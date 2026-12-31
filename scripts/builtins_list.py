"""The built-ins, as Cronch/Goal.lean lists them (protocol spec/languages/lean4.md, "The Built-in Table")."""

BUILTINS = ["Nat", "Nat.zero", "Nat.succ", "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod", "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight", "String", "String.ofList", "Char", "Char.ofNat", "List", "List.nil", "List.cons", "Bool", "Bool.true", "eagerReduce", "Eq", "Quot", "Quot.mk", "Quot.lift", "Quot.ind", "outParam", "semiOutParam", "optParam", "autoParam", "propext", "Quot.sound", "Classical.choice", "Not", "Ne", "GT.gt", "LT.lt", "GE.ge", "LE.le", "False",
            "Array.mk", "ByteArray", "ByteArray.size", "ByteArray.getAsNat!", "UInt8", "UInt8.ofNat"]
