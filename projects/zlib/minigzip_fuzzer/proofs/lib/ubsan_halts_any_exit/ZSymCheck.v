(* SPDX-License-Identifier: MIT *)
(* Each program address written below as a symbol or section of Symbols.v plus an offset (symaddr) equals the
   numeral it replaced, on the current pinned binaries: the build checks every one. *)
From Stdlib Require Import ZArith.
From OSSVerify.zlib.minigzip_fuzzer Require Symbols.
Local Open Scope Z_scope.
Example pin_plain_0x10402 : (Symbols.Plain.Sec.s_rodata + 0x16a)%Z = 0x10402 := eq_refl. (* raw-addr-ok: the numeral this pin keeps *)
Example pin_plain_0x104f8 : (Symbols.Plain.Sec.s_rodata + 0x260)%Z = 0x104f8 := eq_refl. (* raw-addr-ok: the numeral this pin keeps *)
Example pin_plain_0x10767 : (Symbols.Plain.Sec.s_rodata + 0x4cf)%Z = 0x10767 := eq_refl. (* raw-addr-ok: the numeral this pin keeps *)
Example pin_plain_0x16720 : (Symbols.Plain.s_gz_uncompress + 0x24)%Z = 0x16720 := eq_refl. (* raw-addr-ok: the numeral this pin keeps *)
Example pin_plain_0x1672c : (Symbols.Plain.s_gz_uncompress + 0x30)%Z = 0x1672c := eq_refl. (* raw-addr-ok: the numeral this pin keeps *)
Example pin_plain_0x5df08 : (Symbols.Plain.s___libc + 0x38)%Z = 0x5df08 := eq_refl. (* raw-addr-ok: the numeral this pin keeps *)
