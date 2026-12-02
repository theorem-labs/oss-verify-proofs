(*            (shared C5               , rules                ):                                   ,                 11-15 text                                (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                      (md5         ) with the patch list                                (5 patches). THE NON-WALK PART (split by name): the definitions lhd, lf_A, lfF_C, lfD_C, lf_mem1, lfb_mem14, LFREGS, names and argument lists unchanged; the walk lf_pre_a and the Local tactics lia_hd / side / fr_done / rz are in                             `lhd` and `lf_mem1` (seat b2's citations) are word for word. Read off the both listing (                                        L123957-L124042), NOT walked: lf_A (the call's return), lfb_mem14 (no spill before the six stores), LFREGS (five shadow-address registers). *)
(* ZIB_A, arm group LEN (g-residue,           ): LEN's fast path on the dsl ASan image, the machine's straight-line
   legs around inflate_fast's call (the ASan twin of                   ), in the footprint form (          ):
   - lf_pre_a / lf_pre_b: from LEN's entry +0x14e8 (have >= 6, left >= 258) to inflate_fast's entry: strm's next_out /
     avail_out / next_in / avail_in and the state's hold / bits stored, each behind its shadow check (the field
     addresses come from the frame, their shadow bytes are computed off s8); whave = wsize - left when whave < wsize
     (lf_pre_b); a0 = strm, a1 = wsize, ra = the return +0x15f0. The shadow addresses stay in s3 / s9 / s4 / s5 / s6
     and &avail_in in s2 (LFREGS) for the leg after the call;
   - lf_post: from that return to the dispatch: put (frame 288), next (NF + 32), have, hold, bits and left read back
     from strm / state, s9 = in_desc (frame 392), s4 = S + 144 (frame 360). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* a layout disjunction hidden from lia (each one doubles every lia call's work); lia_hd shows lia one or two of them
   at a time *)
Definition lhd (P : Prop) : Prop := P.
(* BOTH (b3 draft, the split): the walk's Local tactics lia_hd / side / fr_done / rz are in IbA_LenFast2aW.v *)

(* inflate_fast's return address in LEN. zlib 1.4 (unit-d           ): `jal inflate_fast` is at + 0x15ac, so the
   return is + 0x15b0 (1.3.1: + 0x15f0) *)
(* BOTH (b3 draft): `jal inflate_fast` is at inflateBack + 0x16f8 (B:L124009), so the return is + 0x16fc *)
Definition lf_A : Z := (addr! (AddrAU.f_inflateBack + 0x16fc)).
Definition lfF_C : cfg := CFG [] [] [] [AddrAU.f_inflate_fast] [].
Definition lfD_C : cfg := CFG [] [] [] [pcb_disp] [].

(* the stores before the call, in the machine's order (kept as it was: J6A's inflate walks InflA_LenF* / InflG1DiA*
   cite it) *)
Definition lf_mem1 (M : word -> option byte) (ZP S nx have PUT left hold bits : Z) : word -> option byte :=
  wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (ZP + 24)) (Z_to_le_bytes 8 PUT)) (zw (ZP + 32))
                                                 (Z_to_le_bytes 4 left))
                                         (zw ZP) (Z_to_le_bytes 8 nx)) (zw (ZP + 8)) (Z_to_le_bytes 4 have))
                 (zw (S + 96)) (Z_to_le_bytes 8 hold)) (zw (S + 104)) (Z_to_le_bytes 4 bits).

(* inflateBack's own chain at zlib 1.4 (unit-d           ): LEN's entry first spills s4 to frame 240
   (`sd s4,240(s1)` at + 0x14d4); put comes from a2; then lf_mem1's six stores *)
Definition lfb_mem14 (M : word -> option byte) (FA ZP S S4 nx have PUT left hold bits : Z) : word -> option byte :=
  (* BOTH (b3 draft): the both LEN entry (+ 0x1628, B:L123957) spills NOTHING before the six stores (ASan:
     `sd s4,240(s1)`); put is read from its frame cell 328 (B:L123968). The six stores, in the machine's order
     (B:L123969 next_out, L123977 avail_out, L123985 next_in, L123989 avail_in, L123996 hold, L124002 bits), are
     lf_mem1's. FA and S4 stay in the argument list (the name's callers) and are not used. *)
  wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (ZP + 24)) (Z_to_le_bytes 8 PUT)) (zw (ZP + 32))
                                                 (Z_to_le_bytes 4 left))
                                         (zw ZP) (Z_to_le_bytes 8 nx)) (zw (ZP + 8)) (Z_to_le_bytes 4 have))
                 (zw (S + 96)) (Z_to_le_bytes 8 hold)) (zw (S + 104)) (Z_to_le_bytes 4 bits).

(* the registers the leg after the call reads, set by the leg before it (callee-saved across inflate_fast). zlib 1.4:
   s2 = &avail_in, s3 / s4 / s6 / s5 / s8 = the shadow bytes' addresses of next_out / avail_out / avail_in / hold / bits,
   s10 = strm *)
Definition LFREGS (ZP S : Z) (R : bvmap 5 word) : Prop :=
  (* BOTH (b3 draft): the leg after the call reads five shadow-address registers and nothing else of the leg
     before it (B:L124010 s2, L124013 s3, L124029 s4, L124031 s6, L124036 s9); strm and &avail_in come from the
     frame (slots 304 and 256, B:L124022-L124023). ASan had seven conjuncts (x18 = &avail_in, x26 = strm). *)
  getr R 18 = zw ((ZP + 24) / 2 ^ 3 + 2147450880) /\ getr R 19 = zw ((ZP + 32) / 2 ^ 3 + 2147450880)
  /\ getr R 20 = zw ((ZP + 8) / 2 ^ 3 + 2147450880) /\ getr R 22 = zw ((S + 96) / 2 ^ 3 + 2147450880)
  /\ getr R 25 = zw ((S + 104) / 2 ^ 3 + 2147450880).

End FXG.
