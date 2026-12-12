(* rb14-reloc c6r1 (                     ): 1.3.1 -> 1.4 round-trip image addresses; source md5                                  *)
(** * ZL2W.U_rt_sd_c6d — plain rt_settings_decode, the c6 case with the format byte fixed (b2 mod 3 = fk).
                ,            (          s3: the c6 cure, split at its case split).  The one-file c6 took
      1,125-1,150 s, over the 900 s lane cap; its walk splits three ways on the format byte b2 mod 3 (sd_pre's
      sd_case3), so each format is now its own file (U_rt_sd_c6f0 .. c6f2) and U_rt_sd_c6 dispatches.  The same
      split as the ASan variant UA_rt_sd_c6d. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Lib.Tac asan_agrees.Lib.Arr asan_agrees.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2 Require Import RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_agrees.ZL2W.RtImage plain_halts.ZL2W.U_rt_settings_decode plain_halts.ZL2W.U_rt_sd_kit.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** rt_sd_case 6, with the premise that the format byte is fk *)
Definition rt_sd_case6f (fk : Z) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (C S p n : Z) (bs junk : list byte),
    (length bs = 6)%nat -> (forall b, nth_error bs 2 = Some b -> bv_unsigned b mod 3 = fk) ->
    a0 = wz C -> a1 = wz S ->
    rw_cells psegs m C [C8 (wz p); C8 (wz n)] ->
    ro_cells psegs m p (map C1 bs) -> length bs = Z.to_nat (Z.min n 6) ->
    rw_cells psegs m S [CB 28 junk] ->
    0 <= p -> p + 6 < 2 ^ 64 -> 0 <= n < 2 ^ 64 ->
    (C + 16 <= p \/ p + 6 <= C) -> (S + 28 <= p \/ p + 6 <= S) -> (C + 16 <= S \/ S + 28 <= C) ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
                 ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7'
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          F (ret_pc ra) fc None m' (seg_rom psegs)
                 /\ munch [(C, C + 16); (S, S + 28)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
                 /\ rw_cells psegs m' C [C8 (wz (p + Z.min n 6)); C8 (wz (n - Z.min n 6))]
                 /\ rw_cells psegs m' S (settings_cells (fst (settings_decode (map (fun b => bv_unsigned b) bs)))))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rt_settings_decode_entry0) fc None m (seg_rom psegs)).

(** a wrapper lia does not look into: the walk's side conditions run lia over the whole context, and the format
    fact must not be there before sd_pre reads the format; the local sd_case3 of each c6f file unwraps it *)
Definition c6_hide (P : Prop) : Prop := P.
