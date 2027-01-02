(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzRdOpsNrLeafPfA GzUngetcCutsA GzUngetcWalkChkA
  GzUngetcFrameA GzUngetcWalkA GzUngetcCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation evt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.
Section Ready.
Context {rc:runConstT}.
Lemma retry Q RNG (spz lo p:Z) m l64 l16 sh15
      (ra x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11:word)
      (link gp tp t0 t1 t2 s0 a1 a2 a3 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) F fc :
  0<=spz<2^64 -> 0<p -> mem_inv psegsAS m -> stk psegsAS m lo (spz + -192) ->
  rw_cells psegsAS m (spz + -192) (gzua_frame1 l64 l16 sh15 ra x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11) ->
  nrl_geoA 192 spz lo -> nrl_fpA RNG 192 spz -> (p+248<=spz-192 \/ spz<=p) ->
  gz_blkA m p -> gz_fpA RNG p -> rw_cells psegsAS m (p+76) [C4 (wz 1)] ->
  (forall m' low,
      munch [(spz + -192,spz)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo (spz + -192) ->
      rw_cells psegsAS m' (spz + -192) (gzua_frame0 low ra x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11) ->
      rw_cells psegsAS m' (spz + -112) [C8 (wz (p+120))] ->
      rw_cells psegsAS m' (spz + -128) [C8 sh15] ->
      evt psegsAS RNG Q (MS (mkR (wz GZUA_SEEKT) (wz(spz + -192)) gp tp t0 t1 t2 s0 (wz p) (wz p) (wz 0) (wz 0) a3 (wz(p+120)) a5 a6 a7
        (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz AddrAS.f_gz_error) fc None m' (seg_rom psegsAS))) ->
  evt psegsAS RNG Q (MS (mkR link (wz(spz + -192)) gp tp t0 t1 t2 s0 (wz p) (wz(p+76)) a1 a2 a3 (wz(p+120)) a5 a6 a7
        (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz GZUA_ERRCLR) fc None m (seg_rom psegsAS)).
Proof.
  intros SP P MI ST FR (LO & SP16 & SPH & SPL & IL) (RIMG & RSTK) APART (AL & SZ & RV) (FPB & FPS) C76 K.
  pose proof (munch_refl [(spz + -192,spz)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  pose proof (nshz_248 p ltac:(lia) AL) as count.
  unfold shz0 in SZ; rewrite count in SZ,FPS; unfold shadow_of in SZ,FPS; change (Z.of_nat 31) with 31 in FPS.
  assert (HC:Z.of_nat (length (repeat (Z_to_bv 8 0) 31))=31) by (rewrite repeat_length;reflexivity).
  assert (client:0<p /\ p+248<=2^47) by (unfold amem_rng,HIGHMEM_LO,SHB in RV;lia).
  assert (off:Z.shiftr (p+76) 3+SHB=Z.shiftr p 3+SHB+9).
  { rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations;lia. }
  assert (shadow:0<=Z.shiftr p 3+SHB /\ Z.shiftr p 3+SHB+31<=spz-192).
  { unfold amem_rng,SHB,HIGHMEM_LO in *. rewrite !Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations;lia. }
  set (sv:=Z.shiftr p 3+SHB) in *;clearbody sv.
  pose proof (u8ro_read psegsAS m sv (repeat (Z_to_bv 8 0) 31) 9 (Z_to_bv 8 0)
    (wa (sv+9)) SZ eq_refl ltac:(lia) eq_refl) as RD.
  unfold HIGHMEM_LO in SPL. unfold gzua_frame1,GZUA_ERRCLR,GZUA_SEEKT in *.
  zstep. zstep. rewrite off. zstep. zstep. if_false. zstep. zstep. zstep. if_false. zstep. zstep. zstep. zstep.
  lazymatch type of FR with rw_cells _ ?m' ?sp (CB 64 ?a :: C8 ?b :: CB 8 ?c :: C8 ?d :: ?saves) =>
   let low := constr:([CB 64 a;C8 b;CB 8 c;C8 d]) in
   pose proof (gzua_cells_take _ _ _ low saves FR) as prefix;
   pose proof (gzua_cells_drop _ _ _ low saves FR) as top;
   pose proof (gzua_cells_drop _ _ _ [CB 64 a;C8 b;CB 8 c] (C8 d::saves) FR) as tail;
   pose proof (gzua_cells_drop _ _ _ [CB 64 a] (C8 b::CB 8 c::C8 d::saves) FR) as shadow_slot;
   eapply (K m' (cells_bytes low)); [exact MU|exact WM|exact MI|exact ST| | |];
   [apply (gzua_cells_join _ _ _ [CB 88 (cells_bytes low)] saves);[exact (gzua_cells_flat _ _ _ _ prefix)|exact top]
   |replace (spz + -112) with (sp + Z.of_nat (cells_size [CB 64 a;C8 b;CB 8 c])) by (cbn [cells_size csize Nat.add];lia);
    exact (gzua_cells_take _ _ _ [C8 d] saves tail)
   |replace (spz + -128) with (sp + Z.of_nat (cells_size [CB 64 a])) by (cbn [cells_size csize Nat.add];lia);
    exact (gzua_cells_take _ _ _ [C8 b] (CB 8 c::C8 d::saves) shadow_slot)]
  end.
Qed.
End Ready.
