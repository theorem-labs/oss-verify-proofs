(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Walk RunConst Arr Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation mem := (word -> option byte).
Definition fields j0 j28 j48 j68 j104 j124 j136 mode level strategy direct :=
  [CB 24 j0; C4 (wz mode); CB 12 j28; C4 (wz 0); C4 (wz 8192); CB 16 j48; C4 (wz direct);
   CB 28 j68; C4 (wz level); C4 (wz strategy); CB 16 j104; C4 (wz 0); CB 4 j124; C8 (wz 0); CB 112 j136].
Definition frame p j0 j8 j16 j64 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 :=
  [CB 8 j0; CB 8 j8; CB 8 j16; C8 (wz 0); C8 (wz (p+120)); C8 (wz (shadow_of (p+128)));
   C8 (wz (p+128)); C8 (wz (shadow_of (p+120))); CB 8 j64; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6;
   C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Local Lemma shadow_byte m p i : 0<=p -> p mod 8=0 -> 0<=i<248 -> shz0 psegsAUS m p 248 ->
  ov_read_bytes psegsAUS m (wa (shadow_of (p+i))) 1=Some [Z_to_bv 8 0].
Proof.
  intros positive aligned range zero. unfold shz0 in zero. rewrite nshz_248 in zero by assumption.
  eapply (u8ro_read psegsAUS m (shadow_of p) _ (i/8) _ _ zero).
  - apply nth_error_repeat. lia.
  - lia.
  - f_equal. unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations;lia.
Qed.

Section Initialize.
Context {rc : runConstT}.
Lemma initialize R (Q : machine_state -> Prop) m sp lo p raw junk
    (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 link gp tp t0 t1 t2 fd path mode a1 a2 a3 a4 a5 a6 a7
     t3 t4 t5 t6 : word) F fc :
  0<p -> p+248<=lo -> HIGHMEM_LO<=lo -> lo<=sp -> sp+176<=2^47 -> mem_inv psegsAUS m ->
  gz_blkA m p -> gz_fpA R p -> rng R sp 176 ->
  rw_cells psegsAUS m p [CB 248 junk] ->
  rw_cells psegsAUS m sp (GzipOpenStateAU.saved raw ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
  (forall m' j0 j28 j48 j68 j104 j124 j136 l0 l8 l16 l64,
     rw_cells psegsAUS m' p (fields j0 j28 j48 j68 j104 j124 j136 0 (-1) 0 0) ->
     rw_cells psegsAUS m' sp (frame p l0 l8 l16 l64 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
     munch [(p,p+248);(sp,sp+176)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
     evtF psegsAUS R Q (MS (mkR link (wz sp) gp tp t0 (wz 0) t2 (wz (shadow_of (p+24))) s1 (wz p) (wz 0) (wz (p+96)) (wz (p+100))
       (wz 0) (wz (shadow_of (p+64))) (wz (shadow_of (p+96))) (wz (shadow_of (p+100)))
       (wz (p+24)) fd path mode s6 (wz (p+64)) (wz SHB) s9 s10 s11 t3 t4 t5 t6)
       F (wz (AddrAUS.f_gz_open+0x14c)) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS R Q (MS (mkR link (wz sp) gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7 s2 fd path mode
     s6 s7 (wz SHB) s9 s10 s11 t3 t4 t5 t6) F (wz (AddrAUS.f_gz_open+100)) fc None m (seg_rom psegsAUS)).
Proof.
  intros positive under high room ceiling MI block fp stack HR FR next.
  pose proof block as (aligned & zero & legal). destruct fp as [alloc shadow].
  assert (preserved : forall m', munch [(p,p+248);(sp,sp+176)] m m' -> gz_blkA m' p).
  { intros mx writes. refine (gz_blkA_munch [(p,p+248);(sp,sp+176)] m mx p ltac:(lia) _ block writes).
    intros x band. cbn [outside]. unfold amem_rng in legal. lia. }
  assert (read : forall mx i, munch [(p,p+248);(sp,sp+176)] m mx -> 0<=i<248 ->
    ov_read_bytes psegsAUS mx (wa (shadow_of (p+i))) 1=Some [Z_to_bv 8 0]).
  { intros mx i stores inside. apply shadow_byte; [lia|exact aligned|exact inside|exact (proj1 (proj2 (preserved _ stores)))]. }
  assert (sr : forall i, 0<=i<248 -> rng R (shadow_of (p+i)) 1).
  { intros i inside. rewrite nshz_248 in shadow by lia. eapply rng_sub; [exact shadow| |].
    all: unfold shadow_of;rewrite !Z.shiftr_div_pow2 by lia; change (2^3) with 8; cbn;Z.div_mod_to_equations;lia. }
  pose proof (munch_refl [(p,p+248);(sp,sp+176)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  unfold GzipOpenStateAU.saved in FR. unfold fields,frame in next.
  apply (rw_cells_split_CB psegsAUS _ _ [] 248 _ [] [24;4;12;4;4;16;4;28;4;4;16;4;4;8;112]%nat) in HR; [|reflexivity].
  apply (rw_cells_split_CB psegsAUS _ _ [] 72 _ _ [8;8;8;8;8;8;8;8;8]%nat) in FR; [|reflexivity].
  cbn [mk_CB_cells app] in HR,FR.
  zstep. brF_f Kzero. zstep. replace (Z.land p 7) with 0 by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; exact (eq_sym aligned)). zstep. if_false.
  let check i :=
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      let B := fresh "byte" in let A := fresh "access" in
      pose proof (read mx i ltac:(eassumption) ltac:(lia)) as B;
      pose proof (sr i ltac:(lia)) as A;
      unfold shadow_of in B,A; zstep; zstep; try if_false; clear B A
    end in
  do 3 zstep; check 40; zstep;
  do 3 zstep; check 44; do 6 zstep; check 120; do 2 zstep;
  do 5 zstep; check 128; zstep;
  do 3 zstep; check 24; zstep;
  do 3 zstep; check 96; do 5 zstep; check 100; zstep;
  do 3 zstep; check 64; do 2 zstep.
  unfold shadow_of in next. eapply next; eassumption.
Qed.
End Initialize.
