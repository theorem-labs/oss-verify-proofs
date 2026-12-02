(*                        (row A_S01_T,    ; api r2         , ASan pin         , lps         ): D17b/DUA/Tr2/Sp/A_tr_T0.v = the r2
   walk of target_run's ASan prologue, part 1: target_run+0x0 up to __asan_stack_malloc_5's entry (the flag on: uar_on).
   WRITTEN ANEW for the r2 code (the 11-15 D17b/DUA/Sp/A_tr_T0.v of         keeps every proof as replay text: its statements
   only are read, through the replay filter; its names are kept). r2 code (symbol + offset):
     +0x0 addi sp,-704 ; sd zero,0(sp) ; the 13 saves at 600..696(sp) ; addi s0,sp,704 ; andi sp,sp,-32 ; mv s1,sp ;
     sd a3,352(s1) ; sd a2,344(s1) ; mv s4,a1 ; auipc a1 ; auipc a2 ; ld a2 (the UAR flag's .got) ; ld a1 (the shadow
     base's .got) ; lw a2,0(a2) ; ld a1,0(a1) ; sd a1,456(s1) ; mv s6,a0 ; beqz a2 (+0x74, not taken) ; li a0,1568 ;
     jal __asan_stack_malloc_5 (+0x7c).
   r2 DIFFERENCES from the 11-15 statement: config_len in s4 and cfgA in s6 (11-15: s9 / s4); the shadow base in a1 and in
   the s1 slot 456 = word 57 (11-15: in s8); the return label A_TR_SM5RA is target_run+0x80 (the jal is at +0x7c). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the evtF steps *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition A_TR_T0 : Z := AddrA.f_target_run.
Definition A_TR_SM5RA : Z := AddrA.f_target_run + 0x80.   (* r2: the ra of [jal __asan_stack_malloc_5] at +0x7c *)

(** ** Cell-list plumbing (the 11-15 names) *)
Lemma rw_cells_skipT : forall m A cs k, rw_cells psegs m A cs -> rw_cells psegs m (A + Z.of_nat (cells_size (firstn k cs))) (skipn k cs).
Proof.
  intros m A cs k H. rewrite <- (firstn_skipn k cs) in H. apply (proj1 (rw_cells_app psegs m A _ _)) in H. destruct H as [_ H]. exact H.
Qed.
Lemma rw_cells_takeT : forall m A cs k, rw_cells psegs m A cs -> rw_cells psegs m A (firstn k cs).
Proof.
  intros m A cs k H. rewrite <- (firstn_skipn k cs) in H. apply (proj1 (rw_cells_app psegs m A _ _)) in H. destruct H as [H _]. exact H.
Qed.

(** a word list is the list of its own entries: the form in which a store finds its cell *)
Lemma zs_nth_eta : forall zs : list Z, zs = map (fun i => nth i zs 0) (seq 0 (length zs)).
Proof.
  induction zs as [|z zs IH]; [reflexivity|]. cbn [length seq map nth]. f_equal.
  rewrite <- seq_shift, map_map. cbn. exact IH.
Qed.

(** the words of an explicit cell list *)
Ltac zs_of cs :=
  lazymatch cs with
  | @nil cell => constr:(@nil Z)
  | C8 (Z_to_bv 64 ?z) :: ?r => let t := zs_of r in constr:(z :: t)
  end.

(** a byte block of 8 k bytes as k words (the 11-15 name; over the ASan image's segments) *)
Lemma cb_wordsT : forall m A k n bs, n = (8 * k)%nat -> rw_cells psegs m A [CB n bs] -> rw_cells psegs m A (zcells (zjunks k bs)).
Proof.
  intros m A k n bs -> H.
  assert (L : length bs = (8 * k)%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  eapply rw_cells_recast; [exact H| apply zcells_wf| |].
  - rewrite zcells_bytes_junks by exact L. cbn [cells_bytes cbytes]. rewrite app_nil_r. reflexivity.
  - rewrite zcells_size, zjunks_length. cbn [cells_size csize]. lia.
Qed.

(** `andi sp,sp,-32` on SPE - 704, as the machine's mask reads (the 11-15 name) *)
Lemma land_m32_s1 : forall SPE, 704 <= SPE <= 2^47 -> Z.land (SPE + -704) 18446744073709551584 = tr_s1 SPE.
Proof.
  intros SPE H. unfold tr_s1, A_TR_REAL. replace (SPE + -704) with (SPE - 704) by lia.
  apply Z.bits_inj'. intros n Hn. rewrite !Z.land_spec.
  destruct (Z.ltb_spec n 64) as [Hl|Hl].
  - f_equal. change 18446744073709551584 with (Z.lxor (Z.ones 64) 31). change (-32) with (Z.lnot 31).
    rewrite Z.lxor_spec, Z.lnot_spec by lia. rewrite Z.ones_spec_low by lia. reflexivity.
  - assert (X : Z.testbit (SPE - 704) n = false).
    { apply Z.testbit_false; [lia|]. rewrite Z.div_small; [reflexivity|]. split; [lia|].
      apply Z.lt_le_trans with (2^64); [lia| apply Z.pow_le_mono_r; lia]. }
    rewrite X. reflexivity.
Qed.

Lemma rw_cells_nilT : forall m A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

Lemma sx32_one : sx32 (Z_to_bv 64 1) = Z_to_bv 64 1.
Proof. vm_compute. reflexivity. Qed.

Lemma rw_eqaT : forall m a b cs, rw_cells psegs m a cs -> a = b -> rw_cells psegs m b cs.
Proof. intros m a b cs H E. subst b. exact H. Qed.

(** the carved 720 bytes in the two layouts of s1 = (SPE - 704) & -32: (A) s1 = SPE - 704: 16 junk bytes, the 75 frame words,
    the 13 save words; (B) s1 = SPE - 720: the 75 frame words, 16 junk bytes, the 13 save words *)
Lemma frame_recastA : forall m SPE junk, rw_cells psegs m (SPE + -720) [CB 720 junk] ->
  exists (j0 : list byte) (ws sv : list Z), length ws = 75%nat /\ length sv = 13%nat
    /\ rw_cells psegs m (SPE + -720) [CB 16 j0] /\ rw_cells psegs m (SPE + -704) (zcells ws) /\ rw_cells psegs m (SPE + -104) (zcells sv).
Proof.
  intros m SPE junk H.
  pose proof (rw_cells_split_CB psegs m _ [] 720 junk [] [16; 600; 104]%nat H eq_refl) as R. cbn [app mk_CB_cells] in R.
  apply (proj1 (rw_cells_app psegs _ _ [_] _)) in R. destruct R as [R1 R]. cbn [cells_size csize Nat.add] in R.
  apply (proj1 (rw_cells_app psegs _ _ [_] _)) in R. destruct R as [R2 R3]. cbn [cells_size csize Nat.add] in R3.
  pose proof (cb_wordsT m _ 75 _ _ eq_refl R2) as W2. pose proof (cb_wordsT m _ 13 _ _ eq_refl R3) as W3.
  do 3 eexists. split; [apply zjunks_length|]. split; [apply zjunks_length|].
  split; [exact R1|]. split; [eapply rw_eqaT; [exact W2| lia]| eapply rw_eqaT; [exact W3| lia]].
Qed.
Lemma frame_recastB : forall m SPE junk, rw_cells psegs m (SPE + -720) [CB 720 junk] ->
  exists (j0 : list byte) (ws sv : list Z), length ws = 75%nat /\ length sv = 13%nat
    /\ rw_cells psegs m (SPE + -720) (zcells ws) /\ rw_cells psegs m (SPE + -120) [CB 16 j0] /\ rw_cells psegs m (SPE + -104) (zcells sv).
Proof.
  intros m SPE junk H.
  pose proof (rw_cells_split_CB psegs m _ [] 720 junk [] [600; 16; 104]%nat H eq_refl) as R. cbn [app mk_CB_cells] in R.
  apply (proj1 (rw_cells_app psegs _ _ [_] _)) in R. destruct R as [R1 R]. cbn [cells_size csize Nat.add] in R.
  apply (proj1 (rw_cells_app psegs _ _ [_] _)) in R. destruct R as [R2 R3]. cbn [cells_size csize Nat.add] in R3.
  pose proof (cb_wordsT m _ 75 _ _ eq_refl R1) as W1. pose proof (cb_wordsT m _ 13 _ _ eq_refl R3) as W3.
  do 3 eexists. split; [apply zjunks_length|]. split; [apply zjunks_length|].
  split; [exact W1|]. split; [eapply rw_eqaT; [exact R2| lia]| eapply rw_eqaT; [exact W3| lia]].
Qed.

(** ** tr_T0: target_run's entry -> __asan_stack_malloc_5's entry *)
Section TrT0.
Context {rc : runConstT}.

Lemma A_tr_T0 : forall (RNG : footprint) (Q : machine_state -> Prop) (SPE lo cfgA Lc payA PL : Z) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32) (ra gp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  AddrA.img_hi <= lo -> lo + 720 <= SPE -> SPE <= 2^47 -> SPE mod 16 = 0 ->
  stk psegs m lo SPE -> mem_inv psegs m ->
  shbase_ok psegs m -> uar_on psegs m ->
  rw_cells psegs m RtCellsA.A_UARGOT [C8 (Z_to_bv 64 A_UAR)] ->
  ExecF.rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> ExecF.rng RNG (SPE - 720) 720 ->
  (forall (m' : word -> option byte) (ws : list Z) (fsv top pad : list cell),
     length ws = 75%nat -> nth 43 ws 0 = payA -> nth 44 ws 0 = PL -> nth 57 ws 0 = SHB ->
     rw_cells psegs m' (tr_s1 SPE) (zcells ws) ->
     cells_size fsv = 104%nat -> Z.of_nat (cells_size top) = SPE - (tr_s1 SPE + 704) ->
     fsv ++ top = pad ++ saves_cells s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra ->
     rw_cells psegs m' (tr_s1 SPE + 600) fsv -> rw_cells psegs m' (tr_s1 SPE + 704) top ->
     stk psegs m' lo (SPE - 720) ->
     munch [(SPE - 720, SPE)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     ExecF.evtF psegs RNG Q
       (MS (mkR (Z_to_bv 64 A_TR_SM5RA) (Z_to_bv 64 (tr_s1 SPE)) gp (Z_to_bv 64 RATP_A) t0 t1 t2 (Z_to_bv 64 SPE)
                (Z_to_bv 64 (tr_s1 SPE)) (Z_to_bv 64 1568) (Z_to_bv 64 SHB) (Z_to_bv 64 1) (Z_to_bv 64 PL) a4 a5 a6 a7
                s2 s3 (Z_to_bv 64 Lc) s5 (Z_to_bv 64 cfgA) s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrA.f___asan_stack_malloc_5) fc None m' (seg_rom psegs))) ->
  ExecF.evtF psegs RNG Q
    (MS (mkR ra (Z_to_bv 64 SPE) gp (Z_to_bv 64 RATP_A) t0 t1 t2 s0 s1 (Z_to_bv 64 cfgA) (Z_to_bv 64 Lc) (Z_to_bv 64 payA)
             (Z_to_bv 64 PL) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 A_TR_T0) fc None m (seg_rom psegs)).
Proof.
  intros until t6. intros LO0 LOS SPB SP16 ST MI SHO UAR UARG RIMG RFR K.
  unfold A_TR_T0, A_TR_SM5RA in *.
  pose proof (munch_refl [(SPE - 720, SPE)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  destruct SHO as [SHG SHV]. unfold uar_on in UAR.
  unfold A_SHGOT, A_SHVAR, A_UAR, RtCellsA.A_UARGOT in *.
  (* +0x0 addi sp,-704 *)
  zstep.
  carve_frame 720%nat ST.
  destruct (tr_s1_cases SPE ltac:(lia) SP16) as [[E|E] S32].
  - (* (A) s1 = SPE - 704 *)
    destruct (frame_recastA m SPE junk FR) as (j0 & ws & sv & LW & LS & J0 & WW & SV). clear FR.
    rewrite (zs_nth_eta ws), LW in WW. unfold zcells in WW. cbn [seq map] in WW.
    rewrite (zs_nth_eta sv), LS in SV. unfold zcells in SV. cbn [seq map] in SV.
    (* sd zero,0(sp) ; the 13 saves ; addi s0,sp,704 ; andi sp,sp,-32 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep.
    rewrite land_m32_s1 by lia. rewrite E. replace (SPE - 704) with (SPE + -704) by lia.
    (* mv s1,sp ; sd a3,352(s1) ; sd a2,344(s1) ; mv s4,a1 ; auipc a1 ; auipc a2 ; ld a2 (UAR .got) ; ld a1 (shadow .got) ;
       lw a2,0(a2) ; ld a1,0(a1) ; sd a1,456(s1) ; mv s6,a0 ; beqz a2 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    (* beqz a2 with a2 = the flag word 1 (uar_on): not taken *)
    replace (bv_eqb (sx32 (Z_to_bv 64 1)) z64) with false by (vm_compute; reflexivity). cbv iota.
    (* li a0,1568 ; jal __asan_stack_malloc_5 *)
    zstep. zstep.
    rewrite sx32_one. change z64 with (Z_to_bv 64 0) in WW.
    replace (tr_s1 SPE) with (SPE + -704) in K by lia.
    lazymatch type of WW with rw_cells _ _ _ ?cs =>
      let zs := zs_of cs in
      eapply (K _ zs (saves_cells s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) [] []) end;
      [ reflexivity | reflexivity | reflexivity | reflexivity | exact WW | reflexivity | cbn; lia | reflexivity
      | eapply rw_eqaT; [exact SV| lia] | apply rw_cells_nilT; lia | exact ST | exact MU | exact WM | exact MI ].
  - (* (B) s1 = SPE - 720 *)
    destruct (frame_recastB m SPE junk FR) as (j0 & ws & sv & LW & LS & WW & J0 & SV). clear FR.
    rewrite (zs_nth_eta ws), LW in WW. unfold zcells in WW. cbn [seq map] in WW.
    rewrite (zs_nth_eta sv), LS in SV. unfold zcells in SV. cbn [seq map] in SV.
    (* sd zero,0(sp) ; the 13 saves ; addi s0,sp,704 ; andi sp,sp,-32 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep.
    rewrite land_m32_s1 by lia. rewrite E. replace (SPE - 720) with (SPE + -720) by lia.
    (* mv s1,sp ; sd a3,352(s1) ; sd a2,344(s1) ; mv s4,a1 ; auipc a1 ; auipc a2 ; ld a2 ; ld a1 ; lw a2,0(a2) ;
       ld a1,0(a1) ; sd a1,456(s1) ; mv s6,a0 ; beqz a2 *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    replace (bv_eqb (sx32 (Z_to_bv 64 1)) z64) with false by (vm_compute; reflexivity). cbv iota.
    (* li a0,1568 ; jal __asan_stack_malloc_5 *)
    zstep. zstep.
    rewrite sx32_one. change z64 with (Z_to_bv 64 0) in WW.
    replace (tr_s1 SPE) with (SPE + -720) in K by lia.
    pose proof (rw_cells_takeT _ _ _ 11 SV) as SVa. pose proof (rw_cells_skipT _ _ _ 11 SV) as SVb.
    cbn [firstn skipn cells_size csize Nat.add] in SVa, SVb.
    assert (FSV : rw_cells psegs m0 (SPE + -120) ([CB 16 j0] ++ firstn 11 (saves_cells s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))).
    { apply (proj2 (rw_cells_app psegs m0 _ _ _)). split; [exact J0|]. cbn [cells_size csize Nat.add].
      eapply rw_eqaT; [exact SVa| lia]. }
    lazymatch type of WW with rw_cells _ _ _ ?cs =>
      let zs := zs_of cs in
      eapply (K _ zs ([CB 16 j0] ++ firstn 11 (saves_cells s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
                      (skipn 11 (saves_cells s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)) [CB 16 j0]) end;
      [ reflexivity | reflexivity | reflexivity | reflexivity | exact WW
      | destruct J0 as [[JW _] _]; cbn in JW |- *; destruct JW as [JL _]; lia
      | cbn; lia | rewrite <- app_assoc, firstn_skipn; reflexivity
      | eapply rw_eqaT; [exact FSV| lia] | eapply rw_eqaT; [exact SVb| cbn; lia] | exact ST | exact MU | exact WM | exact MI ].
Qed.
End TrT0.
