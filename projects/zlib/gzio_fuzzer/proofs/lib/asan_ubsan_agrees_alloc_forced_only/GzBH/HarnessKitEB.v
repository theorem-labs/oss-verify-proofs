(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS
  ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs D_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzClose GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB WalkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzAW Require Import GzSzA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import HarnessB HarnessDefsP HarnessKitB.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** The harness's cells after a call that kept every byte at or above its sp, its fake frame's first 248 bytes and
    the frame's 32 shadow bytes (class 2 on the both image), and gave errno's cell back.  The handle [file] and the
    flag [live8] of the cell at sp1 + 8 are the same after it (HarnessKitB's [hcells_afterA]). *)
Lemma hcells_afterEA : forall (m m' : mem) (usp sp1 f file : Z) (live8 : bool) (rsav : list word),
  hcellsP m usp sp1 f file live8 rsav ->
  (forall x : word, sp1 - 96 <= bv_unsigned x -> m' x = m x) ->
  (forall x : word, f <= bv_unsigned x < f + 248 -> m' x = m x) ->
  (forall x : word, shad f <= bv_unsigned x < shad (f + 256) -> m' x = m x) ->
  (exists ve, rw_cells bsegs m' D_defs.ERRNO_A [C4 ve]) ->
  0 <= f -> sp1 + 136 <= usp - 104 ->
  hcellsP m' usp sp1 f file live8 rsav.
Proof.
  intros m m' usp sp1 f file live8 rsav HC AB FK SH (ve' & KE) F0 SU.
  destruct HC as ((j0 & j16 & j1 & w8 & H1 & HW8) & (vb & HV & VB) & (jb & H2) & H3 & H4 & H5 & H6 & H7 & (jv & H8)
                  & (jw & H9w) & (je & H9) & _).
  assert (FS : f ≫ 3 + 2147450880 = shad f) by (unfold shad, SHB; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (FS1 : shad (f + 256) = shad f + 32) by (unfold shad; Z.div_mod_to_equations; lia).
  refine (conj (ex_intro _ j0 (ex_intro _ j16 (ex_intro _ j1 (ex_intro _ w8 (conj _ HW8)))))
            (conj (ex_intro _ vb (conj _ VB)) (conj (ex_intro _ jb _) (conj _
            (conj H4 (conj _ (conj _ (conj _ (conj (ex_intro _ jv _) (conj (ex_intro _ jw _) (conj (ex_intro _ je _)
            (ex_intro _ ve' KE)))))))))))).
  - apply (rw_cells_agree_nw bsegs m m' sp1 _ H1). intros x Hx. apply AB. lia.
  - apply (rw_cells_agree_nw bsegs m m' (sp1 + 128) _ HV). intros x Hx. apply AB. lia.
  - apply (rw_cells_agree_nw bsegs m m' (sp1 + 136) _ H2). intros x Hx. apply AB. lia.
  - apply (rw_cells_agree_nw bsegs m m' (usp - 104) _ H3). intros x Hx. apply AB. lia.
  - apply (rw_cells_agree_nw bsegs m m' f _ H5). intros x Hx. apply FK. cbn in Hx. lia.
  - apply (rw_cells_agree_nw bsegs m m' (f + 32) _ H6). intros x Hx. apply FK. cbn in Hx. lia.
  - rewrite FS in H7 |- *. apply (rw_cells_agree_nw bsegs m m' (shad f) _ H7). intros x Hx. apply SH.
    rewrite FS1. cbn in Hx. lia.
  - apply (rw_cells_agree_nw bsegs m m' (sp1 - 96) _ H8). intros x Hx. apply AB. lia.
  - apply (rw_cells_agree_nw bsegs m m' (f + 64) _ H9w). intros x Hx. apply FK. cbn in Hx. lia.
  - apply (rw_cells_agree_nw bsegs m m' (f + 128) _ H9). intros x Hx. apply FK. cbn in Hx. lia.
Qed.

Section KitE.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable cl_push : Cl -> Z * nat -> Cl.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
(** The open handle's potential (HarnessDefsP's [hpot]). *)
Variable hpot : option G -> Z.
Hypothesis LAWS : env_laws bsegs addr env frame client.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis PUSH : cl_push_laws addr env frame client cl_live cl_frames cl_push.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis LV24 : forall fn, (lv_of fn <= 24)%nat.

Local Notation hworldA :=
  (hworldA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation envA := (env_A addr env cl_live cl_frames RT).
Local Notation gzf := (gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned := (GzContracts.owned dblocks iblocks).

(** The world at one more operation done, from a call's post at ERRNO_IV that gives errno's cell back ([hw_afterA]
    with the footprint ERRNO_IV), at the amortized credit (HarnessKitB's [hw_afterAr]; [hw_afterEA]: a constant-form
    call whose result's potential is no larger). *)
Lemma hw_afterEAr : forall (i : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G)
    (file dp : Z) (pre rest : list Z) (fn : gz_fn) (s' : St) (m' : mem) (Σ' : rts RT) (r' : option G),
  (i <= 1)%nat ->
  0 < zlen (pre ++ rest) -> hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pre ++ rest) ->
  envA Σ' (cl_push c (f, 2%nat)) s' m' (owned r') (wz (sp1 - 96)) tp lo ->
  frame (cl_push c (f, 2%nat)) s s' m m' (wz (sp1 - 96)) ERRNO_IV ->
  (exists ve, rw_cells bsegs m' D_defs.ERRNO_A [C4 ve]) ->
  rt_after_f RT Σ' (bv_unsigned (wz (sp1 - 96))) lo m m' ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_credit RT Σ - (hpot r + cr_of fn) + hpot r' <= rt_credit RT Σ' ->
  rt_sp0 RT Σ' = rt_sp0 RT Σ ->
  rt_vsh RT Σ' = rt_vsh RT Σ ->
  (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv_of fn)%nat ->
  gzf s' m' file r' -> mode_ok r' -> api_ok r' -> sz_ok r' ->
  hworldA (S i) (fs ++ [fn]) c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s' m' Σ' r' file (dp + zlen pre) rest.
Proof using AF LAWS CLAWS PUSH L_csub LV24.
  intros until r'. intros HI ZPR HW EN' FRM' HE' RAF FRS' CR' SP0' VS' LV' GZF' MOK' API' SZ'.
  destruct HW as (E0 & A0 & FR & EN & GZF & MOK & API & HC & DATA & DRNG & ACC & CL & DPOS & DLO & DLEN & HW16).
  destruct HW16 as (S1 & S2 & S3 & S4 & S5 & F1 & F2 & F3 & F4 & AR & MI & STK & FRS & SP0 & LEN & CR & LV
                    & LOW & B2 & B3 & B4 & INC & NFA & VSH & LVS & C0 & _).
  pose proof PUSH as (P1 & P2 & _ & _ & P5 & _ & P7 & P8 & P9).
  pose proof LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & L_trans & L_mono & L_above & _ & _).
  pose proof CLAWS as (L_cfr & L_ckeep & _).
  destruct RAF as (AR' & MI' & STK').
  pose proof STK as (LO0 & _ & _).
  unfold FUZZ_STACK_GZ, USTACK_TOP in S4, S5.
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  assert (EUU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  rewrite EUS in STK'.
  assert (ZA : zlen (pre ++ rest) = zlen pre + zlen rest) by (unfold zlen; rewrite length_app; lia).
  assert (ZP : 0 <= zlen pre) by (unfold zlen; lia).
  assert (ZR : 0 <= zlen rest) by (unfold zlen; lia).
  rewrite ZA in ACC, CL, DLO, DLEN, INC.
  (* errno lies in the image's statics: below the stack, apart from the fake frame and the live chunks *)
  pose proof errno_below as EB. pose proof errno_above as EA.
  pose proof (af_sp0_range RT AF Σ m AR) as (SPR & _).
  pose proof (af_frames_range RT AF Σ m f 2%nat AR ltac:(rewrite FRS; left; reflexivity)) as (_ & _ & FRG & _).
  rewrite fs_size_2 in FRG.
  (* the frame since the entry, at c *)
  pose proof (P5 c (f, 2%nat) s s' m m' (wz (sp1 - 96)) ERRNO_IV FRM') as FRc.
  assert (FRu : frame c s s' m m' (wz usp) ERRNO_IV).
  { apply (L_mono c s s' m m' (wz usp) (wz (sp1 - 96)) ERRNO_IV ERRNO_IV);
      [exact FRc | rewrite EUS, EUU; lia | intros x H; exact H]. }
  pose proof (L_trans c s0st s s' m00 m m' (wz usp) ERRNO_IV FR FRu) as FR'.
  (* what the call keeps: above sp, the pushed frame and its shadow, the input *)
  assert (INF : In (f, 2%nat) (cl_frames (cl_push c (f, 2%nat)))) by (rewrite P2; left; reflexivity).
  assert (AB : forall x : word, sp1 - 96 <= bv_unsigned x -> m' x = m x).
  { intros x Hx. apply (L_above _ s s' m m' (wz (sp1 - 96)) ERRNO_IV x FRM'); [rewrite EUS; lia|].
    apply errno_out. right. lia. }
  assert (FK : forall x : word, f <= bv_unsigned x < f + 248 -> m' x = m x).
  { intros x Hx. apply (P8 _ s s' m m' (wz (sp1 - 96)) ERRNO_IV f 2%nat x FRM' INF ltac:(lia));
      [left; rewrite fs_size_2; lia | apply errno_out; lia]. }
  assert (SF : 2147450880 <= shad f)
    by (unfold shad, SHB; pose proof (Z.div_pos f 8 ltac:(lia) ltac:(lia)); lia).
  assert (SH : forall x : word, shad f <= bv_unsigned x < shad (f + 256) -> m' x = m x).
  { intros x Hx. apply (P8 _ s s' m m' (wz (sp1 - 96)) ERRNO_IV f 2%nat x FRM' INF ltac:(lia));
      [right; rewrite fs_size_2; lia | apply errno_out; right; unfold D_defs.ERRNO_A, D_defs.TP_A; lia]. }
  assert (EF0 : (0 <? zlen (pre ++ rest)) || (0 <? Z.of_nat i) = true) by (apply Bool.orb_true_iff; left; apply Z.ltb_lt; exact ZPR). assert (EF1 : (0 <? zlen rest) || (0 <? Z.of_nat (S i)) = true) by (apply Bool.orb_true_iff; right; apply Z.ltb_lt; lia). rewrite EF0 in HC. assert (HC' : hcellsP m' usp sp1 f file ((0 <? zlen rest) || (0 <? Z.of_nat (S i))) rsav) by (rewrite EF1; apply (hcells_afterEA m m'); try assumption; lia).
  (* the input left *)
  unfold gz_bytes in DATA. rewrite map_app in DATA. apply bytes_at_app in DATA. destruct DATA as [_ DATA].
  rewrite length_map in DATA. fold (gz_bytes rest) in DATA.
  apply Forall_app in DRNG. destruct DRNG as [_ DRNG].
  assert (CLs : client (cl_push c (f, 2%nat)) s (wz (sp1 - 96)) (dp + zlen pre) (zlen rest))
    by (apply (L_csub _ s (wz (sp1 - 96)) dp (zlen pre + zlen rest)); [exact CL | lia | lia | lia]).
  assert (KP : forall x : word, dp + zlen pre <= bv_unsigned x < dp + zlen pre + zlen rest -> m' x = m x).
  { intros x Hx. destruct (INC ltac:(lia)) as (p & n & IN & P1' & P2').
    pose proof EN as (_ & _ & _ & ICL0 & _).
    assert (IN0 : In (p, n) (rt_live RT Σ)) by (apply ICL0; rewrite P1; exact IN).
    pose proof (af_live_range RT AF Σ m p n AR IN0) as (_ & _ & LR).
    apply (L_ckeep _ s s' m m' (wz (sp1 - 96)) ERRNO_IV (dp + zlen pre) (zlen rest) x FRM' CLs); [lia|].
    apply errno_out. lia. }
  pose proof (L_cfr _ s s' m m' (wz (sp1 - 96)) ERRNO_IV (dp + zlen pre) (zlen rest) FRM' CLs) as CL'.
  assert (INC' : 0 < zlen rest -> exists p n, In (p, n) (cl_live c) /\ p <= dp + zlen pre /\ dp + zlen pre + zlen rest <= p + n).
  { intros Z1. destruct (INC ltac:(lia)) as (p & n & IN & P1' & P2'). exists p, n. split; [exact IN | lia]. }
  assert (DA' : bytes_at bsegs m' (dp + zlen pre) (gz_bytes rest) /\ (0 < zlen rest -> acc bsegs m' (dp + zlen pre) (zlen rest))).
  { destruct (Z_lt_le_dec 0 (zlen rest)) as [Z1|Z1].
    - destruct (INC' Z1) as (p & n & IN & Q1 & Q2).
      pose proof EN' as (_ & _ & _ & ICL & _).
      assert (IN' : In (p, n) (rt_live RT Σ')) by (apply ICL; rewrite P1; exact IN).
      exact (input_afterA RT AF Σ' m m' (dp + zlen pre) rest p n DATA KP AR' IN' Q1 Q2).
    - split; [| intros; lia].
      apply (bytes_at_agree bsegs m m' (dp + zlen pre) _ DATA). intros x Hx. apply KP.
      unfold gz_bytes in Hx. rewrite length_map in Hx. unfold zlen in *. lia. }
  destruct DA' as (DATA' & ACC').
  refine (conj E0 (conj A0 (conj FR' (conj EN' (conj GZF' (conj MOK' (conj API' (conj HC'
    (conj DATA' (conj DRNG (conj ACC' (conj CL' (conj _ (conj _ (conj _ (conj S1 (conj S2 (conj S3 (conj _
    (conj _ (conj F1 (conj F2 (conj F3 (conj F4 (conj AR' (conj MI' (conj STK' (conj _ (conj _ (conj _ (conj _
    (conj _ (conj LOW (conj B2 (conj B3 (conj B4 (conj INC' (conj NFA (conj _ (conj LVS (conj C0 SZ'))))))))))))))))))))
    ))))))))))))))))))))).
  - lia.
  - lia.
  - lia.
  - unfold FUZZ_STACK_GZ. lia.
  - unfold USTACK_TOP. lia.
  - rewrite FRS', FRS. reflexivity.
  - rewrite SP0', SP0. reflexivity.
  - rewrite length_app. cbn [length]. lia.
  - rewrite map_app, fold_right_app. cbn [map fold_right]. rewrite (fold_add_acc (map cr_of fs) (cr_of fn + 0)). lia.
  - pose proof (LV24 fn). unfold live_used in *. lia.
  - rewrite VS'. exact VSH.
Qed.

(** [hw_afterEAr] for a call charged its table entry with no refund, whose result's potential is no larger. *)
Lemma hw_afterEA : forall (i : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G)
    (file dp : Z) (pre rest : list Z) (fn : gz_fn) (s' : St) (m' : mem) (Σ' : rts RT) (r' : option G),
  (i <= 1)%nat ->
  0 < zlen (pre ++ rest) -> hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pre ++ rest) ->
  envA Σ' (cl_push c (f, 2%nat)) s' m' (owned r') (wz (sp1 - 96)) tp lo ->
  frame (cl_push c (f, 2%nat)) s s' m m' (wz (sp1 - 96)) ERRNO_IV ->
  (exists ve, rw_cells bsegs m' D_defs.ERRNO_A [C4 ve]) ->
  rt_after_f RT Σ' (bv_unsigned (wz (sp1 - 96))) lo m m' ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_credit RT Σ - cr_of fn <= rt_credit RT Σ' -> hpot r' <= hpot r ->
  rt_sp0 RT Σ' = rt_sp0 RT Σ ->
  rt_vsh RT Σ' = rt_vsh RT Σ ->
  (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv_of fn)%nat ->
  gzf s' m' file r' -> mode_ok r' -> api_ok r' -> sz_ok r' ->
  hworldA (S i) (fs ++ [fn]) c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s' m' Σ' r' file (dp + zlen pre) rest.
Proof using AF LAWS CLAWS PUSH L_csub LV24.
  intros until r'. intros HI ZPR HW EN' FRM' HE' RAF FRS' CR' HP' SP0' VS' LV' GZF' MOK' API' SZ'.
  exact (hw_afterEAr i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp pre rest fn s' m' Σ' r' HI ZPR HW EN' FRM'
           HE' RAF FRS' ltac:(lia) SP0' VS' LV' GZF' MOK' API' SZ').
Qed.

End KitE.

Section CallJoinE.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable cl_push : Cl -> Z * nat -> Cl.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
Variable hpot : option G -> Z.
Variables (pc_of stack_of : gz_fn -> Z).
Hypothesis LAWS : env_laws bsegs addr env frame client.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis PUSH : cl_push_laws addr env frame client cl_live cl_frames cl_push.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis CRED : credit_budget fk_of cr_of.
Hypothesis LV24 : forall fn, (lv_of fn <= 24)%nat.
Hypothesis STKB : forall fn, 0 <= stack_of fn /\ stack_of fn + 368 <= FUZZ_STACK_GZ.
Local Notation gzf := (gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Hypothesis HPOT0 : forall (s : St) (m : mem) (file : Z) (r : option G), gzf s m file r -> api_ok r -> 0 <= hpot r.

Local Notation hworldA :=
  (hworldA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation at_joinA :=
  (at_joinA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation gz_contract_A :=
  (GzContractsB.gz_contract_A pc_of stack_of addr dblocks iblocks env frame cl_live cl_frames RT nstep fk_of cr_of
     lv_of).

(** [call_branchA] for a callee whose footprint is ERRNO_IV and whose [R] gives errno's cell back. *)

Local Notation gz_contract_Acr :=
  (GzContractsB.gz_contract_Acr pc_of stack_of addr dblocks iblocks env frame cl_live cl_frames RT nstep fk_of lv_of).

(** [call_branchEA] for a refund-form callee ([gz_contract_Acr]; the write side's gzseek): the charge is
    at most the entry handle's potential and the call's table entry, and the refund covers the result's potential
    (HarnessKitB's [call_branchAr] at ERRNO_IV). *)
Lemma call_branchEAr : forall {A : Type} (fn : gz_fn) (cr : Z) (rf : A -> Z) (act : @M St A)
    (kont : A -> @M St (option G * bool)) (hd : A -> option G) (stop : A -> bool)
    (pre : Cl -> St -> mem -> word -> word -> word -> word -> word -> word -> word -> word -> word -> Prop)
    (Bs : Cl -> St -> mem -> word -> list (Z * Z)) (R : A -> St -> mem -> word -> Prop) (kk : Z)
    (k : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z) (gp tp : word)
    (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G) (file dp : Z)
    (pin rest : list Z) (RA : Z) (s5v s6v s9v s10v s11v : word) (F : bvmap 5 word) (fc : bv 32) (PMc : Model -> Prop)
    (ms0 : machine_state) (cf : config),
  (k <= 1)%nat ->
  0 < zlen (pin ++ rest) -> hworldA (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pin ++ rest) ->
  frm0 fc -> croomP k r -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc (eq ms0) cf ->
  gz_contract_Acr fn cr rf r act ERRNO_IV hd pre Bs R ->
  cr <= hpot r + cr_of fn ->
  (gzf s m file r -> api_ok r -> forall x s' m' a0',
     R x s' m' a0' -> gzf s' m' file (hd x) /\ gz_step r (hd x) kk /\ api_ok (hd x)) ->
  (forall x s' m' a0', R x s' m' a0' -> exists ve, rw_cells bsegs m' D_defs.ERRNO_A [C4 ve]) ->
  (forall x s' m' a0', R x s' m' a0' -> hpot (hd x) <= rf x) ->
  (forall x s' m' a0', R x s' m' a0' -> sz_ok r -> sz_ok (hd x)) ->
  0 <= kk <= 2 ^ 32 ->
  (forall x, kont x = mret (hd x, stop x)) ->
  evt bsegs (fun ms => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word,
      ms = MS (mkR (wz RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz file) a1 a2 a3 a4 a5 a6 a7
                   (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) s5v s6v (wz JT_P) (wz (dp + zlen pin))
                   s9v s10v s11v t3 t4 t5 t6)
              F (wz (pc_of fn)) fc None m (seg_rom bsegs)
      /\ pre (cl_push c (f, 2%nat)) s m (wz (sp1 - 96)) (wz file) a1 a2 a3 a4 a5 a6 a7
      /\ Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ B n)
           (Bs (cl_push c (f, 2%nat)) s m (wz (sp1 - 96)))) ms0 ->
  ret_pc (wz RA) = wz RA ->
  (forall (x : A) (s' : St) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32)
          (m' : mem),
     R x s' m' a0 ->
     evt bsegs
       (eq (if stop x
            then MS (mkR (wz RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                         (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) s5v s6v (wz JT_P)
                         (wz (dp + zlen pin)) s9v (wz (-1)) s11v t3 t4 t5 t6)
                    F' (wz loopP_exit) fc' None m' (seg_rom bsegs)
            else MS (mkR (wz RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                         (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) s5v s6v (wz JT_P)
                         (wz (dp + zlen pin)) s9v s10v s11v t3 t4 t5 t6)
                    F' (wz loopP_join) fc' None m' (seg_rom bsegs)))
       (MS (mkR (wz RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) s5v s6v (wz JT_P) (wz (dp + zlen pin))
                s9v s10v s11v t3 t4 t5 t6)
           F' (wz RA) fc' None m' (seg_rom bsegs))) ->
  implMA bsegs node nstep obsF (mbind act kont) s
    (at_joinA k (fs ++ [fn]) c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh (dp + zlen pin) rest) cf.
Proof using AF Hnobs LAWS CLAWS PUSH L_csub CRED LV24 STKB HPOT0.
  intros A fn cr rf act kont hd stop pre Bs R kk k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp pin rest
    RA s5v s6v s9v s10v s11v F fc PMc ms0 cf HK ZPR HW FRM ROOM FDO MST HA CON BX RK RE RP RSZ KB KEQ WALK RAE RWALK.
  pose proof (hw_call_preA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
                cl_push RT fk_of cr_of lv_of hpot stack_of CRED LV24 STKB HPOT0 (1 - k) fs c s0st m00 Σ0 lo usp tp rsav
                sp1 f vsh s m Σ r file dp (pin ++ rest) fn ltac:(lia) HW)
    as (EN & GZF & MOK & API & SKB & AL & AR & COK & BF & _ & BL).
  pose proof (hw_szA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push
                RT cr_of hpot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HW) as SZ0.
  pose proof (hw_call_preAr addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
                cl_push RT fk_of cr_of hpot CRED (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp
                (pin ++ rest) fn ltac:(lia) HW) as BC.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf)); [exact MST | exact (asta_pin RT Σ PMc _ cf HA)
    | intros ms <-; exact WALK |].
  intros c0 Hc0.
  destruct (ASTA_unpack RT Σ _ _ c0 Hc0) as (ms1 & (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6
                                                 & -> & PRE & BUF) & Hc1).
  clear Hc0.
  eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
  - exact CON.
  - exact EN.
  - exact PRE.
  - exact BUF.
  - exact SKB.
  - exact AL.
  - exact FRM.
  - exact (pin_fdfs_only PMc (cfg_model cf) FDO).
  - exact (pin_mat_stable PMc (cfg_model cf) MST).
  - exact AR.
  - exact COK.
  - eapply hw_ceilA. exact HW.
  - exact BF.
  - lia.
  - exact BL.
  - unfold entry_st. exact Hc1.
  - intros x s' cf' POST.
    destruct POST as (Σ' & HA' & FRS' & CR' & SP0' & VS' & LV' & LK).
    destruct (ASTA_unpack RT Σ' _ _ cf' HA') as (ms' & (GP & RAF) & HA'').
    destruct GP as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & -> & FRM' & EN' & FRAME' & KEEP' & RES').
    cbn [ms_mem] in RAF.
    destruct (RK GZF API x s' m' a0' RES') as (GZF' & STEP & API').
    pose proof (RP x s' m' a0' RES') as RP'.
    pose proof (mode_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m s' m' file r (hd x) kk
                  GZF GZF' STEP MOK) as MOK'.
    pose proof (hroom_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m s' m' file r (hd x) kk k
                  GZF GZF' STEP KB ROOM) as HR'.
    pose proof (hw_afterEAr addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
                  cl_push RT AF cr_of lv_of hpot LAWS CLAWS PUSH L_csub LV24 (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1
                  f vsh s m Σ r file dp pin rest fn s' m' Σ' (hd x) ltac:(lia) ZPR HW EN' FRAME' (RE x s' m' a0' RES') RAF
                  FRS' ltac:(lia) SP0' VS' LV' GZF' MOK' API' (RSZ x s' m' a0' RES' SZ0)) as HW'.
    replace (S (1 - k)) with (2 - k)%nat in HW' by lia.
    rewrite RAE in HA''.
    rewrite KEQ.
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σ' (fun _ => True) (cfg_model cf')); [exact mat_stable_true
      | exact (asta_pin RT Σ' _ _ cf' HA'') | intros ms <-; exact (RWALK x s' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RES')
      |].
    intros c2 Hc2. pose proof (asta_true RT Σ' _ _ c2 Hc2) as Hc3. clear Hc2.
    revert Hc3. destruct (stop x); intros Hc3.
    + eapply join_stopA; [exact HW' | exact FRM' | exact HR' | exact Hc3].
    + eapply join_afterA; [exact HW' | exact FRM' | exact HR' | exact Hc3].
Qed.

End CallJoinE.
