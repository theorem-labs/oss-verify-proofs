(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit D_clx I_lift I_lkit Zh_kit
  ZA_kit R_glue_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import KitA ImplMA GzContractsA WalkA GzKeepA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAH Require Import HarnessA HarnessProP HarnessDefsP HarnessKitA HarnessWalkS HarnessVlaK
  HarnessVlaW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** The handle's cell at sp1 + 80 from an hframe whose [j2] is its bytes (read back by `ld s10,80(s1)`); here, not in HarnessCase3W, because every VLA composite imports this text. *)
Lemma hframe_j2 : forall (m : mem) (sp1 f : Z) (w : word) (j0 j1 : list byte),
  hframe m sp1 f j0 j1 (le8 w) -> rw_cells asegs m (sp1 + 80) [C8 w].
Proof.
  intros m sp1 f w j0 j1 H. unfold hframe in H.
  pose proof (proj1 (rw_cells_app m sp1 [CB 32 j0; C8 (wz (f + 64)); C8 (wz sp1); C8 (wz (f + 32)); C8 (wz f);
                                        C8 (wz f); C8 (wz 2147450880)] _) H) as [_ H2].
  pose proof (proj1 (rw_cells_app m _ [CB 8 (le8 w)] _) H2) as [H3 _].
  cbn [cells_size csize Nat.add] in H3. replace (sp1 + Z.of_nat 80) with (sp1 + 80) in H3 by lia.
  destruct H3 as ((_ & BY) & WR). refine (conj (conj _ BY) WR). cbn [cells_wf cell_wf]. split; exact I.
Qed.

Section FStore.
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
Variable cr_of : gz_fn -> Z.
Variable hpot : option G -> Z.
Hypothesis LAWS : env_laws asegs addr env frame client.
Hypothesis PUSH : cl_push_laws addr env frame client cl_live cl_frames cl_push.
Hypothesis LAWK : law_A_keep addr env frame cl_live cl_frames RT.
Hypothesis ZRDK : zrd_keep_law asegs addr zrd dblocks.
Hypothesis ZRIK : zri_keep_law asegs addr zri iblocks.

Local Notation hworldA :=
  (hworldA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation gzf := (gzf asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation envA := (env_A addr env cl_live cl_frames RT).
Local Notation owned := (GzContracts.owned dblocks iblocks).

Lemma hw_fstoreA : forall (i : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G)
    (file dp : Z) (rest : list Z) (m0 : mem) (a n : Z) (j0 j1 j2 : list byte),
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest ->
  (sp1 <= a /\ a + n <= sp1 + 32 \/ sp1 + 80 <= a /\ a + n <= sp1 + 88 \/ sp1 + 88 <= a /\ a + n <= sp1 + 120) ->
  munch [(a, a + n)] m m0 -> wmono asegs m m0 -> mem_inv asegs m0 -> hframe m0 sp1 f j0 j1 j2 ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m0 Σ r file dp rest.
Proof using AF LAWS PUSH LAWK ZRDK ZRIK.
  intros until j2. intros HW HA MU WM MI0 HF0.
  destruct HW as (E0 & A0 & FR & EN & GZF & MOK & API & HC & DATA & DRNG & ACC & CL & DPOS & DLO & DLEN & HW16).
  destruct HW16 as (S1 & S2 & S3 & S4 & S5 & F1 & F2 & F3 & F4 & AR & MI & STK & FRS & SP0 & LEN & CR & LV
                    & LOW & B2 & B3 & B4).
  pose proof PUSH as (P1 & P2 & P3 & P4 & P5 & _ & _ & P8 & ERRC).
  pose proof LAWS as (_ & _ & _ & _ & _ & L_push & L_pop & _ & _ & L_trans & L_mono & L_above & _ & _).
  pose proof STK as (LO0 & _ & _).
  pose proof (af_sp0_win RT AF Σ0 m00 A0) as W0.
  unfold STACK_WIN, FUZZ_STACK_GZ, USTACK_TOP in *.
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  assert (EUU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  (* every byte but the store's is kept *)
  assert (AG : forall x : word, ~ (a <= bv_unsigned x < a + n) -> m0 x = m x).
  { intros x Hx. apply MU. cbn [outside]. split; [lia | exact I]. }
  (* the fake frame, its shadow and musl's errno lie below lo *)
  assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (FS : f ≫ 3 + 2147450880 = shad f) by (unfold shad, SHB; rewrite E3; reflexivity).
  assert (SHL : shad f + 16 <= lo) by (unfold shad, SHB; Z.div_mod_to_equations; lia).
  pose proof errno_below as EB. unfold SEGTOP_A in EB.
  assert (HC0 : hcellsP m0 usp sp1 f rsav).
  { destruct HC as ((j0' & j1' & j2' & H1) & (vb & HV & VB) & (jb & H2) & H3 & H4 & H5 & H6 & H7 & (jv & H8) & (je & H9)
                    & (ve & H10)).
    refine (conj (ex_intro _ j0 (ex_intro _ j1 (ex_intro _ j2 HF0))) (conj (ex_intro _ vb (conj _ VB)) (conj (ex_intro _ jb _)
              (conj _ (conj H4 (conj _ (conj _ (conj _ (conj (ex_intro _ jv _) (conj (ex_intro _ je _)
              (ex_intro _ ve _))))))))))).
    all: first [ apply (rw_cells_agree_nw asegs m m0 _ _ HV) | apply (rw_cells_agree_nw asegs m m0 _ _ H2)
               | apply (rw_cells_agree_nw asegs m m0 _ _ H3) | apply (rw_cells_agree_nw asegs m m0 _ _ H5)
               | apply (rw_cells_agree_nw asegs m m0 _ _ H6)
               | (rewrite FS in H7 |- *; apply (rw_cells_agree_nw asegs m m0 _ _ H7))
               | apply (rw_cells_agree_nw asegs m m0 _ _ H8) | apply (rw_cells_agree_nw asegs m m0 _ _ H9)
               | apply (rw_cells_agree_nw asegs m m0 _ _ H10) ].
    all: intros x Hx; apply AG; unfold hw_hd, hw_sh in Hx; cbn [cells_size csize Nat.add] in Hx;
      rewrite ?size_map_C8_3, ?H4, ?Nat.add_0_r, ?Z2Nat.id in Hx by lia; unfold D_defs.ERRNO_A, D_defs.TP_A in *; lia. }
  (* the stack: below sp1 - 96 untouched, the harness's cells writable stack to the entry's sp *)
  assert (ST0 : stk asegs m0 lo (sp1 - 96)).
  { apply (stk_transport_disjoint asegs _ m m0 lo (sp1 - 96) STK MU WM). cbn [disjoint_from]. split; [lia | exact I]. }
  assert (STKu0 : stk asegs m0 lo usp).
  { apply (stk_merge asegs m0 _ (sp1 - 96) _ ST0); [exact (hcells_stk3 m0 usp sp1 f rsav HC0 ltac:(lia)) | lia]. }
  (* ART: the store is client stack *)
  assert (AR0 : ART RT Σ m0).
  { apply (ART_of_munch RT AF Σ m m0 [(a, a + n)] lo AR); [rewrite SP0; exact LOW | exact MU | exact WM |].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  (* env and the frame at c, at the entry's sp: law_A_keep (the store is not client memory there) *)
  pose proof EN as (ENV & TP & OWN & ICL & IFR & LENO).
  pose proof (P4 c (f, 1%nat) s m _ _ tp lo ENV) as ENc.
  assert (STKu : stk asegs m (sp1 - 96) usp) by exact (hcells_stk3 m usp sp1 f rsav HC ltac:(lia)).
  assert (ENu : env c s m (owned r) (wz usp) tp lo).
  { apply (L_pop c s m (owned r) (wz usp) (wz (sp1 - 96)) tp lo s0st m00 [] ENc (proj1 E0));
      rewrite EUS, EUU; [lia | exact STKu]. }
  assert (EAu : envA Σ c s m (owned r) (wz usp) tp lo).
  { refine (conj ENu (conj TP (conj OWN (conj _ (conj _ _))))).
    - rewrite P1 in ICL. exact ICL.
    - intros e He. apply IFR. rewrite P2. right. exact He.
    - rewrite P1 in LENO. exact LENO. }
  assert (KEEP : forall x : word,
             aclient (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (wz usp)) (bv_unsigned x) ->
             aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (wz usp)) (bv_unsigned x) ->
             outside (fp_of addr (owned r)) (bv_unsigned x) -> m0 x = m x).
  { intros x H0 H1 _. rewrite EUU in H0, H1.
    destruct (aclient_low' RT AF Σ0 m00 _ _ usp lo (bv_unsigned x) A0 LOW (fun e H => H) (fun e H => H) H0) as [Hx|Hx];
      apply AG; lia. }
  destruct (LAWK Σ0 Σ c s0st m00 [] (wz usp) tp lo s m m0 (owned r) (wz usp) E0 A0 ltac:(lia) EAu AR KEEP WM MI0
              ltac:(rewrite EUU; exact STKu0)) as [ENu0 FRu0].
  (* env at sp1 - 96, at the pushed client: the fake frame lies below lo, apart from the owned blocks *)
  assert (ENV0 : env c s m0 (owned r) (wz (sp1 - 96)) tp lo).
  { apply (L_push c s m0 m0 (owned r) (wz usp) (wz (sp1 - 96)) tp lo ENu0); [rewrite EUS, EUU; lia | apply munch_refl
      | apply wmono_refl | exact MI0]. }
  assert (INF : In (f, 1%nat) (rt_frames RT Σ)) by (rewrite FRS; left; reflexivity).
  pose proof (af_frames_range RT AF Σ m0 f 1%nat AR0 INF) as (_ & _ & _ & APF). rewrite fs_size_1 in APF.
  assert (ENp0 : env (cl_push c (f, 1%nat)) s m0 (owned r) (wz (sp1 - 96)) tp lo).
  { apply (P3 c (f, 1%nat) s m0 (owned r) (wz (sp1 - 96)) tp lo ENV0); cbn [fst snd]; rewrite ?fs_size_1;
      [lia| | exact (proj2 (af_frames_align RT AF Σ m f 1%nat AR ltac:(rewrite FRS; left; reflexivity)))].
    unfold fp_of. apply Forall_map. eapply Forall_impl; [| exact OWN]. intros [p q] H. cbn [fst snd] in *.
    destruct (APF _ _ H); lia. }
  (* the frame since the entry *)
  assert (FR0 : frame c s0st s m00 m0 (wz usp) ERRNO_IV).
  { apply (L_trans c s0st s s m00 m m0 (wz usp) ERRNO_IV FR).
    apply (L_mono c s s m m0 (wz usp) (wz usp) [] ERRNO_IV FRu0); [lia | intros x _; exact I]. }
  (* the handle: what it owns is in live chunks below lo *)
  assert (GZF0 : gzf s m0 file r).
  { destruct r as [g|]; [| exact GZF].
    apply (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks ZRDK ZRIK s s m m0 file g GZF
             (proj1 (API g eq_refl))).
    intros x Hx. split; [| apply WM].
    destruct (outside_dec (fp_of addr (gz_allocs dblocks iblocks g)) (bv_unsigned x)) as [O|(lo' & hi' & Hin & R)];
      [exfalso; exact (Hx O)|].
    unfold fp_of in Hin. apply in_map_iff in Hin. destruct Hin as ([p q] & Epq & Hpq). cbn [fst snd] in Epq.
    injection Epq as <- <-.
    assert (INL : In (addr p, q) (rt_live RT Σ)).
    { rewrite Forall_forall in OWN. exact (OWN (p, q) Hpq). }
    pose proof (af_live_range RT AF Σ m (addr p) q AR INL) as (_ & LR & _). rewrite SP0 in LR. unfold STACK_WIN in LR.
    apply AG. lia. }
  (* the input and its shadow lie below lo *)
  assert (DATA0 : bytes_at asegs m0 dp (gz_bytes rest)).
  { apply (bytes_at_agree asegs m m0 dp _ DATA). intros x Hx. apply AG. unfold gz_bytes in Hx.
    rewrite length_map in Hx. unfold zlen in DLO. lia. }
  assert (ACC0 : 0 < zlen rest -> acc asegs m0 dp (zlen rest)).
  { intros Z1 j Hj. destruct (ACC Z1 j Hj) as (bb & HB & OK). exists bb. split; [| exact OK].
    apply (bytes_at_agree asegs m m0 _ _ HB). intros x Hx. apply AG. cbn [length] in Hx.
    unfold shad, SHB in *. Z.div_mod_to_equations. lia. }
  refine (conj E0 (conj A0 (conj FR0 (conj (conj ENp0 (conj TP (conj OWN (conj ICL (conj IFR LENO))))) (conj GZF0
    (conj MOK (conj API (conj HC0 (conj DATA0 (conj DRNG (conj ACC0 (conj CL (conj DPOS (conj DLO (conj DLEN (conj S1
    (conj S2 (conj S3 (conj S4 (conj S5 (conj F1 (conj F2 (conj F3 (conj F4 (conj AR0 (conj MI0 (conj ST0 (conj FRS
    (conj SP0 (conj LEN (conj CR (conj LV (conj LOW (conj B2 (conj B3 B4))))))))))))))))))))))))))))))))))).
Qed.

End FStore.
