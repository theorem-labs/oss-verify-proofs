(* SPDX-License-Identifier: MIT *)
                                                  
(* reloc_lits: moved to the unpatched link (gzA2gzB-a2) *)
(** * GzBH.HarnessCase17 — HWALK case 17, gzerror(file, &errnum), on gzio_fuzzer's PATCHED ASan+UBSan harness (the
    both image; the B twin of GzAH/HarnessCase17)

    [HarnessDefsP.case_stmtA] at 17.  The model's operation is pure ([ret (file, false)]).  The machine makes errnum's
    4 bytes at [f + 128], in the harness's fake frame (class 2 on the both image), addressable (their shadow byte,
    [shad f + 16], := 4), calls gzerror(file, f + 128), poisons them again (:= -8) and jumps to the join
    (GzBH/HarnessWalkS' [c17_pre] / [c17_post]).
    - The two shadow stores ([sh_store17]): the byte is the fake frame's shadow, which was no client memory at the
      entry (hworldA's conjunct), so [law_A_keep] at the entry's state keeps env and the frame since the entry;
      it is client memory now (the frame is on the runtime's frames), so [ZA_kit.ART_of_munch] keeps ART.
    - The call by [gzerror_stmtA] at E = f + 128 ([hw_pre17]: its premises after the first store): errnum is a part
      of the pushed frame ([cl_push_laws]' client law), 4-aligned, addressable after the store, in a frame of the
      runtime.
    - The world at the join ([hw_after17]): the call's frame at the driver's client by [law_fdropA] (errnum was no
      client memory at the entry), the harness's cells by the call's frame laws and the stores' single byte,
      errnum's cell from gzerror's post.  The input before the operation is not empty (hcellsP's [live8] flag on
      the both image: the cell at sp1 + 8 is then known); the case gives it from its operation byte.
    - Section hypotheses beside HarnessCaseZ's: [law_A_keep], [law_fdropA], the stream relations' keep laws, and
      gzerror's B contract and entry. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface I_lift D_defs D_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB WalkB GzKeepB GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import HarnessB HarnessProP HarnessDefsP HarnessWalkS HarnessKitB
  HarnessCaseZ.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** The fake frame [f] (class 2: 256 bytes, below the stack window's [lo]) and its shadow: [f ≫ 3 + 2147450880] is
    [shad f], the frame's 32 shadow bytes lie below [lo], and apart from the frame itself. *)
Lemma f_facts17 : forall f lo, 0 < f -> f + 256 <= lo -> (f + 256 <= 0x7fff7000 \/ 0x10007fff8000 <= f) ->
  0x7fff7f800000 <= lo -> f + 256 <= 0x800000000000 ->
  f ≫ 3 + 2147450880 = shad f /\ shad (f + 256) = shad f + 32 /\ shad f + 32 <= lo
  /\ (f + 256 <= shad f \/ shad f + 32 <= f).
Proof.
  intros f lo F0 FL F4 LOS F47.
  assert (FS : f ≫ 3 + 2147450880 = shad f) by (unfold shad, SHB; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  split; [exact FS|]. unfold shad, SHB. refine (conj _ (conj _ _)); Z.div_mod_to_equations; lia.
Qed.

Section Case17.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable hops : h_ops (@M St).
Variable gfuel : nat.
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
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
(** The kit's hypotheses (GzBH/HarnessKitB's section). *)
Hypothesis LAWS : env_laws bsegs addr env frame client.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis PUSH : cl_push_laws addr env frame client cl_live cl_frames cl_push.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis CRED : credit_budget fk_of cr_of.
Hypothesis LV24 : forall fn, (lv_of fn <= 24)%nat.
Hypothesis STKB : forall fn, 0 <= stack_of fn /\ stack_of fn + 368 <= FUZZ_STACK_GZ.
Hypothesis HPOT0 : forall (s : St) (m : mem) (file : Z) (r : option G),
  gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m file r -> api_ok r -> 0 <= hpot r.
(** The stores' and the call's laws: [law_A_keep] (the instance's GzBInst/GzEnvB), [law_fdropA] (the harness
    instance's laws), and the stream relations' keep laws (the handle across a store). *)
Hypothesis LAWK : law_A_keep addr env frame cl_live cl_frames RT.
Hypothesis FDROP : law_fdropA addr env frame cl_live cl_frames RT.
Hypothesis ZRDK : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis ZRIK : zri_keep_law bsegs addr zri iblocks.
(** gzerror's B contract and its entry on the both image. *)
Hypothesis GZERROR : gzerror_stmtA gops pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env
                       frame client cl_live cl_frames RT nstep fk_of cr_of lv_of.
Hypothesis PC_ERROR : pc_of FGzerror = 0x8925c.

Local Notation hworldA :=
  (hworldA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation case_stmtA :=
  (case_stmtA gops hops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
     cl_push RT nstep cr_of hpot).
Local Notation gzf := (gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation at_file := (GzContracts.at_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation envA := (env_A addr env cl_live cl_frames RT).
Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation hw_call_pre :=
  (hw_call_preA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT
     fk_of cr_of lv_of hpot stack_of CRED LV24 STKB HPOT0).
Local Notation join_after :=
  (join_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT
     cr_of hpot).

(** A store of errnum's shadow byte ([shad f + 16]) by the harness, at a state [Σc] after the entry whose frames are the
    fake frame [f]'s on the entry's: env at the pushed client, the frame at [c] ([law_A_keep] at the entry's state,
    where the byte was no client memory) and ART (the byte is the fake frame's shadow, client memory at [Σc]). *)
Lemma sh_store17 : forall (Σ0 Σc : rts RT) (c : Cl) (s0st s : St) (m00 mc mc' : mem) (O : list (ptr * Z))
    (lo usp sp1 f : Z) (tp : word),
  envA Σ0 c s0st m00 [] (wz usp) tp lo -> ART RT Σ0 m00 ->
  envA Σc (cl_push c (f, 2%nat)) s mc O (wz (sp1 - 96)) tp lo -> ART RT Σc mc ->
  rt_frames RT Σc = (f, 2%nat) :: rt_frames RT Σ0 -> rt_sp0 RT Σc = rt_sp0 RT Σ0 ->
  rt_sp0 RT Σ0 - STACK_WIN <= lo -> f + 256 <= rt_sp0 RT Σ0 - STACK_WIN -> 0 < f ->
  0 <= sp1 - 96 <= usp -> usp < 2 ^ 64 ->
  (forall x, f ≫ 3 + 2147450880 <= x < f ≫ 3 + 2147450880 + 32 ->
     ~ aclient (rt_live RT Σ0) (rt_frames RT Σ0) (sp1 - 96) x) ->
  munch [(f ≫ 3 + 2147450896, f ≫ 3 + 2147450897)] mc mc' -> wmono bsegs mc mc' -> mem_inv bsegs mc' ->
  stk bsegs mc' lo (sp1 - 96) ->
  envA Σc (cl_push c (f, 2%nat)) s mc' O (wz (sp1 - 96)) tp lo /\ frame c s s mc mc' (wz (sp1 - 96)) []
  /\ ART RT Σc mc'.
Proof.
  intros Σ0 Σc c s0st s m00 mc mc' O lo usp sp1 f tp E0 A0 EN ARc FRS SP0 LOW F3 F0 SPU USP NFA MU WM MI ST.
  pose proof PUSH as (P1 & P2 & P3 & P4 & _).
  destruct EN as (ENV & TP & OWN & ICL & IFR & LEN).
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  assert (EUU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  assert (FS : f ≫ 3 + 2147450880 = shad f) by (unfold shad, SHB; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (FS1 : shad (f + 256) = shad f + 32) by (unfold shad; Z.div_mod_to_equations; lia).
  assert (INF : In (f, 2%nat) (rt_frames RT Σc)) by (rewrite FRS; left; reflexivity).
  (* env at c, from the pushed client's *)
  assert (ENc : envA Σc c s mc O (wz (sp1 - 96)) tp lo).
  { refine (conj (P4 c (f, 2%nat) s mc O _ tp lo ENV) (conj TP (conj OWN (conj _ (conj _ _))))).
    - rewrite P1 in ICL. exact ICL.
    - intros e He. apply IFR. rewrite P2. right. exact He.
    - rewrite P1 in LEN. exact LEN. }
  (* the store keeps every byte that was client memory at the entry *)
  assert (KEEP : forall a : word,
             aclient (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (wz (sp1 - 96))) (bv_unsigned a) ->
             aclient (rt_live RT Σc) (rt_frames RT Σc) (bv_unsigned (wz (sp1 - 96))) (bv_unsigned a) ->
             outside (fp_of addr O) (bv_unsigned a) -> mc' a = mc a).
  { intros a H0 _ _. apply MU. cbn [outside]. split; [| exact I]. intros Ha.
    rewrite EUS in H0. exact (NFA (bv_unsigned a) ltac:(lia) H0). }
  assert (SPLE : bv_unsigned (wz (sp1 - 96)) <= bv_unsigned (wz usp)) by (rewrite EUS, EUU; lia).
  assert (ST' : stk bsegs mc' lo (bv_unsigned (wz (sp1 - 96)))) by (rewrite EUS; exact ST).
  destruct (LAWK Σ0 Σc c s0st m00 [] (wz usp) tp lo s mc mc' O (wz (sp1 - 96)) E0 A0 SPLE ENc ARc KEEP WM MI ST')
    as [ENV1 FR1].
  (* env back at the pushed client: the fake frame lies below lo, apart from the owned blocks (live chunks) *)
  pose proof (af_frames_range RT AF Σc mc f 2%nat ARc INF) as (_ & _ & _ & APF). rewrite fs_size_2 in APF.
  assert (ENV1' : env (cl_push c (f, 2%nat)) s mc' O (wz (sp1 - 96)) tp lo).
  { apply (P3 c (f, 2%nat) s mc' O (wz (sp1 - 96)) tp lo ENV1); cbn [fst snd]; rewrite ?fs_size_2;
      [lia| | exact (proj2 (af_frames_align RT AF Σc mc f 2%nat ARc INF))].
    unfold fp_of. apply Forall_map. eapply Forall_impl; [| exact OWN]. intros [p n] H. cbn [fst snd] in *.
    destruct (APF _ _ H); lia. }
  refine (conj (conj ENV1' (conj TP (conj OWN (conj ICL (conj IFR LEN))))) (conj FR1 _)).
  (* ART: the byte is the fake frame's shadow, client memory at Σc *)
  apply (ART_of_munch RT AF Σc mc mc' [(f ≫ 3 + 2147450896, f ≫ 3 + 2147450897)] lo ARc);
    [rewrite SP0; exact LOW | exact MU | exact WM |].
  apply wclient_cons; [| apply wclient_nil]. intros x Hx. unfold aclient. right; right; right; right.
  exists f, 2%nat. split; [exact INF |]. rewrite fs_size_2. lia.
Qed.

(** The handle across such a store: its blocks are live chunks, apart from the fake frame's shadow. *)
Lemma gzf_store17 : forall (Σc : rts RT) (c : Cl) (s : St) (mc mc' : mem) (r : option G) (file f : Z) (sp tp : word)
    (lo : Z),
  envA Σc c s mc (owned r) sp tp lo -> ART RT Σc mc -> In (f, 2%nat) (rt_frames RT Σc) -> api_ok r -> 0 < f ->
  gzf s mc file r -> munch [(f ≫ 3 + 2147450896, f ≫ 3 + 2147450897)] mc mc' -> wmono bsegs mc mc' ->
  gzf s mc' file r.
Proof.
  intros Σc c s mc mc' r file f sp tp lo EN ARc INF API F0 GZF MU WM.
  destruct r as [g|]; [| exact GZF].
  apply (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks ZRDK ZRIK s s mc mc' file g GZF).
  - exact (proj1 (API g eq_refl)).
  - apply (munch_keeps bsegs _ _ mc mc' MU WM).
    pose proof EN as (_ & _ & OWN & _).
    pose proof (af_fshadow_apart RT AF Σc mc f 2%nat ARc INF) as (APS & _). rewrite fs_size_2 in APS.
    assert (FS : f ≫ 3 + 2147450880 = shad f) by (unfold shad, SHB; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    assert (FS1 : shad (f + 256) = shad f + 32) by (unfold shad; Z.div_mod_to_equations; lia).
    apply outside_one_of. unfold fp_of. apply Forall_map. eapply Forall_impl; [| exact OWN].
    intros [p n] H. cbn [fst snd] in *. destruct (APS _ _ H); lia.
Qed.

(** gzerror keeps the fake frame's shadow ([cl_push_laws]' frame-shadow law; errnum lies apart from it). *)
Lemma sh4_after17 : forall (c : Cl) (s s' : St) (m1 m' : mem) (sp : word) (f : Z),
  frame (cl_push c (f, 2%nat)) s s' m1 m' sp [(f + 128, f + 128 + 4)] -> 0 < f ->
  (f + 256 <= 0x7fff7000 \/ 0x10007fff8000 <= f) ->
  rw_cells bsegs m1 (f ≫ 3 + 2147450880) hw_sh4 -> rw_cells bsegs m' (f ≫ 3 + 2147450880) hw_sh4.
Proof.
  intros c s s' m1 m' sp f FRM F0 F4 SH.
  pose proof PUSH as (_ & P2 & _ & _ & _ & _ & _ & P8 & _).
  assert (INF : In (f, 2%nat) (cl_frames (cl_push c (f, 2%nat)))) by (rewrite P2; left; reflexivity).
  assert (FS : f ≫ 3 + 2147450880 = shad f) by (unfold shad, SHB; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (FS1 : shad (f + 256) = shad f + 32) by (unfold shad; Z.div_mod_to_equations; lia).
  assert (SHR : f + 256 <= shad f \/ shad f + 32 <= f) by (unfold shad, SHB; Z.div_mod_to_equations; lia).
  rewrite FS in SH |- *.
  apply (rw_cells_agree_nw bsegs m1 m' (shad f) _ SH). intros x Hx. cbn in Hx.
  apply (P8 _ s s' m1 m' sp _ f 2%nat x FRM INF ltac:(lia));
    [right; rewrite fs_size_2, FS1; lia | cbn [outside]; split; [lia | exact I]].
Qed.

(** The call's premises after the first store (errnum's shadow := 4) at [m1]: env, ART and [call_ok] there, the
    handle, errnum a part of the pushed frame with its old 4 bytes a [C4] cell, addressable, in the fake frame. *)
Lemma hw_pre17 : forall (i : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G)
    (file dp : Z) (rest : list Z) (m1 : mem),
  (i <= 1)%nat ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest ->
  munch [(f ≫ 3 + 2147450896, f ≫ 3 + 2147450897)] m m1 -> wmono bsegs m m1 -> mem_inv bsegs m1 ->
  rw_cells bsegs m1 (f ≫ 3 + 2147450880) hw_sh4 ->
  envA Σ (cl_push c (f, 2%nat)) s m1 (owned r) (wz (sp1 - 96)) tp lo /\ ART RT Σ m1
  /\ call_ok RT Σ m1 (wz (sp1 - 96)) lo /\ at_file r file s m1 (wz file)
  /\ client (cl_push c (f, 2%nat)) s (wz (sp1 - 96)) (f + 128) 4 /\ (exists v, rw_cells bsegs m1 (f + 128) [C4 v])
  /\ acc bsegs m1 (f + 128) 4 /\ rng_class RT Σ (f + 128) 4.
Proof.
  intros i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest m1 HI HW MU WM MI1 SH4.
  pose proof (hw_call_pre i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest FGzerror HI HW)
    as (EN & GZF & _ & API & _ & _ & AR & COK & _).
  destruct HW as (E0 & A0 & _ & _ & _ & _ & _ & HC & _ & _ & _ & _ & _ & _ & _ & HW16).
  destruct HW16 as (S1 & S2 & S3 & S4 & S5 & F1 & F2 & F3 & F4 & _ & MI & STK & FRS & SP0 & _ & _ & _ & LOW & _ & _ & _
                    & _ & NFA & _).
  destruct HC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (je & HE) & _).
  pose proof PUSH as (_ & _ & _ & _ & _ & _ & P7 & _).
  pose proof (af_sp0_win RT AF Σ m AR) as W0. rewrite SP0 in W0.
  pose proof (af_sp0_range RT AF Σ0 m00 A0) as R0.
  unfold STACK_WIN, SEGTOP_A, USTACK_TOP in LOW, F3, R0. unfold FUZZ_STACK_GZ, USTACK_TOP in S4, S5.
  destruct (f_facts17 f lo F1 ltac:(lia) F4 ltac:(lia) ltac:(lia)) as (FS & FS1 & SHL & SHR).
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  assert (INF : In (f, 2%nat) (rt_frames RT Σ)) by (rewrite FRS; left; reflexivity).
  assert (STK1 : stk bsegs m1 lo (sp1 - 96)).
  { apply (stk_transport_disjoint bsegs _ m m1 lo (sp1 - 96) STK MU WM). cbn [disjoint_from]. split; [lia | exact I]. }
  destruct (sh_store17 Σ0 Σ c s0st s m00 m m1 (owned r) lo usp sp1 f tp E0 A0 EN AR FRS SP0 LOW F3 F1 ltac:(lia)
              ltac:(lia) (fun x Hx => NFA x (or_intror Hx)) MU WM MI1 STK1) as (EN1 & _ & AR1).
  pose proof (gzf_store17 Σ (cl_push c (f, 2%nat)) s m m1 r file f _ tp lo EN AR INF API F1 GZF MU WM) as GZF1.
  refine (conj EN1 (conj AR1 (conj _ (conj (conj GZF1 eq_refl) (conj _ (conj _ (conj _ _))))))).
  - destruct COK as (_ & C2). split; [rewrite EUS; exact STK1 | exact C2].
  - apply (L_csub _ s _ f (fs_size 2 - 8)); [exact (P7 c f 2%nat s (wz (sp1 - 96))) | lia | lia | rewrite fs_size_2; lia].
  - (* errnum's old bytes, a C4 cell *)
    assert (HE1 : rw_cells bsegs m1 (f + 128) [CB 4 je]).
    { apply (rw_cells_agree_nw bsegs m m1 (f + 128) _ HE). intros x Hx. cbn in Hx. apply MU. cbn [outside].
      split; [lia | exact I]. }
    pose proof HE1 as [[(LJ & _) _] _].
    destruct (Zh_kit.le4_of_bytes je LJ) as (z & _ & EZ). exists (wz z).
    apply (Zh_kit.rw_cells_recast m1 (f + 128) [CB 4 je] [C4 (wz z)] HE1); [split; exact I |].
    cbn [cells_bytes cbytes]. rewrite EZ. reflexivity.
  - (* addressable: its shadow byte is 4 *)
    pose proof (Zh_kit.rw_cells_bytes m1 _ _ SH4) as SB.
    pose proof (bytes_at_nth1 bsegs m1 _ (cells_bytes hw_sh4) 16 (Z_to_bv 8 4) SB eq_refl) as B16.
    intros j Hj. exists (Z_to_bv 8 4). split.
    + replace (shad (f + 128 + j)) with (f ≫ 3 + 2147450880 + Z.of_nat 16)
        by (rewrite FS; unfold shad; Z.div_mod_to_equations; lia).
      exact B16.
    + unfold sh_ok. right. assert (U4 : bv_unsigned (Z_to_bv 8 4) = 4) by reflexivity. rewrite U4.
      split; [lia | Z.div_mod_to_equations; lia].
  - right; left. exists f, 2%nat. split; [exact INF | rewrite fs_size_2; lia].
Qed.

(** The world at one more operation done, after the first store, gzerror's call and the second store: the call's
    frame at [c] by [law_fdropA] (errnum, its footprint, was no client memory at the entry), the stores' frames by
    [sh_store17], the harness's cells above sp and in the fake frame kept, errnum a [CB 4] cell again, the shadow
    [hw_sh] again (the second store), the input kept (a client chunk, apart from the fake frame and its shadow). *)
Lemma hw_after17 : forall (i : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G)
    (file dp : Z) (pre rest : list Z) (m1 : mem) (s' : St) (m' : mem) (Σ' : rts RT) (m2 : mem),
  (i <= 1)%nat -> 0 < zlen (pre ++ rest) ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pre ++ rest) ->
  munch [(f ≫ 3 + 2147450896, f ≫ 3 + 2147450897)] m m1 -> wmono bsegs m m1 -> mem_inv bsegs m1 ->
  envA Σ' (cl_push c (f, 2%nat)) s' m' (owned r) (wz (sp1 - 96)) tp lo ->
  frame (cl_push c (f, 2%nat)) s s' m1 m' (wz (sp1 - 96)) [(f + 128, f + 128 + 4)] ->
  rt_after_f RT Σ' (bv_unsigned (wz (sp1 - 96))) lo m1 m' ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_credit RT Σ - cr_of FGzerror <= rt_credit RT Σ' ->
  rt_sp0 RT Σ' = rt_sp0 RT Σ -> rt_vsh RT Σ' = rt_vsh RT Σ ->
  (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv_of FGzerror)%nat ->
  gzf s' m' file r -> (exists v, rw_cells bsegs m' (f + 128) [C4 v]) ->
  munch [(f ≫ 3 + 2147450896, f ≫ 3 + 2147450897)] m' m2 -> wmono bsegs m' m2 -> mem_inv bsegs m2 ->
  rw_cells bsegs m2 (f ≫ 3 + 2147450880) hw_sh ->
  hworldA (S i) (fs ++ [FGzerror]) c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s' m2 Σ' r file (dp + zlen pre) rest.
Proof.
  intros i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp pre rest m1 s' m' Σ' m2
    HI ZPR HW MU1 WM1 MI1 EN' FRM' RAF FRS' CR' SP0' VS' LV' GZF' (v & ERR') MU2 WM2 MI2 SH2.
  pose proof (hw_call_pre i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pre ++ rest) FGzerror HI HW)
    as (EN & _ & _ & API & _ & _ & AR & _).
  destruct HW as (E0 & A0 & FR & _ & _ & MOK & _ & HC & DATA & DRNG & ACC & CL & DPOS & DLO & DLEN & HW16).
  destruct HW16 as (S1 & S2 & S3 & S4 & S5 & F1 & F2 & F3 & F4 & _ & MI & STK & FRS & SP0 & LEN & CR & LV
                    & LOW & B2 & B3 & B4 & INC & NFA & VSH & C0).
  pose proof PUSH as (P1 & P2 & _ & _ & P5 & _ & _ & P8 & ERRC).
  pose proof LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & L_trans & L_mono & L_above & _ & _).
  pose proof CLAWS as (L_cfr & L_ckeep & _).
  destruct RAF as (AR' & MI' & STK').
  pose proof (af_sp0_win RT AF Σ m AR) as W0. rewrite SP0 in W0.
  pose proof (af_sp0_range RT AF Σ0 m00 A0) as R0.
  unfold STACK_WIN, SEGTOP_A, USTACK_TOP in LOW, F3, R0. unfold FUZZ_STACK_GZ, USTACK_TOP in S4, S5.
  destruct (f_facts17 f lo F1 ltac:(lia) F4 ltac:(lia) ltac:(lia)) as (FS & FS1 & SHL & SHR).
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  assert (EUU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  rewrite EUS in STK'.
  assert (INF : In (f, 2%nat) (rt_frames RT Σ)) by (rewrite FRS; left; reflexivity).
  assert (INFc : In (f, 2%nat) (cl_frames (cl_push c (f, 2%nat)))) by (rewrite P2; left; reflexivity).
  assert (FRS2 : rt_frames RT Σ' = (f, 2%nat) :: rt_frames RT Σ0) by (rewrite FRS', FRS; reflexivity).
  assert (SP02 : rt_sp0 RT Σ' = rt_sp0 RT Σ0) by (rewrite SP0', SP0; reflexivity).
  assert (INF' : In (f, 2%nat) (rt_frames RT Σ')) by (rewrite FRS2; left; reflexivity).
  assert (NFS : forall x, f ≫ 3 + 2147450880 <= x < f ≫ 3 + 2147450880 + 32 ->
                  ~ aclient (rt_live RT Σ0) (rt_frames RT Σ0) (sp1 - 96) x)
    by (intros x Hx; apply NFA; right; exact Hx).
  (* the first store *)
  assert (STK1 : stk bsegs m1 lo (sp1 - 96)).
  { apply (stk_transport_disjoint bsegs _ m m1 lo (sp1 - 96) STK MU1 WM1). cbn [disjoint_from]. split; [lia | exact I]. }
  destruct (sh_store17 Σ0 Σ c s0st s m00 m m1 (owned r) lo usp sp1 f tp E0 A0 EN AR FRS SP0 LOW F3 F1 ltac:(lia)
              ltac:(lia) NFS MU1 WM1 MI1 STK1) as (_ & FR1 & _).
  (* the second store *)
  assert (STK2 : stk bsegs m2 lo (sp1 - 96)).
  { apply (stk_transport_disjoint bsegs _ m' m2 lo (sp1 - 96) STK' MU2 WM2). cbn [disjoint_from]. split; [lia | exact I]. }
  destruct (sh_store17 Σ0 Σ' c s0st s' m00 m' m2 (owned r) lo usp sp1 f tp E0 A0 EN' AR' FRS2 SP02 LOW F3 F1
              ltac:(lia) ltac:(lia) NFS MU2 WM2 MI2 STK2) as (EN2 & FR3 & AR2).
  pose proof (gzf_store17 Σ' (cl_push c (f, 2%nat)) s' m' m2 r file f _ tp lo EN' AR' INF' API F1 GZF' MU2 WM2) as GZF2.
  (* the call's frame at c: errnum dropped (no client memory at the entry) *)
  assert (FR2 : frame c s s' m1 m' (wz (sp1 - 96)) []).
  { apply (FDROP c s s' m1 m' (wz (sp1 - 96)) [(f + 128, f + 128 + 4)] [] Σ0 s0st m00 [] (wz usp) tp lo
             (P5 c (f, 2%nat) s s' m1 m' (wz (sp1 - 96)) _ FRM') E0).
    intros iv x Hin Hx _. destruct Hin as [<- | []]. cbn [fst snd] in Hx.
    split; [unfold USTACK_TOP; lia | rewrite EUS; apply NFA; left; lia]. }
  (* the frame since the entry *)
  assert (MONO : forall s1 s2 (ma mb : mem), frame c s1 s2 ma mb (wz (sp1 - 96)) [] ->
                   frame c s1 s2 ma mb (wz usp) ERRNO_IV).
  { intros s1 s2 ma mb H. apply (L_mono c s1 s2 ma mb (wz usp) (wz (sp1 - 96)) [] ERRNO_IV H);
      [rewrite EUS, EUU; lia | intros x _; exact I]. }
  pose proof (L_trans c s0st s s m00 m m1 (wz usp) ERRNO_IV FR (MONO _ _ _ _ FR1)) as FRa.
  pose proof (L_trans c s0st s s' m00 m1 m' (wz usp) ERRNO_IV FRa (MONO _ _ _ _ FR2)) as FRb.
  pose proof (L_trans c s0st s' s' m00 m' m2 (wz usp) ERRNO_IV FRb (MONO _ _ _ _ FR3)) as FR'.
  (* one byte changes at each store; the call keeps the bytes above sp and the fake frame below errnum *)
  assert (AG1 : forall x : word, bv_unsigned x <> f ≫ 3 + 2147450896 -> m1 x = m x).
  { intros x H. apply MU1. cbn [outside]. split; [lia | exact I]. }
  assert (AG2 : forall x : word, bv_unsigned x <> f ≫ 3 + 2147450896 -> m2 x = m' x).
  { intros x H. apply MU2. cbn [outside]. split; [lia | exact I]. }
  assert (KHI : forall x : word, sp1 - 96 <= bv_unsigned x -> m2 x = m x).
  { intros x Hx. rewrite AG2 by lia. rewrite <- (AG1 x) by lia.
    apply (L_above _ s s' m1 m' (wz (sp1 - 96)) _ x FRM'); [rewrite EUS; lia | cbn [outside]; split; [lia | exact I]]. }
  assert (KF : forall x : word, f <= bv_unsigned x < f + 128 -> m2 x = m x).
  { intros x Hx. rewrite AG2 by lia. rewrite <- (AG1 x) by lia.
    apply (P8 _ s s' m1 m' (wz (sp1 - 96)) _ f 2%nat x FRM' INFc ltac:(lia));
      [left; rewrite fs_size_2; lia | cbn [outside]; split; [lia | exact I]]. }
  (* musl's errno: every client's memory (cl_push law 9), in the image's statics below the fake frame and its shadow *)
  assert (KERR : forall x : word, D_defs.ERRNO_A <= bv_unsigned x < D_defs.ERRNO_A + 4 -> m2 x = m x).
  { pose proof (af_frames_align RT AF Σ m f 2%nat AR INF) as (_ & FA).
    pose proof errno_below as EB. unfold SEGTOP_A in EB, FA.
    assert (SH0 : SHB <= shad f) by (unfold shad; pose proof (Z.div_pos f 8 ltac:(lia) ltac:(lia)); lia).
    unfold SHB in SH0.
    intros x Hx. rewrite AG2 by lia. rewrite <- (AG1 x) by lia.
    apply (L_ckeep _ s s' m1 m' (wz (sp1 - 96)) _ D_defs.ERRNO_A 4 x FRM' (ERRC _ s _));
      [lia | cbn [outside]; split; [lia | exact I]]. }
  (* the harness's cells; the [live8] flag was already true (the input before the operation was not empty) *)
  destruct HC as ((j0 & j16 & j1 & w8 & H1 & HL8) & (vb & HV & VB) & (jb & H2) & H3 & H4 & H5 & H6 & H7 & (jv & H8)
                  & (jw & H9w) & (je & H9) & (ve & H10)).
  assert (EQT : ((0 <? zlen (pre ++ rest)) || (0 <? Z.of_nat i))%bool = true)
    by (rewrite (proj2 (Z.ltb_lt 0 (zlen (pre ++ rest))) ZPR); reflexivity).
  assert (HC' : hcellsP m2 usp sp1 f file ((0 <? zlen rest) || (0 <? Z.of_nat (S i))) rsav).
  { refine (conj (ex_intro _ j0 (ex_intro _ j16 (ex_intro _ j1 (ex_intro _ w8 (conj _ (fun _ => HL8 EQT))))))
              (conj (ex_intro _ vb (conj _ VB)) (conj (ex_intro _ jb _) (conj _
              (conj H4 (conj _ (conj _ (conj SH2 (conj (ex_intro _ jv _) (conj (ex_intro _ jw _)
              (conj (ex_intro _ (le4 v) _) (ex_intro _ ve _)))))))))))).
    - apply (rw_cells_agree_nw bsegs m m2 sp1 _ H1). intros x Hx. apply KHI. lia.
    - apply (rw_cells_agree_nw bsegs m m2 (sp1 + 128) _ HV). intros x Hx. apply KHI. lia.
    - apply (rw_cells_agree_nw bsegs m m2 (sp1 + 136) _ H2). intros x Hx. apply KHI. lia.
    - apply (rw_cells_agree_nw bsegs m m2 (usp - 104) _ H3). intros x Hx. apply KHI. lia.
    - apply (rw_cells_agree_nw bsegs m m2 f _ H5). intros x Hx. apply KF. cbn in Hx. lia.
    - apply (rw_cells_agree_nw bsegs m m2 (f + 32) _ H6). intros x Hx. apply KF. cbn in Hx. lia.
    - apply (rw_cells_agree_nw bsegs m m2 (sp1 - 96) _ H8). intros x Hx. apply KHI. lia.
    - apply (rw_cells_agree_nw bsegs m m2 (f + 64) _ H9w). intros x Hx. apply KF. cbn in Hx. lia.
    - apply (Zh_kit.rw_cells_recast m2 (f + 128) [C4 v] [CB 4 (le4 v)]); [| split; [apply length_le4 | exact I] | reflexivity].
      apply (rw_cells_agree_nw bsegs m' m2 (f + 128) _ ERR'). intros x Hx. apply AG2. cbn in Hx. lia.
    - apply (rw_cells_agree_nw bsegs m m2 D_defs.ERRNO_A _ H10). intros x Hx. apply KERR. cbn in Hx. lia. }
  (* the input left: a client chunk, apart from the fake frame and its shadow *)
  assert (ZA : zlen (pre ++ rest) = zlen pre + zlen rest) by (unfold zlen; rewrite length_app; lia).
  assert (ZP : 0 <= zlen pre) by (unfold zlen; lia).
  assert (ZR : 0 <= zlen rest) by (unfold zlen; lia).
  rewrite ZA in ACC, CL, DLO, DLEN, INC.
  unfold gz_bytes in DATA. rewrite map_app in DATA. apply bytes_at_app in DATA. destruct DATA as [_ DATA].
  rewrite length_map in DATA. fold (gz_bytes rest) in DATA.
  apply Forall_app in DRNG. destruct DRNG as [_ DRNG].
  assert (CLs : client (cl_push c (f, 2%nat)) s (wz (sp1 - 96)) (dp + zlen pre) (zlen rest))
    by (apply (L_csub _ s (wz (sp1 - 96)) dp (zlen pre + zlen rest)); [exact CL | lia | lia | lia]).
  pose proof (L_cfr _ s s' m1 m' (wz (sp1 - 96)) _ (dp + zlen pre) (zlen rest) FRM' CLs) as CL'.
  assert (INC' : 0 < zlen rest -> exists p n, In (p, n) (cl_live c) /\ p <= dp + zlen pre
                                            /\ dp + zlen pre + zlen rest <= p + n).
  { intros Z1. destruct (INC ltac:(lia)) as (p & n & IN & Q1 & Q2). exists p, n. split; [exact IN | lia]. }
  assert (KP : forall x : word, dp + zlen pre <= bv_unsigned x < dp + zlen pre + zlen rest -> m2 x = m x).
  { intros x Hx. destruct (INC' ltac:(lia)) as (p & n & IN & Q1 & Q2).
    pose proof EN as (_ & _ & _ & ICL & _).
    assert (INL : In (p, n) (rt_live RT Σ)) by (apply ICL; rewrite P1; exact IN).
    pose proof (af_frames_range RT AF Σ m f 2%nat AR INF) as (_ & _ & _ & APF).
    pose proof (af_fshadow_apart RT AF Σ m f 2%nat AR INF) as (APS & _).
    specialize (APF p n INL). specialize (APS p n INL). rewrite fs_size_2 in APF, APS.
    rewrite AG2 by lia. rewrite <- (AG1 x) by lia.
    apply (L_ckeep _ s s' m1 m' (wz (sp1 - 96)) _ (dp + zlen pre) (zlen rest) x FRM' CLs);
      [lia | cbn [outside]; split; [lia | exact I]]. }
  assert (DA' : bytes_at bsegs m2 (dp + zlen pre) (gz_bytes rest)
                /\ (0 < zlen rest -> acc bsegs m2 (dp + zlen pre) (zlen rest))).
  { destruct (Z_lt_le_dec 0 (zlen rest)) as [Z1|Z1].
    - destruct (INC' Z1) as (p & n & IN & Q1 & Q2).
      pose proof EN2 as (_ & _ & _ & ICL2 & _).
      assert (IN' : In (p, n) (rt_live RT Σ')) by (apply ICL2; rewrite P1; exact IN).
      exact (input_afterA RT AF Σ' m m2 (dp + zlen pre) rest p n DATA KP AR2 IN' Q1 Q2).
    - split; [| intros; lia].
      apply (bytes_at_agree bsegs m m2 (dp + zlen pre) _ DATA). intros x Hx. apply KP.
      unfold gz_bytes in Hx. rewrite length_map in Hx. unfold zlen in *. lia. }
  destruct DA' as (DATA' & ACC').
  refine (conj E0 (conj A0 (conj FR' (conj EN2 (conj GZF2 (conj MOK (conj API (conj HC'
    (conj DATA' (conj DRNG (conj ACC' (conj CL' (conj _ (conj _ (conj _ (conj S1 (conj S2 (conj S3 (conj _
    (conj _ (conj F1 (conj F2 (conj F3 (conj F4 (conj AR2 (conj MI2 (conj STK2 (conj FRS2 (conj SP02 (conj _ (conj _
    (conj _ (conj LOW (conj B2 (conj B3 (conj B4 (conj INC' (conj NFA (conj _ C0))))))))))))))))))))))))))))))))))))))).
  - lia.
  - lia.
  - lia.
  - unfold FUZZ_STACK_GZ. lia.
  - unfold USTACK_TOP. lia.
  - rewrite length_app. cbn [length]. lia.
  - rewrite map_app, fold_right_app. cbn [map fold_right].
    rewrite (fold_add_acc (map cr_of fs) (cr_of FGzerror + 0)). lia.
  - pose proof (LV24 FGzerror). unfold live_used in *. lia.
  - rewrite VS'. exact VSH.
Qed.

(** A pure model operation whose machine still calls: the call's own [ret], then the operation's (GzAH/HarnessCaseP's
    lemma, restated here: on the both image this text does not import HarnessCaseP). *)
Lemma implMA_pure_l : forall {A B : Type} (y : A) (x : B) (s : St) Q c,
  implMA bsegs node nstep obsF (mbind (mret y) (fun _ => mret x)) s Q c -> implMA bsegs node nstep obsF (mret x) s Q c.
Proof. intros A B y x s Q c H. unfold implMA in *. rewrite <- (mbind_mret y (fun _ => mret x) s). exact H. Qed.

(** Case 17, gzerror(file, &errnum) (pure in the model). *)
Lemma case17A : case_stmtA 17.
Proof.
  intros k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp b d' ra t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v
    s11v t3 t4 t5 t6 F fc PMc cf HK HB HW FRM ROOM FDO MST HA.
  change (wz (jtP 17)) with (wz 0x86c34) in HA.
  pose proof (hw_call_pre (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (b :: d') FGzerror
                ltac:(lia) HW) as (EN & GZF & MOK & API & SKB & S16 & AR & COK & FKB & CRB & LVB).
  pose proof HW as (_ & A0 & _ & _ & _ & _ & _ & HC & _ & _ & _ & _ & _ & _ & _ & S1 & S2 & S3 & S4 & S5
                    & F1 & F2 & F3 & F4 & _ & MI & STK & FRS & SP0 & _ & _ & _ & LOW & _).
  destruct HC as ((j0 & j16 & j1 & w8 & HF & _) & _ & _ & _ & _ & _ & _ & HSH & _).
  change (hframe m sp1 f (wz file) w8 j0 j16 j1) in HF.
  pose proof (af_sp0_win RT AF Σ m AR) as W0. rewrite SP0 in W0.
  pose proof (af_sp0_range RT AF Σ0 m00 A0) as R0.
  unfold STACK_WIN, SEGTOP_A, USTACK_TOP in LOW, F3, R0. unfold FUZZ_STACK_GZ, USTACK_TOP in S4, S5.
  (* the walks' side facts, in the forms HarnessWalkS's section states them *)
  assert (LO17 : lo <= sp1 - 96) by lia.
  assert (LOS17 : 0x7fff7f800000 <= lo) by lia.
  assert (SPH17 : sp1 + 136 <= USTACK_TOP) by (unfold USTACK_TOP; lia).
  assert (F4717 : f + 128 < 2 ^ 47) by lia.
  assert (E4 : (f + 128) mod 4 = 0) by (Z.div_mod_to_equations; lia).
  (* the kit's premise, from the case's own operation byte *)
  assert (ZPOS : 0 < zlen ([b] ++ d')) by (unfold zlen; cbn [app length]; lia).
  cbn [dec_op_body fst snd run_op_p run_op calls_of].
  change (b :: d') with ([b] ++ d') in HW.
  replace (dp + zlen (b :: d') - zlen d') with (dp + zlen [b]) by (unfold zlen; cbn [length]; lia).
  rewrite GRET. eapply implMA_pure_l with (y := gzerror r). rewrite <- (GRET _ (gzerror r)).
  (* the walk to gzerror's entry: errnum's shadow byte := 4 *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf)); [exact MST | exact (asta_pin RT Σ PMc _ cf HA) | |].
  { intros ms <-.
    first [eapply c17_pre with (lo := lo) (hd := wz file) | eapply c17_pre with (hd := wz file)]; eassumption. }
  intros c1 HA1.
  destruct (ASTA_unpack RT Σ _ _ c1 HA1) as (ms1 & (m1 & -> & MU1 & WM1 & MI1 & SH4 & HF1) & HA1'). clear HA1.
  destruct (hw_pre17 (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp ([b] ++ d') m1 ltac:(lia) HW
              MU1 WM1 MI1 SH4) as (EN1 & AR1 & COK1 & ATF & CLE & ERR1 & ACC1 & RNG1).
  pose proof (GZERROR r file (f + 128) API) as CON.
  assert (E128 : (f + 128 =? 0) = false) by (apply Z.eqb_neq; lia).
  rewrite E128 in CON. cbv iota in CON.
  eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
  { exact CON. }
  { exact EN1. }
  { exact (conj ATF (conj eq_refl (fun _ => conj CLE (conj E4 ERR1)))). }
  { cbv beta iota. constructor; [intros _; exact (conj ACC1 RNG1) | constructor]. }
  { exact SKB. }
  { exact S16. }
  { exact FRM. }
  { exact (pin_fdfs_only PMc (cfg_model cf) FDO). }
  { exact (pin_mat_stable PMc (cfg_model cf) MST). }
  { exact AR1. }
  { exact COK1. }
  { eapply hw_ceilA. exact HW. }
  { exact FKB. }
  { exact CRB. }
  { exact LVB. }
  { rewrite PC_ERROR. exact HA1'. }
  intros x s' cf' (Σ' & HA' & FRS' & CR' & SP' & VS' & LV' & LK').
  cbv beta.
  destruct (ASTA_unpack RT Σ' _ _ cf' HA') as (ms' & (POST & AFT) & HA''); clear HA'.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & -> & FRM' & EN' & FRAME' & _ & (GZF' & ERR' & _)).
  cbn [ms_mem] in AFT. cbv beta in EN'.
  assert (ERRv : exists v, rw_cells bsegs m' (f + 128) [C4 v]).
  { revert ERR'. destruct (snd x) as [e|]; intros ERR'; [exists (gzw e) |]; apply ERR'; lia. }
  pose proof (sh4_after17 c s s' m1 m' (wz (sp1 - 96)) f FRAME' F1 F4 SH4) as SH4'.
  pose proof AFT as (_ & MI' & _).
  (* the return walk: errnum's shadow byte := -8, then the join *)
  assert (RAE : ret_pc (wz 0x86c48) = wz 0x86c48) by (apply bv_eq; vm_compute; reflexivity).
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ' (fun _ => True) (cfg_model cf'));
    [exact mat_stable_true | exact (asta_pin RT Σ' _ _ cf' HA'') | |].
  { intros ms <-. rewrite RAE.
    first [eapply c17_post with (lo := lo) | eapply c17_post]; eassumption. }
  intros c2 Hc2.
  destruct (ASTA_unpack RT Σ' _ _ c2 Hc2) as (ms2 & (m2 & -> & MU2 & WM2 & MI2 & SH2) & Hc3). clear Hc2.
  pose proof (hw_after17 (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp [b] d' m1 s' m' Σ' m2
                ltac:(lia) ZPOS HW MU1 WM1 MI1 EN' FRAME' AFT FRS' CR' SP' VS' LV' GZF' ERRv MU2 WM2 MI2 SH2) as HW2.
  replace (S (1 - k)) with (2 - k)%nat in HW2 by lia.
  change (zlen [b]) with 1 in *.
  eapply join_after; [exact HW2 | eassumption | exact (hroom_of_croomA k r ROOM) |].
  eapply asta_mono; [exact (asta_true RT Σ' _ _ c2 Hc3) |].
  intros ms E. subst ms. unfold case_st. reflexivity.
Qed.

End Case17.
