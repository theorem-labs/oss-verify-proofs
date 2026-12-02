(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import MainExport. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require MainEntry.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Mem Nodes RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import AcctCore ExecF ModelX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2 NodesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ALayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pBase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pLay. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pRep4. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pRep5. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pStack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_j2pHeap. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_j2pMain. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top Require AsanTopDefsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokGenSA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top Require MokSA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition sps_iv (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) : Z * Z :=
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.pagedown (shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_space_beg L) - 4096),
   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.pageup (shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_space_beg L) - 4096 + (shlen K_SPACE_SIZE + 4096))).

Definition al0 (V : nat -> Z) (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) : list (Z * Z) :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.allow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainEntry.ASHOFF V OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainFactsAsan.asan_vis ++ [sps_iv L].

Definition a0of (AL : list (Z * Z)) : ITreeAU2.alw := fun p => bv_unsigned p mod 4096 = 0 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.aallowed AL p.

Definition A0_PAGES : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainFactsAsan.asan_abytes / 4096 + 4194307.

Lemma a0_fits : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainFactsAsan.asan_eager + A0_PAGES * 4096 <= target_alloc_limit.
Proof. vm_compute. discriminate. Qed.

Lemma shlen_space : shlen K_SPACE_SIZE = 17179869184.
Proof. reflexivity. Qed.

Lemma ivz_bytes_app : forall l1 l2, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ivz_bytes (l1 ++ l2) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ivz_bytes l1 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ivz_bytes l2.
Proof. induction l1 as [|iv r IH]; intros l2; cbn; [reflexivity | rewrite IH; ring]. Qed.

Lemma rng_a0 : forall lz AL lo len iv, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ivz_wf AL -> In iv AL -> fst iv <= lo -> lo + len <= snd iv ->
  0 <= lo -> lo + len <= 2 ^ 64 -> rng (fp_ok lz (a0of AL)) lo len.
Proof.
  intros lz AL lo len iv W I L1 L2 H0 H1. apply rng_fp_ok_allowed; [exact H0 | exact H1|].
  intros p (z & Hz & ->). pose proof (proj1 (Forall_forall _ _) W iv I) as (W1 & W2 & W3).
  unfold a0of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.aallowed, page_base_of, page_size.
  rewrite !Z_to_bv_unsigned, !bv_wrap_small by (unfold bv_modulus; Z.div_mod_to_equations; lia).
  split; [Z.div_mod_to_equations; lia|]. exists iv. split; [exact I|]. Z.div_mod_to_equations. lia.
Qed.

Lemma allow_in_app : forall shoff V vis bn, In bn vis ->
  In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.pagedown (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zv V (fst bn)), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.pageup (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zv V (fst bn) + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zv V (snd bn))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.allow_of shoff V vis).
Proof. intros shoff V vis bn H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.allow_of. apply in_flat_map. exists bn. split; [exact H | left; reflexivity]. Qed.

Lemma allow_in_shd : forall shoff V vis bn, In bn vis ->
  In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.pagedown (shoff + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zv V (fst bn) / 8), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.pageup (shoff + (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zv V (fst bn) + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zv V (snd bn)) / 8))
     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.allow_of shoff V vis).
Proof.
  intros shoff V vis bn H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.allow_of. apply in_flat_map. exists bn. split; [exact H | right; left; reflexivity].
Qed.

Lemma rng_vis : forall lz V L bn lo len, In bn OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainFactsAsan.asan_vis -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ivz_wf (al0 V L) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zv V (fst bn) <= lo -> lo + len <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zv V (fst bn) + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zv V (snd bn) -> 0 <= lo -> lo + len <= 2 ^ 64 ->
  rng (fp_ok lz (a0of (al0 V L))) lo len.
Proof.
  intros lz V L bn lo len I W L1 L2 H0 H1.
  apply (rng_a0 lz (al0 V L) lo len _ W (in_or_app _ _ _ (or_introl (allow_in_app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainEntry.ASHOFF V OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainFactsAsan.asan_vis bn I))));
    cbn [fst snd]; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.pagedown, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.pageup; Z.div_mod_to_equations; lia.
Qed.

Lemma rng_vis_shd : forall lz V L bn lo len, In bn OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainFactsAsan.asan_vis -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ivz_wf (al0 V L) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainEntry.ASHOFF + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zv V (fst bn) / 8 <= lo -> lo + len <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainEntry.ASHOFF + (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zv V (fst bn) + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zv V (snd bn)) / 8 ->
  0 <= lo -> lo + len <= 2 ^ 64 -> rng (fp_ok lz (a0of (al0 V L))) lo len.
Proof.
  intros lz V L bn lo len I W L1 L2 H0 H1.
  apply (rng_a0 lz (al0 V L) lo len _ W (in_or_app _ _ _ (or_introl (allow_in_shd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainEntry.ASHOFF V OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainFactsAsan.asan_vis bn I))));
    cbn [fst snd]; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.pagedown, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.pageup; Z.div_mod_to_equations; lia.
Qed.

Lemma rng_sps : forall lz V L, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ivz_wf (al0 V L) -> 0 <= shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_space_beg L) - 4096 ->
  shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_space_beg L) - 4096 + (shlen K_SPACE_SIZE + 4096) <= 2 ^ 64 ->
  rng (fp_ok lz (a0of (al0 V L))) (shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_space_beg L) - 4096) (shlen K_SPACE_SIZE + 4096).
Proof.
  intros lz V L W H0 H1. apply (rng_a0 lz (al0 V L) _ _ (sps_iv L) W); [apply in_or_app; right; left; reflexivity | | |
    exact H0 | exact H1]; unfold sps_iv, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.pagedown, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.pageup; cbn [fst snd]; Z.div_mod_to_equations; lia.
Qed.

Lemma al0_wf : forall V L, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ivz_wf (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.allow_of OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainEntry.ASHOFF V OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainFactsAsan.asan_vis) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ivz_wf (al0 V L).
Proof.
  intros V L W. unfold al0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ivz_wf. apply Forall_app. split; [exact W|]. constructor; [|constructor].
  unfold sps_iv, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.pagedown, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.pageup. cbn [fst snd]. rewrite shlen_space.
  Z.div_mod_to_equations. lia.
Qed.

Definition bn_stk : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zexp * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zexp :=
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ZAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ZAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ZMul (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ZLit 32768) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ZV 0)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ZMul (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ZLit 4096) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ZV 10))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ZLit (-8388608)),
   OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ZAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ZAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ZMul (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ZLit (-32768)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ZV 0)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ZMul (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ZLit (-4096)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ZV 10))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ZLit 140737496743936)).

Definition vis_litlit (p : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zexp * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zexp) : bool := match p with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ZLit _, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ZLit _) => true | _ => false end.
Definition bn_img : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zexp * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zexp :=
  match find vis_litlit OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainFactsAsan.asan_vis_app with Some p => p | None => (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ZLit 0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ZLit 0) end.
Lemma bn_img_unique : length (filter vis_litlit OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainFactsAsan.asan_vis_app) = 1%nat.
Proof. vm_compute. reflexivity. Qed.
Definition bn_obj (k : nat) (n : Z) : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zexp * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zexp := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ZMul (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ZLit 4096) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ZV k), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ZLit n).
Definition bn_ext : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zexp * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zexp :=
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ZAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ZAdd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ZMul (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ZLit 4096) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ZV 208)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ZMul (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ZLit (-4096)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ZV 209))) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ZLit 137439019008), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ZLit 4096).

Ltac invis := unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainFactsAsan.asan_vis; apply in_or_app; left; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainFactsAsan.asan_vis_app; cbn [In];
  repeat (first [left; reflexivity | right]).

Ltac shz := unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, shad, shlen;
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, MainEntry.ASHOFF;
  rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.

Lemma in_stk : In bn_stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainFactsAsan.asan_vis. Proof. invis. Qed.
Lemma in_img : In bn_img OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainFactsAsan.asan_vis. Proof. invis. Qed.
Lemma in_ext : In bn_ext OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainFactsAsan.asan_vis. Proof. invis. Qed.
Lemma in_t : In (bn_obj 227 4096) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainFactsAsan.asan_vis. Proof. invis. Qed.
Lemma in_ctx : In (bn_obj 228 65536) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainFactsAsan.asan_vis. Proof. invis. Qed.
Lemma in_nodes : In (bn_obj 453 1048576) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainFactsAsan.asan_vis. Proof. invis. Qed.
Lemma in_store : In (bn_obj 454 8388608) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainFactsAsan.asan_vis. Proof. invis. Qed.
Lemma in_fake : In (bn_obj 377 11571200) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainFactsAsan.asan_vis. Proof. invis. Qed.
Lemma in_dtls : In (bn_obj 310 4096) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainFactsAsan.asan_vis. Proof. invis. Qed.

Lemma minvA_demat : forall V sp inp mo, valid_input_either inp ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainEntry.amodel V sp (in_fs inp) (in_cwd inp) (in_channel_reader inp) mo -> NodesA.minvA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.AsanTopDefsSA.demat mo).
Proof.
  intros V sp inp mo HVI AM. split; [|reflexivity].

  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainEntry.am_cwd _ _ _ _ AM) as HCWD. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainEntry.am_chan _ _ _ _ AM) as HRDR.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.NodesEvs.vie_image _ HVI)
    as (_ & _ & Hcwd & _ & _ & _ & _ & _ & Hcap & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.NodesEvs.vie_reader _ HVI) as Hrd.
  unfold minv.
  change (m_fds (ModelX.strip (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.AsanTopDefsSA.demat mo))) with (m_fds mo).
  change (m_tid (ModelX.strip (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.AsanTopDefsSA.demat mo))) with (Some (Z_to_bv 64 1)).
  change (m_fs (ModelX.strip (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.AsanTopDefsSA.demat mo))) with (m_fs mo).
  change (m_cwd (ModelX.strip (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.AsanTopDefsSA.demat mo))) with (m_cwd mo).
  change (m_channel_reader (ModelX.strip (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.AsanTopDefsSA.demat mo))) with (m_channel_reader mo).
  rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainEntry.am_fds _ _ _ _ AM), (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainEntry.am_fs _ _ _ _ AM), HCWD, HRDR.
  repeat split; try reflexivity; try exact Hcwd; try exact Hcap; try exact Hrd.
  all: first
    [
      match goal with H : Some _ = Some _ |- _ => injection H as <- end; vm_compute; reflexivity
    | match goal with H : Some _ = Some _ |- _ => injection H as <- end;
      rewrite unsigned_lit by lia; unfold PID_MAX_ENVELOPE; lia
    | intros k c Hk; cbn [fd_lookup] in Hk;
      repeat (destruct (bv_eqb _ k) eqn:E in Hk;
              [apply bv_eqb_eq in E; subst k; vm_compute; reflexivity| clear E]);
      discriminate
    | intros k; intros * Hk; cbn [fd_lookup] in Hk;
      repeat (destruct (bv_eqb _ k) eqn:E in Hk; [discriminate| clear E]); discriminate ].

Qed.

Definition nw (R : footprint) : footprint := fun b j => 0 <= b /\ b + Z.of_nat j <= 2 ^ 64 /\ R b j.

Lemma nw_bound : forall R b j, nw R b j -> 0 <= b /\ b + Z.of_nat j <= 2 ^ 64.
Proof. intros R b j (H0 & H1 & _). split; assumption. Qed.

Lemma rng_nw : forall R lo len, rng R lo len -> rng (nw R) lo len.
Proof.
  intros R lo len (H0 & H1 & H2). split; [exact H0|]. split; [exact H1|]. intros b j Hb Hj.
  split; [lia|]. split; [lia| exact (H2 b j Hb Hj)].
Qed.

Lemma footprint_ok_nw : forall lz AL, footprint_ok lz AL (nw (fp_ok lz AL)).
Proof. intros lz AL b j k (_ & _ & Hf) Hk Hb. exact (Hf k Hk Hb). Qed.

Ltac nw_chain H :=
  lazymatch type of H with
  | ?A /\ ?B => let Hx := fresh "Hx" in let Hy := fresh "Hy" in
               destruct H as [Hx Hy]; split; [exact (rng_nw _ _ _ Hx) | nw_chain Hy]
  | _ => exact (rng_nw _ _ _ H)
  end.

Lemma j2p_fp_nw `{rc : runConstT} : forall R usp L argv envp top execfn,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pMain.j2p_fp R usp L argv envp top execfn -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pMain.j2p_fp (nw R) usp L argv envp top execfn.
Proof.
  intros R usp L argv envp top execfn H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pMain.j2p_fp, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng in *.
  destruct H as [H0 H]. split; [intros b Hb; split; [lia|]; split; [lia| exact (H0 b Hb)]|].
  nw_chain H.
Qed.

Section MokStartA.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : word -> option byte) (mo : Model).
  Hypothesis J : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pBase.j2at en inp w V m mo.
  Hypothesis HAT : ATOP = bv_unsigned (en_sp en) - stack_max_size.

  Hypothesis HSP : valid_sp (en_sp en).
  Hypothesis HVA : valid_argv (in_argv inp).
  Hypothesis HVE : valid_envp (in_envp inp).
  Hypothesis LOK : entry_launch_ok_va Sv48 (mkEntry (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en)) inp.

  Hypothesis HVI : valid_input_either inp.

  #[local] Abbreviation usp := (bv_unsigned (en_sp en)).
  #[local] Abbreviation LL := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.AsanTopDefsSA.L_startSA en V).

  Definition A0s : ITreeAU2.alw := a0of (al0 V LL).
  Definition RNG0f : footprint := fp_ok (m_vm_lazy mo) A0s.
  Definition RNG0s : footprint := nw RNG0f.

  Lemma rng0_nw : forall b j, RNG0s b j -> 0 <= b /\ b + Z.of_nat j <= 2 ^ 64.
  Proof. exact (nw_bound RNG0f). Qed.

  Lemma al0_wf_s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ivz_wf (al0 V LL).
  Proof. apply al0_wf. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainEntry.am_allow_wf _ _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pBase.j_mod _ _ _ _ _ _ J)). Qed.

  Lemma mat_A0s : forall p, In p (m_vm_materialized mo) -> A0s p.
  Proof.
    intros p Hp. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainEntry.am_mat _ _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pBase.j_mod _ _ _ _ _ _ J) p Hp) as (A & _ & (iv & I & B)).
    split; [exact A|]. exists iv. split; [apply in_or_app; left; exact I | exact B].
  Qed.

  Lemma fp_startF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pMain.j2p_fp RNG0f usp LL (in_argv inp) (in_envp inp) (ed_top (en_draw en)) (in_execfn inp).
  Proof.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pLay.j_alayout_ok en inp w V m mo J HAT OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pHeap.A_J2P_U OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pHeap.A_J2P_U_len) as AO.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pRep5.j_space_ok en inp w V m mo J HAT OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pHeap.A_J2P_U) as (_ & SO1 & SO2).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pRep4.j_space en V OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pHeap.A_J2P_U) as SB.

    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainEntry.launch_bounds en inp HSP HVA HVE LOK) as (S1 & S2 & S3 & S4 & S5).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pBase.j_usp en inp w V m mo J) as (U1 & U2).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pBase.j_Vsp _ _ _ _ _ _ J) as SP. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pBase.j_V6 _ _ _ _ _ _ J) as E6.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pBase.j_V _ _ _ _ _ _ J 6%nat) as B6.
    assert (B6' : 0 <= 16 * V 6%nat <= 4080) by (rewrite E6; Z.div_mod_to_equations; lia).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ALayout.ao_stack _ AO) as OS.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ALayout.ao_t _ AO) as Ot. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ALayout.ao_ctx _ AO) as Oc.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ALayout.ao_nodes _ AO) as On. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ALayout.ao_store _ AO) as Os.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ALayout.ao_fake _ AO) as Of. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ALayout.ao_dtls _ AO) as Od.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ALayout.aobj in Ot, Oc, On, Os, Of, Od.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pMain.j2p_fp, RNG0f, A0s, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.AsanTopDefsSA.L_startSA.
    set (L := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pBase.jL usp V OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pHeap.A_J2P_U) in *.
    assert (W : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ivz_wf (al0 V L)) by (apply al0_wf; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainEntry.am_allow_wf _ _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pBase.j_mod _ _ _ _ _ _ J))).
    assert (Et : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_t L = 4096 * V 227%nat) by reflexivity.
    assert (Ec : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_ctx L = 4096 * V 228%nat) by reflexivity.
    assert (En : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_nodes L = 4096 * V 453%nat) by reflexivity.
    assert (Es : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_store L = 4096 * V 454%nat) by reflexivity.
    assert (Ef : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L = 4096 * V 377%nat) by reflexivity.
    assert (Ed : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ALayout.al_dtls L = 4096 * V 310%nat) by reflexivity.
    rewrite Et, Ec, En, Es, Ef, Ed in *.
    assert (KS : K_SPACE_SIZE = 137438953472) by reflexivity.
    assert (KE : K_SPACE_EXTRA = 4096) by reflexivity.
    pose proof (total_arg_bytes_nonneg (in_argv inp)) as TA.

    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainEntry.A_STKW in *.
    change AsanPlan.AP.STKW with 6144000 in *.
    change AsanPlanCore.APC.A_USP_FLOOR with 140735340871680 in *.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _
              (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))))))))))))).
    -  intros b _ k Hk. clear - Hk. lia.
    -
      apply (rng_vis _ V L bn_stk); [exact in_stk | exact W | ..]; cbn [bn_stk fst snd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zv]; clear - U1 U2 SP E6 B6 B6' S1 S2 S3 S4 S5 TA HAT OS KS KE; lia.
    -
      apply (rng_vis _ V L bn_stk); [exact in_stk | exact W | ..]; cbn [bn_stk fst snd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zv]; clear - U1 U2 SP E6 B6 B6' S1 S2 S3 S4 S5 TA HAT OS KS KE; lia.
    -
      apply (rng_vis_shd _ V L bn_stk); [exact in_stk | exact W | ..]; cbn [bn_stk fst snd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zv]; clear - U1 U2 SP E6 B6 B6' S1 S2 S3 S4 S5 TA HAT OS KS KE; shz.
    -
      apply (rng_vis_shd _ V L bn_stk); [exact in_stk | exact W | ..]; cbn [bn_stk fst snd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zv]; clear - U1 U2 SP E6 B6 B6' S1 S2 S3 S4 S5 TA HAT OS KS KE; shz.
    -
      apply (rng_vis _ V L bn_img); [exact in_img | exact W | ..];
        let x := eval vm_compute in bn_img in change bn_img with x; cbn [fst snd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zv]; clear - U1 U2 SP E6 B6 B6' S1 S2 S3 S4 S5 TA HAT OS KS KE; lia.
    -
      apply (rng_vis_shd _ V L bn_img); [exact in_img | exact W | ..];
        let x := eval vm_compute in bn_img in change bn_img with x; cbn [fst snd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zv]; clear - U1 U2 SP E6 B6 B6' S1 S2 S3 S4 S5 TA HAT OS KS KE; shz.
    -
      apply (rng_vis _ V L bn_img); [exact in_img | exact W | ..];
        let x := eval vm_compute in bn_img in change bn_img with x; cbn [fst snd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zv]; clear - U1 U2 SP E6 B6 B6' S1 S2 S3 S4 S5 TA HAT OS KS KE; lia.
    -
      apply (rng_vis _ V L (bn_obj 227 4096)); [exact in_t | exact W | ..]; cbn [bn_obj fst snd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zv]; clear - Ot; lia.
    -
      apply (rng_vis _ V L (bn_obj 228 65536)); [exact in_ctx | exact W | ..]; cbn [bn_obj fst snd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zv]; clear - Oc; lia.
    -
      apply (rng_vis _ V L (bn_obj 453 1048576)); [exact in_nodes | exact W | ..]; cbn [bn_obj fst snd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zv]; clear - On; lia.
    -
      apply (rng_vis _ V L (bn_obj 454 8388608)); [exact in_store | exact W | ..]; cbn [bn_obj fst snd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zv]; clear - Os; lia.
    -
      rewrite KS, KE in *. rewrite SB in *.
      apply (rng_vis _ V L bn_ext); [exact in_ext | exact W | ..]; cbn [bn_ext fst snd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zv]; clear - SB SO1 SO2 KS KE; lia.
    -
      apply (rng_vis _ V L (bn_obj 377 11571200)); [exact in_fake | exact W | ..]; cbn [bn_obj fst snd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zv]; clear - Of; lia.
    -
      apply (rng_vis_shd _ V L (bn_obj 377 11571200)); [exact in_fake | exact W | ..]; cbn [bn_obj fst snd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zv]; clear - Of; shz.
    -
      apply (rng_vis _ V L (bn_obj 310 4096)); [exact in_dtls | exact W | ..]; cbn [bn_obj fst snd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zv]; clear - Od; lia.
    -
      apply rng_sps; [exact W | ..]; rewrite ?shlen_space; rewrite KS, KE in *; clear - SB SO1 SO2 KS KE; shz.
    -
      apply (rng_vis _ V L bn_stk); [exact in_stk | exact W | ..]; cbn [bn_stk fst snd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zv]; clear - U1 U2 SP E6 B6 B6' S1 S2 S3 S4 S5 TA HAT OS KS KE; lia.
    -
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng.
      apply (rng_vis_shd _ V L bn_stk); [exact in_stk | exact W | ..]; cbn [bn_stk fst snd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.zv]; clear - U1 U2 SP E6 B6 B6' S1 S2 S3 S4 S5 TA HAT OS KS KE; shz.
  Qed.

  Lemma fp_startA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pMain.j2p_fp RNG0s usp LL (in_argv inp) (in_envp inp) (ed_top (en_draw en)) (in_execfn inp).
  Proof. exact (j2p_fp_nw _ _ _ _ _ _ _ fp_startF). Qed.

  Lemma minvA_start : NodesA.minvA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.AsanTopDefsSA.demat mo).
  Proof. exact (minvA_demat _ _ _ _ HVI (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pBase.j_mod _ _ _ _ _ _ J)). Qed.

  Lemma mok_startA_ok : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.MokSA.mok_startSA en inp V mo RNG0s A0s.
  Proof. split; [exact fp_startA | split; [exact mat_A0s | exact minvA_start]]. Qed.

  Lemma a0_pages : exists Lp : list word, List.NoDup Lp /\ Z.of_nat (length Lp) <= A0_PAGES /\ forall p, A0s p -> In p Lp.
  Proof.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pBase.j_mod _ _ _ _ _ _ J) as AM. pose proof al0_wf_s as W.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.aallowed_fin (al0 V LL) W) as (Lp & ND & LEN & IN).
    exists Lp. split; [exact ND|]. split; [|intros p (Al & Hp); exact (IN p Al Hp)].
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainEntry.am_allow_wf _ _ _ _ AM) as WA.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ivz_bytes_pages _ WA) as (_ & PA1 & PA2).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainEntry.am_abytes _ _ _ _ AM) as AB.
    unfold al0 in LEN. rewrite ivz_bytes_app in LEN. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.ivz_bytes] in LEN.
    unfold sps_iv, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.pagedown, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.pageup in LEN. cbn [fst snd] in LEN. rewrite shlen_space in LEN.
    unfold A0_PAGES. Z.div_mod_to_equations. lia.
  Qed.

  Lemma acct_startA : forall NMAX : nat, A0_PAGES <= Z.of_nat NMAX ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainFactsAsan.asan_eager + Z.of_nat NMAX * 4096 <= vm_limit (m_vmmaps mo) ->
    ITreeAU2.acct_ok NMAX RNG0s A0s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.AsanTopDefsSA.demat mo).
  Proof.
    intros NMAX HN HL. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pBase.j_mod _ _ _ _ _ _ J) as AM. split; [|split].
    - exact (footprint_ok_nw (m_vm_lazy mo) A0s).
    - destruct a0_pages as (Lp & ND & LEN & IN). exists Lp. split; [exact ND|]. split; [lia | exact IN].
    - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainEntry.am_nonlazy _ _ _ _ AM) as NL.
      change (nonlazy_bytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.AsanTopDefsSA.demat mo)) with (nonlazy_bytes mo).
      change (vm_limit (m_vmmaps (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top.AsanTopDefsSA.demat mo))) with (vm_limit (m_vmmaps mo)).
      unfold page_size. lia.
  Qed.

End MokStartA.
