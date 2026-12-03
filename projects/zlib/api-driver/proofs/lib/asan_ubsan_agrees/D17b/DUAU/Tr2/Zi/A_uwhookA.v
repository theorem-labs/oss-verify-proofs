(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values).
   SPEED (             ,                     ,     proof only): the green ASan twin's hide_ors after the hook call's post (its l.41-44 / l.438; my round b4: the E12 sentences 4.0-4.9 s user). *)
(* BOTH-image text Both/DUA/Zi/A_uwhookA.v (b5 (                ), seat of             ,           ), handed in in
                         NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts, judged literals (rules r7), return addresses by the function map
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none.
   BOTH image (b5,           ): THE STATEMENT uw_hookA IS UNCHANGED. Inside the proof, against the ASan composition:
   - the register files handed to the laid both contracts: at strm->zalloc's entry and back from it s0 = 1 (the both
     prologue's `li s0,1`), s2 = S + 88, s3 = copy, s7 = shadow_of (S + 88), and the caller's x24 is the unknown word
     (ASan: copy in s2, S + 88 in s3, the shadow address in s8, x23 unknown); a4 is the caller's x14;
   - auwA_zaW leaves ONE unknown word (a1); a2 is the hook's;
   - edition 3 of auwA_from_win: its new premise `(0 < copy -> 0 < e - copy)` is discharged here from the heap (the
     copied bytes lie in a block of LB, above the image: PZC); its write set's first interval ends at sp - 104 (E34);
   - the four walks are cited in Both/DUA/Zi/A_updwinFW (the split by name).
   The comments below are the ASan template's. *)
(*        (inflate() G6 cases G / D,          ; r0           ): updatewindow(strm, end, copy) on the set-16 dsl ASan
   image entered with the window UNSET, as ONE [zalloc hk (2^wbits) 1] of the model under zliftD: pc-inflate's laid
   machine contracts (A_updwinStmt: auwA_enter0 to strm->zalloc, then auwA_zaW + auwA_from_win on a grant, auwA_za0 on a
   denial) around pc-inflate's zalloc hook contract (A_hookStmt.zalloc_hookA). The post splits on the model's answer:
   a grant fills the new window (uw_out over the grant's bytes) and returns 0, a denial leaves the window NULL and
   returns 1. The caller (inflate's leave, inflateSetDictionary) gives the window block's facts through the heap: S,
   the z_stream's fields and the copied bytes lie in blocks of LB, so their bytes cross the hook by its frame rule and
   their shadow by AHEAP (AI_block). Plain rw_cells form; the LMEMA form for G6 follows on g-residue's relation. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2 SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShzHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_updwinStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_updwinF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_uwbodyF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_uwFromWinF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_updwinFW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookFW.   (* b5: the prologue's walks and the hook's walk are in the W texts *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanCalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*     (         , r2; carried from the ASan twin): lia case-splits on every disjunction in context; these hide them (as
   id (A \/ B)) around the heavy arithmetic of the hook's post, and a lia that needs one unhides it locally *)
Local Ltac hide_ors := repeat match goal with H : ?A \/ ?B |- _ => change (id (A \/ B)) in H end.
Local Ltac unhide_ors := repeat match goal with H : id (?A \/ ?B) |- _ => change (A \/ B) in H end.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
Local Notation mem := (word -> option byte).
Local Notation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
Local Notation HB p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n).
Local Notation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation asan_win := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win.
Local Notation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le.

(* ------------------------------------------------------------------ *)
(** ** small kit: equality on a range (ASpKit's eqon lemmas, here without the spine's imports) *)
(* ------------------------------------------------------------------ *)
Definition eqonU (m m' : mem) (a : Z) : Prop :=
  m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None).

Lemma bytes_at_eqonU : forall m m' A bs, bytes_at psegs m A bs ->
  (forall a, A <= a < A + Z.of_nat (length bs) -> m' (Mem.wa a) = m (Mem.wa a)) -> bytes_at psegs m' A bs.
Proof.
  intros m m' A bs (Ha & Hl & H) E. split; [lia|]. split; [lia|].
  intros i Hi. unfold Mem.mrd. rewrite E by lia. apply H. exact Hi.
Qed.

Lemma rw_cells_eqonU : forall m m' A cs, rw_cells psegs m A cs ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> eqonU m m' a) -> rw_cells psegs m' A cs.
Proof.
  intros m m' A cs [[Hwf Hb] (Hw0 & Hw1 & Hw)] E. split; [split; [exact Hwf|]|].
  - eapply bytes_at_eqonU; [exact Hb|]. rewrite cells_bytes_length by assumption. intros a Ha. apply (E a Ha).
  - split; [lia|]. split; [lia|]. intros i Hi. apply (E (A + i) ltac:(lia)). apply Hw. exact Hi.
Qed.

Lemma stk_eqonU : forall m m' lo hi, stk psegs m lo hi -> (forall a, lo <= a < hi -> eqonU m m' a) -> stk psegs m' lo hi.
Proof.
  intros m m' lo hi (S0 & S1 & S2) E. split; [exact S0|]. split; [exact S1|].
  intros a Ha. destruct (S2 a Ha) as (WV & b & Hb). destruct (E a Ha) as [E1 E2]. split; [exact (E2 WV)|].
  exists b. rewrite <- Hb. unfold Mem.mrd. rewrite E1. reflexivity.
Qed.

Lemma u8ro_eqonU : forall m m' A bs, u8ro psegs m A bs ->
  (forall a, A <= a < A + Z.of_nat (length bs) -> m' (Mem.wa a) = m (Mem.wa a)) -> u8ro psegs m' A bs.
Proof. intros m m' A bs H E. unfold u8ro in *. eapply bytes_at_eqonU; [exact H|]. exact E. Qed.

(** mem_inv across writes to bytes that are not read-only (UnregA.mem_inv_munchU, for one window) *)
Lemma mem_inv_munch1U : forall a b (m m' : mem), mem_inv psegs m -> munch [(a, b)] m m' -> AddrAU.img_hi <= a ->
  mem_inv psegs m'.
Proof.
  intros a b m m' MI MU HA x v Hx.
  destruct (Z_lt_le_dec (bv_unsigned x) a) as [L|L].
  - rewrite (MU x ltac:(cbn [outside]; split; [lia| exact I])) in Hx. exact (MI x v Hx).
  - apply ref_ro_addr_false. right. lia.
Qed.

(** implMDA, then machine steps (A_fr_V0A.implMDA_post_evtV) *)
Lemma implMDA_post_evtU : forall {A} RNG (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M PStateA A) s (Q Q' : A -> PStateA -> footprint -> machine_state -> Prop) ms,
  ImplA.implMDA RNG c s Q' ms ->
  (forall a s' RNG' ms', Q' a s' RNG' ms' -> ExecF.evtF psegs RNG' (Q a s' RNG') ms') ->
  ImplA.implMDA RNG c s Q ms.
Proof.
  intros A RNG c s Q Q' ms H HQ. unfold ImplA.implMDA in *.
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.SysStepF.implF_epost_evtF; [exact H|].
  intros [a s'] RNG' ms' Hp. cbn in *. apply HQ. exact Hp.
Qed.

Lemma uwA_fp_le : forall RNG RNG' sp pv S, fp_le RNG RNG' -> uwA_fp RNG sp pv S -> uwA_fp RNG' sp pv S.
Proof.
  intros RNG RNG' sp pv S LE (R1 & R2 & R3 & R4 & R5 & R6).
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _)))));
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; eassumption.
Qed.

Lemma munch_eqonU : forall W (m m' : mem) a, munch W m m' -> wmono psegs m m' -> 0 <= a < 2^64 -> outside W a ->
  eqonU m m' a.
Proof.
  intros W m m' a MU WM Ha O. split; [apply MU; rewrite Mem.wa_unsigned by exact Ha; exact O| apply WM].
Qed.

Lemma eqonU_trans : forall m1 m2 m3 a, eqonU m1 m2 a -> eqonU m2 m3 a -> eqonU m1 m3 a.
Proof. intros m1 m2 m3 a [E1 W1] [E2 W2]. split; [congruence| intros H; apply W2, W1, H]. Qed.

(** the     block and its extension lie in the image *)
Lemma aef_cells_eqonU : forall (m m' : mem) (d : DS), aef_cells psegs PAEF_BLOCK PAEF_EXT m d ->
  (forall a, AddrAU.img_lo <= a < AddrAU.img_hi -> eqonU m m' a) -> aef_cells psegs PAEF_BLOCK PAEF_EXT m' d.
Proof.
  intros m m' d (A1 & A2 & A3 & rest & RL & A4) E.
  split; [|split; [|split]].
  - eapply rw_cells_eqonU; [exact A1|]. intros a Ha. apply E. cbn [cells_size csize] in Ha.
    unfold PAEF_BLOCK in *. lia.
  - eapply rw_cells_eqonU; [exact A2|]. intros a Ha. apply E. cbn [cells_size csize] in Ha.
    unfold PAEF_BLOCK in *. lia.
  - eapply rw_cells_eqonU; [exact A3|]. intros a Ha. apply E. cbn [cells_size csize] in Ha.
    unfold PAEF_BLOCK in *. lia.
  - exists rest. split; [exact RL|]. eapply rw_cells_eqonU; [exact A4|]. intros a Ha. apply E.
    cbn [cells_size csize] in Ha. unfold PAEF_EXT in *. lia.
Qed.

(** a block of whole granules has zero shadow under any sub-range (ASpKit.shz0_of_ablock_full) *)
Lemma shz0_of_ablockU : forall (m : mem) (A n P len : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_shadow m A n -> 0 <= A -> A + n <= 2^60 -> A mod 8 = 0 ->
  P mod 8 = 0 -> len mod 8 = 0 -> A <= P -> P + len <= A + n -> 0 < len ->
  shz0 psegs m P len.
Proof.
  intros m A n P len SB A0 AN AM PM LM PA PL L0.
  pose proof (nshz_pos P len ltac:(lia) L0) as Hn.
  unfold shz0, u8ro, bytes_at, shadow_of. rewrite repeat_length.
  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB.
  assert (NE : Z.of_nat (nshz P len) = (P + len - 1) / 8 - P / 8 + 1)
    by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        rewrite Z2Nat.id by (Z.div_mod_to_equations; lia); reflexivity).
  split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
  intros i Hi.
  set (g := P / 8 + Z.of_nat i - A / 8).
  assert (G0 : 0 <= g) by (subst g; Z.div_mod_to_equations; lia).
  assert (G8 : 8 * g + 8 <= n) by (subst g; Z.div_mod_to_equations; lia).
  specialize (SB g G0 ltac:(lia)).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa in SB.
  rewrite Z.shiftr_div_pow2 in SB by lia. change (2 ^ 3) with 8 in SB.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa.
  replace (P / 8 + 2147450880 + Z.of_nat i) with (2147450880 + A / 8 + g) by (subst g; lia).
  rewrite SB. rewrite nth_error_repeat by exact Hi.
  replace (8 * g + 8 <=? n) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
Qed.

(** the shadow bytes of a granule-aligned range: each is the shadow of an address of the range *)
Lemma shadow_back_rangeU : forall X n a, 0 <= X -> 0 < n -> X mod 8 = 0 ->
  shadow_of X <= a < shadow_of X + Z.of_nat (nshz X n) -> SHB <= a /\ X <= 8 * (a - SHB) < X + n.
Proof.
  intros X n a H0 Hn HM Ha. unfold shadow_of, nshz in Ha. rewrite !Z.shiftr_div_pow2 in Ha by lia.
  change (2 ^ 3) with 8 in Ha. rewrite Z2Nat.id in Ha by (Z.div_mod_to_equations; lia).
  Z.div_mod_to_equations. lia.
Qed.

(** a fact lia must not split (lia case-splits every disjunction in the context) *)
Definition hideU (P : Prop) : Prop := P.
Lemma hideU_intro : forall P : Prop, P -> hideU P. Proof. intros P H. exact H. Qed.

(** a range inside one heap block of LB *)
Definition in_lbU (LB : list ablock) (P n : Z) : Prop :=
  exists p A k, In (HB p A k) LB /\ A <= P /\ P + n <= A + k.

(** zlib 1.4 (                 ): the window block's shadow, shz0 (S + 68) 28, is the four shadow bytes of
    [S + 64, S + 96) when S is 8-aligned *)
Lemma shz0_6468U : forall (m : mem) S, S mod 8 = 0 -> 0 <= S -> shz0 psegs m (S + 64) 32 -> shz0 psegs m (S + 68) 28.
Proof.
  intros m S H8 H0 H. unfold shz0 in *.
  replace (shadow_of (S + 68)) with (shadow_of (S + 64))
    by (unfold shadow_of; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  replace (nshz (S + 68) 28) with (nshz (S + 64) 32)
    by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; f_equal; Z.div_mod_to_equations; lia).
  exact H.
Qed.

Section UwHook.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  Variable garb : Z -> Z -> Z.
  (** the laid machine contracts (A_updwinF, A_uwFromWinF, A_hookF prove them) and __asan_memcpy's *)
  Hypothesis UWE0 : auwA_enter0.
  Hypothesis UWZ0 : auwA_za0.
  Hypothesis UWZW : auwA_zaW.
  Hypothesis UWF : auwA_from_win.
  Hypothesis MC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeR6a.asan_memcpy_run6aR.
  Hypothesis ZH : zalloc_hookA AI RESV garb.

  (** the post at updatewindow's return; [r] = (the model's answer, d'): the tick advanced once; on a grant the block
      joins, the window W = A + 32 is set and filled (uw_out over the grant's bytes), a0 = 0; on a denial nothing joins,
      the window stays NULL, a0 = 1. Callee-saved registers kept; every client address of LB at sp but S's window block
      and the hook's two counters kept *)
  Definition uw_hook_postA (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (F : bvmap 5 word) (fc : bv 32)
      (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (RNG : footprint) (d : DS) (s : PStateA)
      (LB : list ablock) (sp lo S copy wbits wsize whave wnext : Z) (dcb : list byte) (m : mem)
      (r : option (N * (Z -> Z)) * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    let '(o, d') := r in
    fp_le RNG RNG' /\
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem) (nb : list (N * (aptrA * Z))) (NL : list ablock),
      d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (DslBytes.m32 (d_alloc_n d + 1))
      /\ AHEAPa L RNG' (psa_m s') (NL ++ LB) m' /\ psa_so s' = psa_so s /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d'
      /\ mem_inv psegs m' /\ rt_cellsA m' /\ stk psegs m' lo sp /\ stk_shz0 psegs m' (sp - 112) AM_STK
      /\ (forall a, 0 <= a < 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB sp a ->
            ~ hook_XA a -> ~ (S + 68 <= a < S + 96) -> ~ (shadow_of (sp - 112 - AM_STK) <= a < shadow_of (sp - 112)) ->
            eqonU m m' a)
      /\ match o with
         | None =>
             nb = [] /\ NL = []
             /\ ms' = MS (mkR x1 (Z_to_bv 64 sp) x3 x4 t0 t1 t2 x8 x9 (Z_to_bv 64 1) a1 a2 a3 a4 a5 a6 a7
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (ret_pc x1) fc None m' (seg_rom psegs)
             /\ uw_blk m' S wbits wsize whave wnext 0
         | Some (b, _) =>
             b = Z.to_N (d_alloc_n d)
             /\ exists (p : aptrA) (A wh' wn' : Z) (body bs' : list byte),
                  nb = [(b, (p, req_fa (2 ^ wbits) 1))] /\ NL = [HB p A (req_fa (2 ^ wbits) 1)]
                  /\ uw_out wbits wsize whave wnext copy body dcb = (wh', wn', bs')
                  /\ ms' = MS (mkR x1 (Z_to_bv 64 sp) x3 x4 t0 t1 t2 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (ret_pc x1) fc None m'
                              (seg_rom psegs)
                  /\ uw_blk m' S wbits (2 ^ wbits) wh' wn' (A + HOOK_HDR_A)
                  /\ rw_cells psegs m' A [C8 (Z_to_bv 64 (2 ^ wbits))]
                  /\ rw_cells psegs m' (A + HOOK_HDR_A) [CB (Z.to_nat (2 ^ wbits)) bs']
         end.

  (* ------------------------------------------------------------------ *)
  (** ** a live heap block's facts at any memory AHEAP holds (AI_block, AI_block_bounds) *)
  (* ------------------------------------------------------------------ *)
  Lemma blk_boundsU : forall L RNG st LB m p A k, AHEAPa L RNG st LB m -> In (HB p A k) LB ->
    1 <= k /\ A mod 16 = 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI <= A /\ A + k <= ATOP
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk A (A + k) /\ rng RNG A k.
  Proof.
    intros L RNG st LB m p A k HA IN.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA IN)
      as ((N1 & _) & (BK & BN0 & BT & BM) & RA & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA IN) as (B1 & _).
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr] in B1.
    split; [lia|]. split; [exact BM|]. split; [exact B1|]. split; [exact BT|]. split; [exact BK| exact RA].
  Qed.

  Lemma shz0_blkU : forall L RNG st LB m p A k P len, AHEAPa L RNG st LB m -> In (HB p A k) LB ->
    A <= P -> P + len <= A + k -> P mod 8 = 0 -> len mod 8 = 0 -> 0 < len -> shz0 psegs m P len.
  Proof.
    intros L RNG st LB m p A k P len HA IN H1 H2 H3 H4 H5.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA IN)
      as (_ & (BK & BN0 & BT & BM) & _ & _ & SB & _).
    pose proof (@ATOP_hi rc) as AH.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BK.
    eapply (shz0_of_ablockU m A k P len SB); [lia| unfold ATOP_MAX in *; lia| Z.div_mod_to_equations; lia| exact H3| exact H4
                                            | exact H1| exact H2| exact H5].
  Qed.

  Lemma shz_blkU : forall L RNG st LB m p A k P len, AHEAPa L RNG st LB m -> In (HB p A k) LB ->
    A <= P -> P + len <= A + k -> 0 < len -> shz psegs m P len.
  Proof.
    intros L RNG st LB m p A k P len HA IN H1 H2 H5.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA IN)
      as (_ & (BK & BN0 & BT & BM) & _ & _ & SB & _).
    pose proof (@ATOP_hi rc) as AH.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BK.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShzHeapA.shz_of_ablock_any psegs m A k P len SB);
      [lia| unfold ATOP_MAX in *; lia| Z.div_mod_to_equations; lia| exact H1| exact H2| exact H5].
  Qed.

  Lemma asan_win_blkU : forall L RNG st LB m p A k P len, AHEAPa L RNG st LB m -> In (HB p A k) LB ->
    A <= P -> P + len <= A + k -> 0 <= len -> asan_win m P len.
  Proof.
    intros L RNG st LB m p A k P len HA IN H1 H2 H3.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA IN)
      as ((N1 & N2) & (BK & BN0 & BT & BM) & _ & _ & _ & _ & _ & (RLO & RHI & RL0 & RH0 & RLA & RHA & RRW & WRW)).
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AREQMAX in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win.
    split; [unfold amem_rng, SHB, HIGHMEM_LO; unfold ATOP_MAX, ATOP_MIN in *; lia|].
    split; [lia|]. exists RLO, RHI. split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
    split; [lia|]. split; [lia|]. unfold shw. change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs.
    replace (shadow_of RLO) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad RLO)
      by (unfold shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, SHB; lia).
    replace (Z.of_nat (nshz RLO (RHI - RLO))) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen (RHI - RLO)); [exact WRW|].
    unfold nshz, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
  Qed.

  (** a client address of LB at sp avoids any window below sp, above the image, apart from LB's blocks and outside
      the shadow region [SHB, HIGHMEM_LO) *)
  Lemma client_notinU : forall L RNG st LB m sp a X Y, AHEAPa L RNG st LB m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB sp a ->
    Y <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI <= X ->
    (forall b, In b LB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
                          + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b <= X
                          \/ Y <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b) ->
    (Y <= SHB \/ HIGHMEM_LO <= X) ->
    ~ (X <= a < Y).
  Proof.
    intros L RNG st LB m sp a X Y HA HC HY HX HB HS R.
    pose proof (@ATOP_hi rc) as AH.
    destruct HC as [HC|[HC|[(b & Hb & Hr)|(a' & Ha' & Ea)]]].
    - lia.
    - destruct HC as (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv). lia.
    - destruct (HB b Hb); lia.
    - assert (A' : 0 <= a' < 2 ^ 47).
      { destruct Ha' as [Ha'|[(iv & Hiv & Hr)|(cls & A & n & Hin & Hr)]].
        - lia.
        - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv).
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv).
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in *. lia.
        - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA Hin) as (B1 & B2 & B3).
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in B1, B2, B3.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, ATOP_MAX in *. lia. }
      subst a. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in R.
      rewrite Z.shiftr_div_pow2 in R by lia. change (2 ^ 3) with 8 in R. unfold SHB, HIGHMEM_LO in HS.
      Z.div_mod_to_equations. lia.
  Qed.

  Lemma client_monoU : forall LB sp sp' a, sp' <= sp ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB sp a ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB sp' a.
  Proof. intros LB sp sp' a H [X|X]; [left; lia| right; exact X]. Qed.

  (** the image cells are not stack addresses: hook_XA lies in the image *)
  Lemma hook_XA_imgU : forall a, hook_XA a -> a < AddrAU.img_hi.
  Proof. intros a [H|H]; unfold PAEF_BLOCK in H; lia. Qed.

  (* ------------------------------------------------------------------ *)
  (** ** uw_hookA: updatewindow with the window unset, around ONE zalloc of the model *)
  (* ------------------------------------------------------------------ *)
  Lemma uw_hookA : forall (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (RNG : footprint) (d : DS)
      (s : PStateA) (LB : list ablock) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (sp lo pv S e copy wbits wsize whave wnext opq : Z) (dcb : list byte)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    (* updatewindow's entry with the window unset (auwA_enter0), strm->zalloc = fa_zalloc_hook *)
    uwA_geo sp lo pv S -> uwA_fp RNG sp pv S -> stk psegs m lo sp -> mem_inv psegs m -> rt_cellsA m ->
    rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S)] -> rw_cells psegs m (pv + 64) [C8 (Z_to_bv 64 A_FA_ZALLOC)] ->
    rw_cells psegs m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    uw_blk m S wbits wsize whave wnext 0 -> shz0 psegs m (pv + 56) 32 -> shz0 psegs m (S + 68) 28 ->
    8 <= wbits <= 15 -> (wsize = 0 \/ wsize = 2 ^ wbits) -> 0 <= whave <= wsize -> 0 <= wnext <= wsize ->
    0 <= opq < 2 ^ 64 -> 0 <= copy < 2 ^ 31 -> copy <= e -> e < 2 ^ 64 -> x4 = Z_to_bv 64 RATP_A ->
    stk_shz0 psegs m (sp - 112) AM_STK ->
    (* the heap at the hook (zalloc_hookA) *)
    AHEAPa L RNG (psa_m s) LB m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV -> hook_ciA CI ->
    ATOP + 4096 <= lo -> lo <= sp - 112 - HOOK_STACK_A -> sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L ->
    In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; A_HOOK_MRA]
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
    In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m d ->
    0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d < 2^32 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
    HOOK_HDR_A + 2 ^ wbits <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AREQMAX ->
    rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L - lo) ->
    (* S lies in a heap block of LB; the copied bytes [e - copy, e) too, when there are any *)
    in_lbU LB S 96 ->
    bytes_at psegs m (e - copy) dcb -> Z.of_nat (length dcb) = copy ->
    (e <= sp - 112 - AM_STK \/ sp <= e - copy) -> rng RNG (e - copy) copy ->
    (0 < copy -> in_lbU LB (e - copy) copy /\ (e <= S + 68 \/ S + 96 <= e - copy)) ->
    implMDA RNG (zliftD (amallocD RESV) afreeD req_fa garb (fun hk => zalloc hk (2 ^ wbits) 1) d) s
      (uw_hook_postA x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc L RNG d s LB sp lo S copy wbits wsize whave
         wnext dcb m)
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 e) (Z_to_bv 64 copy) x13 x14 x15 x16
               x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_UW) fc None m (seg_rom psegs)).
  Proof.
    intros L RNG d s LB m F fc sp lo pv S e copy wbits wsize whave wnext opq dcb
      x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
      GEO FPU ST MI RT PS PZ PO SC SZP SZS WB WS WH WN OPQ CP CE EB X4 SSZ
      HA RV HCI ALO LOS STOP AU1 AU2 AEF SCH ALN CFGB REQ RLO INS BYC LC CPL RCP CPF.
    subst x4.
    pose proof GEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15).
    pose proof FPU as (F1 & F2 & F3 & F4 & F5 & F6).
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    unfold AM_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *.
    destruct INS as (pS & AS & kS & INS & SA1 & SA2).
    pose proof (blk_boundsU _ _ _ _ _ _ _ _ HA INS) as (SK1 & SM16 & SIMG & STOPb & SBK & SRNG).
    assert (WSZ : 2 ^ 8 <= 2 ^ wbits <= 2 ^ 15) by (split; apply Z.pow_le_mono_r; lia).
    change (2 ^ 8) with 256 in WSZ. change (2 ^ 15) with 32768 in WSZ.
    assert (WM8 : (2 ^ wbits) mod 8 = 0).
    { replace wbits with ((wbits - 3) + 3) by lia. rewrite Z.pow_add_r by lia. change (2 ^ 3) with 8.
      apply Z.mod_mul. lia. }
    set (ws := 2 ^ wbits) in *.
    apply A_zallocA.implMDA_prefix.
    eapply (UWE0 RNG F fc sp lo pv S _ m e copy wbits wsize whave wnext opq A_FA_ZALLOC
              x1 x3 (Z_to_bv 64 RATP_A) x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
              x28 x29 x30 x31 GEO FPU ST MI RT PS PZ PO SC SZP SZS);
      [ lia | exact OPQ | unfold A_FA_ZALLOC; lia | unfold A_FA_ZALLOC; reflexivity | lia | lia | ].
    intros m1 junk MU1 WM1 MI1 RT1 ST1 FR1 PS1 PZ1 PO1 SC1 SZP1 SZS1.
    apply ExecF.evtF_done.
    (* what the frame write keeps *)
    assert (E01 : forall a, 0 <= a < 2 ^ 64 -> ~ (sp - 112 <= a < sp) -> eqonU m m1 a).
    { intros a Ha Hn. eapply munch_eqonU; [exact MU1| exact WM1| exact Ha|]. cbn [outside]. split; [lia| exact I]. }
    assert (HA1 : AHEAPa L RNG (psa_m s) LB m1).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m m1 [(sp - 112, sp)] HA MU1 WM1).
      constructor; [| constructor]. left. left. cbn [fst snd]. lia. }
    assert (AEF1 : aef_cells psegs PAEF_BLOCK PAEF_EXT m1 d).
    { eapply aef_cells_eqonU; [exact AEF|]. intros a Ha. apply E01; lia. }
    eapply implMDA_post_evtU.
    { eapply (ZH L RNG d s LB m1 (Z_to_bv 64 A_UW_RA_ZA) x3 x5 x6 x7 (Z_to_bv 64 1) (Z_to_bv 64 e) (Z_to_bv 64 opq)
                (Z_to_bv 64 A_FA_ZALLOC) x14 x15 x16 x17 (Z_to_bv 64 (S + 88)) (Z_to_bv 64 copy) x20
                (Z_to_bv 64 SHB) (Z_to_bv 64 S) (Z_to_bv 64 (shadow_of (S + 88))) x24 x25 x26 x27 x28 x29 x30 x31 F fc
                (sp - 112) lo ws 1);
        [ exact HA1 | exact RV | exact HCI | exact MI1 | exact ST1 | exact ALO | exact LOS
        | Z.div_mod_to_equations; lia | lia | exact AU1 | exact AU2 | exact RT1 | exact AEF1 | exact SCH | exact ALN
        | exact CFGB | lia | lia | rewrite Z.mul_1_r; exact REQ | exact RLO | exact F1 ]. }
    intros [o d'] s' RNG' ms' POST.
    destruct POST as (LE & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2 & nb & NL & EMS & ED & EO
                      & HA2 & SO2 & BLK & AEF2 & MI2 & ST2 & RT2 & HP2).
    subst ms'.
    replace (ret_pc (Z_to_bv 64 A_UW_RA_ZA)) with (Z_to_bv 64 A_UW_RA_ZA)
      by (symmetry; apply ret_pc_even; unfold A_UW_RA_ZA; lia).
    pose proof (uwA_fp_le _ _ _ _ _ LE FPU) as FPU2.
    pose proof FPU2 as (F1' & F2' & F3' & F4' & F5' & F6').
    hide_ors.
    (* what the hook keeps: client addresses at sp - 112 but its two counters *)
    assert (E12 : forall a, 0 <= a < 2 ^ 64 ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB (sp - 112) a -> ~ hook_XA a ->
                  eqonU m1 m2 a)
      by (intros a Ha Hc Hx; exact (HP2 a Ha Hc Hx)).
    assert (FR2 : uwA_frame sp m2 junk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27).
    { unfold uwA_frame in *. eapply rw_cells_eqonU; [exact FR1|]. intros a Ha.
      cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha.
      apply E12; [lia| left; lia| intros HX; apply hook_XA_imgU in HX; lia]. }
    assert (INS2 : In (HB pS AS kS) (NL ++ LB)) by (apply in_or_app; right; exact INS).
    assert (SC2 : uw_blk m2 S wbits wsize whave wnext 0).
    { destruct SC1 as [SCa SCb]. split.
      - eapply rw_cells_eqonU; [exact SCa|]. intros a Ha. unfold uw_cells in Ha.
        cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha.
        apply E12; [lia| right; right; left; exists (HB pS AS kS); cbn; split; [exact INS| lia]
                 | intros HX; apply hook_XA_imgU in HX; lia].
      - eapply rw_cells_eqonU; [exact SCb|]. intros a Ha.
        cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha.
        apply E12; [lia| right; right; left; exists (HB pS AS kS); cbn; split; [exact INS| lia]
                 | intros HX; apply hook_XA_imgU in HX; lia]. }
    assert (SZS2 : shz0 psegs m2 (S + 68) 28)
      by (apply shz0_6468U; [exact G10| lia|];
          eapply (shz0_blkU _ _ _ _ _ _ _ _ _ _ HA2 INS2); [lia| lia| Z.div_mod_to_equations; lia| reflexivity| lia]).
    (* the shadow of the stack below sp - 112: client addresses (the shadow of the stack) the frame write misses *)
    assert (ESH : forall a, shadow_of (sp - 112 - 4096) <= a < shadow_of (sp - 112 - 4096) + Z.of_nat (nshz (sp - 112 - 4096) 4096) ->
                  0 <= a < 2 ^ 64 /\ a < HIGHMEM_LO /\ SHB <= a
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB (sp - 112) a).
    { intros a Ha. destruct (shadow_back_rangeU (sp - 112 - 4096) 4096 a ltac:(lia) ltac:(lia)
                               ltac:(Z.div_mod_to_equations; lia) Ha) as (H1 & H2 & H3).
      split; [unfold SHB in *; lia|]. split; [unfold SHB, HIGHMEM_LO in *; lia|]. split; [exact H1|].
      right; right; right. exists (8 * (a - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF)).
      split; [| symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.shad_unshad].
      left. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF. unfold SHB in *. lia. }
    assert (SSZ2 : stk_shz0 psegs m2 (sp - 112) 4096).
    { unfold stk_shz0, shz0 in *. eapply u8ro_eqonU; [exact SSZ|]. rewrite repeat_length. intros a Ha.
      destruct (ESH a Ha) as (Ha0 & Ha1 & Ha2 & Hc).
      apply (eqonU_trans m m1 m2 a); [apply E01; [exact Ha0| lia]| apply E12; [exact Ha0| exact Hc|]].
      intros HX. apply hook_XA_imgU in HX. unfold SHB in Ha2. lia. }
    destruct o as [[b f]|].
    2:{ (* denied: NULL back, the window stays NULL, return 1 *)
      destruct EO as (-> & ->).
      apply (UWZ0 RNG' F fc sp lo pv S _ m2 e copy wbits wsize whave wnext junk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26
               x27 (Z_to_bv 64 A_UW_RA_ZA) x3 (Z_to_bv 64 RATP_A) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x24 x25 x26 x27
               t3 t4 t5 t6 GEO FPU2 ST2 MI2 FR2 SC2 SZS2).
      intros m3 b1 b2 MU3 WM3 MI3 ST3 SC3 SZS3.
      assert (E23 : forall a, 0 <= a < 2 ^ 64 -> ~ (S + 88 <= a < S + 96) -> eqonU m2 m3 a).
      { intros a Ha Hn. eapply munch_eqonU; [exact MU3| exact WM3| exact Ha|]. cbn [outside]. split; [lia| exact I]. }
      split; [exact LE|].
      exists t0, t1, t2, b1, b2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m3, [], [].
      split; [exact ED|].
      split.
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m2 m3 [(S + 88, S + 96)] HA2 MU3 WM3).
        constructor; [| constructor]. right; left. exists (HB pS AS kS). cbn [fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size]. split; [exact INS| lia]. }
      split; [exact SO2|].
      split; [eapply aef_cells_eqonU; [exact AEF2| intros a Ha; apply E23; lia]|].
      split; [exact MI3|].
      split; [exact (A_updwinF.rt_cellsA_munch _ _ _ _ RT2 MU3 ltac:(lia))|].
      split; [exact ST3|].
      split.
      { unfold stk_shz0, shz0 in *. eapply u8ro_eqonU; [exact SSZ2|]. rewrite repeat_length. intros a Ha.
        destruct (ESH a Ha) as (Ha0 & Ha1 & Ha2 & Hc). apply E23; [exact Ha0|].
        unfold amem_rng in G11. unfold SHB, HIGHMEM_LO in G11, Ha1, Ha2. lia. }
      split.
      { intros a Ha Hc Hx Hs Hsh. apply (eqonU_trans m m2 m3 a); [apply (eqonU_trans m m1 m2 a)|].
        - apply E01; [exact Ha|].
          eapply (client_notinU _ _ _ _ _ _ _ _ _ HA Hc); [lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI; lia
                                                        | | right; lia].
          intros b' Hb'. left.
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA Hb') as (_ & _ & B3).
          lia.
        - apply E12; [exact Ha| exact (client_monoU LB sp (sp - 112) a ltac:(lia) Hc)| exact Hx].
        - apply E23; [exact Ha| lia]. }
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity| exact SC3]. }
    subst ws.
    (* granted: the block (HB p A (32 + (2 ^ wbits))) at the front, the window W = A + 32 *)
    destruct EO as (Eb & p & A & Enb & ENL). subst nb NL.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr].
    assert (INN : In (HB p A (req_fa (2 ^ wbits) 1)) ([HB p A (req_fa (2 ^ wbits) 1)] ++ LB)) by (left; reflexivity).
    pose proof (blk_boundsU _ _ _ _ _ _ _ _ HA2 INN) as (NK1 & NM16 & NIMG & NTOP & NBK & NRNG).
    destruct (BLK _ (or_introl eq_refl)) as (HDR & (body & BODY) & NRNG' & _).
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr] in HDR, BODY, NRNG'.
    rewrite Z.mul_1_r in HDR, BODY.
    unfold ATOP_MAX, ATOP_MIN in *.
    unfold req_fa in NK1, NTOP, NBK, NRNG, NRNG'. rewrite Z.mul_1_r in NK1, NTOP, NBK, NRNG, NRNG'.
    unfold HOOK_HDR_A in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in NIMG.
    (* the new block is none of LB's *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HA2) as ND.
    assert (NIN : ~ In (HB p A (req_fa (2 ^ wbits) 1)) LB) by (cbn [app] in ND; inversion ND; assumption).
    assert (DJN : forall b', In b' LB ->
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b' + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b' <= A
               \/ A + (32 + (2 ^ wbits)) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b').
    { intros b' Hb'. assert (NE : HB p A (req_fa (2 ^ wbits) 1) <> b') by (intros E; apply NIN; rewrite E; exact Hb').
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA2 INN
                    (in_or_app _ _ _ (or_intror Hb')) NE) as D.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in D.
      unfold req_fa in D. rewrite Z.mul_1_r in D. lia. }
    pose proof (DJN _ INS) as DJS.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in DJS.
    (* keep the disjunctions this branch rarely needs away from lia *)
    apply hideU_intro in DJS. apply hideU_intro in G8. apply hideU_intro in G13. apply hideU_intro in WS.
    apply hideU_intro in CPL. apply hideU_intro in NBK.
    (* zaW: state->window = W *)
    apply (UWZW RNG' F fc sp lo pv S _ m2 e copy wbits wsize whave wnext (A + 32)
             (Z_to_bv 64 A_UW_RA_ZA) x3 (Z_to_bv 64 RATP_A) t0 t1 t2 (Z_to_bv 64 1) a1 a2 a3 a4 a5 a6 a7 x20 x24 x25 x26 x27 t3 t4 t5 t6
             GEO FPU2 ltac:(lia) SC2 SZS2).
    intros m3 c1 MU3 WM3 SC3 SZS3.
    assert (E23 : forall a, 0 <= a < 2 ^ 64 -> ~ (S + 88 <= a < S + 96) -> eqonU m2 m3 a).
    { intros a Ha Hn. eapply munch_eqonU; [exact MU3| exact WM3| exact Ha|]. cbn [outside]. split; [lia| exact I]. }
    assert (ST3 : stk psegs m3 lo (sp - 112)) by (eapply stk_eqonU; [exact ST2| intros a Ha; apply E23; lia]).
    assert (MI3 : mem_inv psegs m3) by (eapply mem_inv_munch1U; [exact MI2| exact MU3| lia]).
    assert (RT3 : rt_cellsA m3) by exact (A_updwinF.rt_cellsA_munch _ _ _ _ RT2 MU3 ltac:(lia)).
    assert (SSZ3 : stk_shz0 psegs m3 (sp - 112) 4096).
    { unfold stk_shz0, shz0 in *. eapply u8ro_eqonU; [exact SSZ2|]. rewrite repeat_length. intros a Ha.
      destruct (ESH a Ha) as (Ha0 & Ha1 & Ha2 & Hc). apply E23; [exact Ha0|].
      unfold amem_rng in G11. unfold SHB, HIGHMEM_LO in G11, Ha1, Ha2. lia. }
    assert (FR3 : uwA_frame sp m3 junk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27).
    { unfold uwA_frame in *. eapply rw_cells_eqonU; [exact FR2|]. intros a Ha.
      cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha. apply E23; lia. }
    assert (WB3 : rw_cells psegs m3 (A + 32) [CB (Z.to_nat (2 ^ wbits)) body]).
    { eapply rw_cells_eqonU; [exact BODY|]. intros a Ha. cbn [cells_size csize Nat.add] in Ha.
      rewrite ?Nat.add_0_r in Ha. rewrite Z2Nat.id in Ha by lia. unfold hideU in DJS. apply E23; lia. }
    assert (SHW3 : shz0 psegs m3 (A + 32) (2 ^ wbits)).
    { assert (A32 : (A + 32) mod 8 = 0) by (clear - NM16; Z.div_mod_to_equations; lia).
      pose proof (shz0_blkU _ _ _ _ _ _ _ _ (A + 32) (2 ^ wbits) HA2 INN ltac:(lia)
                    ltac:(unfold req_fa; rewrite Z.mul_1_r; lia) A32 WM8 ltac:(lia)) as SH2.
      unfold shz0 in SH2 |- *. eapply u8ro_eqonU; [exact SH2|]. rewrite repeat_length. intros a Ha.
      assert (Hr : SHB <= a < HIGHMEM_LO).
      { clear - Ha NIMG NTOP AH WSZ. unfold shadow_of, nshz in Ha. rewrite !Z.shiftr_div_pow2 in Ha by lia.
        change (2 ^ 3) with 8 in Ha. rewrite Z2Nat.id in Ha by (Z.div_mod_to_equations; lia).
        unfold SHB, HIGHMEM_LO in *. Z.div_mod_to_equations. lia. }
      apply E23; [unfold SHB, HIGHMEM_LO in Hr; lia|].
      clear - Hr G11. unfold amem_rng, SHB, HIGHMEM_LO in *. lia. }
    assert (AW3 : asan_win m3 (A + 32) (2 ^ wbits)).
    { eapply A_uwbodyF.asan_win_wmono; [| exact WM3].
      eapply (asan_win_blkU _ _ _ _ _ _ _ _ (A + 32) (2 ^ wbits) HA2 INN); [lia| unfold req_fa; rewrite Z.mul_1_r; lia| lia]. }
    assert (WSR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG' (A + 32) (2 ^ wbits))
      by (eapply (A_zallocA.win_shad_rng_blk AI _ _ _ _ _ p A (req_fa (2 ^ wbits) 1) (A + 32) (2 ^ wbits) HA2 INN);
          [lia| unfold req_fa; rewrite Z.mul_1_r; lia| lia]).
    assert (RW3 : rng RNG' (A + 32) (2 ^ wbits)) by (eapply ExecF.rng_sub'; [exact NRNG'| lia]).
    (* the copied bytes *)
    assert (CPB : 0 < copy -> exists pC AC kC, In (HB pC AC kC) LB /\ AC <= e - copy /\ e <= AC + kC
                                         /\ (e <= S + 68 \/ S + 96 <= e - copy)).
    { intros Hc. destruct (CPF Hc) as ((pC & AC & kC & INC & C1 & C2) & C3). exists pC, AC, kC.
      split; [exact INC|]. split; [lia|]. split; [lia| exact C3]. }
    assert (BY3 : bytes_at psegs m3 (e - copy) dcb).
    { eapply bytes_at_eqonU; [exact BYC|]. intros a Ha. rewrite LC in Ha.
      destruct (CPB ltac:(lia)) as (pC & AC & kC & INC & C1 & C2 & C3).
      pose proof (blk_boundsU _ _ _ _ _ _ _ _ HA INC) as (CK1 & CM16 & CIMG & CTOP & CBK & CRNG).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in CIMG.
      refine (proj1 (eqonU_trans m m2 m3 a (eqonU_trans m m1 m2 a _ _) _)).
      - unfold hideU in CPL. apply E01; lia.
      - apply E12; [lia| right; right; left; exists (HB pC AC kC); cbn; split; [exact INC| lia]|].
        intros HX. apply hook_XA_imgU in HX. lia.
      - apply E23; lia. }
    (* BOTH (edition 3 of auwA_from_win): `end - copy` is not NULL: the copied bytes lie in a heap block of LB *)
    assert (PZC : 0 < copy -> 0 < e - copy).
    { intros Hc. destruct (CPB Hc) as (pC & AC & kC & INC & C1 & C2 & C3).
      pose proof (blk_boundsU _ _ _ _ _ _ _ _ HA INC) as (CK1 & CM16 & CIMG & CTOP & CBK & CRNG).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in CBK, CIMG.
      lia. }
    apply (UWF MC RNG' F fc sp lo pv S _ m3 e copy wbits wsize whave wnext (A + 32) body dcb junk
             x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
             (Z_to_bv 64 A_UW_RA_ZA) x3 (Z_to_bv 64 RATP_A) t0 t1 t2 (Z_to_bv 64 1) (Z_to_bv 64 (A + 32)) c1 a2 a3 a4 a5 a6 a7 x20 x24
             x25 x26 x27 t3 t4 t5 t6
             GEO FPU2 ST3 MI3 RT3 SSZ3 FR3 SC3 SZS3 WB3 BY3 LC ltac:(lia) WS WH WN CP CE EB PZC ltac:(lia)
             ltac:(unfold SHB in *; lia)
             ltac:(clear - NBK WSZ; unfold hideU, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk,
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in NBK;
                   unfold amem_rng, SHB, HIGHMEM_LO; lia)
             ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; left; lia)
             ltac:(clear - DJS SA1 SA2; unfold hideU in DJS; lia)).
    - destruct (Z.eq_dec copy 0) as [C0|C0]; [left; exact C0| right].
      destruct (CPB ltac:(lia)) as (pC & AC & kC & INC & C1 & C2 & C3).
      assert (NE : HB p A (req_fa (2 ^ wbits) 1) <> HB pC AC kC) by (intros E; apply NIN; rewrite E; exact INC).
      destruct (DJN _ INC) as [D|D]; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
                                         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in D; lia.
    - exact SHW3.
    - exact AW3.
    - exact RW3.
    - exact WSR.
    - exact CPL.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE| exact RCP].
    - intros Hc. destruct (CPB Hc) as (pC & AC & kC & INC & C1 & C2 & C3).
      assert (INC2 : In (HB pC AC kC) ([HB p A (req_fa (2 ^ wbits) 1)] ++ LB)) by (apply in_or_app; right; exact INC).
      pose proof (blk_boundsU _ _ _ _ _ _ _ _ HA INC) as (CK1 & CM16 & CIMG & CTOP & CBK & CRNG).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in CBK, CIMG.
      split; [unfold amem_rng, SHB, HIGHMEM_LO; lia|]. split; [exact CPL|]. split; [exact C3|].
      split.
      { pose proof (shz_blkU _ _ _ _ _ _ _ _ (e - copy) copy HA2 INC2 C1 ltac:(lia) Hc) as SH2.
        destruct SH2 as (r & RL & SH2). exists r. split; [exact RL|].
        eapply u8ro_eqonU; [exact SH2|]. unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
        intros a Ha.
        assert (Hr : SHB <= a < HIGHMEM_LO).
        { pose proof (nshz_pos (e - copy) copy ltac:(lia) Hc) as NP.
          rewrite Nat.add_1_r, Nat.succ_pred_pos in Ha by lia.
          clear - Ha C1 C2 CTOP AH CIMG Hc CE. unfold shadow_of, nshz in Ha. rewrite !Z.shiftr_div_pow2 in Ha by lia.
          change (2 ^ 3) with 8 in Ha. rewrite Z2Nat.id in Ha by (Z.div_mod_to_equations; lia).
          unfold SHB, HIGHMEM_LO in *. Z.div_mod_to_equations. lia. }
        apply E23; [unfold SHB, HIGHMEM_LO in Hr; lia|].
        clear - Hr G11. unfold amem_rng, SHB, HIGHMEM_LO in *. lia. }
      split; [eapply A_uwbodyF.asan_win_wmono; [| exact WM3];
              eapply (asan_win_blkU _ _ _ _ _ _ _ _ (e - copy) copy HA2 INC2); lia|].
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE| exact RCP]|].
      eapply (A_zallocA.win_shad_rng_blk AI _ _ _ _ _ pC AC kC (e - copy) copy HA2 INC2); lia.
    - intros m4 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 wh' wn' bs' UO MU4 WM4 MI4 RT4 ST4 SSZ4 SC4 WC4.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in MU4, SSZ4.
      assert (E34 : forall a, 0 <= a < 2 ^ 64 -> ~ (sp - 112 - 4096 <= a < sp - 104) ->
                    ~ (shadow_of (sp - 112 - 4096) <= a < shadow_of (sp - 112)) -> ~ (S + 68 <= a < S + 96) ->
                    ~ (A + 32 <= a < A + 32 + (2 ^ wbits)) -> eqonU m3 m4 a).
      { intros a Ha H1 H2 H3 H4. eapply munch_eqonU; [exact MU4| exact WM4| exact Ha|].
        cbn [outside]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia| exact I]. }
      split; [exact LE|].
      exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, m4, [(b, (p, req_fa (2 ^ wbits) 1))], [HB p A (req_fa (2 ^ wbits) 1)].
      split; [exact ED|].
      split.
      { assert (HA3 : AHEAPa L RNG' (psa_m s') ([HB p A (req_fa (2 ^ wbits) 1)] ++ LB) m3).
        { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m2 m3 [(S + 88, S + 96)] HA2 MU3 WM3).
          constructor; [| constructor]. right; left. exists (HB pS AS kS).
          cbn [fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
          split; [exact INS2| lia]. }
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m3 m4 _ HA3 MU4 WM4).
        - constructor; [| constructor; [| constructor; [| constructor; [| constructor]]]].
          + left. left. cbn [fst snd]. lia.
          + right; right. left. cbn [fst snd]. clear - G1 G3 ALO AL AH.
            unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
            rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
          + right; left. exists (HB pS AS kS).
            cbn [fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
            split; [exact INS2| lia].
          + right; left. exists (HB p A (req_fa (2 ^ wbits) 1)).
            cbn [fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
            split; [exact INN| unfold req_fa; rewrite Z.mul_1_r; lia]. }
      split; [exact SO2|].
      split.
      { eapply aef_cells_eqonU; [exact AEF2|]. intros a Ha. apply (eqonU_trans m2 m3 m4 a); [apply E23; lia|].
        apply E34; [lia| lia| clear - Ha G4; unfold HIGHMEM_LO in G4; unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia;
                                change (2 ^ 3) with 8;
                                Z.div_mod_to_equations; lia| lia| lia]. }
      split; [exact MI4|]. split; [exact RT4|]. split; [exact ST4|]. split; [exact SSZ4|].
      split.
      { intros a Ha Hc Hx Hs Hsh. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in Hsh.
        assert (NSTK : ~ (sp - 112 - 4096 <= a < sp)).
        { eapply (client_notinU _ _ _ _ _ _ _ _ _ HA Hc); [lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI; lia
                                                        | | right; lia].
          intros b' Hb'. left.
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA Hb') as (_ & _ & B3).
          lia. }
        assert (NWIN : ~ (A + 32 <= a < A + 32 + (2 ^ wbits))).
        { eapply (client_notinU _ _ _ _ _ _ _ _ _ HA Hc); [lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI; lia
                                                        | | clear - NBK WSZ;
                                                          unfold hideU, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk,
                                                            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
                                                            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in NBK;
                                                          unfold SHB, HIGHMEM_LO; lia].
          intros b' Hb'. destruct (DJN b' Hb'); [left| right]; lia. }
        apply (eqonU_trans m m3 m4 a); [apply (eqonU_trans m m2 m3 a); [apply (eqonU_trans m m1 m2 a)|]|].
        - apply E01; [exact Ha| lia].
        - apply E12; [exact Ha| exact (client_monoU LB sp (sp - 112) a ltac:(lia) Hc)| exact Hx].
        - apply E23; [exact Ha| lia].
        - apply E34; [exact Ha| lia| | exact Hs| exact NWIN].
          intros Hr. apply Hsh. split; [lia|]. clear - Hr G3 G4. unfold HIGHMEM_LO in G4.
          unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          unfold shadow_of in Hr. rewrite !Z.shiftr_div_pow2 in Hr by lia. change (2 ^ 3) with 8 in Hr.
          Z.div_mod_to_equations. lia. }
      split; [exact Eb|].
      exists p, A, wh', wn', body, bs'.
      split; [reflexivity|]. split; [reflexivity|]. split; [exact UO|]. split; [reflexivity|].
      split; [exact SC4|].
      split.
      { unfold hideU in DJS.
        eapply rw_cells_eqonU; [exact HDR|]. intros a Ha. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha.
        apply (eqonU_trans m2 m3 m4 a); [apply E23; lia|].
        apply E34; [lia| lia| clear - Ha NBK G3 G4 WSZ; unfold HIGHMEM_LO in G4;
                                unfold hideU, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk,
                                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
                                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in NBK;
                                unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia;
                                change (2 ^ 3) with 8; Z.div_mod_to_equations; lia| lia| lia]. }
      exact WC4.
  Qed.

End UwHook.

(** uw_hookA with the laid contracts: pc-inflate's A_updwinF / A_uwFromWinF / A_hookF and mmap-port's AsanCalleeR6a *)
Definition uw_hook_okA {rc : runConstT} (AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface)
    (RESV : list (Z * Z)) (garb : Z -> Z -> Z) :=
  uw_hookA AI RESV garb A_updwinFW.auwA_enter0_ok A_updwinFW.auwA_za0_ok A_updwinFW.auwA_zaW_ok
    A_uwFromWinF.auwA_from_win_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AsanCalleeR6a.asan_memcpy_run6aR_ok
    (A_hookFW.zalloc_hookA_ok AI RESV garb).
