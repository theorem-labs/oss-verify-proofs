(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from proofs/jsoncons/fuzz_bigint/lib/L5TCopyS.v, with its module paths and module names changed; 3501 of its 3539 lines of code are new or changed and 210 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-12: the run reac_ctrl_parse_x_F_holds, which no file used, and the definitions and lemmas that only it or no file used are removed; the whole file is projects/libreac/fuzz_ctrl/proofs/lib/B/Prog/reac_ctrl_parseF.v of theorem-labs/oss-verify-proofs commit 1993f7b908b36a9ac1fcb4577d6ea3fa7fd1e147. *)
(* The definitions, lemmas and tactics that the footprint run of reac_ctrl_parse on image B uses: C_reac_ctrl_parseOn.v,
   C_reac_ctrl_parseLib.v and C_reac_ctrl_parsePf.v load them.  They speak of StepF's step (evtF goals). *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Proofs.libreac.fuzz_ctrl.lib.Lib Require Import PropExec MState Mem Exec Frame Cells Step Tac Bytes ZBridge.
From OSSVerify.Proofs.libreac.fuzz_ctrl.lib.B Require Import Img0 AsanRT.
From OSSVerify.Proofs.libreac.fuzz_ctrl.lib.B.Spec Require Import StrFun.
From OSSVerify.Proofs.libreac.fuzz_ctrl.lib.Prog Require Import RcKind RcKindLib RcLib RcParse RcParseLib
  RcAsan RcAsanLib RcBoxLib RcClassifyLib.
(* asan_memset_cF / asan_memcpy_cF before reac_ctrl_parse_c: the unqualified IMG_LO, IMG_LEN, sh_lo and sh_len stay
   reac_ctrl_parse_c's (the statement's), not those of ImgBounds / rng_asan, which the shared texts Export (rng_asan's
   sh_len is a different text: it has an n = 0 guard). *)
From OSSVerify.Proofs.libreac.fuzz_ctrl.lib.B.Prog Require Import RcAsanRT RcAsanFP RcAsanFPLib
  asan_stack_malloc_c asan_memset_c asan_memcpy_c asan_memset_cF asan_memcpy_cF memcmp_c bcmp_wrap_c
  kind_of_link1_c kind_of_link1F reac_ctrl_parse_c.
(* Last: StepF's step / if_cases (evtF goals) shadow Step's (evt goals). *)
From OSSVerify.Proofs.libreac.fuzz_ctrl.lib.Lib Require Import ExecF StepF RngBytes.
Import ListNotations.
Open Scope Z_scope.

(* The end of image B: IMG_LO + IMG_LEN of reac_ctrl_parse_c.v (= ASAN_GT). *)
Definition IMG_HI : Z := 0x5fe000.

(* ------------------------------------------------------------------------------------------------------------ *)
(* The shadow covers, carried through the proof as quantified facts.  Z.div is opaque to lia, and a GROUND rng
   premise whose bounds hold a division makes every later lia pay for that division's Euclidean equations, so the
   consequences of the statement's 8-aligned shadow word covers are drawn once here, each in a context with no other
   division, and used through shcov (the shadow byte of one checked byte), shblk (the i-th shadow byte of an
   8-aligned block) and shkov (the aligned cover a callee's _F contract names). *)
Definition shcov (RG : ExecF.footprint) (p n : Z) : Prop :=
  forall x, p <= x < p + n -> ExecF.rng RG (x / 8 + ASAN_K) 1.
Definition shblk (RG : ExecF.footprint) (p k : Z) : Prop :=
  forall i, 0 <= i <= k -> ExecF.rng RG (p / 8 + ASAN_K + i) 1.
Definition shkov (RG : ExecF.footprint) (p n : Z) : Prop :=
  forall a b, p <= a -> a <= b -> b < p + n ->
    ExecF.rng RG ((a / 8 + ASAN_K) / 8 * 8) ((b / 8 + ASAN_K) / 8 * 8 + 8 - (a / 8 + ASAN_K) / 8 * 8).

Lemma shcov_sub : forall RG p n p' n', shcov RG p n -> p <= p' -> p' + n' <= p + n -> shcov RG p' n'.
Proof. intros RG p n p' n' H H1 H2 x Hx. apply H. lia. Qed.

Lemma shkov_sub : forall RG p n p' n', shkov RG p n -> p <= p' -> p' + n' <= p + n -> shkov RG p' n'.
Proof. intros RG p n p' n' H H1 H2 a b H3 H4 H5. apply H; lia. Qed.

(* ------------------------------------------------------------------------------------------------------------ *)
(* A shadow access: its address holds a division, which StepF's [alia] does not reason about, so it goes through
   StepF's acc_hint hook and closes from one of the quantified covers above. *)
Ltac rcpF_has_div E := lazymatch E with context [Z.div _ _] => idtac end.

Ltac rcpF_rng1 :=
  lazymatch goal with
  | |- ExecF.rng ?RG ?E 1 =>
      first
        [ (* the i-th shadow byte of the 8-aligned block at p *)
          match goal with H : shblk RG _ _ |- _ => apply H; lia end
        | (* the shadow byte of X, a byte of a shcov range *)
          lazymatch E with ?X / 8 + ASAN_K =>
            match goal with H : shcov RG _ _ |- _ => apply (H X); lia end end
        | (* the same two, with the address written another way *)
          match goal with H : shblk RG ?p _ |- _ =>
            replace E with (p / 8 + ASAN_K + (E - (p / 8 + ASAN_K))) by lia;
            apply H; unfold ASAN_K in *; lia end
        | lazymatch E with ?X / 8 + ?c =>
            replace E with (X / 8 + ASAN_K) by (unfold ASAN_K in *; lia);
            match goal with H : shcov RG _ _ |- _ => apply (H X); lia end end ]
  end.

(* The hook also puts two access shapes into the one StepF's literal branch matches: an address written
   [wa E] (a pointer the run loaded from a GOT word) becomes [Z_to_bv 64 E], and a closed address written with
   named constants (GOT_UAR, CELL_K, ...) becomes its literal value. *)
Ltac acc_hintF :=
  lazymatch goal with
  | |- acc_in ?RG (wa ?E, ?nn) => change (acc_in RG (Z_to_bv 64 E, nn)); solve_acc1
  | |- acc_in ?RG (Z_to_bv 64 ?E, ?nn) =>
      tryif rcpF_has_div E then
        (let nz := eval cbv in (Z.of_nat nn) in
         refine (rng_acc_litZ' RG E nz E nn nz _ (@eq_refl Z nz) (@eq_refl bool true)
                   (conj (Z.le_refl E) (Z.le_refl (E + nz))));
         rcpF_rng1)
      else
        (tryif is_closed_lits E then fail else
           (let E' := eval vm_compute in E in
            is_Zlit E'; change (acc_in RG (Z_to_bv 64 E', nn)); solve_acc1))
  end.

Local Ltac OSSVerify.Proofs.libreac.fuzz_ctrl.lib.Lib.StepF.acc_hint ::= acc_hintF.

(* The store hook of this file: Tac.v's mem_after_store_opt (the hook reac_ctrl_parse.v runs under) on evtF goals.
   It folds Z_to_le_bytes of a literal into le8 / le4 / le2 / le1 as Tac's fix_lit_store does, and it does not run
   StepF's norm_lit_store_bytes, whose le1 (Z_to_bv 64 z) -> [Z_to_bv 8 z] folding would leave nothing for the
   script's own `rewrite rc_le1_lit` (sstep, the flag clear of the exit). *)
Ltac rcpF_fix_lit_store :=
  match goal with
  | |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?z)) _) => rewrite (le8_lit z) by lia
  | |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 ?z)) _) => rewrite (le4_lit z) by lia
  | |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 2 ?z)) _) => rewrite (le2_lit z) by lia
  | |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 1 ?z)) _) => rewrite (le1_zlit z) by lia
  | _ => idtac
  end.

Ltac rcpF_store_opt :=
  try rcpF_fix_lit_store;
  lazymatch goal with
  | |- evtF ?segs _ _ (MS _ _ _ _ _ (write_to_mem ?m (wa (?A + Z.of_nat _)) _) _) =>
      match goal with
      | H : rw_cells segs m A _ |- _ => mem_after_store
      | _ => idtac
      end
  | _ => idtac
  end.

Local Ltac OSSVerify.Proofs.libreac.fuzz_ctrl.lib.Lib.StepF.mem_after_store_opt ::= rcpF_store_opt.

(* Every byte readable in m is readable in m'. *)
Definition rd_mono (m m' : word -> option byte) : Prop :=
  forall x : word, (exists b, mrd rsegs m x = Some b) -> exists b, mrd rsegs m' x = Some b.

Lemma rd_mono_refl : forall m, rd_mono m m.
Proof. intros m x H. exact H. Qed.

Lemma rd_mono_trans : forall m1 m2 m3, rd_mono m1 m2 -> rd_mono m2 m3 -> rd_mono m1 m3.
Proof. intros m1 m2 m3 H1 H2 x Hx. apply H2, H1, Hx. Qed.

Lemma wtm_cases : forall bs m (a x : word), write_to_mem m a bs x = m x \/ exists v, write_to_mem m a bs x = Some v.
Proof.
  induction bs as [|b bs IH]; intros m a x; cbn [write_to_mem]; [left; reflexivity|].
  destruct (IH (fun y => if bv_eqb y a then Some b else m y) (a + 1)%bv x) as [E|E]; [|right; exact E].
  rewrite E. destruct (bv_eqb x a); [right; eexists; reflexivity | left; reflexivity].
Qed.

Lemma rd_mono_write : forall m0 m a bs, rd_mono m0 m -> rd_mono m0 (write_to_mem m a bs).
Proof.
  intros m0 m a bs H x Hx. destruct (H x Hx) as [v Hv]. unfold mrd in *.
  destruct (wtm_cases bs m a x) as [E|[w E]]; rewrite E; [exists v; exact Hv | exists w; reflexivity].
Qed.

Lemma rd_mono_munch : forall W m m', munch W m m' ->
  (forall x : word, ~ outside W (bv_unsigned x) -> exists b, mrd rsegs m' x = Some b) -> rd_mono m m'.
Proof.
  intros W m m' Hm H x Hx. destruct (rc_outside_dec W (bv_unsigned x)) as [Ho|Ho].
  - unfold mrd in *. rewrite (Hm x Ho). exact Hx.
  - exact (H x Ho).
Qed.

Lemma stk_mono : forall m m' lo hi, stk rsegs m lo hi -> wmono rsegs m m' -> rd_mono m m' -> stk rsegs m' lo hi.
Proof.
  intros m m' lo hi (H1 & H2 & H) Hw Hr. split; [lia|]. split; [lia|].
  intros a Ha. destruct (H a Ha) as [Hv Hb]. split; [apply Hw, Hv | apply Hr, Hb].
Qed.

Lemma wv_store_ok : forall m m' a (n : nat),
  (forall i, 0 <= i < Z.of_nat n -> wview rsegs m (wa (a + i)) <> None) -> wmono rsegs m m' ->
  0 <= a -> a + Z.of_nat n <= 2^64 -> store_ok rsegs m' (wa a) n = true.
Proof.
  intros m m' a n H Hw Ha Hn.
  assert (WR : wr_at rsegs m' a (Z.of_nat n)) by (split; [lia|]; split; [lia|]; intros i Hi; apply Hw, H, Hi).
  pose proof (wr_at_store_ok rsegs m' a (Z.of_nat n) 0 n WR ltac:(lia) ltac:(lia)) as HS.
  rewrite Z.add_0_r in HS. exact HS.
Qed.

Lemma stk_wv : forall m lo hi a, stk rsegs m lo hi -> lo <= a < hi -> wview rsegs m (wa a) <> None.
Proof. intros m lo hi a (_ & _ & H) Ha. exact (proj1 (H a Ha)). Qed.

Lemma sh_add8 : forall fr i, fr mod 8 = 0 -> shadow_addr (fr + 8 * i) = shadow_addr fr + i.
Proof. intros fr i Hf. unfold shadow_addr. Z.div_mod_to_equations. lia. Qed.

Lemma land_align32 : forall x, 0 <= x < 2^64 -> Z.land x 18446744073709551584 = x / 32 * 32.
Proof.
  intros x Hx.
  replace 18446744073709551584 with (Z.land (Z.lnot (Z.ones 5)) (Z.ones 64)) by reflexivity.
  rewrite Z.land_assoc, (Z.land_comm x), <- Z.land_assoc, (Z.land_ones x 64) by lia.
  rewrite Z.mod_small by lia. rewrite Z.land_comm, <- Z.ldiff_land, Z.ldiff_ones_r by lia.
  rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma rd_of_stk : forall m lo hi, stk rsegs m lo hi -> forall y, lo <= y < hi -> exists b, mrd rsegs m (wa y) = Some b.
Proof. intros m lo hi (_ & _ & H) y Hy. exact (proj2 (H y Hy)). Qed.

Lemma not_outside_in : forall W x, ~ outside W x -> exists r, In r W /\ fst r <= x < snd r.
Proof.
  induction W as [|[lo hi] W IH]; intros x H; cbn in H; [exfalso; exact (H I)|].
  destruct (Z.le_gt_cases lo x); destruct (Z.lt_ge_cases x hi).
  - exists (lo, hi). split; [left; reflexivity | cbn; lia].
  - destruct (IH x) as (r & Hr & Hx); [intros Ho; apply H; split; [lia | exact Ho]|]. exists r. split; [right; exact Hr | exact Hx].
  - destruct (IH x) as (r & Hr & Hx); [intros Ho; apply H; split; [lia | exact Ho]|]. exists r. split; [right; exact Hr | exact Hx].
  - destruct (IH x) as (r & Hr & Hx); [intros Ho; apply H; split; [lia | exact Ho]|]. exists r. split; [right; exact Hr | exact Hx].
Qed.

Lemma rd_mono_list : forall W m m', munch W m m' ->
  Forall (fun r => forall y, fst r <= y < snd r -> exists b, mrd rsegs m' (wa y) = Some b) W -> rd_mono m m'.
Proof.
  intros W m m' Hm HF. apply (rd_mono_munch W m m' Hm). intros x Hx.
  destruct (not_outside_in W _ Hx) as (r & Hr & Hin). rewrite Forall_forall in HF.
  pose proof (HF r Hr (bv_unsigned x) Hin) as R. unfold wa in R. rewrite Z_to_bv_lit_self in R. exact R.
Qed.

Local Ltac footprint_after_store segs m a bs ::=
  repeat match goal with
  | MU : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_write Wq mq m a bs) in MU; [ | lia | simpl_sizes; slia | cbn [inside]; simpl_sizes; slia ]
            | fail 100 "store outside the declared footprint:" a ]
  | WMo : wmono segs ?mq m |- _ => apply (wmono_write segs mq m (wa a) bs) in WMo
  | RMo : rd_mono ?mq m |- _ => apply (rd_mono_write mq m (wa a) bs) in RMo
  | STq : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_write segs m loq hiq a bs) in STq; [ | lia | simpl_sizes; slia ]
            | fail 100 "cannot transport stk hypothesis" STq ]
  end.

Lemma bytes_ro : forall m A c, bytes_at rsegs m A (cbytes c) -> cell_wf c -> ro_cells rsegs m A [c].
Proof. intros m A c H Hw. split; [split; [exact Hw | exact I] | cbn [cells_bytes]; rewrite app_nil_r; exact H]. Qed.
Lemma bytes_ro8 : forall m A v, bytes_at rsegs m A (le8 v) -> ro_cells rsegs m A [C8 v].
Proof. intros m A v H. exact (bytes_ro m A (C8 v) H I). Qed.
Lemma bytes_ro4 : forall m A v, bytes_at rsegs m A (le4 v) -> ro_cells rsegs m A [C4 v].
Proof. intros m A v H. exact (bytes_ro m A (C4 v) H I). Qed.

(* ----- generic shadow helpers (as in reac_ctrl_classify_box_frame.v) ----- *)

Lemma acl_app_in : forall m p nn i, addressable m p nn -> 0 <= i < nn -> app_mem (p + i).
Proof. intros m p nn i (_ & _ & _ & HA) Hi. exact (proj1 (HA i Hi)). Qed.

Lemma acl_app_not_shadow : forall x, app_mem x -> in_shadow x -> False.
Proof. unfold app_mem, in_shadow, LOWMEM_END, LOWSHADOW_END, HIGHSHADOW_BEG, HIGHMEM_BEG, APPMEM_END. intros; lia. Qed.

Lemma acl_addr_sub : forall m p nn p' n', addressable m p nn -> p <= p' -> 0 <= n' -> p' + n' <= p + nn ->
  addressable m p' n'.
Proof.
  intros m p nn p' n' (H0 & Hn & He & HA) H1 H2 H3. split; [lia|]. split; [lia|]. split; [lia|].
  intros i Hi. replace (p' + i) with (p + (p' - p + i)) by lia. apply HA. lia.
Qed.

Lemma acl_addr_munch : forall W m m' p nn, addressable m p nn -> munch W m m' ->
  (forall i, 0 <= i < nn -> outside W (shadow_addr (p + i))) -> addressable m' p nn.
Proof.
  intros W m m' p nn (H0 & Hn & He & HA) Hm HW. split; [exact H0|]. split; [exact Hn|]. split; [exact He|].
  intros i Hi. destruct (HA i Hi) as (Hap & b & Hb & Hok). split; [exact Hap|]. exists b. split; [|exact Hok].
  pose proof (rt_app_shadow (p + i) Hap) as Hs. pose proof (rt_shadow_bound _ Hs) as Hbd.
  unfold mrd in *. rewrite Hm; [exact Hb|]. rewrite wa_unsigned by lia. apply HW, Hi.
Qed.

Lemma acl_rw : forall W m m' A cs, rw_cells rsegs m A cs -> munch W m m' -> wmono rsegs m m' ->
  (forall x, A <= x < A + Z.of_nat (cells_size cs) -> outside W x) -> rw_cells rsegs m' A cs.
Proof.
  intros W m m' A cs [[Hwf Hb] Hw] Hm Hwm Ho. split; [split; [exact Hwf|]|].
  - eapply fl_bytes; [exact Hb | exact Hm |]. rewrite cells_bytes_length by exact Hwf. exact Ho.
  - eapply wr_at_transport; eassumption.
Qed.

Lemma acl_shadow : forall mc p nn j w X, addressable mc p nn -> 0 <= j -> 1 <= w -> j + w <= nn ->
  X mod 8 + w <= 8 -> X = p + j ->
  exists k : byte, ov_read_bytes rsegs mc (wa (X / 8 + ASAN_K)) 1 = Some [k]
                   /\ (bv_signed k = 0 \/ X mod 8 + (w - 1) < bv_signed k) /\ -128 <= bv_signed k < 128.
Proof.
  intros mc p nn j w X HA Hj Hw Hjw Hm ->.
  pose proof (rt_shadow_rd mc p nn [] HA (fun _ _ => I)) as HSR.
  pose proof (rt_addressable mc p nn HA) as HAD.
  destruct (asan_shadow_read rsegs mc ASAN_K p nn [] j HSR ltac:(lia)) as (k & RK & BK).
  exists k. split; [exact RK|]. split; [|apply rc_byte_signed].
  exact (asan_check_lt rsegs mc ASAN_K p nn j w k HAD Hj Hw Hjw Hm BK).
Qed.

Lemma acl_sh_lt : forall x L, L mod 8 = 0 -> x < L -> shadow_addr x < shadow_addr L.
Proof. unfold shadow_addr. intros x L HL Hx. Z.div_mod_to_equations. lia. Qed.

Lemma acl_sh_ge : forall x L, L <= x -> shadow_addr L <= shadow_addr x.
Proof. unfold shadow_addr. intros x L H. pose proof (Z.div_le_mono L x 8 ltac:(lia) H). lia. Qed.

Lemma acl_out_app_inv : forall A B x, outside (A ++ B) x -> outside A x /\ outside B x.
Proof.
  induction A as [|[lo hi] A IH]; intros B x H; cbn [app outside] in *; [split; [exact I | exact H]|].
  destruct H as [H1 H2]. destruct (IH B x H2) as [H3 H4]. split; [split; [exact H1 | exact H3] | exact H4].
Qed.

Lemma acl_sh_out : forall x a b, app_mem x -> 0 <= a -> b <= APPMEM_END -> ~ (shadow_addr a <= x < shadow_addr b).
Proof.
  intros x a b Hx Ha Hb. unfold shadow_addr.
  pose proof (Z.div_pos a 8 Ha ltac:(lia)) as H1.
  pose proof (Z.div_le_mono b APPMEM_END 8 ltac:(lia) Hb) as H2.
  replace (APPMEM_END / 8) with 0x100000000000 in H2 by reflexivity.
  unfold app_mem, ASAN_K, LOWMEM_END, HIGHMEM_BEG, APPMEM_END in *. lia.
Qed.

Lemma acl_win_sh : forall x lo hi, lo mod 8 = 0 -> ~ (lo <= x < hi) ->
  ~ (shadow_addr lo <= shadow_addr x < shadow_addr hi).
Proof.
  intros x lo hi Hm Hx [H1 H2]. destruct (Z_lt_le_dec x lo) as [L|L].
  - pose proof (acl_sh_lt x lo Hm L). lia.
  - pose proof (acl_sh_ge x hi ltac:(lia)). lia.
Qed.

Lemma acl_mod_al : forall x j w, x mod 4 = 0 -> 0 <= j -> j mod 4 + w <= 4 -> (x + j) mod 8 + w <= 8.
Proof. intros x j w H Hj Hw. Z.div_mod_to_equations. lia. Qed.

Lemma acl_mod_al0 : forall x, x mod 4 = 0 -> x mod 8 + 4 <= 8.
Proof. intros x H. Z.div_mod_to_equations. lia. Qed.

Lemma acl_bytes_rd : forall mc A bs x, bytes_at rsegs mc A bs -> A <= x < A + Z.of_nat (length bs) ->
  exists b, mrd rsegs mc (wa x) = Some b.
Proof.
  intros mc A bs x (_ & _ & H) Hx.
  destruct (nth_error bs (Z.to_nat (x - A))) as [b|] eqn:E.
  - exists b. rewrite <- E, <- H by lia. f_equal. f_equal. lia.
  - apply nth_error_None in E. lia.
Qed.

Ltac steps_to P :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (Z_to_bv 64 P) _ _ _ _) => idtac
  | _ => step; steps_to P
  end.

(* ----- shadow-check tactics (as in reac_ctrl_classify_box_frame.v / declaration_of.v) ----- *)
Ltac steps_until_if :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (Z_to_bv 64 _) _ _ _ _) => step; steps_until_if
  | _ => idtac
  end.

Ltac bjoin G r := lazymatch goal with |- evtF _ _ _ (MS ?R _ _ _ _ _ _) => exact (G (reg_get R r)) end.

(* A shadow check of the access of w bytes at X (RX : 0 <= X < 2^64): SH gives the shadow byte k, its read at
   X / 8 + ASAN_K and the check fact (k = 0, or X mod 8 + (w - 1) < k); `pre` steps to the shadow address,
   then the load of k and `bnez` go on when k = 0; else the slow path `andi r, X, 7` (and `addi r, r, w - 1` by
   `extra`) and `blt r, k` go on as the check passes. The register r is generalized at the join, and the call of
   __asan_report_* is not reached. *)
Ltac chk_core X RX r SH pre extra :=
  let k := fresh "k" in let RK := fresh "RK" in let OK := fresh "OK" in let KR := fresh "KR" in
  destruct SH as (k & RK & OK & KR);
  pre X RX; steps_until_if; clear RK;
  unfold sxb; rewrite (rc_eqb0_signed (bv_signed k)) by (clear -KR; lia);
  lazymatch goal with
  | |- evtF ?segs ?rgq ?Q (MS ?R ?Fm (if _ then _ else ?B) ?fcc ?rv ?mm ?ro) =>
      let G := fresh "G" in
      enough (G : forall rr : word, evtF segs rgq Q (MS (bvmap_set r rr R) Fm B fcc rv mm ro));
      [ let K0 := fresh "K0" in
        destruct (Z.eqb_spec (bv_signed k) 0) as [K0|K0]; cbn [negb];
        [ bjoin G r
        | step; rewrite ?(unsigned_lit X) by (clear -RX; lia); rewrite rc_land7; extra X;
          step;
          let MB := fresh "MB" in pose proof (Z.mod_pos_bound X 8 eq_refl) as MB;
          first [ rewrite (rc_lts_signed (X mod 8) (bv_signed k)) by (clear -MB KR; lia);
                  replace (X mod 8 <? bv_signed k) with true
                    by (symmetry; apply Z.ltb_lt; destruct OK as [OK|OK]; [exfalso; exact (K0 OK) | clear -OK; lia])
                | rewrite (rc_lts_signed (X mod 8 + 1) (bv_signed k)) by (clear -MB KR; lia);
                  replace (X mod 8 + 1 <? bv_signed k) with true
                    by (symmetry; apply Z.ltb_lt; destruct OK as [OK|OK]; [exfalso; exact (K0 OK) | clear -OK; lia])
                | rewrite (rc_lts_signed (X mod 8 + 3) (bv_signed k)) by (clear -MB KR; lia);
                  replace (X mod 8 + 3 <? bv_signed k) with true
                    by (symmetry; apply Z.ltb_lt; destruct OK as [OK|OK]; [exfalso; exact (K0 OK) | clear -OK; lia]) ];
          clear MB; bjoin G r ]
      | intros ?; simp_regs; clear OK KR ]
  end.

Ltac pre_sr X RX := step; rewrite ?(unsigned_lit X) by (clear -RX; lia); rewrite rc_shr3.
Ltac no_extra X := idtac.
Ltac add1 X :=
  step; let MB := fresh "MB" in pose proof (Z.mod_pos_bound X 8 eq_refl) as MB;
  rewrite ?(unsigned_lit (X mod 8)) by (clear -MB; lia); clear MB.
Ltac add3 X :=
  step; let MB := fresh "MB" in pose proof (Z.mod_pos_bound X 8 eq_refl) as MB;
  rewrite ?(unsigned_lit (X mod 8)) by (clear -MB; lia); clear MB.

(* The 16 shadow bytes of the frame [shadow_addr fra, + 16) are in the shadow region: the frame is low or high
   application memory, so its shadow is in the low or high shadow. *)
Lemma frame_shadow_in : forall fra i,
  0 <= fra -> (fra + 128 <= 2147450880 \/ 17594333495296 <= fra) ->
  2147450880 <= fra / 8 + ASAN_K -> fra / 8 + ASAN_K + 16 <= 17594333495296 ->
  0 <= i < 16 -> in_shadow (fra / 8 + ASAN_K + i).
Proof.
  intros fra i H0 HFRA SHlo SHhi Hi.
  unfold in_shadow, ASAN_K, LOWMEM_END, LOWSHADOW_END, HIGHSHADOW_BEG, HIGHMEM_BEG in *.
  destruct HFRA as [L|H]; [left | right]; Z.div_mod_to_equations; lia.
Qed.

(* The box of the class-1 frame lives at fra + 32; its 36 bytes are addressable from the shadow bytes the frame
   poisoning wrote: granules 4..7 (fra + 32 .. fra + 64) are zero, granule 8 (fra + 64 .. fra + 72) is 4, so the
   first 4 bytes of it are addressable. *)
Lemma frame_shadow_addr : forall mc fra,
  0 <= fra -> fra mod 8 = 0 -> fra + 68 <= APPMEM_END ->
  (forall i, 0 <= i < 36 -> app_mem (fra + 32 + i)) ->
  (forall g, 4 <= g <= 7 -> exists b, mrd rsegs mc (wa (fra / 8 + ASAN_K + g)) = Some b /\ bv_signed b = 0) ->
  (exists b, mrd rsegs mc (wa (fra / 8 + ASAN_K + 8)) = Some b /\ bv_signed b = 4) ->
  addressable mc (fra + 32) 36.
Proof.
  intros mc fra Hfra0 Hmod Hend Hap Hz H8.
  split; [lia|]. split; [lia|]. split; [unfold APPMEM_END in *; lia|].
  intros i Hi. unfold addr_byte. split; [apply Hap; exact Hi|].
  assert (ESH : shadow_addr (fra + 32 + i) = fra / 8 + ASAN_K + (32 + i) / 8).
  { unfold shadow_addr.
    replace (fra + 32 + i) with ((32 + i) + fra / 8 * 8) by (Z.div_mod_to_equations; lia).
    rewrite Z.div_add by lia. lia. }
  destruct (Z_lt_le_dec i 32) as [L|L].
  - assert (Hg : 4 <= (32 + i) / 8 <= 7) by (Z.div_mod_to_equations; lia).
    destruct (Hz ((32 + i) / 8) Hg) as (b & Hb & Hs).
    exists b. rewrite ESH. split; [exact Hb|]. unfold shadow_ok. left. exact Hs.
  - assert (Eg : (32 + i) / 8 = 8) by (Z.div_mod_to_equations; lia).
    destruct H8 as (b & Hb & Hs). exists b. rewrite ESH, Eg. split; [exact Hb|].
    unfold shadow_ok. right. split; [|lia].
    assert (Em : (fra + 32 + i) mod 8 = i - 32)
      by (replace (fra + 32 + i) with ((32 + i) + fra / 8 * 8) by (Z.div_mod_to_equations; lia);
          rewrite Z.mod_add by lia; Z.div_mod_to_equations; lia).
    rewrite Em, Hs. lia.
Qed.
