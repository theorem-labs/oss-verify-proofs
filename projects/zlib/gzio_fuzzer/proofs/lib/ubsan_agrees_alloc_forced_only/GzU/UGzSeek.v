(* SPDX-License-Identifier: MIT *)
(** * GzU.UGzSeek — U4, on the UBSan image ([usegs]), ported from GzP.GzSeekP — gzseek64 and gzseek on gzio_fuzzer's image (c1)

    gzseek64 (UBSan 0x17848) in a 32-byte frame saving ra and s0..s2, the offset in s0: NULL, a mode other than
    reading or writing, a fatal error or a whence other than SEEK_SET / SEEK_CUR give -1 (every exit is the
    epilogue at 0x17a04, the result in a1: [sk_exit]); the offset is made relative (SEEK_SET subtracts x.pos,
    SEEK_CUR adds a pending skip) and the pending seek cleared.  Reading: a forward seek drains what out holds and
    leaves the rest pending; a backward one rewinds ([UGzRewind.gzrewind_x_stmt], a call) and then skips forward.
    Writing: only forward, all of it pending.  The COPY arm (an lseek and a gz_error call on UBSan) is unreachable at
    the API: [er_api] fixes how = LOOK on a reading handle.  UBSan's checks: the handle's alignment
    ([UTrap.handle_align]); signed overflow of off - x.pos, off + skip, x.pos + off and x.pos + n; and the pointer
    x.next + n (wrap, or NULL plus a non-zero n), all closed from the handle's ranges.  gzseek (0x17b84) is one jump
    to gzseek64.  [gzseek64_ok] / [gzseek_ok] prove [GzContracts.gzseek64_stmt] / [gzseek_stmt]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRel GzFrame GzContracts GzCallees GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzLeaf GzCall GzLibP GzOpenKit GzOpenP GzKeep GzClearP GzRewindP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU UTrap UGzKeep UGzOpenKit UGzLibP UCallees UGzClear UGzRewind.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UTacSk.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** The range side goals of the walk ([0 <= e < 2 ^ 64] for a register value), the stores' interval checks and
    the trap branches are linear facts about the handle's fields, the frame and the offset; they need none of the
    hypotheses that make the arithmetic case-split (implications, disjunctions, negations, boolean connectives,
    [Z.max], [Z.min]).  [sk_prune] (GzU.UTacSk) drops them.  [flia], [slia] and [zt_ins] are UTacSk's pruned
    forms: [lia] only after [sk_prune], no fallback, so a goal that needs a dropped hypothesis fails to compile;
    [zt_ins]'s inside test uses only the pruned calls, and when they fail it takes its not-inside branch.
    [sk_lia] falls back to [lia] over the whole context; [utrap_close] falls back to keeping the disjunctions,
    then to the whole context. *)
Local Ltac sk_prune_nd :=
  repeat match goal with
  | H : ?A -> ?B |- _ => lazymatch type of A with Prop => lazymatch type of B with Prop => clear H end end
  | H : ~ _ |- _ => clear H
  | H : @eq bool ?l _ |- _ =>
      lazymatch l with context [andb _ _] => clear H | context [orb _ _] => clear H | context [negb _] => clear H end
  | H : ?T |- _ => lazymatch T with context [Z.max _ _] => clear H | context [Z.min _ _] => clear H end
  end.
Local Ltac sk_lia := first [ sk_prune; lia | lia ].
Local Ltac flia ::= flia_sk.
Local Ltac slia ::= slia_sk.
Local Ltac zt_ins Wq A sT k kfail ::= zt_ins_sk Wq A sT k kfail.
Local Ltac sk_utc K :=
  exfalso;
  first
    [ match type of K with
      | context [Z.land ?x 7] => rewrite (land7_mod x) in K
      | context [Z.land ?x 3] => rewrite (land3_mod x) in K
      | context [Z.land ?x 1] => rewrite (land1_mod x) in K
      end; lia
    | slt_norm K; lia
    | slt_norm K; rewrite ?lxor_00, ?lxor_01, ?lxor_10, ?lxor_11 in K; lia ].
Local Ltac utrap_close K ::=
  first [ revert K; sk_prune; intros K; sk_utc K | revert K; sk_prune_nd; intros K; sk_utc K | sk_utc K ].
(** A check branch whose trap side follows from the facts the caller names (the drain's bounds on next, have and
    the offset): on the trap side those facts contradict the branch condition; on the other side they do not, and
    the branch fact is dropped. *)
Local Ltac utrk K cl :=
  brf K;
  first [ rewrite ?gzw_wz, ?unsigned_lit_wrap in K;
          (let v := eval vm_compute in (2 ^ 64) in try (change (2 ^ 64) with v in K));
          cl; sk_utc K
        | clear K ].
Section GzSeek.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Variable stack_of : gz_fn -> Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Hypothesis Halign : law_owned_align addr env.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.

Hypothesis Hlaws : env_laws usegs addr env frame client.
Hypothesis Hzrd : zrd_keep_law usegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law usegs addr zri iblocks.
Hypothesis Hrw : gzrewind_x_stmt gops stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame.
Hypothesis Hstk_rw : 32 + stack_of FGzrewind <= stack_of FGzseek64.
Hypothesis Hstk_nn : forall fn, 0 <= stack_of fn.

Local Notation gzf := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned := (owned dblocks iblocks).
Local Notation res_api := (res_api usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

Ltac zfix :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?k)) _) =>
      replace (Z_to_le_bytes 8 k) with (le8 (wz k)) by (vm_compute; reflexivity); mem_after_store
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 ?k)) _) =>
      replace (Z_to_le_bytes 4 k) with (le4 (wz k)) by (vm_compute; reflexivity); mem_after_store
  | _ => idtac
  end.

Ltac zs0 := zstep; zfix.

Ltac ileave := lazymatch goal with |- evt _ _ _ => apply evt_done | _ => idtac end;
  lazymatch goal with
  | |- ITree.impl _ _ (?c ?s) (ITree.epost (fun p => ?Q (fst p) (snd p))) ?ms => change (implM usegs c s Q ms)
  | _ => idtac
  end.

Lemma implM_gbind : forall {A B : Type} (c : M St A) (k : A -> M St B) s Q ms,
  implM usegs c s (fun a s' ms' => implM usegs (k a) s' Q ms') ms -> implM usegs (gbind gops c k) s Q ms.
Proof using gbind_mbind.
  intros A B c k s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'.
Qed.

Lemma implM_gret : forall {A : Type} (a : A) s Q ms, evt usegs (Q a s) ms -> implM usegs (gret gops a) s Q ms.
Proof using gret_mret. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

(** A refinement of [c] followed by a pure return is one of [c] with the return in the post (for a call of
    [gzrewind f] standing for [gzrewind_st g] in gzseek64's model). *)
Lemma impl_ebind_ret_inv : forall {A B} (t : ITree.itree Nodes.node (ITree.Exc.exc A))
    (f : A -> ITree.itree Nodes.node (ITree.Exc.exc B)) (h : A -> B) (Q : B -> machine_state -> Prop) ms,
  (forall a, f a = ITree.Ret (ITree.Exc.Ok (h a))) ->
  ITree.impl usegs (Nodes.at_node usegs) (ITree.ebind t f) (ITree.epost Q) ms ->
  ITree.impl usegs (Nodes.at_node usegs) t (ITree.epost (fun a => Q (h a))) ms.
Proof using.
  intros A B t f h Q ms Hf. revert ms.
  (* the cases are taken without naming the constructors: gzio's Lib/ITree has Ret, Vis and Pick; a U1 stage keeps
     compress's, which has Ret and Vis only *)
  induction t; intros ms Hi.
  1: { match goal with r : ITree.Exc.exc A |- _ => destruct r as [|a] end; cbn in Hi |- *; [exact Hi|].
       rewrite Hf in Hi. exact Hi. }
  1: { cbn in Hi |- *. eapply evt_mono; [exact Hi|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp.
       match goal with IH : forall _ _, _ |- _ => apply IH; apply Hk end. }
  all: cbn in Hi |- *; destruct Hi as [bs Hi]; exists bs;
    match goal with IH : forall _ _, _ |- _ => apply IH; exact Hi end.
Qed.

Lemma implM_bind_ret_inv : forall {A B : Type} (c : M St A) (f : A -> M St B) (h : A -> B) s Q ms,
  (forall a s', f a s' = ITree.Ret (ITree.Exc.Ok (h a, s'))) ->
  implM usegs (mbind c f) s Q ms -> implM usegs c s (fun a s' ms' => Q (h a) s' ms') ms.
Proof using.
  intros A B c f h s Q ms Hf H. unfold implM, mbind in *.
  exact (impl_ebind_ret_inv (c s) (fun p => f (fst p) (snd p)) (fun p => (h (fst p), snd p))
           (fun p ms' => Q (fst p) (snd p) ms') ms (fun p => Hf (fst p) (snd p)) H).
Qed.

Lemma sk_stk_keeps : forall c s m m1 O sp tp lo, env c s m O sp tp lo -> munch [(lo, bv_unsigned sp)] m m1 ->
  wmono usegs m m1 -> keeps usegs (fp_of addr O) m m1.
Proof using Hlaws client frame.
  intros c s m m1 O sp tp lo He MU WM. pose proof Hlaws as (_ & _ & Lssep & _).
  pose proof (Lssep _ _ _ _ _ _ _ He) as Hs. apply (disj_all_keeps usegs _ _ m m1 MU WM).
  unfold disj_all. refine (Forall_impl _ _ Hs). intros [a b] Hab. cbn [fst snd disjoint_from] in Hab |- *.
  split; [lia| exact I].
Qed.

Lemma sk_fr_carry : forall c st st' m1 m2 (sp' : word) a cs, frame c st st' m1 m2 sp' [] ->
  rw_cells usegs m1 a cs -> bv_unsigned sp' <= a -> rw_cells usegs m2 a cs.
Proof using Hlaws client env addr ptr.
  intros c st st' m1 m2 sp' a cs Hf H Ha. pose proof Hlaws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Labove & _).
  apply (rw_cells_agree usegs m1 m2 a cs H). intros x Hx. eapply Labove; [exact Hf| lia| exact I].
Qed.

(** Stores inside the head keep what a handle with the same blocks keeps. *)
Lemma sk_kh : forall (gc g' : G) mA mB, g_self g' = g_self gc ->
  incl (fp_of addr (gz_owned dblocks iblocks g')) (fp_of addr (gz_owned dblocks iblocks gc)) ->
  ivs_disjoint (gz_fp addr dblocks iblocks gc) ->
  munch [(addr (g_self gc), addr (g_self gc) + 128)] mA mB -> wmono usegs mA mB ->
  keeps usegs (tail_K addr dblocks iblocks g') mA mB.
Proof.
  intros gc g' mA mB Es' Hinc Hdisj MUh WMh. apply (disj_all_keeps usegs _ _ mA mB MUh WMh). unfold disj_all, tail_K.
  constructor.
  - cbn. rewrite Es'. unfold GZ_OFF_STRM, GZ_STATE_SIZE. split; [lia| exact I].
  - apply Forall_forall. intros iv Hiv. apply Hinc in Hiv.
    pose proof Hdisj as Hd. unfold gz_fp, gz_allocs, fp_of in Hd. cbn [map ivs_disjoint fst snd] in Hd.
    destruct Hd as [Hd _]. rewrite Forall_forall in Hd. specialize (Hd iv Hiv). cbn.
    unfold GZ_STATE_SIZE in Hd. split; [lia| exact I].
Qed.

(** 1.4: a store of skip (the ghost seek follows) changes only skip among the fields. *)
Lemma sk_fields14 : forall (gc : G) o inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr gc inp outp nxt start skip ni no how eof past rst ao ->
  gz_fields addr (set_skip14 o gc) inp outp nxt start o ni no how eof past rst ao.
Proof.
  intros gc o inp outp nxt start skip ni no how eof past rst ao (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  unfold gz_fields, out_live, comp_live in *. cbn [set_skip14 set_skip set_seek g_size g_in g_out g_mode g_direct g_x
    g_start g_how g_eof g_past g_reset g_seek g_skip g_strm].
  refine (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj eq_refl (conj F7 F8))))))).
Qed.

(** What a reading seek of [o] takes from out, and the handle after it. *)
Definition sk_n (gc : G) (o : Z) : Z := if x_have (g_x gc) >? o then o else x_have (g_x gc).
Definition sk_dr (gc : G) (o : Z) : G :=
  set_pos (x_pos (g_x gc) + sk_n gc o) (set_xnext (x_next (g_x gc) + sk_n gc o) (set_have (x_have (g_x gc) - sk_n gc o) gc)).

Lemma sk_n_range : forall gc o, 0 <= o -> 0 <= x_have (g_x gc) -> 0 <= sk_n gc o <= o /\ sk_n gc o <= x_have (g_x gc).
Proof. intros gc o Ho Hh. unfold sk_n. destruct (Z.gtb_spec (x_have (g_x gc)) o); lia. Qed.

Lemma sk_dr_fields : forall (gc : G) o inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr gc inp outp nxt start skip ni no how eof past rst ao -> g_mode gc = GZ_READ -> 0 <= o ->
  0 <= x_have (g_x gc) ->
  gz_fields addr (sk_dr gc o) inp outp (nxt + sk_n gc o) start skip ni no how eof past rst ao.
Proof.
  intros gc o inp outp nxt start skip ni no how eof past rst ao (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8) Hm Ho Hh.
  pose proof (sk_n_range gc o Ho Hh) as Hn.
  unfold gz_fields, out_live, comp_live, sk_dr in *. cbn [set_pos set_xnext set_have set_x g_size g_in g_out g_mode
    g_direct g_x g_start g_how g_eof g_past g_reset g_seek g_skip g_strm x_have x_next x_pos] in *.
  refine (conj F1 (conj F2 (conj _ (conj F4 (conj F5 (conj F6 (conj F7 F8))))))).
  intros Hol Hrd. assert (Hnz : x_have (g_x gc) <> 0) by (specialize (Hrd Hm); lia).
  rewrite (F3 Hol (fun _ => Hnz)). lia.
Qed.

Lemma sk_swrap : forall x, - 2 ^ 31 <= x < 2 ^ 31 -> bv_swrap 32 x = x.
Proof.
  intros x Hx. unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with (2 ^ 31). change (bv_modulus 32) with (2 ^ 32).
  rewrite (Z.mod_small (x + 2 ^ 31)) by lia. lia.
Qed.

Lemma sk_zx32 : forall v, 0 <= v < 2 ^ 32 -> zx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof.
  intros v Hv. unfold zx32. rewrite unsigned_lit_wrap. rewrite (Z.mod_small v) by lia.
  rewrite Z.mod_small by lia. reflexivity.
Qed.

Lemma wz_eqm : forall a b, a mod 2 ^ 64 = b mod 2 ^ 64 -> wz a = wz b.
Proof. intros a b E. apply bv_eq. rewrite !unsigned_lit_wrap. exact E. Qed.

Lemma sk_add_norm2 : forall a b, wz (a + bv_unsigned (gzw b)) = wz (b + a).
Proof.
  intros a b. apply wz_eqm. rewrite gzw_wz, unsigned_lit_wrap. rewrite Zplus_mod, Zmod_mod, <- Zplus_mod. f_equal. lia.
Qed.

(** A signed comparison of two values in range. *)
Lemma sk_lts : forall a b, - 2 ^ 63 <= a < 2 ^ 63 -> - 2 ^ 63 <= b < 2 ^ 63 -> bv_lts (wz a) (wz b) = (a <? b).
Proof.
  intros a b Ha Hb. unfold bv_lts. rewrite !Z_to_bv_signed, !bv_swrap_small; [reflexivity| |].
  all: unfold bv_half_modulus, bv_modulus; change (2 ^ Z.of_N 64 / 2) with (2 ^ 63); lia.
Qed.

(** A signed test against 0 of an offset in range. *)
Lemma sk_lts0 : forall o, - 2 ^ 63 <= o < 2 ^ 63 -> bv_lts (wz o) (wz 0) = (o <? 0).
Proof.
  intros o Ho. unfold bv_lts. rewrite Z_to_bv_signed, bv_swrap_small.
  2: { unfold bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 64 / 2) with (2 ^ 63). lia. }
  change (bv_signed (wz 0)) with 0. reflexivity.
Qed.

Lemma sk_mode_int : forall g : G, gz_ok g -> in_int (g_mode g).
Proof. intros g H. unfold gz_ok in H. tauto. Qed.

Lemma sk_how_int : forall g : G, gz_ok g -> in_int (g_how g).
Proof. intros g H. unfold gz_ok in H. tauto. Qed.

Lemma sk_sub_mod : forall a b, wz (a - b mod 18446744073709551616) = wz (a - b).
Proof. intros a b. apply wz_eqm. change 18446744073709551616 with (2 ^ 64). apply Zminus_mod_idemp_r. Qed.

(** 1.4's results: a skip store (the ghost seek follows) after an optional drain. *)
Lemma sk_api14 : forall (gc : G) o, api_ok (Some gc) -> api_ok (Some (set_skip14 o gc)).
Proof. intros gc o H g0 E. injection E as <-. exact (H gc eq_refl). Qed.

Lemma sk_dr_api : forall (gc : G) o, api_ok (Some gc) -> g_mode gc = GZ_READ -> 0 <= o -> 0 <= x_have (g_x gc) ->
  api_ok (Some (sk_dr gc o)).
Proof.
  intros gc o H Hrd Ho Hh g0 E. injection E as <-. pose proof (sk_n_range gc o Ho Hh) as Hn.
  destruct (H gc eq_refl) as (Hsrc & Hwr & Her).
  split; [exact Hsrc|].
  split; [unfold wr_api, sk_dr; cbn [set_pos set_xnext set_have set_x g_mode]; intros Hm; exfalso; rewrite Hrd in Hm;
          unfold GZ_READ, GZ_WRITE in Hm; lia|].
  intros _. destruct (Her Hrd) as (R1 & R2 & R3 & R4 & R5 & Rrest).
  refine (conj R1 (conj R2 (conj R3 (conj R4 (conj _ Rrest))))).
  unfold sk_dr. cbn [set_pos set_xnext set_have set_x g_x x_have x_next g_size].
  intros Hh'. assert (Hnz : x_have (g_x gc) <> 0) by lia. specialize (R5 Hnz). lia.
Qed.

Lemma sk_step14 : forall (g gc : G) o k, g_mode gc = g_mode g -> g_fd gc = g_fd g -> 0 <= o ->
  x_pos (g_x gc) + o <= Z.max 0 (gz_used g) + k -> Z.min 0 (x_pos (g_x g)) - 1 <= x_pos (g_x gc) ->
  gz_step (Some g) (Some (set_skip14 o gc)) k.
Proof.
  intros g gc o k Emd Efd Ho Hu Hl. split; [intros E; discriminate E|].
  intros g0 g0' E1 E2. injection E1 as <-. injection E2 as <-.
  unfold gz_used. cbn [set_skip14 set_skip set_seek g_x g_seek g_skip g_mode g_fd].
  rewrite Emd, Efd. split; [reflexivity|]. split; [reflexivity|].
  destruct (Z.eqb_spec o 0) as [E|E]; cbn; [subst o|]; unfold gz_used in Hu; lia.
Qed.

Lemma sk_step_mono : forall (f f' : option G) k k', gz_step f f' k -> k <= k' -> gz_step f f' k'.
Proof.
  intros f f' k k' [H1 H2] Hk. split; [exact H1|]. intros g g' E1 E2.
  destruct (H2 g g' E1 E2) as (A & B & C & D). split; [exact A|]. split; [exact B|]. split; [lia| exact D].
Qed.

Lemma sk_ok_w14 : forall (gc : G) o, gz_ok gc -> 0 <= o < 2 ^ 63 -> gz_ok (set_skip14 o gc).
Proof.
  intros gc o Hg Ho. pose proof Hg as Hg'. gz_ok_parts Hg'.
  unfold gz_ok, out_live in *. cbn [set_skip14 set_skip set_seek g_x g_mode g_fd g_path g_size g_want g_in g_out
    g_direct g_how g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_strm g_again].
  unfold in_int, POS_MAX in *. repeat split; try assumption; try reflexivity; try sk_lia.
Qed.

Lemma sk_ok_r14 : forall (gc : G) n o, gz_ok gc -> 0 <= n <= x_have (g_x gc) -> x_next (g_x gc) + n <= 2 * g_size gc ->
  - POS_MAX <= x_pos (g_x gc) + n <= POS_MAX -> 0 <= o < 2 ^ 63 ->
  gz_ok (set_skip14 o (set_pos (x_pos (g_x gc) + n) (set_xnext (x_next (g_x gc) + n)
                                                       (set_have (x_have (g_x gc) - n) gc)))).
Proof.
  intros gc n o Hg Hn Hx Hp Ho. pose proof Hg as Hg'. gz_ok_parts Hg'.
  unfold gz_ok, out_live in *. cbn [set_skip14 set_skip set_seek set_pos set_xnext set_have set_x g_x x_have x_next
    x_pos g_mode g_fd g_path g_size g_want g_in g_out g_direct g_how g_start g_eof g_past g_level g_strategy g_reset
    g_skip g_seek g_err g_strm g_again].
  unfold in_int, POS_MAX in *. repeat split; try assumption; try reflexivity; try sk_lia.
Qed.

(** A reading seek's result: drain [o]'s share of out, the rest pending. *)
Lemma sk_ok_dr : forall (gc : G) o, gz_ok gc -> api_ok (Some gc) -> g_mode gc = GZ_READ -> 0 <= o < 2 ^ 63 ->
  x_pos (g_x gc) + o <= POS_MAX -> gz_ok (set_skip14 (o - sk_n gc o) (sk_dr gc o)).
Proof.
  intros gc o Hg Ha Hrd Ho Hp.
  assert (Hg2 := Hg). unfold gz_ok in Hg2.
  destruct Hg2 as ((Hh0 & Hh1) & (Hx0 & Hx1) & (Hp0 & Hp1) & _).
  destruct (Ha gc eq_refl) as (_ & _ & Her). destruct (Her Hrd) as (_ & _ & _ & _ & R5 & _).
  pose proof (sk_n_range gc o ltac:(lia) ltac:(lia)) as Hn.
  assert (Hnx : x_next (g_x gc) + sk_n gc o <= 2 * g_size gc).
  { destruct (Z.eq_dec (x_have (g_x gc)) 0) as [E|E]; [lia| specialize (R5 E); lia]. }
  unfold sk_dr. apply sk_ok_r14; [exact Hg| lia| exact Hnx| unfold POS_MAX in *; lia| lia].
Qed.

Lemma sk_step_dr : forall (g gc : G) o k, g_mode gc = g_mode g -> g_fd gc = g_fd g -> 0 <= o ->
  x_pos (g_x gc) + o <= Z.max 0 (gz_used g) + k -> Z.min 0 (x_pos (g_x g)) - 1 <= x_pos (g_x gc) ->
  0 <= x_have (g_x gc) -> gz_step (Some g) (Some (set_skip14 (o - sk_n gc o) (sk_dr gc o))) k.
Proof.
  intros g gc o k Emd Efd Ho Hu Hl Hh. pose proof (sk_n_range gc o Ho Hh) as Hn. unfold sk_dr.
  apply sk_step14; cbn [set_pos set_xnext set_have set_x g_mode g_fd g_x x_pos]; [exact Emd| exact Efd| lia| lia| lia].
Qed.

(** An equality test of two C ints (zify_cond takes minutes on these in a large context). *)
Lemma sk_eqb_int : forall a b, - 2 ^ 31 <= a < 2 ^ 31 -> - 2 ^ 31 <= b < 2 ^ 31 -> bv_eqb (wz a) (wz b) = (a =? b).
Proof.
  intros a b Ha Hb. unfold bv_eqb. rewrite !unsigned_lit_wrap. apply eq_true_iff_eq. rewrite !Z.eqb_eq.
  split; [apply mod64_inj; assumption| intros ->; reflexivity].
Qed.

Lemma sk_eqb_m1 : forall r, - 2 ^ 63 <= r < 2 ^ 63 -> bv_eqb (gzw r) (wz (-1)) = (r =? -1).
Proof.
  intros r Hr. unfold bv_eqb. rewrite gzw_wz, !unsigned_lit_wrap. change ((-1) mod 2 ^ 64) with 18446744073709551615.
  destruct (Z.eqb_spec r (-1)) as [E|Hn]; [subst r; reflexivity|]. apply Z.eqb_neq.
  destruct (Z_lt_le_dec r 0) as [Hneg|Hpos].
  - replace (r mod 2 ^ 64) with (r + 2 ^ 64)
      by (first [apply (Z.mod_unique _ _ (-1)); lia | symmetry; apply (Z.mod_unique _ _ (-1)); lia]). lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

(** A C value in range read back signed. *)
Lemma sk_signed : forall o, - 2 ^ 63 <= o < 2 ^ 63 -> bv_signed (gzw o) = o.
Proof.
  intros o Ho. rewrite gzw_wz. rewrite Z_to_bv_signed, bv_swrap_small; [reflexivity|].
  unfold bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 64 / 2) with (2 ^ 63). lia.
Qed.

(** PR #1361's first range test (0x176b4-0x176c8): a2 = (pos0 > 0) and a6 = (GZ_OFF_MAX - pos0 < offset), then
    a2 & a6.  The walk tactics read both slt results through their lxor form; these turn them back into Z tests. *)
Lemma skp_lts_lx : forall a b, - 2 ^ 63 <= a < 2 ^ 63 -> - 2 ^ 63 <= b < 2 ^ 63 ->
  (Z.lxor (a mod 18446744073709551616) 9223372036854775808 <? Z.lxor (b mod 18446744073709551616) 9223372036854775808)
  = (a <? b).
Proof.
  intros a b Ha Hb. rewrite <- (sk_lts a b Ha Hb). rewrite bv_lts_lxor. rewrite !unsigned_lit_wrap. reflexivity.
Qed.

Lemma skp_sgtz : forall b, - 2 ^ 63 <= b < 2 ^ 63 ->
  (9223372036854775808 <? Z.lxor (b mod 18446744073709551616) 9223372036854775808) = (0 <? b).
Proof. intros b Hb. rewrite <- (skp_lts_lx 0 b) by lia. reflexivity. Qed.

Lemma skp_slt_pos : forall p o, 0 < p < 2 ^ 63 -> - 2 ^ 63 <= o < 2 ^ 63 ->
  (Z.lxor ((9223372036854775807 - p mod 18446744073709551616) mod 18446744073709551616) 9223372036854775808 <?
   Z.lxor (bv_unsigned (gzw o)) 9223372036854775808) = (9223372036854775807 - p <? o).
Proof.
  intros p o Hp Ho. rewrite (Z.mod_small p) by lia. rewrite gzw_wz, unsigned_lit_wrap. apply skp_lts_lx; lia.
Qed.

(** a2 & a6 at 0x176c4: the PR's overflow test, run only for pos0 > 0. *)
Lemma skp_and : forall p o, - 2 ^ 63 <= p < 2 ^ 63 -> - 2 ^ 63 <= o < 2 ^ 63 ->
  Z.land (Z.b2z (9223372036854775808 <? Z.lxor (p mod 18446744073709551616) 9223372036854775808))
         (Z.b2z (Z.lxor ((9223372036854775807 - p mod 18446744073709551616) mod 18446744073709551616)
                   9223372036854775808 <? Z.lxor (bv_unsigned (gzw o)) 9223372036854775808))
  = Z.b2z ((0 <? p) && (9223372036854775807 - p <? o)).
Proof.
  intros p o Hp Ho. rewrite skp_sgtz by exact Hp. destruct (Z.ltb_spec 0 p) as [Hpos|Hnp].
  - rewrite skp_slt_pos by lia. cbn [andb]. destruct (9223372036854775807 - p <? o); reflexivity.
  - reflexivity.
Qed.

Lemma sk_signed_wz : forall o, - 2 ^ 63 <= o < 2 ^ 63 -> bv_signed (wz o) = o.
Proof. intros o Ho. pose proof (sk_signed o Ho) as E. rewrite gzw_wz in E. exact E. Qed.

(** ** The model, step by step, in a small context (its reductions inside a walk's large one cost minutes) *)
(** What a backward reading seek owes after its gzrewind (x = the rewound handle and gzrewind's value). *)
Definition skm_rb_k (Q : option G * Z -> St -> machine_state -> Prop) (pos : Z) (x : G * Z) (s' : St)
    (ms' : machine_state) : Prop :=
  let '(g', r) := x in
  if r =? -1 then evt usegs (Q (Some g', -1) s') ms'
  else if g_mode g' =? GZ_READ then
    evt usegs (Q (Some (set_skip14 (pos - x_pos (g_x g') - sk_n g' (pos - x_pos (g_x g'))) (sk_dr g' (pos - x_pos (g_x g')))),
                  pos) s') ms'
  else evt usegs (Q (Some (set_skip14 (pos - x_pos (g_x g')) g'), pos) s') ms'.

Section Model.
Variables (g : G) (off whence pos0 : Z).
Hypotheses (H1 : not_rw g = false) (H2 : negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)) = false)
  (H3 : negb ((whence =? SEEK_SET) || (whence =? SEEK_CUR)) = false)
  (Ep0 : (if whence =? SEEK_SET then 0 else x_pos (g_x g) + (if negb (g_past g =? 0) then 0 else g_skip g)) = pos0).

(** -1 from a range test (PR #1361: the overflow test only for pos0 > 0). *)
Lemma skm_range : forall Q s ms,
  ((0 <? pos0) && (off >? GZ_OFF_MAX - pos0)) = true \/ (off <? - pos0) = true ->
  evt usegs (Q (Some g, -1) s) ms -> implM usegs (gzseek64 gops (Some g) off whence) s Q ms.
Proof.
  intros Q s ms Hf HQ. unfold gzseek64. rewrite H1, H2, H3. cbv zeta. rewrite Ep0.
  destruct ((0 <? pos0) && (off >? GZ_OFF_MAX - pos0)); [apply implM_gret; exact HQ|].
  destruct (off <? - pos0); [apply implM_gret; exact HQ|].
  exfalso. destruct Hf as [E|E]; discriminate E.
Qed.

(** E3 is PR #1361's new test (from a negative x.pos, pos - x.pos must fit in z_off64_t). *)
Hypotheses (E1 : ((0 <? pos0) && (off >? GZ_OFF_MAX - pos0)) = false) (E2 : (off <? - pos0) = false)
  (E3 : ((x_pos (g_x g) <? 0) && (GZ_OFF_MAX + x_pos (g_x g) <? pos0 + off)) = false).

(** Writing: backward is -1; forward, the rest of the way becomes skip. *)
Lemma skm_wb : forall Q s ms, g_mode g = GZ_WRITE -> pos0 + off < x_pos (g_x g) ->
  evt usegs (Q (Some g, -1) s) ms -> implM usegs (gzseek64 gops (Some g) off whence) s Q ms.
Proof.
  intros Q s ms Hm Hb HQ. unfold gzseek64. rewrite H1, H2, H3. cbv zeta. rewrite Ep0, E1, E2, E3.
  rewrite Hm. cbn [Z.eqb GZ_WRITE GZ_READ andb negb].
  apply implM_gbind. replace (pos0 + off <? x_pos (g_x g)) with true by (symmetry; apply Z.ltb_lt; exact Hb).
  apply implM_gret. apply evt_done. cbv beta iota. cbn [negb]. cbv iota zeta. apply implM_gret. exact HQ.
Qed.

Lemma skm_wf : forall Q s ms, g_mode g = GZ_WRITE -> x_pos (g_x g) <= pos0 + off ->
  evt usegs (Q (Some (set_skip14 (pos0 + off - x_pos (g_x g)) g), pos0 + off) s) ms ->
  implM usegs (gzseek64 gops (Some g) off whence) s Q ms.
Proof.
  intros Q s ms Hm Hf HQ. unfold gzseek64. rewrite H1, H2, H3. cbv zeta. rewrite Ep0, E1, E2, E3.
  rewrite Hm. cbn [Z.eqb GZ_WRITE GZ_READ andb negb].
  apply implM_gbind. replace (pos0 + off <? x_pos (g_x g)) with false by (symmetry; apply Z.ltb_ge; exact Hf).
  apply implM_gret. apply evt_done. cbv beta iota. cbn [negb]. cbv iota zeta.
  rewrite Hm. cbn [Z.eqb GZ_WRITE GZ_READ]. cbv iota zeta.
  apply implM_gret. exact HQ.
Qed.

(** Reading (how not COPY): forward drains, the rest becomes skip; backward rewinds first. *)
Lemma skm_rf : forall Q s ms, g_mode g = GZ_READ -> (g_how g =? COPY) = false -> x_pos (g_x g) <= pos0 + off ->
  evt usegs (Q (Some (set_skip14 (pos0 + off - x_pos (g_x g) - sk_n g (pos0 + off - x_pos (g_x g)))
                                 (sk_dr g (pos0 + off - x_pos (g_x g)))), pos0 + off) s) ms ->
  implM usegs (gzseek64 gops (Some g) off whence) s Q ms.
Proof.
  intros Q s ms Hm Hc Hf HQ. unfold gzseek64. rewrite H1, H2, H3. cbv zeta. rewrite Ep0, E1, E2, E3.
  rewrite Hm, Hc. cbn [Z.eqb GZ_READ andb negb].
  apply implM_gbind. replace (pos0 + off <? x_pos (g_x g)) with false by (symmetry; apply Z.ltb_ge; exact Hf).
  apply implM_gret. apply evt_done. cbv beta iota. cbn [negb]. cbv iota zeta.
  rewrite Hm. cbn [Z.eqb GZ_READ]. cbv iota zeta.
  apply implM_gret. unfold sk_dr, sk_n in HQ. exact HQ.
Qed.

Lemma skm_rb : forall Q s ms, g_mode g = GZ_READ -> (g_how g =? COPY) = false -> pos0 + off < x_pos (g_x g) ->
  implM usegs (gzrewind_st gops g) s (skm_rb_k Q (pos0 + off)) ms ->
  implM usegs (gzseek64 gops (Some g) off whence) s Q ms.
Proof.
  intros Q s ms Hm Hc Hb HR. unfold gzseek64. rewrite H1, H2, H3. cbv zeta. rewrite Ep0, E1, E2, E3.
  rewrite Hm, Hc. cbn [Z.eqb GZ_READ andb negb].
  apply implM_gbind. replace (pos0 + off <? x_pos (g_x g)) with true by (symmetry; apply Z.ltb_lt; exact Hb).
  apply implM_gbind. eapply implM_mono; [exact HR|].
  intros [g' r] s' ms' Hk. unfold skm_rb_k in Hk. apply implM_gret. apply evt_done. cbv beta iota.
  destruct (r =? -1); cbn [negb]; cbv iota zeta.
  - apply implM_gret. exact Hk.
  - destruct (g_mode g' =? GZ_READ); cbv iota zeta; apply implM_gret; unfold sk_dr, sk_n in Hk; exact Hk.
Qed.

End Model.

Lemma skm_rb_k_fail : forall Q pos (g' : G) r s' ms', r = -1 -> evt usegs (Q (Some g', -1) s') ms' ->
  skm_rb_k Q pos (g', r) s' ms'.
Proof. intros Q pos g' r s' ms' E H. subst r. exact H. Qed.
Lemma skm_rb_k_rd : forall Q pos (g' : G) r s' ms', (r =? -1) = false -> g_mode g' = GZ_READ ->
  evt usegs (Q (Some (set_skip14 (pos - x_pos (g_x g') - sk_n g' (pos - x_pos (g_x g'))) (sk_dr g' (pos - x_pos (g_x g')))),
                pos) s') ms' ->
  skm_rb_k Q pos (g', r) s' ms'.
Proof. intros Q pos g' r s' ms' E Hm H. unfold skm_rb_k. rewrite E, Hm. exact H. Qed.

(** The epilogue at 0x17abc (a3 returned) or at 0x17c44 (s1 returned): mv a0, ra and s0..s1 back, the frame popped,
    the return. *)
Lemma sk_exit : forall (E : Z) (rv : word) (R : option G * Z -> St -> mem -> word -> Prop) (r : option G * Z)
    (O0 : list (ptr * Z)) (rao sp gp tp s0o s1o s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (j : list byte) (c : Cl)
    (s st1 : St) (m m1 : mem) (lo : Z)
    (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  (E = 0x17ae8 /\ a3 = rv \/ E = 0x17c70 /\ s1 = rv) ->
  env c s m O0 sp tp lo ->
  env c st1 m1 (owned (fst r)) (wz (bv_unsigned sp + -32)) tp lo -> frame c s st1 m m1 sp [] ->
  rw_cells usegs m1 (bv_unsigned sp + -32) [CB 8 j; C8 s1o; C8 s0o; C8 rao] ->
  R r st1 m1 rv ->
  frm0 fc -> lo + 32 <= bv_unsigned sp ->
  evt usegs (gz_post usegs env frame rao sp gp tp s0o s1o s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] []
               (fun r => owned (fst r)) R r st1)
    (MS (mkR ra (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
             s9 s10 s11 t3 t4 t5 t6)
        F (wz E) fc None m1 (seg_rom usegs)).
Proof.
  intros E rv R r O0 rao sp gp tp s0o s1o s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j c s st1 m m1 lo ra t0 t1 t2 s0 s1 a0 a1 a2
         a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc HE Henv0 Henv1 Hfr1 FR HR Hfc Hlo.
  pose proof Hlaws as (Lmi & Lstk & _ & _ & _ & _ & Lpop & _).
  pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as Hst0.
  assert (Hlo0 : 0 <= lo) by (destruct Hst0 as (? & _); lia). clear Hst0.
  assert (Hs32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply ge_sp_minus; lia).
  pose proof (stk_of_rw_cells usegs _ _ _ FR) as Hsfr. cbn in Hsfr. change (Z.of_nat 32) with 32 in Hsfr.
  replace (bv_unsigned sp + -32 + 32) with (bv_unsigned sp) in Hsfr by lia.
  pose proof (keep_intro _ Hsfr) as Ksfr. clear Hsfr.
  pose proof (keep_intro _ HR) as KR. clear HR.
  pose proof (keep_intro _ Henv1) as Kenv1. clear Henv1.
  destruct HE as [[-> ->]|[-> ->]].
  all: zstep; zstep; zstep; zstep; zstep; zstep.
  all: unfold keep in Ksfr, KR, Kenv1.
  all: apply evt_done; unfold gz_post; do 18 eexists; split; [reflexivity|].
  all: split; [exact Hfc|].
  all: split; [eapply (Lpop c st1 m1 _ sp _ tp lo s m O0 Kenv1 Henv0); [rewrite Hs32; lia| rewrite Hs32; exact Ksfr]|].
  all: split; [exact Hfr1|]; split; [apply keeps_nil| exact KR].
Qed.

(** UBSan's check branches: the trap side (the [unimp] at 0x17c5c) is closed by [UTrap.utrap_close]; the other
    side drops the branch fact. *)
Local Ltac utr K :=
  brf K;
  lazymatch goal with
  | |- evt _ _ (MS _ _ (Z_to_bv 64 97416) _ _ _ _) =>
      rewrite ?gzw_wz, ?unsigned_lit_wrap in K; try (change (2 ^ 64) with 18446744073709551616 in K); utrap_close K
  | _ => clear K
  end.


(** UBSan's pointer check of x.next + n: a reading handle's next, when out holds bytes, is inside out (above 0,
    below 2^63 with what it holds). *)
Lemma sk_next_rng : forall (gc : G) inpc outpc nxtc startc skipc nic noc howc eofc pastc rstc aoc,
  gz_ok gc -> api_ok (Some gc) -> g_mode gc = GZ_READ -> x_have (g_x gc) <> 0 ->
  gz_fields addr gc inpc outpc nxtc startc skipc nic noc howc eofc pastc rstc aoc ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks gc) ->
  0 < nxtc /\ nxtc + x_have (g_x gc) < 2 ^ 63.
Proof using.
  intros gc inpc outpc nxtc startc skipc nic noc howc eofc pastc rstc aoc Hg Ha Hm Hh Hf Hr.
  pose proof Hg as (Ok1 & Ok2 & _ & _ & _ & Ok6 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok23 & _).
  destruct (Ha gc eq_refl) as (_ & _ & Her). destruct (Her Hm) as (_ & _ & _ & _ & Hnx & _).
  specialize (Hnx Hh).
  assert (Hsz : g_size gc <> 0) by lia.
  assert (Hol : out_live gc) by (split; [exact Hsz| left; exact Hm]).
  pose proof Hf as (_ & Fout & Fnxt & _).
  destruct (Fout Hol) as (po & Eout & Eoutp).
  pose proof (Fnxt Hol (fun _ => Hh)) as Enxt.
  pose proof (Ok23 Hol) as Hlen. rewrite Hm, Z.eqb_refl in Hlen. cbv iota in Hlen.
  assert (Hpo : In (addr po, addr po + zlen (b_data (g_out gc))) (gz_fp addr dblocks iblocks gc)).
  { change (In (addr po, addr po + zlen (b_data (g_out gc)))
               ((addr (g_self gc), addr (g_self gc) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks gc))).
    right. apply (in_fp addr _ (po, zlen (b_data (g_out gc)))). apply in_owned_out; [exact Hsz| exact Eout]. }
  rewrite Forall_forall in Hr. destruct (Hr _ Hpo) as [R1 R2]. cbn [fst snd] in R1, R2.
  lia.
Qed.

Lemma sk_add_norm4 : forall a b, wz (bv_unsigned (wz a) + bv_unsigned (gzw b)) = wz (a + b).
Proof. intros a b. apply wz_eqm. rewrite gzw_wz, !unsigned_lit_wrap. symmetry. apply Zplus_mod. Qed.

Lemma sk_add_ul : forall a b, wz (bv_unsigned (wz a) + b) = wz (a + b).
Proof. intros a b. apply wz_eqm. rewrite unsigned_lit_wrap. first [apply Zplus_mod_idemp_l | rewrite Z.add_mod_idemp_l by lia; reflexivity]. Qed.
Lemma sk_add_ur : forall a b, wz (a + bv_unsigned (wz b)) = wz (a + b).
Proof. intros a b. apply wz_eqm. rewrite unsigned_lit_wrap. first [apply Zplus_mod_idemp_r | rewrite Z.add_mod_idemp_r by lia; reflexivity]. Qed.
Lemma sk_add_ml : forall a b, wz (a mod 18446744073709551616 + b) = wz (a + b).
Proof. intros a b. apply wz_eqm. change 18446744073709551616 with (2 ^ 64). first [apply Zplus_mod_idemp_l | rewrite Z.add_mod_idemp_l by lia; reflexivity]. Qed.

Lemma sk_add_norm5 : forall a b, wz (a + bv_unsigned (gzw b)) = wz (a + b).
Proof. intros a b. rewrite gzw_wz. apply sk_add_ur. Qed.

Local Ltac utrc K cl :=
  brf K;
  lazymatch goal with
  | |- evt _ _ (MS _ _ (Z_to_bv 64 97416) _ _ _ _) =>
      rewrite ?gzw_wz, ?unsigned_lit_wrap in K; try (change (2 ^ 64) with 18446744073709551616 in K);
      rewrite ?Zminus_mod_idemp_r, ?Z.add_mod_idemp_l, ?Z.add_mod_idemp_r in K by discriminate;
      cl; first [utrap_close K | (let T := type of K in fail 1 "UTRC" T)]
  | _ => clear K
  end.

(** ** From 0x17a70: the handle, its error and whence passed, the frame pushed *)
Section Main.
Variables (g : G) (off whence : Z).
Hypotheses (Habs : Z.abs off <= POS_MAX) (Hwh2 : whence = SEEK_SET \/ whence = SEEK_CUR)
  (Hroom : gz_room (Some g) (Z.max off 0)) (Hapi : api_ok (Some g)).
Variables (ra sp gp tp t0 t1 t2 s0 s1 a6x a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
  (fc : bv 32) (m m1 : mem) (c : Cl) (s : St) (lo : Z) (junk : list byte).
Hypotheses (Henv : env c s m (owned (Some g)) sp tp lo) (Hlo : lo <= bv_unsigned sp - stack_of FGzseek64)
  (Hsp : bv_unsigned sp mod 16 = 0) (Hfc : frm0 fc) (Hlo0 : 0 <= lo)
  (Hs32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32)
  (Hsp32 : bv_unsigned (wz (bv_unsigned sp + -32)) mod 16 = 0)
  (Henv1 : env c s m1 (owned (Some g)) (wz (bv_unsigned sp + -32)) tp lo) (Hfr1 : frame c s s m m1 sp [])
  (Hf1 : gzf s m1 (addr (g_self g)) (Some g)).
Variables (nxt inp outp start skip ni no ti to how eof past rst ao : Z) (pad0 pad1 p1 p2 : list byte).
Hypotheses
  (Hfields : gz_fields addr g inp outp nxt start skip ni no how eof past rst ao)
  (Hmem : gz_mem usegs addr dblocks iblocks m1 g inp outp ni)
  (Hz : gz_zstate usegs zrd zri d_tin d_tout i_tin i_tout m1 (addr (g_self g) + GZ_OFF_STRM) g ti to)
  (Hdisj : ivs_disjoint (gz_fp addr dblocks iblocks g))
  (Hrng : Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g))
  (Hgok : gz_ok g) (Hhi : addr (g_self g) + 248 < 2 ^ 63) (Hnz : 0 < addr (g_self g))
  (Hmd : g_mode g = GZ_WRITE \/ g_mode g = GZ_READ) (Herr2 : g_err g = Z_OK \/ g_err g = Z_BUF_ERROR)
  (Hlow : - POS_MAX < x_pos (g_x g))
  (Hnrw : not_rw g = false) (Herr3 : negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)) = false)
  (Hwh3 : negb ((whence =? SEEK_SET) || (whence =? SEEK_CUR)) = false).

Local Notation Q := (fun p : option G * Z * St =>
  gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] []
    (fun r : option G * Z => owned (fst r)) (res_api (Some g) (Z.max off 0) (addr (g_self g))) (fst p) (snd p)).

Local Notation R := (res_api (Some g) (Z.max off 0) (addr (g_self g))).

(** 0x177e4: what is left of the way, [o], becomes skip (1.4 stores it even when 0; the ghost seek follows); pos,
    in s1, is returned through the epilogue. *)
Lemma sk_tail : forall (gc : G) (o pos : Z) (st : St) (m2 : mem)
    (nxtc inpc outpc startc skipc nic noc tic toc howc eofc pastc rstc aoc : Z) (pad0c pad1c p1c p2c : list byte)
    (rax t0x t1x t2x s0x a1x a3x a4x a5x a6y a7x t3x t4x t5x t6x : word) (Fx : bvmap 5 word) (fcx : bv 32),
  addr (g_self gc) = addr (g_self g) -> 0 <= o < 2 ^ 63 -> pos = x_pos (g_x gc) + o -> - 2 ^ 63 <= pos < 2 ^ 63 ->
  rw_cells usegs m2 (addr (g_self g) + GZ_OFF_STRM) (zs_head nic (s_ain (g_strm gc)) tic noc aoc toc p1c p2c) ->
  rw_cells usegs m2 (addr (g_self g))
    (gz_head (x_have (g_x gc)) nxtc (x_pos (g_x gc)) (g_mode gc) (g_fd gc) (addr (fst (g_path gc)))
             (g_size gc) (g_want gc) inpc outpc (g_direct gc) howc startc eofc pastc
             (g_level gc) (g_strategy gc) rstc skipc (g_seek gc) (g_err gc) (msg_addr addr gc) (pad0_14 gc pad0c) pad1c) ->
  gz_fields addr gc inpc outpc nxtc startc skipc nic noc howc eofc pastc rstc aoc ->
  gz_mem usegs addr dblocks iblocks m2 gc inpc outpc nic ->
  gz_zstate usegs zrd zri d_tin d_tout i_tin i_tout m2 (addr (g_self g) + GZ_OFF_STRM) gc tic toc ->
  ivs_disjoint (gz_fp addr dblocks iblocks gc) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks gc) -> src_ok gc ->
  env c st m2 (owned (Some gc)) (wz (bv_unsigned sp + -32)) tp lo -> frame c s st m m2 sp [] ->
  rw_cells usegs m2 (bv_unsigned sp + -32) [CB 8 (firstn 8 junk); C8 s1; C8 s0; C8 ra] -> mem_inv usegs m2 ->
  frm0 fcx ->
  gz_ok (set_skip14 o gc) -> gz_step (Some g) (Some (set_skip14 o gc)) (Z.max off 0) ->
  api_ok (Some (set_skip14 o gc)) ->
  evt usegs (gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] []
               (fun r : option G * Z => owned (fst r)) R (Some (set_skip14 o gc), pos) st)
    (MS (mkR rax (wz (bv_unsigned sp + -32)) gp tp t0x t1x t2x s0x (wz pos) (wz (addr (g_self g))) a1x (wz o) a3x
             a4x a5x a6y a7x s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3x t4x t5x t6x) Fx (wz 0x17c6c) fcx None m2 (seg_rom usegs)).
Proof.
  intros gc o pos st m2 nxtc inpc outpc startc skipc nic noc tic toc howc eofc pastc rstc aoc pad0c pad1c p1c p2c
         rax t0x t1x t2x s0x a1x a3x a4x a5x a6y a7x t3x t4x t5x t6x Fx fcx
         Es Ho Epos Hpr Hzsc Hheadc Hfieldsc Hmemc Hzc Hdisjc Hrngc Hsrcc Henv2 Hfr2 FR2 Hmi2 Hfcx Hok4 Hstep4 Hapi4.
  pose proof Hlaws as (Lmi & Lstk & Lssep & _ & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & _).
  pose proof (Hstk_nn FGzrewind) as Hsr.
  pose proof (Lssep _ _ _ _ _ _ _ Henv) as Hss. unfold GzContracts.owned, gz_allocs, fp_of in Hss.
  cbn [map] in Hss. apply Forall_cons_iff in Hss. destruct Hss as [HsA _]. cbn [fst snd] in HsA.
  unfold GZ_STATE_SIZE in HsA.
  pose proof (keep_intro _ Hzsc) as KZs.
  pose proof Hheadc as Hhc. unfold gz_head in Hhc.
  pose proof (munch_refl [(addr (g_self g), addr (g_self g) + 128)] m2) as MU3.
  pose proof (wmono_refl usegs m2) as WM3.
  zs0.
  lazymatch goal with Hm : mem_inv usegs ?m3, MU : munch _ m2 ?m3, WM : wmono usegs m2 ?m3 |- _ =>
    destruct (Lown c st m2 m3 (owned (Some gc)) (wz (bv_unsigned sp + -32)) tp lo Henv2
                ltac:(eapply munch_weaken; [|exact MU]; intros x [_ Hx];
                      unfold GzContracts.owned, gz_allocs, fp_of in Hx; cbn [map outside fst snd] in Hx;
                      rewrite Es in Hx; destruct Hx as [Hx _]; cbn [outside];
                      split; [unfold GZ_STATE_SIZE in Hx; lia| exact I])
                WM Hm) as [Henv3 Hfr3];
    pose proof (sk_kh gc (set_skip14 o gc) m2 m3 eq_refl (fun iv H => H) Hdisjc ltac:(rewrite Es; exact MU) WM) as Kt3;
    rename m3 into m3'
  end.
  eapply (sk_exit _ (wz pos) _ (Some (set_skip14 o gc), pos));
    [ right; split; reflexivity| exact Henv| exact Henv3
    | exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr2 (Lmono _ _ _ _ _ sp _ [] [] Hfr3 ltac:(rewrite Hs32; lia) (fun x H => H)))
    | match goal with H : rw_cells _ m3' (bv_unsigned sp + -32) _ |- _ => exact H end| | exact Hfcx| lia].
  split; [split; [rewrite gzw_wz; reflexivity|]|].
  - split; [split; [exact (eq_sym Es)|]|].
    + rewrite <- Es. unfold keep in KZs.
      eapply (gz_rel_move addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri m2 m3' gc
                (set_skip14 o gc) nxtc inpc outpc startc o nic noc tic toc howc eofc pastc rstc aoc
                pad0c pad1c p1c p2c ltac:(rewrite Es; exact KZs) Hmemc ltac:(rewrite Es; exact Hzc) Hdisjc Hrngc Hsrcc);
        [ reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
        | reflexivity| right; reflexivity| exact Kt3
        | unfold head_cells, gz_head, pad0_14, msg_addr;
          cbn [set_skip14 set_skip set_seek g_x g_mode g_fd g_path g_size g_want g_direct g_level g_strategy g_seek
               g_err g_msg g_junk g_again]; rewrite Es;
          match goal with H : rw_cells _ m3' (addr (g_self g)) _ |- _ => unfold pad0_14 in H; exact H end
        | exact (sk_fields14 gc o inpc outpc nxtc startc skipc nic noc howc eofc pastc rstc aoc Hfieldsc) ].
    + intros g0 E. injection E as <-. split; [exact Hok4|]. split; [exact Hnz| unfold GZ_STATE_SIZE; lia].
  - split; [cbn [snd fst]; lia|]. split; [exact Hstep4| exact Hapi4].
Qed.

(** 0x177ac (reading, [o] >= 0, x.pos in a2): out gives up to [o] of what it holds, then the tail. *)
Lemma sk_drain : forall (gc : G) (o pos : Z) (st : St) (m2 : mem)
    (nxtc inpc outpc startc skipc nic noc tic toc howc eofc pastc rstc aoc : Z) (pad0c pad1c p1c p2c : list byte)
    (rax t0x t1x t2x s0x a3x a4x a5x a6y a7x t3x t4x t5x t6x : word) (Fx : bvmap 5 word) (fcx : bv 32),
  addr (g_self gc) = addr (g_self g) -> g_mode gc = GZ_READ -> 0 <= o < 2 ^ 63 -> gz_ok gc -> api_ok (Some gc) ->
  pos = x_pos (g_x gc) + o -> - 2 ^ 63 <= pos < 2 ^ 63 ->
  rw_cells usegs m2 (addr (g_self g) + GZ_OFF_STRM) (zs_head nic (s_ain (g_strm gc)) tic noc aoc toc p1c p2c) ->
  rw_cells usegs m2 (addr (g_self g))
    (gz_head (x_have (g_x gc)) nxtc (x_pos (g_x gc)) (g_mode gc) (g_fd gc) (addr (fst (g_path gc)))
             (g_size gc) (g_want gc) inpc outpc (g_direct gc) howc startc eofc pastc
             (g_level gc) (g_strategy gc) rstc skipc (g_seek gc) (g_err gc) (msg_addr addr gc) (pad0_14 gc pad0c) pad1c) ->
  gz_fields addr gc inpc outpc nxtc startc skipc nic noc howc eofc pastc rstc aoc ->
  gz_mem usegs addr dblocks iblocks m2 gc inpc outpc nic ->
  gz_zstate usegs zrd zri d_tin d_tout i_tin i_tout m2 (addr (g_self g) + GZ_OFF_STRM) gc tic toc ->
  ivs_disjoint (gz_fp addr dblocks iblocks gc) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks gc) -> src_ok gc ->
  env c st m2 (owned (Some gc)) (wz (bv_unsigned sp + -32)) tp lo -> frame c s st m m2 sp [] ->
  rw_cells usegs m2 (bv_unsigned sp + -32) [CB 8 (firstn 8 junk); C8 s1; C8 s0; C8 ra] -> mem_inv usegs m2 ->
  frm0 fcx ->
  gz_ok (set_skip14 (o - sk_n gc o) (sk_dr gc o)) ->
  gz_step (Some g) (Some (set_skip14 (o - sk_n gc o) (sk_dr gc o))) (Z.max off 0) ->
  api_ok (Some (set_skip14 (o - sk_n gc o) (sk_dr gc o))) ->
  evt usegs (gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] []
               (fun r : option G * Z => owned (fst r)) R (Some (set_skip14 (o - sk_n gc o) (sk_dr gc o)), pos) st)
    (MS (mkR rax (wz (bv_unsigned sp + -32)) gp tp t0x t1x t2x s0x (wz pos) (wz (addr (g_self g))) (wz (x_pos (g_x gc)))
             (wz o) a3x a4x a5x a6y a7x s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3x t4x t5x t6x)
        Fx (wz 0x17c04) fcx None m2 (seg_rom usegs)).
Proof.
  intros gc o pos st m2 nxtc inpc outpc startc skipc nic noc tic toc howc eofc pastc rstc aoc pad0c pad1c p1c p2c
         rax t0x t1x t2x s0x a3x a4x a5x a6y a7x t3x t4x t5x t6x Fx fcx
         Es Hrd Ho Hgc Hapc Epos Hpr Hzsc Hheadc Hfieldsc Hmemc Hzc Hdisjc Hrngc Hsrcc Henv2 Hfr2 FR2 Hmi2 Hfcx Hok4 Hstep4
         Hapi4.
  pose proof Hlaws as (Lmi & Lstk & Lssep & _ & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & _).
  pose proof (Hstk_nn FGzrewind) as Hsr.
  pose proof (Lssep _ _ _ _ _ _ _ Henv) as Hss. unfold GzContracts.owned, gz_allocs, fp_of in Hss.
  cbn [map] in Hss. apply Forall_cons_iff in Hss. destruct Hss as [HsA _]. cbn [fst snd] in HsA.
  unfold GZ_STATE_SIZE in HsA.
  pose proof Hgc as Hgc'. gz_ok_parts Hgc'.
  pose proof (sk_n_range gc o ltac:(lia) ltac:(lia)) as Hn.
  pose proof (keep_intro _ Hzsc) as KZs.
  pose proof Hheadc as Hhc. unfold gz_head in Hhc.
  pose proof (munch_refl [(addr (g_self g), addr (g_self g) + 128)] m2) as MU3.
  pose proof (wmono_refl usegs m2) as WM3.
  clear Hmd Herr2 Habs Hwh2 Hroom Hlow Hwh3 Herr3.
  assert (Hxr : - 2 ^ 62 <= x_pos (g_x gc) <= 2 ^ 62)
    by (pose proof Hgc as (_ & _ & H3 & _); unfold POS_MAX in H3; exact H3).
  assert (Hnx : sk_n gc o = 0 \/ (0 < nxtc /\ nxtc + x_have (g_x gc) < 2 ^ 63)).
  { destruct (Z.eq_dec (x_have (g_x gc)) 0) as [E|E]; [left; unfold sk_n; destruct (Z.gtb_spec (x_have (g_x gc)) o); lia| right].
    exact (sk_next_rng gc inpc outpc nxtc startc skipc nic noc howc eofc pastc rstc aoc Hgc Hapc Hrd E Hfieldsc Hrngc). }
  lazymatch goal with |- evt usegs ?P _ => remember P as PP eqn:EPP end.
  zstep. rewrite sk_zx32 by lia. zstep. zstep. brf K.
  2: zstep.
  all: rewrite !sk_signed_wz in K by lia.
  all: unfold sk_dr in *.
  1: replace (sk_n gc o) with o in * by (unfold sk_n; destruct (Z.gtb_spec (x_have (g_x gc)) o); lia).
  2: replace (sk_n gc o) with (x_have (g_x gc)) in * by (unfold sk_n; destruct (Z.gtb_spec (x_have (g_x gc)) o); lia).
  all: do 5 zstep.
  1: zstep. 2: zstep.
  all: zstep.
  1: utrk KT1 ltac:(clear - KT1 K Hnx Hn Ho Hhave Hxr). 2: utrk KT1 ltac:(clear - KT1 K Hnx Hn Ho Hhave Hxr).
  1: do 4 zstep; utrk KT2 ltac:(clear - KT2 K Hnx Hn Ho Hhave Hxr). 2: do 4 zstep; utrk KT2 ltac:(clear - KT2 K Hnx Hn Ho Hhave Hxr).
  1: do 5 zstep. 1: utrk KT3 ltac:(clear - KT3 K Hnx Hn Ho Hhave Hxr). 2: do 5 zstep. 2: utrk KT3 ltac:(clear - KT3 K Hnx Hn Ho Hhave Hxr).
  1: do 5 zstep. 1: utrk KT4 ltac:(clear - KT4 K Hnx Hn Ho Hhave Hxr). 2: do 5 zstep. 2: utrk KT4 ltac:(clear - KT4 K Hnx Hn Ho Hhave Hxr).
  all: do 1 zstep.
  all: subst PP.
  1: rewrite (Z.mod_small o 4294967296) in * by lia.
  2: rewrite (Z.mod_small (x_have (g_x gc)) 4294967296) in * by lia.
  all: rewrite ?sk_swrap in Hhc by lia.
  all: rewrite ?(Z.add_comm o nxtc), ?(Z.add_comm (x_have (g_x gc)) nxtc) in Hhc.
  all: lazymatch goal with
       | |- context [Some (set_skip14 _ (set_pos (_ + ?n) _))] =>
           assert (Hn' : 0 <= n <= o /\ n <= x_have (g_x gc)) by lia;
           set (gd := set_pos (x_pos (g_x gc) + n) (set_xnext (x_next (g_x gc) + n) (set_have (x_have (g_x gc) - n) gc)))
             in *;
           pose proof (sk_dr_fields gc o inpc outpc nxtc startc skipc nic noc howc eofc pastc rstc aoc Hfieldsc Hrd
                         ltac:(lia) ltac:(lia)) as Hgdf;
           unfold sk_dr in Hgdf;
           first [ replace (sk_n gc o) with n in Hgdf by (unfold sk_n; destruct (Z.gtb_spec (x_have (g_x gc)) o); lia)
                 | idtac ];
           fold gd in Hgdf
       end.
  all: unfold keep in KZs.
  all: lazymatch goal with Hm : mem_inv usegs ?m3, MU : munch [(_, _)] ?mA ?m3, WM : wmono usegs ?mA ?m3 |- _ =>
         destruct (Lown c st mA m3 (owned (Some gc)) (wz (bv_unsigned sp + -32)) tp lo Henv2
                     ltac:(eapply munch_weaken; [|exact MU]; intros x [_ Hx];
                           unfold GzContracts.owned, gz_allocs, fp_of in Hx; cbn [map outside fst snd] in Hx;
                           rewrite Es in Hx; destruct Hx as [Hx _]; cbn [outside];
                           split; [unfold GZ_STATE_SIZE in Hx; lia| exact I])
                     WM Hm) as [Henv3 Hfr3];
         pose proof (sk_kh gc gd mA m3 eq_refl (fun iv H => H) Hdisjc ltac:(rewrite Es; exact MU) WM) as Kt3;
         rename m3 into m3'; rename mA into m2'
       end.
  all: lazymatch type of Hgdf with gz_fields _ _ _ _ ?nn _ _ _ _ _ _ _ _ _ =>
         assert (Hrd2 : gz_rel usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m3' (addr (g_self gc)) gd)
           by (eapply (gz_rel_move addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri m2' m3' gc gd nn
                         inpc outpc startc skipc nic noc tic toc howc eofc pastc rstc aoc pad0c pad1c p1c p2c
                         ltac:(rewrite Es; exact KZs) Hmemc ltac:(rewrite Es; exact Hzc) Hdisjc Hrngc Hsrcc);
               [ reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
               | reflexivity| right; reflexivity| exact Kt3
               | unfold head_cells, gz_head, pad0_14, msg_addr, gd;
                 cbn [set_pos set_xnext set_have set_x g_x x_have x_next x_pos g_mode g_fd g_path g_size g_want g_direct
                      g_level g_strategy g_seek g_err g_msg g_junk g_again];
                 rewrite Es; unfold pad0_14 in Hhc; exact Hhc
               | exact Hgdf ])
       end.
  all: destruct Hrd2 as (nxd & inpd & outpd & startd & skipd & nid & nod & tid & tod & howd & eofd & pastd & rstd & aod &
                         pad0d & pad1d & p1d & p2d & Hhd & Hzd & Hfdd & Hmmd & Hzzd & Hdisjd & Hrngd).
  all: rewrite Es in Hhd, Hzd, Hzzd.
  all: eapply (sk_tail gd _ pos st m3');
       [ exact Es| lia| unfold gd; cbn [set_pos set_xnext set_have set_x g_x x_pos]; lia| lia
       | exact Hzd| exact Hhd| exact Hfdd| exact Hmmd| exact Hzzd| exact Hdisjd| exact Hrngd| exact Hsrcc
       | exact Henv3
       | exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr2 (Lmono _ _ _ _ _ sp _ [] [] Hfr3 ltac:(rewrite Hs32; lia) (fun x H => H)))
       | assumption| assumption| exact Hfcx| exact Hok4| exact Hstep4| exact Hapi4 ].
Qed.

(** 0x17b14: pos = pos0 + offset in s1, x.pos in a2, every range test passed (PR #1361's included); the mode,
    then the way. *)
Lemma sk_mode : forall (pos0 : Z) (a2x a5y a6y : word),
  (if whence =? SEEK_SET then 0 else x_pos (g_x g) + (if negb (g_past g =? 0) then 0 else g_skip g)) = pos0 ->
  - pos0 <= off -> pos0 <= Z.max 0 (gz_used g) -> pos0 + off <= POS_MAX ->
  mem_inv usegs m1 -> stk usegs m1 lo (bv_unsigned sp + -32) ->
  rw_cells usegs m1 (bv_unsigned sp + -32) [CB 8 (firstn 8 junk); C8 s1; C8 s0; C8 ra] ->
  rw_cells usegs m1 (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  rw_cells usegs m1 (addr (g_self g))
    (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g)))
             (g_size g) (g_want g) inp outp (g_direct g) how start eof past
             (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g) (pad0_14 g pad0) pad1) ->
  evt usegs (fun ms' => ITree.impl usegs (Nodes.at_node usegs) (gzseek64 gops (Some g) off whence s) (ITree.epost Q) ms')
    (MS (mkR ra (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0 (wz (pos0 + off)) (wz (addr (g_self g)))
             (wz (x_pos (g_x g))) a2x (wz (-1)) (wz (g_mode g)) a5y a6y a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x17b40) fc None m1 (seg_rom usegs)).
Proof.
  intros pos0 a2x a5y a6y Ep0 Hr2 Hpu Hpm Hmi Hst FR Hzs Hhead.
  clear Habs Herr2 Hwh2.
  assert (Hhv : 0 <= x_have (g_x g)) by (clear - Hgok; unfold gz_ok in Hgok; lia).
  pose proof Hfields as (_ & _ & _ & HF4 & _).
  pose proof Hlaws as (Lmi & Lstk & Lssep & _ & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & _).
  pose proof (Hstk_nn FGzrewind) as Hsr.
  assert (Hlo32 : lo + 32 <= bv_unsigned sp) by lia.
  assert (Hxp : - POS_MAX <= x_pos (g_x g) <= POS_MAX) by (clear - Hgok; unfold gz_ok in Hgok; tauto).
  assert (E1 : ((0 <? pos0) && (off >? GZ_OFF_MAX - pos0)) = false).
  { destruct (Z.ltb_spec 0 pos0); [|reflexivity]. cbn [andb]. rewrite Z.gtb_ltb. apply Z.ltb_ge.
    clear - Hpm. unfold GZ_OFF_MAX, POS_MAX in *. lia. }
  assert (E2 : (off <? - pos0) = false) by (apply Z.ltb_ge; lia).
  assert (E3 : ((x_pos (g_x g) <? 0) && (GZ_OFF_MAX + x_pos (g_x g) <? pos0 + off)) = false).
  { destruct (Z.ltb_spec (x_pos (g_x g)) 0); [|reflexivity]. cbn [andb]. apply Z.ltb_ge.
    clear - Hpm Hlow. unfold GZ_OFF_MAX, POS_MAX in *. lia. }
  assert (Hpr : - 2 ^ 63 <= pos0 + off < 2 ^ 63) by (clear - Hr2 Hpm; unfold POS_MAX in *; lia).
  assert (Hxp' : - 2 ^ 63 <= x_pos (g_x g) < 2 ^ 63) by (clear - Hxp; unfold POS_MAX in *; lia).
  assert (Hpr2 : - 2 ^ 63 <= pos0 + off < 2 ^ 63) by (clear - Hpr; lia).
  pose proof Hhead as Hhd. unfold gz_head in Hhd.
  zstep. zstep. zstep. if_cases K11.
  all: rewrite sk_eqb_int in K11
         by (first [exact (sk_mode_int g Hgok) | (split; vm_compute; first [reflexivity | discriminate])]).
  - (* writing: 0x17768 *)
    assert (Hmw : g_mode g = GZ_WRITE)
      by (destruct Hmd as [E|E]; [exact E| exfalso; rewrite E in K11; cbn in K11; discriminate K11]).
    zstep. if_cases K12.
    all: rewrite sk_lts in K12 by assumption.
    + (* backward: -1 *)
      apply Z.ltb_lt in K12.
      apply evt_done. ileave. apply (skm_wb g off whence pos0 Hnrw Herr3 Hwh3 Ep0 E1 E2 E3);
        [exact Hmw| exact K12|].
      eapply (sk_exit _ (wz (-1)) _ (Some g, -1)); [left; split; reflexivity| exact Henv| exact Henv1| exact Hfr1| exact FR| | exact Hfc| exact Hlo32].
      split; [split; [rewrite gzw_wz; reflexivity| exact Hf1]|]. split; [split; vm_compute; first [reflexivity| discriminate]|].
      split; [apply gz_step_same; apply Z.le_max_r| exact Hapi].
    + (* forward: the rest becomes skip *)
      apply Z.ltb_ge in K12.
      zstep. do 4 zstep. utrc KT ltac:(clear - KT Hxp Hpm K12 Hlow Hr2; unfold POS_MAX in *).
      zstep. rewrite sx32_wz by exact (sk_mode_int g Hgok). zstep. zstep. zstep. if_cases K17.
      all: rewrite sk_eqb_int in K17
             by (first [exact (sk_mode_int g Hgok) | (split; vm_compute; first [reflexivity | discriminate])]).
      2: { exfalso. apply negb_false_iff, Z.eqb_eq in K17. rewrite Hmw in K17. cbn in K17. discriminate K17. }
      apply evt_done. ileave. apply (skm_wf g off whence pos0 Hnrw Herr3 Hwh3 Ep0 E1 E2 E3);
        [exact Hmw| exact K12|].
      try rewrite sk_sub_mod.
      eapply (sk_tail g (pos0 + off - x_pos (g_x g)) (pos0 + off) s m1 nxt inp outp start skip ni no ti to how eof past
                rst ao pad0 pad1 p1 p2);
        [ reflexivity| clear - K12 Hpm Hlow; unfold POS_MAX in *; lia| clear; lia| exact Hpr2| exact Hzs| exact Hhead| exact Hfields
        | exact Hmem| exact Hz| exact Hdisj| exact Hrng| exact (proj1 (Hapi g eq_refl))| exact Henv1| exact Hfr1
        | exact FR| exact Hmi| exact Hfc
        | apply sk_ok_w14; [exact Hgok| clear - K12 Hpm Hlow; unfold POS_MAX in *; lia]
        | apply sk_step14; [reflexivity| reflexivity| clear - K12; lia| clear - Hpu; lia| clear; lia]
        | apply sk_api14; exact Hapi ].
  - (* reading: 0x176f4 *)
    assert (Hrd : g_mode g = GZ_READ) by (apply negb_false_iff, Z.eqb_eq in K11; exact K11).
    destruct (Hapi g eq_refl) as (Hsrc & _ & Her). destruct (Her Hrd) as (Ehow & _).
    destruct (HF4 Hrd) as (_ & Ehw & _ & _).
    assert (Ehc : (g_how g =? COPY) = false) by (destruct Ehow as [E|(E & _)]; rewrite E; reflexivity).
    assert (Hhi' : in_int how) by (rewrite Ehw; exact (sk_how_int g Hgok)).
    zstep. rewrite sx32_wz by exact Hhi'. zstep. zstep. if_cases K13.
    all: rewrite sk_eqb_int in K13 by (first [exact Hhi' | (split; vm_compute; first [reflexivity | discriminate])]).
    2: { exfalso. apply negb_false_iff, Z.eqb_eq in K13. rewrite Ehw in K13. rewrite K13 in Ehc. discriminate Ehc. }
    (* 0x17774: forward or back (x.pos is already in a2) *)
    zstep. if_cases K14.
    all: rewrite sk_lts in K14 by assumption.
    2: { (* backward: rewind first (0x1777c, a call), then drain from x.pos 0 *)
      apply negb_false_iff, Z.ltb_lt in K14.
      assert (Hrz : gz_room (Some g) 0)
        by (intros g0 E; injection E as <-; pose proof (Hroom g eq_refl) as Hr; clear - Hr; lia).
      assert (Hlo2 : lo <= bv_unsigned (wz (bv_unsigned sp + -32)) - stack_of FGzrewind)
        by (rewrite Hs32; clear - Hlo Hstk_rw; lia).
      zstep. zstep.
      apply evt_done. ileave.
      apply (skm_rb g off whence pos0 Hnrw Herr3 Hwh3 Ep0 E1 E2 E3); [exact Hrd| exact Ehc| exact K14|].
      pose proof (Hrw (Some g) (addr (g_self g)) Hrz Hapi) as HR.
      unfold gz_contract, call_contract in HR. cbn [gzio_pc] in HR.
      eapply implM_mono.
      { apply (implM_bind_ret_inv (gzrewind_st gops g)
                 (fun x => match x with (g', r) => gret gops (Some g', r) end) (fun a => (Some (fst a), snd a))).
        - intros [g' r] s'. rewrite gret_mret. reflexivity.
        - rewrite <- gbind_mbind.
          eapply HR; [ exact Henv1 | split; [exact Hf1| reflexivity] | exact Hlo2 | exact Hsp32 | exact Hfc ]. }
      intros [g' r] s' ms' Hpost. cbv beta iota in Hpost.
      destruct Hpost as (y0 & y1 & y2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y3 & y4 & y5 & y6 & F2 & fc2 & m2 &
                         Ems & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR2).
      subst ms'.
      destruct HR2 as [[[Hb0 Hf2] [Hrng2 [Hstep2 Hapi2]]] Hshape].
      cbn [fst snd] in Hb0, Hf2, Hrng2, Hstep2, Hapi2, Hshape. subst b0.
      pose proof (proj2 Hstep2 g g' eq_refl eq_refl) as (Emd2 & Efd2 & Hu2 & Hl2).
      pose proof (Lmi _ _ _ _ _ _ _ Henv2) as Hmi2.
      pose proof (sk_fr_carry _ _ _ _ _ _ _ _ Hfr2 FR ltac:(rewrite Hs32; clear - Hlo0; lia)) as FR2.
      assert (Hfr12 : frame c s s' m m2 sp [])
        by exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 (Lmono _ _ _ _ _ sp _ [] [] Hfr2 ltac:(rewrite Hs32; clear - Hlo0; lia)
                                                  (fun x H => H))).
      replace (ret_pc (wz 97236)) with (wz 97236) by (apply bv_eq; vm_compute; reflexivity).
      destruct (Z.eqb_spec r (-1)) as [Er|Er].
      - (* the rewind failed: -1 *)
        subst r. apply skm_rb_k_fail; [reflexivity|].
        zstep. zstep. if_cases K15.
        all: rewrite sk_eqb_m1 in K15 by (clear; lia).
        2: { exfalso. cbn in K15. discriminate K15. }
        eapply (sk_exit _ (wz (-1)) _ (Some g', -1)); [left; split; reflexivity| exact Henv| exact Henv2| exact Hfr12| exact FR2| | exact Hfc2| exact Hlo32].
        split; [split; [rewrite gzw_wz; reflexivity| exact Hf2]|]. split; [split; vm_compute; first [reflexivity| discriminate]|].
        split; [exact (sk_step_mono _ _ 0 (Z.max off 0) Hstep2 ltac:(clear; lia))| exact Hapi2].
      - (* rewound: x.pos 0, the target ahead *)
        apply skm_rb_k_rd; [apply Z.eqb_neq; exact Er| rewrite Emd2; exact Hrd|].
        destruct (Hshape Er g' eq_refl) as [Ep2 Esk2].
        assert (Hrd2 : g_mode g' = GZ_READ) by (rewrite Emd2; exact Hrd).
        pose proof Hf2 as Hf2'. destruct Hf2' as [[Hfile2 Hrel2] Hok2]. destruct (Hok2 g' eq_refl) as [Hgok2 _].
        destruct Hrel2 as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 & past2 & rst2 &
                           ao2 & r0 & r1 & r2 & r3 & Hh2 & Hz2 & Hfd2 & Hm2 & Hzz2 & Hd2 & Hr2').
        pose proof Hh2 as Hh2u. unfold gz_head in Hh2u.
        assert (Hhv2 : 0 <= x_have (g_x g')) by (clear - Hgok2; unfold gz_ok in Hgok2; lia).
        assert (Hmi2' : in_int (g_mode g')) by exact (sk_mode_int g' Hgok2).
        zstep. zstep. if_cases K15.
        all: rewrite sk_eqb_m1 in K15 by exact Hrng2.
        { exfalso. apply Z.eqb_eq in K15. exact (Er K15). }
        zstep. zstep. do 4 zstep. utrc KT ltac:(clear - KT Ep2 Hpr2 Hr2).
        zstep. rewrite sx32_wz by exact Hmi2'. zstep. zstep. zstep. if_cases K16.
        all: rewrite sk_eqb_int in K16 by (first [exact Hmi2' | (split; vm_compute; first [reflexivity | discriminate])]).
        1: { exfalso. apply negb_true_iff, Z.eqb_neq in K16. exact (K16 Hrd2). }
        clear Hh2u.
          eapply (sk_drain g' (pos0 + off - x_pos (g_x g')) (pos0 + off) s' m2 nxt2 inp2 outp2 start2 skip2 ni2 no2 ti2 to2
                  how2 eof2 past2 rst2 ao2 r0 r1 r2 r3);
          [ exact (eq_sym Hfile2)| exact Hrd2| rewrite Ep2; clear - Hr2 Hpr2; lia| exact Hgok2| exact Hapi2| clear; lia| exact Hpr2
          | exact Hz2| exact Hh2| exact Hfd2| exact Hm2| exact Hzz2| exact Hd2| exact Hr2'
          | exact (proj1 (Hapi2 g' eq_refl))| exact Henv2| exact Hfr12| exact FR2| exact Hmi2| exact Hfc2
          | apply sk_ok_dr; [exact Hgok2| exact Hapi2| exact Hrd2| rewrite Ep2; clear - Hr2 Hpr2; lia
                            | rewrite Ep2; clear - Hpm; lia]
          | apply sk_step_dr; [exact Emd2| exact Efd2| rewrite Ep2; clear - Hr2; lia| rewrite Ep2; clear - Hpu; lia
                              | rewrite Ep2; clear; lia| exact Hhv2]
          | apply sk_api14, sk_dr_api; [exact Hapi2| exact Hrd2| rewrite Ep2; clear - Hr2; lia| exact Hhv2] ]. }
    + (* forward: drain, the rest becomes skip *)
      apply negb_true_iff, Z.ltb_ge in K14.
      zstep.
      zstep.
      Time zstep.
      Time zstep.
      utrc KT ltac:(clear - KT Hxp Hpm K14 Hlow Hr2; unfold POS_MAX in *).
      zstep. rewrite sx32_wz by exact (sk_mode_int g Hgok). zstep. zstep. zstep. if_cases K17.
      all: rewrite sk_eqb_int in K17
             by (first [exact (sk_mode_int g Hgok) | (split; vm_compute; first [reflexivity | discriminate])]).
      all: try (exfalso; rewrite Hrd in K17; vm_compute in K17; discriminate K17).
      apply evt_done. ileave. apply (skm_rf g off whence pos0 Hnrw Herr3 Hwh3 Ep0 E1 E2 E3);
        [exact Hrd| exact Ehc| exact K14|].
      try rewrite sk_sub_mod.

      eapply (sk_drain g (pos0 + off - x_pos (g_x g)) (pos0 + off) s m1 nxt inp outp start skip ni no ti to how eof past
                rst ao pad0 pad1 p1 p2);
        [ reflexivity| exact Hrd| clear - K14 Hpm Hlow; unfold POS_MAX in *; lia| exact Hgok| exact Hapi| clear; lia| exact Hpr2| exact Hzs| exact Hhead
        | exact Hfields| exact Hmem| exact Hz| exact Hdisj| exact Hrng| exact Hsrc| exact Henv1| exact Hfr1
        | exact FR| exact Hmi| exact Hfc
        | apply sk_ok_dr; [exact Hgok| exact Hapi| exact Hrd| clear - K14 Hpm Hlow; unfold POS_MAX in *; lia| clear - K14 Hpm Hxp; lia]
        | apply sk_step_dr; [reflexivity| reflexivity| clear - K14; lia| clear - Hpu; lia| clear; lia| exact Hhv]
        | apply sk_api14, sk_dr_api; [exact Hapi| exact Hrd| clear - K14; lia| exact Hhv] ].
Qed.


(** 0x17aec: pos0 in a2 and both range tests passed: pos = pos0 + offset into s1 (UBSan checks its overflow), then
    x.pos into a1 and PR #1361's x.pos test.  From a negative x.pos it never refuses under the contract's bounds,
    so both of its arms reach [sk_mode]. *)
Lemma sk_go : forall (pos0 : Z) (s1x a3x a5x a6y : word),
  (if whence =? SEEK_SET then 0 else x_pos (g_x g) + (if negb (g_past g =? 0) then 0 else g_skip g)) = pos0 ->
  - pos0 <= off -> pos0 <= Z.max 0 (gz_used g) -> pos0 + off <= POS_MAX ->
  mem_inv usegs m1 -> stk usegs m1 lo (bv_unsigned sp + -32) ->
  rw_cells usegs m1 (bv_unsigned sp + -32) [CB 8 (firstn 8 junk); C8 s1; C8 s0; C8 ra] ->
  rw_cells usegs m1 (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  rw_cells usegs m1 (addr (g_self g))
    (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g)))
             (g_size g) (g_want g) inp outp (g_direct g) how start eof past
             (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g) (pad0_14 g pad0) pad1) ->
  evt usegs (fun ms' => ITree.impl usegs (Nodes.at_node usegs) (gzseek64 gops (Some g) off whence s) (ITree.epost Q) ms')
    (MS (mkR ra (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0 s1x (wz (addr (g_self g))) (gzw off) (wz pos0) a3x
             (wz (g_mode g)) a5x a6y a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x17b18) fc None m1 (seg_rom usegs)).
Proof.
  intros pos0 s1x a3x a5x a6y Ep0 Hr2 Hpu Hpm Hmi Hst FR Hzs Hhead.
  assert (Hxp : - POS_MAX <= x_pos (g_x g) <= POS_MAX) by (clear - Hgok; unfold gz_ok in Hgok; tauto).
  assert (Hxp' : - 2 ^ 63 <= x_pos (g_x g) < 2 ^ 63) by (clear - Hxp; unfold POS_MAX in *; lia).
  assert (Hpr2 : - 2 ^ 63 <= pos0 + off < 2 ^ 63) by (clear - Hr2 Hpm; unfold POS_MAX in *; lia).
  assert (Hp0 : - 2 ^ 62 <= pos0 <= 2 ^ 62)
    by (pose proof (Hroom g eq_refl) as Hrm; clear - Hr2 Hpm Habs Hpu Hrm; unfold gz_used in Hpu; unfold POS_MAX in *; lia).
  assert (Hoff : - 2 ^ 62 <= off <= 2 ^ 62) by (clear - Habs; unfold POS_MAX in *; lia).
  clear Habs Herr2 Hwh2.
  pose proof Hhead as Hhd. unfold gz_head in Hhd.
  do 4 zstep. utrc KT ltac:(clear - KT Hp0 Hoff Hpr2).
  try rewrite sk_add_norm4.
  rewrite (sk_add_norm5 pos0 off).
  zstep. zstep. zstep. if_cases K0. clear Hhd.
  all: rewrite sk_lts0 in K0 by exact Hxp'.
  - (* x.pos >= 0 *)
    eapply sk_mode; eassumption.
  - (* x.pos < 0: pos - x.pos must fit in z_off64_t; it does *)
    apply negb_false_iff, Z.ltb_lt in K0.
    zstep. zstep. zstep. if_cases K00.
    all: rewrite ?gzw_wz, ?sk_add_ul, ?sk_add_ur, ?sk_add_ml, ?sk_sub_mod in K00.
    all: first [rewrite sk_lts in K00 by (clear - Hxp' Hpr2 K0 Hlow; unfold POS_MAX in *; lia)
               | let T := type of K00 in idtac "K00X" T; fail].
    + exfalso. apply Z.ltb_lt in K00. clear - K00 Hpm Hlow. unfold POS_MAX in *. lia.
    + eapply sk_mode; eassumption.
Qed.

(** 0x17ad4: pos0 in a2; the negation test (-pos0 must not overflow) and the before-start test (-1 through the
    epilogue at 0x17abc), then [sk_go]. *)
Lemma sk_range0 : forall (pos0 : Z) (s1x a3x a5x a6y : word),
  (if whence =? SEEK_SET then 0 else x_pos (g_x g) + (if negb (g_past g =? 0) then 0 else g_skip g)) = pos0 ->
  - POS_MAX < pos0 -> pos0 <= Z.max 0 (gz_used g) -> pos0 + Z.max off 0 <= POS_MAX ->
  mem_inv usegs m1 -> stk usegs m1 lo (bv_unsigned sp + -32) ->
  rw_cells usegs m1 (bv_unsigned sp + -32) [CB 8 (firstn 8 junk); C8 s1; C8 s0; C8 ra] ->
  rw_cells usegs m1 (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  rw_cells usegs m1 (addr (g_self g))
    (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g)))
             (g_size g) (g_want g) inp outp (g_direct g) how start eof past
             (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g) (pad0_14 g pad0) pad1) ->
  evt usegs (fun ms' => ITree.impl usegs (Nodes.at_node usegs) (gzseek64 gops (Some g) off whence s) (ITree.epost Q) ms')
    (MS (mkR ra (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0 s1x (wz (addr (g_self g))) (gzw off) (wz pos0) a3x
             (wz (g_mode g)) a5x a6y a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x17b00) fc None m1 (seg_rom usegs)).
Proof.
  intros pos0 s1x a3x a5x a6y Ep0 Hpl Hpu Hroom0 Hmi Hst FR Hzs Hhead.
  pose proof (Hstk_nn FGzrewind) as Hsr.
  assert (Hp : - 2 ^ 63 <= pos0 < 2 ^ 63) by (clear - Hpl Hroom0; unfold POS_MAX in *; lia).
  assert (Hoff : - 2 ^ 63 <= off < 2 ^ 63) by (clear - Habs; unfold POS_MAX in *; lia).
  pose proof sk_go as SKGO.
  clear Habs Herr2 Hwh2.
  do 4 zstep. utrc KT ltac:(clear - KT Hp Hpl; unfold POS_MAX in *).
  zstep. zstep. if_cases K10.
  all: rewrite ?sk_sub_mod, ?gzw_wz, sk_lts in K10 by (first [assumption | clear - Hp Hpl; unfold POS_MAX in *; lia]).
  + (* before the start: -1 *)
    apply Z.ltb_lt in K10.
    apply evt_done. ileave. apply (skm_range g off whence pos0 Hnrw Herr3 Hwh3 Ep0).
    { right. apply Z.ltb_lt. clear - K10; lia. }
    eapply (sk_exit _ (wz (-1)) _ (Some g, -1)); [left; split; reflexivity| exact Henv| exact Henv1| exact Hfr1| exact FR| | exact Hfc
                                    | clear - Hlo Hstk_rw Hsr; lia].
    split; [split; [rewrite gzw_wz; reflexivity| exact Hf1]|].
    split; [split; vm_compute; first [reflexivity| discriminate]|].
    split; [apply gz_step_same; apply Z.le_max_r| exact Hapi].
  + apply Z.ltb_ge in K10.
    eapply (SKGO pos0);
      [ exact Ep0| clear - K10; lia| exact Hpu| clear - Hroom0; lia
      | exact Hmi| exact Hst| exact FR| exact Hzs| exact Hhead ].
Qed.

(** 0x17aa8: pos0 in a2 (the SEEK_CUR path); PR #1361's overflow test, run only for pos0 > 0. *)
Lemma sk_cur : forall (pos0 : Z) (s1x a3x a5x a6y : word),
  (if whence =? SEEK_SET then 0 else x_pos (g_x g) + (if negb (g_past g =? 0) then 0 else g_skip g)) = pos0 ->
  - POS_MAX < pos0 -> pos0 <= Z.max 0 (gz_used g) -> pos0 + Z.max off 0 <= POS_MAX ->
  mem_inv usegs m1 -> stk usegs m1 lo (bv_unsigned sp + -32) ->
  rw_cells usegs m1 (bv_unsigned sp + -32) [CB 8 (firstn 8 junk); C8 s1; C8 s0; C8 ra] ->
  rw_cells usegs m1 (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  rw_cells usegs m1 (addr (g_self g))
    (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g)))
             (g_size g) (g_want g) inp outp (g_direct g) how start eof past
             (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g) (pad0_14 g pad0) pad1) ->
  evt usegs (fun ms' => ITree.impl usegs (Nodes.at_node usegs) (gzseek64 gops (Some g) off whence s) (ITree.epost Q) ms')
    (MS (mkR ra (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0 s1x (wz (addr (g_self g))) (gzw off) (wz pos0) a3x
             (wz (g_mode g)) a5x a6y a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x17ad4) fc None m1 (seg_rom usegs)).
Proof.
  intros pos0 s1x a3x a5x a6y Ep0 Hpl Hpu Hroom0 Hmi Hst FR Hzs Hhead.
  pose proof (Hstk_nn FGzrewind) as Hsr.
  assert (Hp : - 2 ^ 63 <= pos0 < 2 ^ 63) by (clear - Hpl Hroom0; unfold POS_MAX in *; lia).
  assert (Hoff : - 2 ^ 63 <= off < 2 ^ 63) by (clear - Habs; unfold POS_MAX in *; lia).
  pose proof sk_range0 as SKR0.
  clear Habs Herr2 Hwh2.
  zstep. if_cases K9.
  all: rewrite ?gzw_wz, sk_lts in K9 by (first [assumption | lia]).
  - eapply SKR0; try eassumption. 
  - assert (Hp64 : 0 <= pos0 < 2 ^ 64) by first [ slim; lia | lia ]. (* the range of pos0, once *) zstep. zstep. zstep. zstep. if_cases K10.
    all: rewrite ?sk_sub_mod, ?gzw_wz in K10.
    all: try rewrite sk_lts in K10 by (first [assumption | clear - Hp Hpl; unfold POS_MAX in *; lia]).
    + eapply SKR0; try eassumption.
    + (* pos0 > 0 and the offset past GZ_OFF_MAX - pos0: -1 *)
      apply evt_done. ileave. apply (skm_range g off whence pos0 Hnrw Herr3 Hwh3 Ep0).
      { left.
        rewrite negb_false_iff in K9, K10. apply Z.ltb_lt in K9.
        rewrite sk_lts in K10 by (clear - Hp Hoff K9; unfold POS_MAX in *; lia). apply Z.ltb_lt in K10.
        apply andb_true_iff; split; [apply Z.ltb_lt| rewrite Z.gtb_ltb; apply Z.ltb_lt]; unfold GZ_OFF_MAX; lia. }
      eapply (sk_exit _ (wz (-1)) _ (Some g, -1)); [left; split; reflexivity| exact Henv| exact Henv1| exact Hfr1| exact FR| | exact Hfc
                                      | clear - Hlo Hstk_rw Hsr; lia].
      split; [split; [rewrite gzw_wz; reflexivity| exact Hf1]|].
      split; [split; vm_compute; first [reflexivity| discriminate]|].
      split; [apply gz_step_same; apply Z.le_max_r| exact Hapi].
Qed.

(** 0x17a70: a5 = 1 (whence is 0 or 1 here); SEEK_SET (whence 0) goes to the tests at 0x17ad4 with pos0 = 0,
    SEEK_CUR reads x.pos and the pending skip (counted unless past) into a2 first. *)
Lemma sk_main :
  mem_inv usegs m1 -> stk usegs m1 lo (bv_unsigned sp + -32) ->
  rw_cells usegs m1 (bv_unsigned sp + -32) [CB 8 (firstn 8 junk); C8 s1; C8 s0; C8 ra] ->
  rw_cells usegs m1 (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  rw_cells usegs m1 (addr (g_self g))
    (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g)))
             (g_size g) (g_want g) inp outp (g_direct g) how start eof past
             (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g) (pad0_14 g pad0) pad1) ->
  evt usegs (fun ms' => ITree.impl usegs (Nodes.at_node usegs) (gzseek64 gops (Some g) off whence s) (ITree.epost Q) ms')
    (MS (mkR ra (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0 s1 (wz (addr (g_self g))) (gzw off) (gzw whence)
             (wz (-1)) (wz (g_mode g)) (wz 1) a6x a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x17a9c) fc None m1 (seg_rom usegs)).
Proof.
  intros Hmi Hst FR Hzs Hhead.
  pose proof Hlaws as (Lmi & Lstk & Lssep & _ & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & _).
  pose proof Hgok as Hgok'. gz_ok_parts Hgok'.
  pose proof (Hstk_nn FGzrewind) as Hsr.
  pose proof Hfields as (_ & _ & _ & HF4 & HF5 & HF6 & _).
  assert (Epast : past = g_past g) by (destruct Hmd as [E|E]; [apply HF5; rewrite E; unfold GZ_WRITE, GZ_READ; lia
                                                            | apply HF4; exact E]).
  clear HF4 HF5.
  assert (Hwu : bv_unsigned (gzw whence) = whence mod 2 ^ 64) by (rewrite gzw_wz, unsigned_lit_wrap; reflexivity).
  zstep. brf K7.
  - (* SEEK_SET: pos0 = 0 *)
    assert (Ew : whence = SEEK_SET)
      by (unfold SEEK_SET, SEEK_CUR in *; destruct Hwh2 as [E|E]; [exact E| subst whence; cbn in K7; lia]).
    clear K7.
    pose proof sk_range0 as SKR0.
    subst whence. rewrite (gzw_wz SEEK_SET).
    eapply (SKR0 0);
      [ reflexivity| unfold POS_MAX; lia| clear; lia| clear - Habs; lia
      | exact Hmi| exact Hst| exact FR| exact Hzs| exact Hhead ].
  - (* SEEK_CUR: pos0 = x.pos plus skip unless past *)
    assert (Ew : whence = SEEK_CUR)
      by (unfold SEEK_SET, SEEK_CUR in *; destruct Hwh2 as [E|E]; [subst whence; cbn in K7; first [ clear - K7; lia | lia ]| exact E]).
    clear K7.
    assert (Hpi : in_int (g_past g)) by (clear - Hgok; unfold gz_ok in Hgok; tauto).
    assert (Hski : 0 <= g_skip g < 2 ^ 63) by (clear - Hgok; unfold gz_ok in Hgok; tauto).
    assert (Hru : x_pos (g_x g) + g_skip g + Z.max off 0 <= POS_MAX)
      by (exact (gz_room_ok g (Z.max off 0) Hgok Hroom)).
    assert (Hxr : - 2 ^ 62 <= x_pos (g_x g) <= 2 ^ 62)
      by (clear - Hgok; pose proof Hgok as (_ & _ & H3 & _); unfold POS_MAX in H3; exact H3).
    pose proof (gz_used_ok g Hgok) as Eu.
    pose proof Hhead as Hhd. unfold gz_head in Hhd. rewrite Epast, HF6 in Hhd.
    zstep. rewrite sx32_wz by exact Hpi. zstep. zstep. if_cases K8.
    all: rewrite sk_eqb_int in K8 by (first [exact Hpi | (split; vm_compute; first [reflexivity | discriminate])]).
    + (* past = 0: skip counts *)
      apply Z.eqb_eq in K8.
      assert (Ep0 : (if whence =? SEEK_SET then 0 else x_pos (g_x g) + (if negb (g_past g =? 0) then 0 else g_skip g))
                    = x_pos (g_x g) + g_skip g) by (rewrite Ew, K8; cbn [Z.eqb SEEK_SET SEEK_CUR negb]; lia).
      do 5 zstep. utrc KT ltac:(clear - KT Hxr Hski Hru; unfold POS_MAX in *). clear Hhd.
      eapply (sk_cur (x_pos (g_x g) + g_skip g));
        [ exact Ep0| clear - Hski Hlow; lia| rewrite Eu; clear; lia| clear - Hru; lia
        | exact Hmi| exact Hst| exact FR| exact Hzs| exact Hhead ].
    + (* past <> 0: skip does not count *)
      assert (Ep0 : (if whence =? SEEK_SET then 0 else x_pos (g_x g) + (if negb (g_past g =? 0) then 0 else g_skip g))
                    = x_pos (g_x g) + 0) by (rewrite Ew, K8; cbn [Z.eqb SEEK_SET SEEK_CUR negb]; lia).
      do 4 zstep. brf K9.
      2: { exfalso; revert K9; rewrite ?Z.ltb_irrefl; cbn; intros K9;
           first [ (apply K9; reflexivity) | discriminate | sk_lia | congruence
                 | (let T := type of K9 in fail 1 "K9DBG" T) ]. }
      clear Hhd.
      eapply (sk_cur (x_pos (g_x g)));
        [ rewrite Ep0; lia| clear - Hlow; lia| rewrite Eu; clear - Hski; lia| clear - Hru Hski; lia
        | exact Hmi| exact Hst| exact FR| exact Hzs| exact Hhead ].
Qed.

End Main.

Theorem gzseek64_ok :
  gzseek64_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame.
Proof using Hstk_nn Hstk_rw Hrw Hzri Hzrd Hlaws client Halign gbind_mbind gret_mret.
  unfold gzseek64_stmt, gzseek_at_stmt, gz_contract, call_contract.
  intros f file off whence Habs Hwh Hroom Hapi Hlowf.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv [[Hf Ha0] [Ha1 Ha2]] Hlo Hsp Hfc.
  subst a0 a1 a2.
  pose proof Hlaws as (Lmi & Lstk & Lssep & _ & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & _).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  assert (Hlo0 : 0 <= lo) by (destruct Hst as (? & _); lia).
  pose proof (Hstk_nn FGzrewind) as Hsr.
  unfold gzio_pc_u.
  assert (Hs32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply ge_sp_minus; lia).
  assert (Hsp32 : bv_unsigned (wz (bv_unsigned sp + -32)) mod 16 = 0)
    by (rewrite Hs32; replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia;
        rewrite Z.mod_add by lia; exact Hsp).
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  carve_frame 32%nat Hst.
  apply (rw_cells_split_CB usegs _ _ [] 32 junk [] [8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  pose proof (keep_intro _ Hf) as Kf0. clear Hf.
  unfold implM. apply impl_from_evt.
  (* the frame (ra, s0, s1, s2), the offset to s0, -1 to a1 *)
  do 4 zstep.
  lazymatch goal with Hm : mem_inv usegs ?m1, MU : munch _ ?m0 ?m1, WM : wmono usegs ?m0 ?m1 |- _ =>
    pose proof (Lpush c s m m1 (owned f) sp (wz (bv_unsigned sp + -32)) tp lo Henv ltac:(rewrite Hs32; lia)
                  ltac:(eapply munch_weaken; [|exact MU]; intros x [Hx _]; cbn [outside]; split; [exact Hx| exact I])
                  WM Hm) as Henv1;
    pose proof (Lloc c s m m1 sp [] lo MU WM ltac:(do 3 eexists; split; [eassumption| lia])) as Hfr1;
    pose proof (sk_stk_keeps c s m m1 (owned f) sp tp lo Henv MU WM) as Kt1;
    clear MU WM; rename m1 into m1'
  end.
  unfold keep in Kf0.
  destruct f as [g|].
  2: { (* NULL: -1 *)
    destruct Kf0 as [Hfile _]. cbn in Hfile. subst file.
    zstep. zstep. if_lit.
    apply evt_done. ileave. unfold gzseek64. apply implM_gret.
    eapply (sk_exit _ (wz (-1)) _ (None, -1)); [left; split; reflexivity| exact Henv| exact Henv1| exact Hfr1| exact FR| | exact Hfc | lia].
    split; [split; [rewrite gzw_wz; reflexivity| exact I]|]. split; [cbn; lia|].
    split; [apply gz_step_same; lia| intros g E; discriminate E]. }
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m1' _ g Kf0
                (proj1 (Hapi g eq_refl)) Kt1) as Hf1.
  pose proof Hf1 as Hf1'. destruct Hf1' as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  unfold GZ_STATE_SIZE in Hhi. pose proof Hgok as Hgok'. gz_ok_parts Hgok'.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold gz_head in Hhead. unfold zs_head, GZ_OFF_STRM in Hzs. subst file.
  pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Henv) as Hal.
  zstep. zstep. br K.
  zstep. zstep. ubr KA.
  zstep. rewrite sx32_wz by lia. zstep. zstep. zstep. brf K2.
  2: zstep; zstep; zstep; brf K3.
  2: { (* neither reading nor writing: -1 *)
    assert (Hnrw : not_rw g = true)
      by (unfold not_rw;
          replace (g_mode g =? GZ_READ) with false by (symmetry; apply Z.eqb_neq; intros E; apply K3; rewrite E; reflexivity);
          replace (g_mode g =? GZ_WRITE) with false by (symmetry; apply Z.eqb_neq; intros E; apply K2; rewrite E; reflexivity);
          reflexivity).
    apply evt_done. ileave. unfold gzseek64. rewrite Hnrw. apply implM_gret.
    eapply (sk_exit _ (wz (-1)) _ (Some g, -1)); [left; split; reflexivity| exact Henv| exact Henv1| exact Hfr1| exact FR| | exact Hfc| lia].
    split; [split; [rewrite gzw_wz; reflexivity| exact Hf1]|]. split; [cbn; lia|].
    split; [apply gz_step_same; lia| exact Hapi]. }
  all: assert (Hmd : g_mode g = GZ_WRITE \/ g_mode g = GZ_READ)
         by (first [left; apply mod64_int_eq_l in K2; [exact K2| lia| lia]
                   | right; apply mod64_int_eq_l in K3; [exact K3| lia| lia]]).
  all: try clear K3; clear K2.
  all: assert (Hnrw : not_rw g = false)
         by (unfold not_rw; destruct Hmd as [E|E]; rewrite E; reflexivity).
  (* the error *)
  all: zstep; rewrite sx32_wz by lia; zstep; brf K4.
  2,4: zstep; zstep; brf K5.
  (* a fatal error: -1 *)
  all: lazymatch goal with
       | |- evt _ _ (MS _ _ (Z_to_bv 64 0x17ae8) _ _ _ _) =>
           assert (Hfat : negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)) = true)
             by (apply negb_true_iff, orb_false_iff; split; apply Z.eqb_neq; intros E;
                 [apply K4| apply K5]; rewrite E; reflexivity);
           apply evt_done; ileave; unfold gzseek64; rewrite Hnrw, Hfat; apply implM_gret;
           eapply (sk_exit _ (wz (-1)) _ (Some g, -1));
             [left; split; reflexivity| exact Henv| exact Henv1| exact Hfr1| exact FR| | exact Hfc| lia];
           split; [split; [rewrite gzw_wz; reflexivity| exact Hf1]|]; split; [cbn; lia|];
           split; [apply gz_step_same; lia| exact Hapi]
       | _ => idtac
       end.
  all: assert (Herr2 : g_err g = Z_OK \/ g_err g = Z_BUF_ERROR)
         by (first [left; apply (mod64_inj (g_err g) Z_OK); [lia| unfold Z_OK; lia| assumption]
                   | right; apply (mod64_inj (g_err g) Z_BUF_ERROR); [lia| unfold Z_BUF_ERROR; lia| assumption]]).
  all: try clear K5; clear K4.
  all: assert (Herr3 : negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)) = false)
         by (destruct Herr2 as [E|E]; rewrite E; reflexivity).
  (* 0x1789c: whence *)
  all: assert (Hwu : bv_unsigned (gzw whence) = whence mod 2 ^ 64) by (rewrite gzw_wz, unsigned_lit_wrap; reflexivity).
  all: zstep; zstep; brf K6.
  (* a whence other than SEEK_SET / SEEK_CUR: -1 *)
  all: lazymatch goal with
       | |- evt _ _ (MS _ _ (Z_to_bv 64 0x17ae8) _ _ _ _) =>
           assert (Hbw : negb ((whence =? SEEK_SET) || (whence =? SEEK_CUR)) = true)
             by (apply negb_true_iff, orb_false_iff; unfold SEEK_SET, SEEK_CUR, in_int in *;
                 rewrite Hwu in K6; split; apply Z.eqb_neq; intros E; subst whence; cbn in K6; sk_lia);
           apply evt_done; ileave; unfold gzseek64; rewrite Hnrw, Herr3, Hbw; apply implM_gret;
           eapply (sk_exit _ (wz (-1)) _ (Some g, -1));
             [left; split; reflexivity| exact Henv| exact Henv1| exact Hfr1| exact FR| | exact Hfc| sk_lia];
           split; [split; [rewrite gzw_wz; reflexivity| exact Hf1]|]; split; [cbn; sk_lia|];
           split; [apply gz_step_same; sk_lia| exact Hapi]
       | _ => idtac
       end.
  all: assert (Hwh2 : whence = SEEK_SET \/ whence = SEEK_CUR)
         by (unfold SEEK_SET, SEEK_CUR, in_int in *; rewrite Hwu in K6;
             destruct (Z_lt_le_dec whence 0) as [Hn|Hp];
             [ replace (whence mod 2 ^ 64) with (whence + 2 ^ 64) in K6
                 by (first [apply (Z.mod_unique _ _ (-1)); lia | symmetry; apply (Z.mod_unique _ _ (-1)); lia]); lia
             | rewrite Z.mod_small in K6 by lia; lia ]).
  all: clear K6.
  all: assert (Hwh3 : negb ((whence =? SEEK_SET) || (whence =? SEEK_CUR)) = false)
         by (destruct Hwh2 as [E|E]; rewrite E; reflexivity).
  all: pose proof (Hlowf g eq_refl) as Hlow.
  all: (eapply sk_main; eassumption).
Qed.

(** gzseek (0x17b84) is [j gzseek64]. *)
Theorem gzseek_ok : stack_of FGzseek64 <= stack_of FGzseek ->
  gzseek_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame.
Proof using Hstk_nn Hstk_rw Hrw Hzri Hzrd Hlaws client Halign gbind_mbind gret_mret.
  intros Hst. unfold gzseek_stmt, gzseek_at_stmt, gz_contract, call_contract.
  intros f file off whence Habs Hwh Hroom Hapi Hlowf.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  pose proof (gzseek64_ok f file off whence Habs Hwh Hroom Hapi Hlowf) as H.
  unfold gz_contract, call_contract in H. cbn [gzio_pc_u] in H |- *.
  unfold implM. apply impl_from_evt. zstep. apply evt_done.
  exact (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m c s lo Henv Hpre ltac:(lia) Hsp Hfc).
Qed.

End GzSeek.
