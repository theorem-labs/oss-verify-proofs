(*                      (                 helper, owner          ; writer by         's hand-back via            
            ;                          ): D17b/DUAU/Tr2/AsanW/F_afree_tail.v = relabel_au r13 (                 , TOOLS
           ): relabel of DUA F_afree_tail edition 2          (published, not yet placed; speed only): the PUBLISHED DUA r2 text                                                                               md5                                   Paths D17b.DUA.Tr2 -> D17b.DUAU.Tr2,
   AddrA -> AddrAU by name; no statement change beyond paths / names. REVIEW decisions: REVIEW-SIZE: AddrAU.img_hi * k (k = 0 or 1) is an ADDRESS (the image bound chosen by k), not a size, kept; REVIEW-HEX: 0x10007fff8000, the ASan runtime layout constant (the HighMem / HighShadow start, as the DUA header says; the same runtime on AU), a value, kept (8 lines); REVIEW-GOT: each .got slot name encodes the symbol it holds, the same symbol on ASan and AU (        's           over       AddrA / AddrAU: SAME), kept (2 lines); REVIEW-ASANADDR (4) / REVIEW-DEC (5): fixed, see below.
   TWO LITERAL FIXES, proof only: (a) the four ITb asserts `.. \/         <= t` (closed by unfolding AIMG_HI) spelled the ASan
   img_hi          as a decimal, which a relabel keeps; AU's AIMG_HI is AddrAU.img_hi =         , so they read
   `AddrAU.img_hi <= t`; (b) the AIMG_LO literal 65536 -> AddrAU.img_lo in those asserts and in the Local lemma iclr_int's
   statement (an only-parsing notation for the same        : the statement term is unchanged).
   The source text's own header follows. *)
(*                         (                             , in bundle               ,                     ): the r2 port of
          's                           to                                    Source:        's text through                   
   (every stored-replay line dropped UNREAD, 8 lines) and relabel_a1 / repath_a1; the statements and definitions are kept with
   their names. Every proof of the base was a replay record, so EVERY LEMMA HERE IS PROVED FROM SCRATCH over the r2 ASan pin's
   code (StepF walks; the callee specs F_aput.putA_spec, F_apoison.poison_shadow_spec, F_aenqueue.enqueue_append_spec /
   enqueue_new_spec, F_adrain.drain_norecycle_spec); no replay text was read or used.     donor (           /            ):
                                                                   md5                                  (replay 0 by grep -c;
   statements =        's, 50 sentences), consulted for tactic text only (the shape-directed closer of Enqueue's full-batch
   premise, explicit callee arguments); every proof rebuilt from zero on r2.
   r2 facts (symbol + offset only):
   - Quarantine::Put keeps the 11-15 shape: putA_spec runs it to + 0x188; then PoisonShadow(hm + 16, rup n 8, 253), the
     cache's Enqueue at + 0x1a0, the size test at + 0x1a4 (Drain at + 0xd8 when over Q_CACHE), the epilogue + 0xdc .. + 0x100;
   - the .got cell holding &asan_flags_dont_use_directly is Put's own r2 alias slot (the one F_aput's putA_spec names);
   - the two local band lemmas iclr_int / ablk_int name the image's top by AddrAU.img_hi (11-15: its literal).
   New in r2 (no 11-15 name): dk_wlast (the tail's last write window), rest_postA and put_tail_restA (the walk from Put + 0x1a4
   to the return, cut out of put_tail_spec, which runs the head and this once per case of the drain / full flags).
   Speed (    ):              's helper text (                                                  ; its handoff          over
   my         ) is adopted: dj1 by the goal's variables, post_call_k / callx_sp_k with per-fact carries in the append branch,
   the one-lia stack case, clsP's Q_* route.
   Edition 2 (SUPERSEDES         , statements unchanged; clears its SLOW rows):              's EkNew carries (handoff
   43a96c00 over 8dd190a1,                                                         callx_sp_k / post_call_k with per-fact
   carries at PoisonShadow, Enqueue's new path and the six EkNew tail cuts, the batch-block pre-closer), and my Qed split
   (                  ): put_tail_stmt (put_tail_spec's statement after its ek binder, verbatim) and the case lemmas
   put_tail_specA / put_tail_specNF / put_tail_specNE, so put_tail_spec's own Qed checks only the case split.
   Section hypotheses: none. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg ABase AQConst ABytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AKit AKit2 AKitQ F_apoison F_aenqueue F_adrain F_aput.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.   (* rw_cells_app *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Lemma outside_In8 : forall (W : list ivl) x lo hi, outside W x -> In (lo, hi) W -> ~ (lo <= x < hi)%Z.
Proof.
  induction W as [|[a b] W IH]; intros x lo hi HO HI; cbn in *; [contradiction|].
  destruct HO as [H1 H2]. destruct HI as [E|HI]; [injection E as <- <-; exact H1| exact (IH x lo hi H2 HI)].
Qed.
Local Lemma sub_fp_cover8 : forall W W' : list ivl,
  Forall (fun iv : ivl => (snd iv <= fst iv)%Z \/ Exists (fun jv : ivl => (fst jv <= fst iv /\ snd iv <= snd jv)%Z) W') W -> sub_fp W W'.
Proof.
  intros W W' H x HO. induction H as [|[a b] W Hab HW IH]; cbn; [exact I|]. split; [|exact IH].
  cbn [fst snd] in Hab. destruct Hab as [Hab|HE]; [lia|].
  apply Exists_exists in HE as ([c d] & HIn & Hc & Hd). cbn [fst snd] in Hc, Hd.
  pose proof (outside_In8 W' x c d HO HIn). lia.
Qed.
Local Ltac fp_cheap8 := first [ match goal with Hs : bv_unsigned _ = (bv_unsigned _ + _)%Z |- _ => clear -Hs end | clear ]; Stdlib.micromega.Lia.lia.
Local Ltac fp_find8c := first [ apply Exists_cons_hd; cbn [fst snd]; split; fp_cheap8 | apply Exists_cons_tl; fp_find8c ].
Local Ltac fp_find8 := first [ apply Exists_cons_hd; cbn [fst snd]; split; lia | apply Exists_cons_tl; fp_find8 ].
Local Ltac fp_cover8 := apply sub_fp_cover8; repeat (apply Forall_cons; [ cbn [fst snd]; first [left; fp_cheap8 | right; fp_find8c | right; fp_find8] | ]); apply Forall_nil.
(**      (r2): the band disjunctions are kept BOXED (lia ignores them); a linear goal first tries lia without them, then
    with one of them split (each transport's disjointness needs at most one) *)
(*               (helper,                                                   ): dj1 picks the band by the goal's
   variables: a band sharing two distinct variables with the goal first (the relational bands), then a plain lia, then a
   band sharing one variable, then any band (the old search, so the same goals close); the split band's two cases by
   lia_keep1 (the case is the newest hypothesis) *)
Local Ltac shares1 B G := match B with context [?x] => is_var x; match G with context [x] => idtac end end.
Local Ltac shares2 B G :=
  match B with context [?x] => is_var x; match G with context [x] =>
    match B with context [?y] => is_var y; tryif constr_eq x y then fail else match G with context [y] => idtac end end end end.
Local Ltac dj_band D := let D' := fresh "DJ" in pose proof D as D'; unbox D'; destruct D' as [D'|D']; lia_keep1.
Local Ltac dj1 :=
  lazymatch goal with |- ?G =>
    first [ match goal with D : boxed (?P \/ ?Q) |- _ => shares2 (P \/ Q) G; dj_band D end
          | lia
          | match goal with D : boxed (?P \/ ?Q) |- _ => shares1 (P \/ Q) G; dj_band D end
          | match goal with D : boxed (_ \/ _) |- _ => dj_band D end ] end.



Local Ltac djs := first [ exact I | repeat (match goal with |- _ /\ _ => split end); try exact I; dj1 ].
Local Ltac transport_after_call segs m m' MU WM ::=
  let W := lazymatch type of MU with munch ?W _ _ => W end in
  repeat match goal with
  | H : bytes_at segs m ?A2 ?bs2 |- _ =>
      first [ apply (bytes_at_transport segs W m m' A2 bs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; djs ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : wr_at segs m ?A2 ?n2 |- _ => apply (wr_at_transport segs m m' A2 n2) in H; [ | exact WM ]
  | H : rw_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (rw_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; djs ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : ro_cells segs m ?A2 ?cs2 |- _ =>
      first [ apply (ro_cells_transport segs W m m' A2 cs2) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; djs ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8arr segs m ?A2 ?xs |- _ =>
      first [ apply (u8arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; djs ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u32arr segs m ?A2 ?xs |- _ =>
      first [ apply (u32arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; djs ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u64arr segs m ?A2 ?xs |- _ =>
      first [ apply (u64arr_transport segs W m m' A2 xs) in H; [ | exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; djs ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : u8ro segs m ?A2 ?xs |- _ =>
      first [ apply (u8ro_transport segs W m m' A2 xs) in H; [ | exact MU | cbn [disjoint_from]; simpl_sizes; simpl_arr_sizes; djs ]
            | idtac "note: dropping hypothesis (not provably disjoint from callee footprint):" H; clear H ]
  | H : stk segs m ?loq ?hiq |- _ =>   (*                one plain lia: a stack fact overlapping the callee's frame window is cleared at once *)
      first [ apply (stk_transport_disjoint segs W m m' loq hiq) in H; [ | exact MU | exact WM | cbn [disjoint_from]; solve [lia] ]
            | clear H ]
  | H : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_trans Wq mq m m') in H; [ | eapply (munch_weaken W Wq m m'); [ first [ fp_cover8 | unfold sub_fp; cbn [outside]; first [ match goal with Hs : bv_unsigned _ = (bv_unsigned _ + _)%Z |- _ => clear -Hs; intros; lia end | clear; intros; lia | intros; slia ] ] | exact MU ] ]
            | fail 100 "callee footprint not inside caller footprint" ]
  | H : wmono segs ?mq m |- _ => apply (wmono_trans segs mq m m') in H; [ | exact WM ]
  end.

Local Ltac band_lin :=
  repeat match goal with H : iclr ?a ?n |- _ => unfold iclr, AIMG_LO, AIMG_HI in H end.
Local Ltac with_band H tac :=
  let H' := fresh H in pose proof H as H'; unfold sclr, iclr, ablk, KLS, AIMG_LO, AIMG_HI in H'; tac; try clear H'.
Local Ltac with_sclr tac := idtac; match goal with H : sclr ?a ?n |- _ => with_band H tac | _ => tac end.
Local Ltac iclr_of H := clear -H; unfold iclr, AIMG_LO, AIMG_HI in *; lia.
(** a closed Z expression, to its literal everywhere *)
Local Ltac zclosed t := let v := eval vm_compute in t in is_Zlit v; change t with v in *.
Local Ltac zlitsP := repeat match goal with |- context [Z_to_bv 64 ?e] => tryif is_Zlit e then fail else zclosed e end.
(** after a call's closers: only the continuation may remain *)
Local Ltac at_callP := match goal with |- evtF _ _ _ _ => idtac | |- ?G => fail 100 "UNSOLVED-PREMISE" G end.
(**       StepF's call / call_sp with a clean-up `cl` run in the continuation before its transports (clear there the cells
    the callee overwrites; its premise goals keep them): a dropped cell costs every disjointness attempt *)
Local Ltac callx tac cl :=
  lazymatch goal with
  | |- evtF ?segs _ _ (MS _ _ _ _ _ ?m _) =>
      eapply evtF_cut; [ tac | cl; post_call segs m ];
      try (lazymatch goal with |- rng _ _ _ => solve_rng end)
  end.
Local Ltac callx_sp tac cl :=
  lazymatch goal with
  | |- evtF _ _ _ (MS (TNode _ None (TNode _ (Some (Z_to_bv 64 (bv_unsigned ?sp + ?k))) _)) _ _ _ _ _ _) =>
      name_sp sp k; callx tac cl; unname_sp
  | _ => callx tac cl
  end.
(**                StepF's post_call word for word, but it runs the continuation K on the callee's own munch / wmono facts
    (MUc WMc) after the transports and before it clears them: K carries the BOXED passive facts one by one, each with the
    bands it needs (AKit2's carry; the method of      's donor F_afree_tail) *)
Local Ltac post_call_k segs m K :=
  let ms' := fresh "ms'" in let PO := fresh "POST" in
  intros ms' PO;
  destruct_exs PO;
  let E := fresh "E" in let MUc := fresh "MUc" in let WMc := fresh "WMc" in let MIc := fresh "MI" in
  destruct PO as [E [MUc [WMc PO]]];
  first [ destruct PO as [MIc PO] | rename PO into MIc ];
  subst ms';
  lazymatch type of MUc with
  | munch _ m ?m' =>
      transport_after_call segs m m' MUc WMc;
      K MUc WMc;
      clear MUc WMc;
      try match goal with H : mem_inv segs m |- _ => clear H end;
      try clear m
  end;
  try destruct_ands PO;
  try (lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ])
  end).
(** callx / callx_sp over post_call_k *)
Local Ltac callx_k tac cl K :=
  lazymatch goal with
  | |- evtF ?segs _ _ (MS _ _ _ _ _ ?m _) =>
      eapply evtF_cut; [ tac | cl; post_call_k segs m K ];
      try (lazymatch goal with |- rng _ _ _ => solve_rng end)
  end.
Local Ltac callx_sp_k tac cl K :=
  lazymatch goal with
  | |- evtF _ _ _ (MS (TNode _ None (TNode _ (Some (Z_to_bv 64 (bv_unsigned ?sp + ?k))) _)) _ _ _ _ _ _) =>
      name_sp sp k; callx_k tac cl K; unname_sp
  | _ => callx_k tac cl K
  end.
(** after a call: the callee's stack fact under the caller's name *)
Local Ltac st_againP ST := try clear ST; lazymatch goal with H : stk asegs _ _ _ |- _ => rename H into ST end.
(** a callee premise, by its shape (vm_compute only on an equation; the continuation is left at once) *)
Local Ltac clsP AB :=
  first [ lazymatch goal with |- evtF _ _ _ _ => idtac end
        | solve [assumption] | solve [reflexivity] | solve [eassumption] | solve [exact I]
        | lazymatch goal with |- _ mod _ = _ =>
            solve [match goal with H : boxed _ |- _ => let X := fresh "X" in pose proof H as X; unbox X; exact X end] end
        | lazymatch goal with |- (if _ then _ else _) => solve [cbv iota; first [assumption | exact I | lia]] end
        | lazymatch goal with |- ex _ => solve [eexists; eassumption] end
        | lazymatch goal with |- @eq _ _ _ => solve [unfold AQUAR_Q, AQ_MAX, AQ_MUTEX, AQ_GCACHE; vm_compute; reflexivity] end
        | lazymatch goal with |- poison_cells _ => solve [unfold poison_cells; repeat (split; [eassumption|]); eassumption] end
        | lazymatch goal with |- iclr _ _ => first [ solve [match goal with H : iclr _ _ |- _ => iclr_of H end] | solve [unfold iclr, AIMG_LO, AIMG_HI; dj1] ] end
        (*                a premise naming a Q_* constant goes to the unfolding dj1 at once (it reached it after three
           failing lias and a failing dj1: 1.3 s for one Enqueue premise) *)
        | match goal with
          | |- context [Q_BATCH] => idtac | |- context [Q_BATCH_BYTES] => idtac | |- context [Q_MAX] => idtac
          | |- context [Q_MIN] => idtac | |- context [Q_CACHE] => idtac | |- context [K_BATCH_CLASS] => idtac end;
          solve [unfold Q_BATCH, Q_BATCH_BYTES, Q_MAX, Q_MIN, Q_CACHE, K_BATCH_CLASS, AIMG_HI, AIMG_LO in *; dj1]
        | match goal with H : rng _ _ _ |- rng _ _ _ => solve [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub'; [exact H| lia]] end
        | solve [unfold AIMG_HI; with_band AB lia]
        | solve [unfold rup; Z.div_mod_to_equations; lia]
        | solve [unfold ablk, AIMG_HI, KLS in *; Z.div_mod_to_equations; lia]
        | solve [dj1]
        | solve [unfold Q_BATCH, Q_BATCH_BYTES, Q_MAX, Q_MIN, Q_CACHE, K_BATCH_CLASS, AIMG_HI, AIMG_LO in *; dj1]
        | idtac ].
Local Lemma sclr_int : forall a n, sclr a n -> 0 <= a -> a + n <= 18446744073709551616 ->
  exists k, 0 <= k <= 1 /\ a + n <= 2147446784 + k * 18446744073709551616 /\ 17594333495296 * k <= a.
Proof.
  intros a n H H0 H1. unfold sclr, KLS in H. destruct H as [H|H]; [exists 0| exists 1]; lia.
Qed.
Local Lemma iclr_int : forall a n, iclr a n -> a + n <= 18446744073709551616 ->
  exists k, 0 <= k <= 1 /\ 4096 <= a /\ a + n <= AddrAU.img_lo + k * 18446744073709551616 /\ AddrAU.img_hi * k <= a.
Proof.
  intros a n H H1. unfold iclr, AIMG_LO, AIMG_HI in H. destruct H as [H0 [H|H]]; [exists 0| exists 1]; lia.
Qed.
Local Lemma ablk_int {rc : runConstT} : forall lo hi, ablk lo hi ->
  exists k, 0 <= k <= 1 /\ AddrAU.img_hi <= lo /\ 17594333495296 * k <= lo /\ hi <= 2147446784 + k * 18446744073709551616 /\ hi <= ATOP.
Proof.
  intros lo hi H. atop_facts. unfold ablk, AIMG_HI, KLS in H.
  destruct H as [[H1 H2]|[H1 H2]]; [exists 0| exists 1]; unfold KLS in *; lia.
Qed.
Local Ltac band_int H :=
  let k := fresh "k" H in let A := fresh "KA" H in let B := fresh "KB" H in let C := fresh "KC" H in let D := fresh "KD" H in
  let G1 := fresh "G" in let G2 := fresh "G" in
  lazymatch type of H with
  | sclr ?a ?n =>
      assert (G1 : 0 <= a) by (atop_facts; unfold AIMG_HI, AIMG_LO, KLS in *; lia); assert (G2 : a + n <= 18446744073709551616) by (atop_facts; unfold AIMG_HI, AIMG_LO, KLS in *; lia);
      destruct (sclr_int a n H G1 G2) as (k & A & B & C); clear G1 G2
  | iclr ?a ?n =>
      assert (G2 : a + n <= 18446744073709551616) by (atop_facts; unfold AIMG_HI, AIMG_LO, KLS in *; lia);
      destruct (iclr_int a n H G2) as (k & A & B & C & D); clear G2
  | 4096 <= ?a /\ (?a + ?n <= _ \/ _ <= ?a) =>
      assert (G2 : a + n <= 18446744073709551616) by (atop_facts; unfold AIMG_HI, AIMG_LO, KLS in *; lia);
      destruct (iclr_int a n H G2) as (k & A & B & C & D); clear G2
  | ablk ?lo ?hi => let E := fresh "KE" H in destruct (ablk_int lo hi H) as (k & A & B & E & C & D)
  end.


Section CANSEC1. Context {rc : runConstT}.
Inductive enq_kind :=
| EkAppend (nx bsz cnt : Z) (hs : list word) (cnt24 : Z) (maxc csz stj : word)
| EkNew (full : bool) (nx bsz cnt24 : Z) (maxc csz stj idxw : word) (chunks : list word) (spacebeg b : Z) (hs : list word).

Record gqd := mkGQ { g_drain : bool; g_full : bool; g_nb : Z; g_fst : Z; g_lst : Z; g_qb : Z; g_nx : Z }.

Definition ek_nb (ek : enq_kind) (nb : Z) : Z := match ek with EkAppend _ _ _ _ _ _ _ _ => nb | EkNew _ _ _ _ _ _ _ _ _ _ _ _ => nb + 1 end.
Definition ek_fst (ek : enq_kind) (fst0 : Z) : Z :=
  match ek with EkAppend _ _ _ _ _ _ _ _ => fst0 | EkNew full _ _ _ _ _ _ _ _ _ b _ => if full then fst0 else b end.
Definition ek_lst (ek : enq_kind) (lst : Z) : Z := match ek with EkAppend _ _ _ _ _ _ _ _ => lst | EkNew _ _ _ _ _ _ _ _ _ _ b _ => b end.
Definition ek_delta (ek : enq_kind) (n : Z) : Z := match ek with EkAppend _ _ _ _ _ _ _ _ => n | EkNew _ _ _ _ _ _ _ _ _ _ _ _ => n + 8192 end.
Definition ek_b (ek : enq_kind) (lst : Z) : Z := match ek with EkAppend _ _ _ _ _ _ _ _ => lst | EkNew _ _ _ _ _ _ _ _ _ _ b _ => b end.
Definition dk_glst (g : gqd) (lst : Z) : Z := if g_drain g then g_lst g else lst.
(** r2 (new): the tail's last write window, the global batch's link when it drains, else inside the cache (t + 80): it
    keeps the current batch's header out of the tail's write set when nothing drains *)
Definition dk_wlast (g : gqd) (t : Z) : Z := if g_drain g then g_lst g else t + 80.

Definition ek_pre (ek : enq_kind) (RNG : footprint) (t nb lst n hm : Z) (m : amem) : Prop :=
  match ek with
  | EkAppend nx bsz cnt hs cnt24 maxc csz stj =>
         0 < nb /\ rw_cells asegs m lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 cnt)]
      /\ 0 <= cnt < 1021 /\ 0 <= bsz /\ bsz + n < 2^63 /\ 0 <= nx < 2^64
      /\ u64arr asegs m (lst + 24) hs /\ length hs = Z.to_nat cnt
      /\ (exists bs, rw_cells asegs m (lst + 24 + 8 * cnt) [CB (Z.to_nat (8192 - 24 - 8 * cnt)) bs])
      /\ 0x10007fff8000 <= lst /\ lst + 8192 <= ATOP /\ (t + 4096 <= lst \/ lst + 8192 <= t) /\ (hm + 16 <= lst \/ lst + 8192 <= hm)
      /\ rw_cells asegs m (t + 2128) [C4 (Z_to_bv 64 cnt24); C4 maxc; C8 csz] /\ rw_cells asegs m (t + 2784) [C8 stj]
      /\ rng RNG lst 8192
  | EkNew full nx bsz cnt24 maxc csz stj idxw chunks spacebeg b hs =>
         (if full then 0 < nb /\ rw_cells asegs m lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 1021)]
                    /\ 0 <= nx < 2^64 /\ 0 <= bsz < 2^64 /\ 0x10007fff8000 <= lst /\ lst + 8192 <= ATOP
                    /\ u64arr asegs m (lst + 24) hs /\ length hs = 1021%nat
                    /\ rng RNG lst 8192
          else nb = 0 /\ lst = 0)
      /\ rw_cells asegs m (AddrAU.d__ZN6__asanL8instanceE + 0x20) [C8 (Z_to_bv 64 spacebeg)]
      /\ rw_cells asegs m (t + 2128) [C4 (Z_to_bv 64 cnt24); C4 maxc; C8 csz]
      /\ u32arr asegs m (t + 2128 + 16) chunks /\ length chunks = 16%nat
      /\ 0 < cnt24 <= 16 /\ nth_error chunks (Z.to_nat (cnt24 - 1)) = Some idxw /\ bv_unsigned idxw < 2^32
      /\ rw_cells asegs m (t + 2784) [C8 stj]
      /\ b = spacebeg + 24 * 2^32 + 16 * bv_unsigned idxw
      /\ (exists bs, rw_cells asegs m b [CB (Z.to_nat 8192) bs])
      /\ 0 < spacebeg /\ 0x10007fff8000 <= b /\ b + 8192 <= ATOP
      /\ (t + 4096 <= b \/ b + 8192 <= t) /\ (t + 4096 <= lst \/ lst + 8192 <= t \/ lst = 0) /\ (b + 8192 <= lst \/ lst + 8192 <= b)
      /\ (hm + 16 <= b \/ b + 8192 <= hm) /\ (hm + 16 <= lst \/ lst + 8192 <= hm)
      /\ rng RNG b 8192
  end.

Definition ek_post (ek : enq_kind) (t lst hm n : Z) (m' : amem) : Prop :=
  match ek with
  | EkAppend nx bsz cnt hs cnt24 maxc csz stj =>
         rw_cells asegs m' lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 (bsz + n)); C8 (Z_to_bv 64 (cnt + 1))]
      /\ u64arr asegs m' (lst + 24) (hs ++ [Z_to_bv 64 hm])
      /\ (exists bs, rw_cells asegs m' (lst + 24 + 8 * (cnt + 1)) [CB (Z.to_nat (8192 - 24 - 8 * (cnt + 1))) bs])
      /\ rw_cells asegs m' (t + 2128) [C4 (Z_to_bv 64 cnt24); C4 maxc; C8 csz] /\ rw_cells asegs m' (t + 2784) [C8 stj]
  | EkNew full nx bsz cnt24 maxc csz stj idxw chunks spacebeg b hs =>
         rw_cells asegs m' (t + 2128) [C4 (Z_to_bv 64 (cnt24 - 1)); C4 maxc; C8 csz]
      /\ (exists stj' : word, rw_cells asegs m' (t + 2784) [C8 stj'])
      /\ rw_cells asegs m' b [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 (n + 8192)); C8 (Z_to_bv 64 1)]
      /\ u64arr asegs m' (b + 24) [Z_to_bv 64 hm]
      /\ (exists bs, rw_cells asegs m' (b + 24 + 8 * 1) [CB (Z.to_nat (8192 - 24 - 8 * 1)) bs])
      /\ (if full then rw_cells asegs m' lst [C8 (Z_to_bv 64 b); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 1021)] /\ u64arr asegs m' (lst + 24) hs else True)
  end.

Definition dk_pre (ek : enq_kind) (g : gqd) (RNG : footprint) (t lst hm qb' : Z) (m : amem) : Prop :=
     rw_cells asegs m (AddrAU.d__ZN6__asanL8instanceE + 0x370) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]
  /\ rw_cells asegs m (AddrAU.d__ZN6__asanL8instanceE + 0x378) [C8 (Z_to_bv 64 (g_nb g)); C8 (Z_to_bv 64 (g_fst g)); C8 (Z_to_bv 64 (g_lst g)); C8 (Z_to_bv 64 (g_qb g))]
  /\ 0 <= g_nb g < 2^62 /\ 0 <= g_qb g /\ 0 <= g_fst g < 2^64 /\ 0 <= g_lst g < 2^64
  /\ if g_drain g then
          Q_CACHE < qb' /\ g_qb g + qb' <= Q_MAX
       /\ (if g_full g then 0 < g_nb g /\ rw_cells asegs m (g_lst g) [C8 (Z_to_bv 64 (g_nx g))] /\ 0x10007fff8000 <= g_lst g /\ g_lst g + 8192 <= ATOP
                          /\ (t + 4096 <= g_lst g \/ g_lst g + 8192 <= t) /\ (hm + 16 <= g_lst g \/ g_lst g + 8 <= hm)
                          /\ (lst + 8192 <= g_lst g \/ g_lst g + 8192 <= lst) /\ (ek_b ek lst + 8192 <= g_lst g \/ g_lst g + 8192 <= ek_b ek lst)
                          /\ rng RNG (g_lst g) 8192
           else g_nb g = 0 /\ g_lst g = 0)
     else qb' <= Q_CACHE.

Definition dk_post (g : gqd) (nb' fst' lst' qb' : Z) (m' : amem) : Prop :=
     rw_cells asegs m' (AddrAU.d__ZN6__asanL8instanceE + 0x370) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]
  /\ if g_drain g then
          rw_cells asegs m' (AddrAU.d__ZN6__asanL8instanceE + 0x378) [C8 (Z_to_bv 64 (g_nb g + nb')); C8 (Z_to_bv 64 (if g_full g then g_fst g else fst'));
                                C8 (Z_to_bv 64 lst'); C8 (Z_to_bv 64 (g_qb g + qb'))]
       /\ (if g_full g then rw_cells asegs m' (g_lst g) [C8 (Z_to_bv 64 fst')] else True)
     else rw_cells asegs m' (AddrAU.d__ZN6__asanL8instanceE + 0x378) [C8 (Z_to_bv 64 (g_nb g)); C8 (Z_to_bv 64 (g_fst g)); C8 (Z_to_bv 64 (g_lst g)); C8 (Z_to_bv 64 (g_qb g))].
Definition tcache_post (g : gqd) (nb' fst' lst' qb' : Z) : list cell :=
  if g_drain g then [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]
  else [C8 (Z_to_bv 64 nb'); C8 (Z_to_bv 64 fst'); C8 (Z_to_bv 64 lst'); C8 (Z_to_bv 64 qb')].

Definition put_tail_post (ek : enq_kind) (g : gqd)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (t hm n nb fst0 lst qb b1 actx lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 144, bv_unsigned sp); (shad (hm + 16), shad (hm + 16) + shlen (rup n 8));
              (t + 80, t + 112); (t + 2128, t + 2132); (t + 2784, t + 2792);
              (lst, lst + qsz lst); (ek_b ek lst, ek_b ek lst + 8192);
              ((AddrAU.d__ZN6__asanL8instanceE + 0x370), (AddrAU.d__ZN6__asanL8instanceE + 0x370) + 4); ((AddrAU.d__ZN6__asanL8instanceE + 0x378), (AddrAU.d__ZN6__asanL8instanceE + 0x378) + 32); (dk_glst g lst, dk_glst g lst + 8)]%Z m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ rw_cells asegs m' (shad (hm + 16)) [CB (Z.to_nat (shlen (rup n 8))) (repeat (Z_to_bv 8 253) (Z.to_nat (shlen (rup n 8))))]
    /\ rw_cells asegs m' hm [C1 (Z_to_bv 8 3); C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 actx)]
    /\ rw_cells asegs m' (t + 80) (tcache_post g (ek_nb ek nb) (ek_fst ek fst0) (ek_lst ek lst) (qb + ek_delta ek n))
    /\ ek_post ek t lst hm n m'
    /\ dk_post g (ek_nb ek nb) (ek_fst ek fst0) (ek_lst ek lst) (qb + ek_delta ek n) m'.

(** r2 (new, no 11-15 name): the walk is cut where the cache's Enqueue returns, Put + 0x1a4: the size test, Drain when
    over Q_CACHE, the restores and the return; put_tail_spec runs the head (putA_spec, PoisonShadow, Enqueue) and this *)
Local Notation PUT := AddrAU.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m (only parsing).
Definition rest_postA (g : gqd) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (t lst nb' fst' lst' qb' lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 144, bv_unsigned sp); (t + 80, t + 112);
              ((AddrAU.d__ZN6__asanL8instanceE + 0x370), (AddrAU.d__ZN6__asanL8instanceE + 0x370) + 4); ((AddrAU.d__ZN6__asanL8instanceE + 0x378), (AddrAU.d__ZN6__asanL8instanceE + 0x378) + 32); (dk_wlast g t, dk_wlast g t + 8)]%Z m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ rw_cells asegs m' (t + 80) (tcache_post g nb' fst' lst' qb')
    /\ dk_post g nb' fst' lst' qb' m'.

Lemma put_tail_restA : forall (g : gqd) (t lst nb' fst' lst' qb' lo : Z) RNG
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a3o : word) (F : bvmap 5 word) (fc : bv 32)
    (zra z0 z1 z2 za0 za1 za2 za3 za4 za5 za6 za7 zs2 zs3 zs4 zs5 zt3 zt4 zt5 zt6 : word) (m : amem),
  rw_cells asegs m (bv_unsigned sp + -80)
    [C8 (Z_to_bv 64 (t + 208)); C8 a3o; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  stk asegs m lo (bv_unsigned sp + -80) -> ATOP <= lo -> lo <= bv_unsigned sp - 144 -> mem_inv asegs m ->
  rw_cells asegs m (t + 80) [C8 (Z_to_bv 64 nb'); C8 (Z_to_bv 64 fst'); C8 (Z_to_bv 64 lst'); C8 (Z_to_bv 64 qb')] ->
  0 < nb' < 2^63 -> 0 <= qb' -> 0 <= fst' < 2^64 -> 0 <= lst' < 2^64 ->
  rw_cells asegs m (AddrAU.d__ZN6__asanL8instanceE + 0x318) [C8 (Z_to_bv 64 Q_MAX); C8 (Z_to_bv 64 Q_MIN); C8 (Z_to_bv 64 Q_CACHE)] ->
  rw_cells asegs m (AddrAU.d__ZN6__asanL8instanceE + 0x370) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] ->
  rw_cells asegs m (AddrAU.d__ZN6__asanL8instanceE + 0x378) [C8 (Z_to_bv 64 (g_nb g)); C8 (Z_to_bv 64 (g_fst g)); C8 (Z_to_bv 64 (g_lst g)); C8 (Z_to_bv 64 (g_qb g))] ->
  0 <= g_nb g < 2^62 -> 0 <= g_qb g -> 0 <= g_fst g < 2^64 -> 0 <= g_lst g < 2^64 ->
  (if g_drain g then
       Q_CACHE < qb' /\ g_qb g + qb' <= Q_MAX
    /\ (if g_full g then 0 < g_nb g /\ rw_cells asegs m (g_lst g) [C8 (Z_to_bv 64 (g_nx g))] /\ 0x10007fff8000 <= g_lst g
                         /\ g_lst g + 8192 <= ATOP /\ (t + 4096 <= g_lst g \/ g_lst g + 8192 <= t) /\ rng RNG (g_lst g) 8192
        else g_nb g = 0 /\ g_lst g = 0)
   else qb' <= Q_CACHE) ->
  iclr t 4096 -> t + 4096 <= ATOP -> rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG t 4096 ->
  evtF asegs RNG (rest_postA g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t lst nb' fst' lst' qb' lo m)
    (MS (mkR zra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp z0 z1 z2 (Z_to_bv 64 (addr! AQUAR_Q)) (Z_to_bv 64 (t + 80))
             za0 za1 za2 za3 za4 za5 za6 za7 zs2 zs3 zs4 zs5 (Z_to_bv 64 (addr! Q_CACHE)) s7 s8 s9 s10 s11 zt3 zt4 zt5 zt6)
        F (Z_to_bv 64 (PUT + 0x1a4)) fc None m (seg_rom asegs)).
Proof.
  intros g t lst nb' fst' lst' qb' lo RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a3o F fc
    zra z0 z1 z2 za0 za1 za2 za3 za4 za5 za6 za7 zs2 zs3 zs4 zs5 zt3 zt4 zt5 zt6 m
    FR ST CEIL LO MI CC NB QB FST LST QK DMX DGC GNB GQB GFST GLST DK IT T0 RIMG RSTK RT.
  word_range sp SPR. atop_facts.
  assert (ITb : 4096 <= t /\ (t + 4096 <= AddrAU.img_lo \/ AddrAU.img_hi <= t)) by (unfold iclr, AIMG_LO, AIMG_HI in IT; exact IT).
  (* Drain reads the first cell of the limits' triple *)
  change [C8 (Z_to_bv 64 Q_MAX); C8 (Z_to_bv 64 Q_MIN); C8 (Z_to_bv 64 Q_CACHE)]
    with ([C8 (Z_to_bv 64 Q_MAX)] ++ [C8 (Z_to_bv 64 Q_MIN); C8 (Z_to_bv 64 Q_CACHE)]) in QK.
  apply Startup_kit.rw_cells_app in QK. destruct QK as [QM _].
  unfold rest_postA, tcache_post, dk_post, dk_wlast.
  zlitsP.
  destruct (g_drain g) eqn:GD.
  - (* over Q_CACHE: Drain *)
    destruct DK as (QC & GQM & DK).
    pose proof (munch_refl [(bv_unsigned sp - 144, bv_unsigned sp); (t + 80, t + 112);
                ((AddrAU.d__ZN6__asanL8instanceE + 0x370), (AddrAU.d__ZN6__asanL8instanceE + 0x370) + 4); ((AddrAU.d__ZN6__asanL8instanceE + 0x378), (AddrAU.d__ZN6__asanL8instanceE + 0x378) + 32); (g_lst g, g_lst g + 8)]%Z m) as MU.
    pose proof (wmono_refl asegs m) as WM.
    unfold Q_CACHE, Q_MAX in QC, GQM.
    step. step. if_cases K0; zify_cond K0; [|exfalso; lia].
    do 4 step. step.
    destruct (g_full g) eqn:GF.
    + destruct DK as (G1 & G2 & G3 & G4 & G5 & G6).
      assert (GP : 0 < g_nb g /\ rw_cells asegs m (g_lst g) [C8 (Z_to_bv 64 (g_nx g))] /\ AIMG_HI <= g_lst g
                   /\ g_lst g + Q_BATCH_BYTES <= ATOP /\ (t + 4096 <= g_lst g \/ g_lst g + Q_BATCH_BYTES <= t))
        by (unfold AIMG_HI, Q_BATCH_BYTES; repeat (split; [first [assumption | lia]|]); first [assumption | lia]).
      call_sp (drain_norecycle_spec true t (g_lst g) _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _).
      all: clsP G1.
      1: at_callP. st_againP ST.
      do 8 step. release_frame FR ST (bv_unsigned sp). step. step.
      finish.
    + pose proof (proj1 DK) as GN0.
      call_sp (drain_norecycle_spec false t (g_lst g) _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _).
      all: clsP DK.
      1: at_callP. st_againP ST.
      do 8 step. release_frame FR ST (bv_unsigned sp). step. step.
      finish.
  - (* under Q_CACHE: no drain *)
    pose proof (munch_refl [(bv_unsigned sp - 144, bv_unsigned sp); (t + 80, t + 112);
                ((AddrAU.d__ZN6__asanL8instanceE + 0x370), (AddrAU.d__ZN6__asanL8instanceE + 0x370) + 4); ((AddrAU.d__ZN6__asanL8instanceE + 0x378), (AddrAU.d__ZN6__asanL8instanceE + 0x378) + 32); (t + 80, t + 80 + 8)]%Z m) as MU.
    pose proof (wmono_refl asegs m) as WM.
    unfold Q_CACHE in DK.
    step. step. if_cases K0; zify_cond K0; [exfalso; lia|].
    step.
    do 8 step. release_frame FR ST (bv_unsigned sp). step. step.
    finish.
    (* the write set, up to the sums' literal forms *)
    eapply munch_weaken; [| exact MU]. unfold sub_fp. cbn [outside].
    let xq := fresh "xq" in let Hxq := fresh "Hxq" in intros xq Hxq; repeat split; try exact I; lia.
Qed.

Ltac ub H := let X := fresh "Y" in pose proof H as X; unbox X.
(**      Qed split (no 11-15 name): put_tail_spec's statement after its ek binder, verbatim; the three case lemmas
    below are its three ek shapes, so put_tail_spec's Qed checks only the case split *)
Definition put_tail_stmt (ek : enq_kind) : Prop := forall (g : gqd) (t hm lst : Z) RNG
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (n nb fst0 qb b1 actx lo : Z) (sjunk : list byte),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 144 ->
  mem_inv asegs m ->
  a0 = Z_to_bv 64 (AddrAU.d__ZN6__asanL8instanceE + 0x2d8) -> a1 = Z_to_bv 64 (t + 80) -> a2 = Z_to_bv 64 (t + 208) -> a4 = Z_to_bv 64 hm -> a5 = Z_to_bv 64 n ->
  rw_cells asegs m (AddrAU.d__ZN6__asanL8instanceE + 0x318) [C8 (Z_to_bv 64 Q_MAX); C8 (Z_to_bv 64 Q_MIN); C8 (Z_to_bv 64 Q_CACHE)] ->
  rw_cells asegs m AddrAU.a__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_1 [C8 (Z_to_bv 64 AFLAGS)] ->
  rw_cells asegs m (AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x2c) [C4 (Z_to_bv 64 0x1000); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0xbe)] ->
  poison_cells m ->
  rw_cells asegs m hm [C1 (Z_to_bv 8 3); C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 actx)] ->
  1 <= n <= Q_MAX -> 0 <= b1 < 256 -> hm mod 16 = 0 -> ablk hm (hm + 16 + rup n 8) -> hm + 16 + rup n 8 <= ATOP -> hm + 16 <= ATOP ->
  rw_cells asegs m (shad (hm + 16)) [CB (Z.to_nat (shlen (rup n 8))) sjunk] ->
  rw_cells asegs m (t + 80) [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst0); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 qb)] ->
  0 <= nb < 2^62 -> 0 <= qb -> qb + n + 8192 < 2^62 -> 0 <= fst0 < 2^64 -> 0 <= lst < 2^64 ->
  sclr t 4096 -> t + 4096 <= ATOP -> t mod 4096 = 0 -> (hm + 16 <= t \/ t + 4096 <= hm) ->
  ek_pre ek RNG t nb lst n hm m ->
  dk_pre ek g RNG t lst hm (qb + ek_delta ek n) m ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG t 4096 -> rng RNG hm 16 -> rng RNG (shad (hm + 16)) (shlen (rup n 8)) ->
  iclr t 4096 ->
  evtF asegs RNG (put_tail_post ek g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t hm n nb fst0 lst qb b1 actx lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrAU.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m) fc None m (seg_rom asegs)).
Lemma put_tail_specA : forall (nx bsz cnt : Z) (hs : list word) (cnt24 : Z) (maxc csz stj : word),
  put_tail_stmt (EkAppend nx bsz cnt hs cnt24 maxc csz stj).
Proof.
  intros nx bsz cnt hs cnt24 maxc csz stj. unfold put_tail_stmt.
  intros g t hm lst RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m n nb fst0 qb b1 actx lo sjunk
    ST CEIL LO MI -> -> -> -> -> QK GF FL PC HD N B1 HA AB H0 H1 SJ CC NB QB QBN FST LST TS T0 TA DTH EK DK RIMG RSTK RT RH RSH IT.
  pose proof PC as (P1 & P2 & P3 & P4 & P5 & P6 & P7). clear PC.
  word_range sp SPR. atop_facts.
  unfold dk_pre in DK. destruct DK as (DMX & DGC & GNB & GQB & GFST & GLST & DK).
  (* the chunk's shadow lies at ASHOFF or above and below KHIGH: above the image and the cache, below every frame *)
  assert (SHR : 2147450880 <= shad (hm + 16) /\ shad (hm + 16) + shlen (rup n 8) <= addr! LibA.Shadow.KHIGH
                /\ 1 <= shlen (rup n 8)).
  { unfold shad, shlen, ASHOFF. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
    unfold ablk, AIMG_HI, KLS in AB. unfold rup in *. Z.div_mod_to_equations. lia. }
  (* the bands of t and hm, as plain linear facts *)
  assert (TSb : t + 4096 <= 2147446784 \/ 17594333495296 <= t) by (unfold sclr, KLS in TS; exact TS).
  assert (ITb : 4096 <= t /\ (t + 4096 <= AddrAU.img_lo \/ AddrAU.img_hi <= t)) by (unfold iclr, AIMG_LO, AIMG_HI in IT; exact IT).
  assert (ABb : (AddrAU.img_hi <= hm /\ hm + 16 + rup n 8 <= 2147446784) \/ (17594333495296 <= hm /\ hm + 16 + rup n 8 <= ATOP))
    by (unfold ablk, AIMG_HI, KLS in AB; exact AB).
  assert (RUP : 8 <= rup n 8 /\ rup n 8 mod 8 = 0) by (unfold rup; Z.div_mod_to_equations; lia).
  assert (HM0 : AddrAU.img_hi <= hm) by (destruct ABb as [[A1 _]|[A1 _]]; lia).
  (*       every band disjunction boxed; the transports' and closers' dj1 splits one when lia needs it *)
  destruct ITb as [ITb0 ITb].
  box TSb. box ITb. box ABb. box DTH.
  (*       the alignment facts boxed too (every lia pays for a mod fact in its context); PoisonShadow's two premises and
     Enqueue's t mod 4096 = 0 close by assumption through the box *)
  assert (HA8 : (hm + 16) mod 8 = 0) by (clear - HA; Z.div_mod_to_equations; lia).
  destruct RUP as [RUP RUPm]. box HA. box HA8. box TA. box RUPm.
  unfold put_tail_post.
  - (* EkAppend: the current batch has room *)
    cbn [ek_pre ek_delta ek_b ek_nb ek_fst ek_lst ek_post] in EK, DK |- *.
    destruct EK as (NB0 & LC & CNT & BSZ & BSZN & NX & LA & LEN & (bj & LJ) & L0 & L1 & DTL & DHL & C24 & STJ & RL).
    box DTL. box DHL.
    assert (QS : qsz lst = 8192) by (unfold qsz; replace (lst =? 0) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity).
    rewrite QS.
    pose proof (munch_refl [(bv_unsigned sp - 144, bv_unsigned sp); (shad (hm + 16), shad (hm + 16) + shlen (rup n 8));
                (t + 80, t + 112); (t + 2128, t + 2132); (t + 2784, t + 2792); (lst, lst + 8192); (lst, lst + 8192);
                ((AddrAU.d__ZN6__asanL8instanceE + 0x370), (AddrAU.d__ZN6__asanL8instanceE + 0x370) + 4); ((AddrAU.d__ZN6__asanL8instanceE + 0x378), (AddrAU.d__ZN6__asanL8instanceE + 0x378) + 32);
                (dk_wlast g t, dk_wlast g t + 8)]%Z m) as MU.
    pose proof (wmono_refl asegs m) as WM.
    pose proof (munch_refl [(bv_unsigned sp - 144, bv_unsigned sp); (shad (hm + 16), shad (hm + 16) + shlen (rup n 8));
                (t + 80, t + 112); (t + 2128, t + 2132); (t + 2784, t + 2792); (lst, lst + 8192)]%Z m) as MUh.
    (*       the passive cells ride as boxed copies of the entry memory, which the walk's transports skip: the chunk
       header is moved once to the end (by MU); the queue's limits, the mutex and the global batch once to the tail (by MUh) *)
    pose proof HD as HDb. box HDb. pose proof QK as QKb. box QKb. box DMX. box DGC.
    (* Put + 0 .. + 0x188 *)
    callx ltac:(eapply (putA_spec t hm n)) ltac:(clear HD QK).
    all: clsP AB.
    1: at_callP.
    zlitsP.
    (* PoisonShadow(hm + 16, rup n 8, 253): the jal at + 0x188 *)
    step.
    (*                the passive cells boxed across the call (post_call skips them), carried after it with their bands *)
    box CC. box LC. box LA. box LJ. box C24. box STJ.
    callx_sp_k ltac:(eapply (poison_shadow_spec _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ (hm + 16) (rup n 8) 253 lo sjunk))
             ltac:(clear SJ P1 P2 P3 P4 P5 P6 P7 GF FL; try clear PC)
             ltac:(fun MUt WMt =>
               carry CC MUt WMt ltac:(first [ub TSb; lia_keep1 | djs]);
               carry C24 MUt WMt ltac:(first [ub TSb; lia_keep1 | djs]);
               carry STJ MUt WMt ltac:(first [ub TSb; lia_keep1 | djs]);
               carry LC MUt WMt ltac:(first [lia | djs]);
               carry LA MUt WMt ltac:(first [lia | djs]);
               carry LJ MUt WMt ltac:(first [lia | djs])).
    all: clsP AB.
    1: at_callP.
    zlitsP.
    (* the cache's Enqueue(t + 80, t + 208, a3, hm, n): the moves + 0x18c .. + 0x19c and the jal at + 0x1a0 *)
    do 5 step. step.
    box C24. box STJ. box POST0.   (*                as at PoisonShadow; CC LC LA LJ are Enqueue's premises *)
    callx_sp_k ltac:(eapply (enqueue_append_spec (t + 80) lst cnt _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _))
             ltac:(clear CC LC LJ LA; try clear PC)
             ltac:(fun MUt WMt =>
               carry C24 MUt WMt ltac:(first [ub DTL; lia_keep1 | djs]);
               carry STJ MUt WMt ltac:(first [ub DTL; lia_keep1 | djs]);
               carry POST0 MUt WMt ltac:(first [ub TSb; lia_keep1 | djs])).
    all: clsP AB.
    1: at_callP.
    zlitsP.
    (* the batch's free tail as a plain cell fact, so the tail's transport carries it *)
    match goal with H : exists _ : list byte, rw_cells _ _ (lst + 24 + 8 * (cnt + 1)) _ |- _ => destruct H as (bj1 & LJ1) end.
    (* the tail's premises at this memory: the boxed instance cells, and the global batch's cell under dk_pre's ifs, by MUh *)
    unbox DMX. unbox DGC. unbox QKb.
    eapply rw_cells_transport in DMX; [| exact MUh | exact WM | cbn [disjoint_from]; simpl_sizes; djs].
    eapply rw_cells_transport in DGC; [| exact MUh | exact WM | cbn [disjoint_from]; simpl_sizes; djs].
    eapply rw_cells_transport in QKb; [| exact MUh | exact WM | cbn [disjoint_from]; simpl_sizes; djs].
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (DKc : if g_drain g then
                       Q_CACHE < qb + n /\ g_qb g + (qb + n) <= Q_MAX
                    /\ (if g_full g then 0 < g_nb g /\ rw_cells asegs mc (g_lst g) [C8 (Z_to_bv 64 (g_nx g))] /\ 0x10007fff8000 <= g_lst g
                                         /\ g_lst g + 8192 <= ATOP /\ (t + 4096 <= g_lst g \/ g_lst g + 8192 <= t) /\ rng RNG (g_lst g) 8192
                        else g_nb g = 0 /\ g_lst g = 0)
                    else qb + n <= Q_CACHE) end.
    { destruct (g_drain g); [|exact DK]. destruct DK as (Q1 & Q2 & DK). split; [exact Q1|]. split; [exact Q2|].
      destruct (g_full g); [|exact DK]. destruct DK as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9).
      split; [exact G1|]. split; [|split; [exact G3|]; split; [exact G4|]; split; [exact G5| exact G9]].
      eapply rw_cells_transport; [exact G2| exact MUh| exact WM|]. cbn [disjoint_from cells_size csize]. djs. }
    (* the tail's last window (dk_wlast g t), case by case as a plain equation: each transport past the tail then needs at
       most one band split *)
    assert (DW : (dk_wlast g t = t + 80) \/ (dk_wlast g t = g_lst g /\ g_lst g = 0)
                 \/ (dk_wlast g t = g_lst g /\ 17594333495296 <= g_lst g /\ g_lst g + 8192 <= ATOP
                     /\ (t + 4096 <= g_lst g \/ g_lst g + 8192 <= t) /\ (hm + 16 <= g_lst g \/ g_lst g + 8 <= hm)
                     /\ (lst + 8192 <= g_lst g \/ g_lst g + 8192 <= lst))).
    { unfold dk_wlast. destruct (g_drain g); [|left; reflexivity]. right.
      destruct DK as (Q1 & Q2 & DK). destruct (g_full g); [right|left; split; [reflexivity| exact (proj2 DK)]].
      destruct DK as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9).
      split; [reflexivity|]. repeat (split; [assumption|]). assumption. }
    clear MUh DK.
    (* Put + 0x1a4 .. the return, once per case of the last window *)
    destruct DW as [DW|[(DW & DW0)|(DW & DW1 & DW2 & DW3 & DW4 & DW5)]].
    + (* no drain: the window is the cache's (t + 80) *)
      (*                the six passive facts boxed across the tail cut, carried with their bands; the stack fact PC
         overlaps rest_postA's frame window: cleared (rest_postA gives the new one) *)
      box C24. box STJ. box POST0. box PC2. box PC1. box LJ1.
      lazymatch goal with |- evtF ?segs _ _ (MS _ _ _ _ _ ?mc _) =>
        eapply evtF_cut; [ eapply (put_tail_restA g t lst nb fst0 lst (qb + n) lo RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a3 F fc)
                         | clear DMX DGC QKb; try clear PC0; try clear POST; try clear PC;
                           post_call_k segs mc ltac:(fun MUt WMt =>
                             carry C24 MUt WMt ltac:(first [ub ITb; lia_keep1 | djs]);
                             carry STJ MUt WMt ltac:(first [ub ITb; lia_keep1 | djs]);
                             carry POST0 MUt WMt ltac:(first [ub TSb; lia_keep1 | djs]);
                             carry PC2 MUt WMt ltac:(first [rewrite length_app, LEN; cbn [length]; ub DTL; lia_keep1 | simpl_arr_sizes; djs]);
                             carry PC1 MUt WMt ltac:(first [ub DTL; lia_keep1 | djs]);
                             carry LJ1 MUt WMt ltac:(first [ub DTL; lia_keep1 | djs])) ] end.
      all: clsP AB.
      1: at_callP.
      unbox HDb. eapply rw_cells_transport in HDb; [| exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; djs].
      finish.
      all: try (eapply munch_weaken; [| exact MU]; unfold sub_fp, dk_wlast, dk_glst; destruct (g_drain g);
                cbn [outside]; let xq := fresh "xq" in let Hxq := fresh "Hxq" in intros xq Hxq; repeat split; try exact I; first [lia_keep1 | lia]).
      all: try (eexists; eassumption).
    + (* drain, no global batch yet: the window is at 0 *)
      box C24. box STJ. box POST0. box PC2. box PC1. box LJ1.   (*                as in the first case *)
      lazymatch goal with |- evtF ?segs _ _ (MS _ _ _ _ _ ?mc _) =>
        eapply evtF_cut; [ eapply (put_tail_restA g t lst nb fst0 lst (qb + n) lo RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a3 F fc)
                         | clear DMX DGC QKb; try clear PC0; try clear POST; try clear PC;
                           post_call_k segs mc ltac:(fun MUt WMt =>
                             carry C24 MUt WMt ltac:(first [ub ITb; lia_keep1 | djs]);
                             carry STJ MUt WMt ltac:(first [ub ITb; lia_keep1 | djs]);
                             carry POST0 MUt WMt ltac:(first [ub TSb; lia_keep1 | djs]);
                             carry PC2 MUt WMt ltac:(first [rewrite length_app, LEN; cbn [length]; ub DTL; lia_keep1 | simpl_arr_sizes; djs]);
                             carry PC1 MUt WMt ltac:(first [ub DTL; lia_keep1 | djs]);
                             carry LJ1 MUt WMt ltac:(first [ub DTL; lia_keep1 | djs])) ] end.
      all: clsP AB.
      1: at_callP.
      unbox HDb. eapply rw_cells_transport in HDb; [| exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; djs].
      finish.
      all: try (eapply munch_weaken; [| exact MU]; unfold sub_fp, dk_wlast, dk_glst; destruct (g_drain g);
                cbn [outside]; let xq := fresh "xq" in let Hxq := fresh "Hxq" in intros xq Hxq; repeat split; try exact I; first [lia_keep1 | lia]).
      all: try (eexists; eassumption).
    + (* drain into a full global batch: the window is its link (g_lst g) *)
      box DW3. box DW4. box DW5.
      box C24. box STJ. box POST0. box PC2. box PC1. box LJ1.   (*                as in the first case, plus DW3 / DW5 *)
      lazymatch goal with |- evtF ?segs _ _ (MS _ _ _ _ _ ?mc _) =>
        eapply evtF_cut; [ eapply (put_tail_restA g t lst nb fst0 lst (qb + n) lo RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a3 F fc)
                         | clear DMX DGC QKb; try clear PC0; try clear POST; try clear PC;
                           post_call_k segs mc ltac:(fun MUt WMt =>
                             carry C24 MUt WMt ltac:(first [ub ITb; ub DW3; lia_keep2 | djs]);
                             carry STJ MUt WMt ltac:(first [ub ITb; ub DW3; lia_keep2 | djs]);
                             carry POST0 MUt WMt ltac:(first [ub TSb; lia_keep1 | djs]);
                             carry PC2 MUt WMt ltac:(first [rewrite length_app, LEN; cbn [length]; ub DTL; ub DW5; lia_keep2 | simpl_arr_sizes; djs]);
                             carry PC1 MUt WMt ltac:(first [ub DTL; ub DW5; lia_keep2 | djs]);
                             carry LJ1 MUt WMt ltac:(first [ub DTL; ub DW5; lia_keep2 | djs])) ] end.
      all: clsP AB.
      1: at_callP.
      unbox HDb. eapply rw_cells_transport in HDb; [| exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; djs].
      finish.
      all: try (eapply munch_weaken; [| exact MU]; unfold sub_fp, dk_wlast, dk_glst; destruct (g_drain g);
                cbn [outside]; let xq := fresh "xq" in let Hxq := fresh "Hxq" in intros xq Hxq; repeat split; try exact I; first [lia_keep1 | lia]).
      all: try (eexists; eassumption).
Qed.
Lemma put_tail_specNF : forall (nx bsz cnt24 : Z) (maxc csz stj idxw : word) (chunks : list word) (spacebeg b : Z) (hs : list word),
  put_tail_stmt (EkNew true nx bsz cnt24 maxc csz stj idxw chunks spacebeg b hs).
Proof.
  intros nx bsz cnt24 maxc csz stj idxw chunks spacebeg b hs. unfold put_tail_stmt.
  intros g t hm lst RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m n nb fst0 qb b1 actx lo sjunk
    ST CEIL LO MI -> -> -> -> -> QK GF FL PC HD N B1 HA AB H0 H1 SJ CC NB QB QBN FST LST TS T0 TA DTH EK DK RIMG RSTK RT RH RSH IT.
  pose proof PC as (P1 & P2 & P3 & P4 & P5 & P6 & P7). clear PC.
  word_range sp SPR. atop_facts.
  unfold dk_pre in DK. destruct DK as (DMX & DGC & GNB & GQB & GFST & GLST & DK).
  (* the chunk's shadow lies at ASHOFF or above and below KHIGH: above the image and the cache, below every frame *)
  assert (SHR : 2147450880 <= shad (hm + 16) /\ shad (hm + 16) + shlen (rup n 8) <= addr! LibA.Shadow.KHIGH
                /\ 1 <= shlen (rup n 8)).
  { unfold shad, shlen, ASHOFF. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
    unfold ablk, AIMG_HI, KLS in AB. unfold rup in *. Z.div_mod_to_equations. lia. }
  (* the bands of t and hm, as plain linear facts *)
  assert (TSb : t + 4096 <= 2147446784 \/ 17594333495296 <= t) by (unfold sclr, KLS in TS; exact TS).
  assert (ITb : 4096 <= t /\ (t + 4096 <= AddrAU.img_lo \/ AddrAU.img_hi <= t)) by (unfold iclr, AIMG_LO, AIMG_HI in IT; exact IT).
  assert (ABb : (AddrAU.img_hi <= hm /\ hm + 16 + rup n 8 <= 2147446784) \/ (17594333495296 <= hm /\ hm + 16 + rup n 8 <= ATOP))
    by (unfold ablk, AIMG_HI, KLS in AB; exact AB).
  assert (RUP : 8 <= rup n 8 /\ rup n 8 mod 8 = 0) by (unfold rup; Z.div_mod_to_equations; lia).
  assert (HM0 : AddrAU.img_hi <= hm) by (destruct ABb as [[A1 _]|[A1 _]]; lia).
  (*       every band disjunction boxed; the transports' and closers' dj1 splits one when lia needs it *)
  destruct ITb as [ITb0 ITb].
  box TSb. box ITb. box ABb. box DTH.
  (*       the alignment facts boxed too (every lia pays for a mod fact in its context); PoisonShadow's two premises and
     Enqueue's t mod 4096 = 0 close by assumption through the box *)
  assert (HA8 : (hm + 16) mod 8 = 0) by (clear - HA; Z.div_mod_to_equations; lia).
  destruct RUP as [RUP RUPm]. box HA. box HA8. box TA. box RUPm.
  unfold put_tail_post.
  - (* EkNew: Enqueue opens a fresh batch b from the allocator's class-24 cache *)
    cbn [ek_pre ek_delta ek_b ek_nb ek_fst ek_lst ek_post] in EK, DK |- *.
    destruct EK as (FULL & SB & C24 & CH & LCH & CNT24 & NTH & IXS & STJ & HB & (bj & BJ) & SBP & BG0 & BG1 & DTB & DTL3 & DBL & DHB & DHL & RB).
    let v := eval vm_compute in (AddrAU.d__ZN6__asanL8instanceE + 0x20) in change (AddrAU.d__ZN6__asanL8instanceE + 0x20) with v in SB.
    box DTB. box DHB.
    + (* the current batch is full: Enqueue links b behind it *)
      cbv iota in FULL. cbn iota.
      destruct FULL as (NB0 & LB & NX & BSZ & L0 & L1 & HS & LHS & RL).
      assert (DTL : t + 4096 <= lst \/ lst + 8192 <= t) by (clear - DTL3 L0; lia). clear DTL3.
      box DTL. box DHL. box DBL.
      assert (QS : qsz lst = 8192) by (unfold qsz; replace (lst =? 0) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity).
      rewrite QS.
      pose proof (munch_refl [(bv_unsigned sp - 144, bv_unsigned sp); (shad (hm + 16), shad (hm + 16) + shlen (rup n 8));
                  (t + 80, t + 112); (t + 2128, t + 2132); (t + 2784, t + 2792); (lst, lst + 8); (b, b + 8192);
                  ((AddrAU.d__ZN6__asanL8instanceE + 0x370), (AddrAU.d__ZN6__asanL8instanceE + 0x370) + 4); ((AddrAU.d__ZN6__asanL8instanceE + 0x378), (AddrAU.d__ZN6__asanL8instanceE + 0x378) + 32);
                  (dk_wlast g t, dk_wlast g t + 8)]%Z m) as MU.
      pose proof (wmono_refl asegs m) as WM.
      pose proof (munch_refl [(bv_unsigned sp - 144, bv_unsigned sp); (shad (hm + 16), shad (hm + 16) + shlen (rup n 8));
                  (t + 80, t + 112); (t + 2128, t + 2132); (t + 2784, t + 2792); (lst, lst + 8); (b, b + 8192)]%Z m) as MUh.
      pose proof HD as HDb. box HDb. pose proof QK as QKb. box QKb. box DMX. box DGC.
      (* Put + 0 .. + 0x188 *)
      callx ltac:(eapply (putA_spec t hm n)) ltac:(clear HD QK).
      all: clsP AB.
      1: at_callP.
      zlitsP.
      (* PoisonShadow(hm + 16, rup n 8, 253): the jal at + 0x188 *)
      step.
      (*                as in the append branch, the passive cells boxed across the call (post_call skips them), carried
         after it with their bands; the old stack fact PC overlaps the callee's frame: cleared (its post gives the new one) *)
      box CC. box C24. box STJ. box CH. box LB. box HS. box BJ. box SB.
      callx_sp_k ltac:(eapply (poison_shadow_spec _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ (hm + 16) (rup n 8) 253 lo sjunk))
               ltac:(clear SJ P1 P2 P3 P4 P5 P6 P7 GF FL; try clear PC)
               ltac:(fun MUt WMt =>
                 carry CC MUt WMt ltac:(first [ub TSb; lia_keep1 | djs]);
                 carry C24 MUt WMt ltac:(first [ub TSb; lia_keep1 | djs]);
                 carry STJ MUt WMt ltac:(first [ub TSb; lia_keep1 | djs]);
                 carry CH MUt WMt ltac:(first [ub TSb; lia_keep1 | simpl_arr_sizes; djs]);
                 carry LB MUt WMt ltac:(first [lia | djs]);
                 carry HS MUt WMt ltac:(first [lia | simpl_arr_sizes; djs]);
                 carry BJ MUt WMt ltac:(first [lia | djs]);
                 carry SB MUt WMt ltac:(first [lia | djs])).
      all: clsP AB.
      1: at_callP.
      zlitsP.
      (* the cache's Enqueue(t + 80, t + 208, a3, hm, n), new-batch path: the moves + 0x18c .. + 0x19c and the jal at + 0x1a0 *)
      do 5 step. step.
      (* the trailing arguments explicitly: an evar left under bv_unsigned (idxw) is captured by call_sp's unname_sp rewrite *)
      (*                the passive shadow and lst cells boxed across the call and carried with their bands; the rest are
         Enqueue's premises *)
      box POST0. box HS.
      callx_sp_k ltac:(eapply (enqueue_new_spec true t lst b _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _
                                 nb fst0 qb hm n nx bsz cnt24 spacebeg lo maxc csz stj idxw chunks))
               ltac:(clear CC LB C24 STJ BJ CH SB LCH NTH IXS; try clear PC)
               ltac:(fun MUt WMt =>
                 carry POST0 MUt WMt ltac:(first [ub TSb; lia_keep1 | djs]);
                 carry HS MUt WMt ltac:(first [ub DTL; ub DBL; lia_keep2 | simpl_arr_sizes; djs])).
      (* the full batch's premise first, by its shape: given to clsP, assumption / eassumption would try conversions of its
         conjunction against the cell facts, which read the walked memory (it hung in ft27) *)
      all: try (lazymatch goal with |- context [Z_to_bv 64 Q_BATCH] =>
                  split; [exact NB0|]; split; [exact LB|]; unfold AIMG_HI, Q_BATCH_BYTES; repeat split; lia end).
      all: try (lazymatch goal with |- context [Z_to_bv 64 Q_BATCH] =>
                  match goal with |- ?G => let T := type of LB in fail 100 "FULL-PREMISE-UNSOLVED" G "LB:" T end end).
      (* the batch-size and image-top premises by their shape (clsP reaches their unfolding only after its failing tries) *)
      all: try (lazymatch goal with |- ex _ => fail | |- context [Q_BATCH_BYTES] => solve [unfold Q_BATCH_BYTES, AIMG_HI; dj1]
                                  | |- context [AIMG_HI] => solve [unfold AIMG_HI; dj1] end).
      (*                the fresh batch's block premise by the cell fact at its address (in clsP, eassumption tried the
         other cell facts first: 2.0 s for this premise alone, every other premise under 0.02 s); no local names, since
         `all:` may have no goal *)
      all: try (lazymatch goal with |- exists _ : list byte, rw_cells ?s ?mq ?a [CB _ _] =>
                  match goal with H : rw_cells s mq a [CB _ ?v] |- _ => exists v; exact H end end).
      all: clsP AB.
      1: at_callP.
      zlitsP.
      (* the post's link cell and its two existentials as plain cell facts, so the tail's transport carries them *)
      try (match goal with H : (if true then _ else _) |- _ => cbv iota in H end).
      match goal with H : exists _ : word, rw_cells _ _ (t + 2784) _ |- _ => destruct H as (stj1 & STJ1) end.
      match goal with H : exists _ : list byte, rw_cells _ _ (b + 24 + 8 * 1) _ |- _ => destruct H as (bj1 & BJ1) end.
      (* the tail's premises at this memory: the boxed instance cells, and the global batch's cell under dk_pre's ifs, by MUh *)
      unbox DMX. unbox DGC. unbox QKb.
      eapply rw_cells_transport in DMX; [| exact MUh | exact WM | cbn [disjoint_from]; simpl_sizes; djs].
      eapply rw_cells_transport in DGC; [| exact MUh | exact WM | cbn [disjoint_from]; simpl_sizes; djs].
      eapply rw_cells_transport in QKb; [| exact MUh | exact WM | cbn [disjoint_from]; simpl_sizes; djs].
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
        assert (DKc : if g_drain g then
                         Q_CACHE < qb + (n + 8192) /\ g_qb g + (qb + (n + 8192)) <= Q_MAX
                      /\ (if g_full g then 0 < g_nb g /\ rw_cells asegs mc (g_lst g) [C8 (Z_to_bv 64 (g_nx g))] /\ 0x10007fff8000 <= g_lst g
                                           /\ g_lst g + 8192 <= ATOP /\ (t + 4096 <= g_lst g \/ g_lst g + 8192 <= t) /\ rng RNG (g_lst g) 8192
                          else g_nb g = 0 /\ g_lst g = 0)
                      else qb + (n + 8192) <= Q_CACHE) end.
      { destruct (g_drain g); [|exact DK]. destruct DK as (Q1 & Q2 & DK). split; [exact Q1|]. split; [exact Q2|].
        destruct (g_full g); [|exact DK]. destruct DK as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9).
        split; [exact G1|]. split; [|split; [exact G3|]; split; [exact G4|]; split; [exact G5| exact G9]].
        eapply rw_cells_transport; [exact G2| exact MUh| exact WM|]. cbn [disjoint_from cells_size csize]. djs. }
      assert (DW : (dk_wlast g t = t + 80) \/ (dk_wlast g t = g_lst g /\ g_lst g = 0)
                   \/ (dk_wlast g t = g_lst g /\ 17594333495296 <= g_lst g /\ g_lst g + 8192 <= ATOP
                       /\ (t + 4096 <= g_lst g \/ g_lst g + 8192 <= t) /\ (hm + 16 <= g_lst g \/ g_lst g + 8 <= hm)
                       /\ (lst + 8192 <= g_lst g \/ g_lst g + 8192 <= lst) /\ (b + 8192 <= g_lst g \/ g_lst g + 8192 <= b))).
      { unfold dk_wlast. destruct (g_drain g); [|left; reflexivity]. right.
        destruct DK as (Q1 & Q2 & DK). destruct (g_full g); [right|left; split; [reflexivity| exact (proj2 DK)]].
        destruct DK as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9).
        split; [reflexivity|]. repeat (split; [assumption|]). assumption. }
      clear MUh DK.
      (* Put + 0x1a4 .. the return, once per case of the last window *)
      destruct DW as [DW|[(DW & DW0)|(DW & DW1 & DW2 & DW3 & DW4 & DW5 & DW6)]].
      * lazymatch goal with |- evtF ?segs _ _ (MS _ _ _ _ _ ?mc _) =>
          eapply evtF_cut; [ eapply (put_tail_restA g t lst (nb + 1) fst0 b (qb + (n + 8192)) lo RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a3 F fc)
                           | clear DMX DGC QKb; (match goal with H : rw_cells _ _ (t + 80) _ |- _ => clear H end); try clear POST; try clear PC;
                             (*                as in the append branch, the passive cells boxed in the continuation (the walk's
                                transports skip them) and carried after it, each with the band it needs; the stack cells POST / PC
                                overlap rest_postA's frame window: cleared (its post gives the new ones) *)
                             box STJ1; box PC1; box POST0; box POST1; box HS; box PC3; box PC4; box BJ1;
                             post_call_k segs mc ltac:(fun MUt WMt =>
                               carry STJ1 MUt WMt ltac:(first [ub ITb; lia_keep1 | djs]);
                               carry PC1 MUt WMt ltac:(first [ub ITb; lia_keep1 | djs]);
                               carry POST0 MUt WMt ltac:(first [ub TSb; lia_keep1 | djs]);
                               carry POST1 MUt WMt ltac:(first [ub DTL; lia_keep1 | djs]);
                               carry HS MUt WMt ltac:(first [ub DTL; lia_keep1 | simpl_arr_sizes; djs]);
                               carry PC3 MUt WMt ltac:(first [ub DTB; lia_keep1 | djs]);
                               carry PC4 MUt WMt ltac:(first [cbn [length Z.of_nat Pos.of_succ_nat]; ub DTB; lia_keep1 | simpl_arr_sizes; djs]);
                               carry BJ1 MUt WMt ltac:(first [ub DTB; lia_keep1 | djs])) ] end.
        all: clsP AB.
        1: at_callP.
        unbox HDb. eapply rw_cells_transport in HDb; [| exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; djs].
        finish.
        all: try (eapply munch_weaken; [| exact MU]; unfold sub_fp, dk_wlast, dk_glst; destruct (g_drain g);
                  cbn [outside]; let xq := fresh "xq" in let Hxq := fresh "Hxq" in intros xq Hxq; repeat split; try exact I; first [lia_keep1 | lia]).
        (* the post's two existentials from their cell facts, matched by address (no local names: `all:` may have no goal) *)
        all: try (lazymatch goal with |- exists _ : word, rw_cells ?s ?mq ?a [C8 _] =>
                    match goal with H : rw_cells s mq a [C8 ?v] |- _ => exists v; exact H end end).
        all: try (lazymatch goal with |- exists _ : list byte, rw_cells ?s ?mq ?a [CB _ _] =>
                    match goal with H : rw_cells s mq ?a' [CB _ ?v] |- _ => exists v; replace a with a' by lia; exact H end end).
      * lazymatch goal with |- evtF ?segs _ _ (MS _ _ _ _ _ ?mc _) =>
          eapply evtF_cut; [ eapply (put_tail_restA g t lst (nb + 1) fst0 b (qb + (n + 8192)) lo RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a3 F fc)
                           | clear DMX DGC QKb; (match goal with H : rw_cells _ _ (t + 80) _ |- _ => clear H end); try clear POST; try clear PC;
                             (*                as in the append branch, the passive cells boxed in the continuation (the walk's
                                transports skip them) and carried after it, each with the band it needs; the stack cells POST / PC
                                overlap rest_postA's frame window: cleared (its post gives the new ones) *)
                             box STJ1; box PC1; box POST0; box POST1; box HS; box PC3; box PC4; box BJ1;
                             post_call_k segs mc ltac:(fun MUt WMt =>
                               carry STJ1 MUt WMt ltac:(first [ub ITb; lia_keep1 | djs]);
                               carry PC1 MUt WMt ltac:(first [ub ITb; lia_keep1 | djs]);
                               carry POST0 MUt WMt ltac:(first [ub TSb; lia_keep1 | djs]);
                               carry POST1 MUt WMt ltac:(first [ub DTL; lia_keep1 | djs]);
                               carry HS MUt WMt ltac:(first [ub DTL; lia_keep1 | simpl_arr_sizes; djs]);
                               carry PC3 MUt WMt ltac:(first [ub DTB; lia_keep1 | djs]);
                               carry PC4 MUt WMt ltac:(first [cbn [length Z.of_nat Pos.of_succ_nat]; ub DTB; lia_keep1 | simpl_arr_sizes; djs]);
                               carry BJ1 MUt WMt ltac:(first [ub DTB; lia_keep1 | djs])) ] end.
        all: clsP AB.
        1: at_callP.
        unbox HDb. eapply rw_cells_transport in HDb; [| exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; djs].
        finish.
        all: try (eapply munch_weaken; [| exact MU]; unfold sub_fp, dk_wlast, dk_glst; destruct (g_drain g);
                  cbn [outside]; let xq := fresh "xq" in let Hxq := fresh "Hxq" in intros xq Hxq; repeat split; try exact I; first [lia_keep1 | lia]).
        (* the post's two existentials from their cell facts, matched by address (no local names: `all:` may have no goal) *)
        all: try (lazymatch goal with |- exists _ : word, rw_cells ?s ?mq ?a [C8 _] =>
                    match goal with H : rw_cells s mq a [C8 ?v] |- _ => exists v; exact H end end).
        all: try (lazymatch goal with |- exists _ : list byte, rw_cells ?s ?mq ?a [CB _ _] =>
                    match goal with H : rw_cells s mq ?a' [CB _ ?v] |- _ => exists v; replace a with a' by lia; exact H end end).
      * box DW3. box DW4. box DW5. box DW6.
        lazymatch goal with |- evtF ?segs _ _ (MS _ _ _ _ _ ?mc _) =>
          eapply evtF_cut; [ eapply (put_tail_restA g t lst (nb + 1) fst0 b (qb + (n + 8192)) lo RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a3 F fc)
                           | clear DMX DGC QKb; (match goal with H : rw_cells _ _ (t + 80) _ |- _ => clear H end); try clear POST; try clear PC;
                             (*                as in the first case, plus the window's bands DW3 / DW5 / DW6 *)
                             box STJ1; box PC1; box POST0; box POST1; box HS; box PC3; box PC4; box BJ1;
                             post_call_k segs mc ltac:(fun MUt WMt =>
                               carry STJ1 MUt WMt ltac:(first [ub ITb; ub DW3; lia_keep2 | djs]);
                               carry PC1 MUt WMt ltac:(first [ub ITb; ub DW3; lia_keep2 | djs]);
                               carry POST0 MUt WMt ltac:(first [ub TSb; lia_keep1 | djs]);
                               carry POST1 MUt WMt ltac:(first [ub DTL; ub DW5; lia_keep2 | djs]);
                               carry HS MUt WMt ltac:(first [ub DTL; ub DW5; lia_keep2 | simpl_arr_sizes; djs]);
                               carry PC3 MUt WMt ltac:(first [ub DTB; ub DW6; lia_keep2 | djs]);
                               carry PC4 MUt WMt ltac:(first [cbn [length Z.of_nat Pos.of_succ_nat]; ub DTB; ub DW6; lia_keep2 | simpl_arr_sizes; djs]);
                               carry BJ1 MUt WMt ltac:(first [ub DTB; ub DW6; lia_keep2 | djs])) ] end.
        all: clsP AB.
        1: at_callP.
        unbox HDb. eapply rw_cells_transport in HDb; [| exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; djs].
        finish.
        all: try (eapply munch_weaken; [| exact MU]; unfold sub_fp, dk_wlast, dk_glst; destruct (g_drain g);
                  cbn [outside]; let xq := fresh "xq" in let Hxq := fresh "Hxq" in intros xq Hxq; repeat split; try exact I; first [lia_keep1 | lia]).
        (* the post's two existentials from their cell facts, matched by address (no local names: `all:` may have no goal) *)
        all: try (lazymatch goal with |- exists _ : word, rw_cells ?s ?mq ?a [C8 _] =>
                    match goal with H : rw_cells s mq a [C8 ?v] |- _ => exists v; exact H end end).
        all: try (lazymatch goal with |- exists _ : list byte, rw_cells ?s ?mq ?a [CB _ _] =>
                    match goal with H : rw_cells s mq ?a' [CB _ ?v] |- _ => exists v; replace a with a' by lia; exact H end end).
Qed.
Lemma put_tail_specNE : forall (nx bsz cnt24 : Z) (maxc csz stj idxw : word) (chunks : list word) (spacebeg b : Z) (hs : list word),
  put_tail_stmt (EkNew false nx bsz cnt24 maxc csz stj idxw chunks spacebeg b hs).
Proof.
  intros nx bsz cnt24 maxc csz stj idxw chunks spacebeg b hs. unfold put_tail_stmt.
  intros g t hm lst RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m n nb fst0 qb b1 actx lo sjunk
    ST CEIL LO MI -> -> -> -> -> QK GF FL PC HD N B1 HA AB H0 H1 SJ CC NB QB QBN FST LST TS T0 TA DTH EK DK RIMG RSTK RT RH RSH IT.
  pose proof PC as (P1 & P2 & P3 & P4 & P5 & P6 & P7). clear PC.
  word_range sp SPR. atop_facts.
  unfold dk_pre in DK. destruct DK as (DMX & DGC & GNB & GQB & GFST & GLST & DK).
  (* the chunk's shadow lies at ASHOFF or above and below KHIGH: above the image and the cache, below every frame *)
  assert (SHR : 2147450880 <= shad (hm + 16) /\ shad (hm + 16) + shlen (rup n 8) <= addr! LibA.Shadow.KHIGH
                /\ 1 <= shlen (rup n 8)).
  { unfold shad, shlen, ASHOFF. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
    unfold ablk, AIMG_HI, KLS in AB. unfold rup in *. Z.div_mod_to_equations. lia. }
  (* the bands of t and hm, as plain linear facts *)
  assert (TSb : t + 4096 <= 2147446784 \/ 17594333495296 <= t) by (unfold sclr, KLS in TS; exact TS).
  assert (ITb : 4096 <= t /\ (t + 4096 <= AddrAU.img_lo \/ AddrAU.img_hi <= t)) by (unfold iclr, AIMG_LO, AIMG_HI in IT; exact IT).
  assert (ABb : (AddrAU.img_hi <= hm /\ hm + 16 + rup n 8 <= 2147446784) \/ (17594333495296 <= hm /\ hm + 16 + rup n 8 <= ATOP))
    by (unfold ablk, AIMG_HI, KLS in AB; exact AB).
  assert (RUP : 8 <= rup n 8 /\ rup n 8 mod 8 = 0) by (unfold rup; Z.div_mod_to_equations; lia).
  assert (HM0 : AddrAU.img_hi <= hm) by (destruct ABb as [[A1 _]|[A1 _]]; lia).
  (*       every band disjunction boxed; the transports' and closers' dj1 splits one when lia needs it *)
  destruct ITb as [ITb0 ITb].
  box TSb. box ITb. box ABb. box DTH.
  (*       the alignment facts boxed too (every lia pays for a mod fact in its context); PoisonShadow's two premises and
     Enqueue's t mod 4096 = 0 close by assumption through the box *)
  assert (HA8 : (hm + 16) mod 8 = 0) by (clear - HA; Z.div_mod_to_equations; lia).
  destruct RUP as [RUP RUPm]. box HA. box HA8. box TA. box RUPm.
  unfold put_tail_post.
  - (* EkNew: Enqueue opens a fresh batch b from the allocator's class-24 cache *)
    cbn [ek_pre ek_delta ek_b ek_nb ek_fst ek_lst ek_post] in EK, DK |- *.
    destruct EK as (FULL & SB & C24 & CH & LCH & CNT24 & NTH & IXS & STJ & HB & (bj & BJ) & SBP & BG0 & BG1 & DTB & DTL3 & DBL & DHB & DHL & RB).
    let v := eval vm_compute in (AddrAU.d__ZN6__asanL8instanceE + 0x20) in change (AddrAU.d__ZN6__asanL8instanceE + 0x20) with v in SB.
    box DTB. box DHB.
    + (* no current batch (lst = 0): b becomes the cache's first and last batch *)
      cbv iota in FULL. cbn iota.
      destruct FULL as (NB0 & LZ). subst lst.
      clear DTL3 DBL DHL.
      assert (QS : qsz 0 = 8) by reflexivity.
      rewrite QS.
      pose proof (munch_refl [(bv_unsigned sp - 144, bv_unsigned sp); (shad (hm + 16), shad (hm + 16) + shlen (rup n 8));
                  (t + 80, t + 112); (t + 2128, t + 2132); (t + 2784, t + 2792); (0, 0 + 8); (b, b + 8192);
                  ((AddrAU.d__ZN6__asanL8instanceE + 0x370), (AddrAU.d__ZN6__asanL8instanceE + 0x370) + 4); ((AddrAU.d__ZN6__asanL8instanceE + 0x378), (AddrAU.d__ZN6__asanL8instanceE + 0x378) + 32);
                  (dk_wlast g t, dk_wlast g t + 8)]%Z m) as MU.
      pose proof (wmono_refl asegs m) as WM.
      pose proof (munch_refl [(bv_unsigned sp - 144, bv_unsigned sp); (shad (hm + 16), shad (hm + 16) + shlen (rup n 8));
                  (t + 80, t + 112); (t + 2128, t + 2132); (t + 2784, t + 2792); (0, 0 + 8); (b, b + 8192)]%Z m) as MUh.
      pose proof HD as HDb. box HDb. pose proof QK as QKb. box QKb. box DMX. box DGC.
      (* Put + 0 .. + 0x188 *)
      callx ltac:(eapply (putA_spec t hm n)) ltac:(clear HD QK).
      all: clsP AB.
      1: at_callP.
      zlitsP.
      (* PoisonShadow(hm + 16, rup n 8, 253): the jal at + 0x188 *)
      step.
      box CC. box C24. box STJ. box CH. box BJ. box SB.   (*                as in the full branch *)
      callx_sp_k ltac:(eapply (poison_shadow_spec _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ (hm + 16) (rup n 8) 253 lo sjunk))
               ltac:(clear SJ P1 P2 P3 P4 P5 P6 P7 GF FL; try clear PC)
               ltac:(fun MUt WMt =>
                 carry CC MUt WMt ltac:(first [ub TSb; lia_keep1 | djs]);
                 carry C24 MUt WMt ltac:(first [ub TSb; lia_keep1 | djs]);
                 carry STJ MUt WMt ltac:(first [ub TSb; lia_keep1 | djs]);
                 carry CH MUt WMt ltac:(first [ub TSb; lia_keep1 | simpl_arr_sizes; djs]);
                 carry BJ MUt WMt ltac:(first [lia | djs]);
                 carry SB MUt WMt ltac:(first [lia | djs])).
      all: clsP AB.
      1: at_callP.
      zlitsP.
      (* the cache's Enqueue(t + 80, t + 208, a3, hm, n), new-batch path: the moves + 0x18c .. + 0x19c and the jal at + 0x1a0 *)
      do 5 step. step.
      (* the trailing arguments explicitly: an evar left under bv_unsigned (idxw) is captured by call_sp's unname_sp rewrite *)
      box POST0.   (*                as in the full branch *)
      callx_sp_k ltac:(eapply (enqueue_new_spec false t 0 b _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _
                                 nb fst0 qb hm n nx bsz cnt24 spacebeg lo maxc csz stj idxw chunks))
               ltac:(clear CC C24 STJ BJ CH SB LCH NTH IXS; try clear PC)
               ltac:(fun MUt WMt =>
                 carry POST0 MUt WMt ltac:(first [ub TSb; lia_keep1 | djs])).
      all: try (lazymatch goal with |- ex _ => fail | |- context [Q_BATCH_BYTES] => solve [unfold Q_BATCH_BYTES, AIMG_HI; dj1]
                                  | |- context [AIMG_HI] => solve [unfold AIMG_HI; dj1] end).
      (*                the fresh batch's block premise by the cell fact at its address (in clsP, eassumption tried the
         other cell facts first: 2.0 s for this premise alone, every other premise under 0.02 s); no local names, since
         `all:` may have no goal *)
      all: try (lazymatch goal with |- exists _ : list byte, rw_cells ?s ?mq ?a [CB _ _] =>
                  match goal with H : rw_cells s mq a [CB _ ?v] |- _ => exists v; exact H end end).
      all: clsP AB.
      1: at_callP.
      zlitsP.
      try (match goal with H : (if false then _ else _) |- _ => clear H end).
      match goal with H : exists _ : word, rw_cells _ _ (t + 2784) _ |- _ => destruct H as (stj1 & STJ1) end.
      match goal with H : exists _ : list byte, rw_cells _ _ (b + 24 + 8 * 1) _ |- _ => destruct H as (bj1 & BJ1) end.
      unbox DMX. unbox DGC. unbox QKb.
      eapply rw_cells_transport in DMX; [| exact MUh | exact WM | cbn [disjoint_from]; simpl_sizes; djs].
      eapply rw_cells_transport in DGC; [| exact MUh | exact WM | cbn [disjoint_from]; simpl_sizes; djs].
      eapply rw_cells_transport in QKb; [| exact MUh | exact WM | cbn [disjoint_from]; simpl_sizes; djs].
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
        assert (DKc : if g_drain g then
                         Q_CACHE < qb + (n + 8192) /\ g_qb g + (qb + (n + 8192)) <= Q_MAX
                      /\ (if g_full g then 0 < g_nb g /\ rw_cells asegs mc (g_lst g) [C8 (Z_to_bv 64 (g_nx g))] /\ 0x10007fff8000 <= g_lst g
                                           /\ g_lst g + 8192 <= ATOP /\ (t + 4096 <= g_lst g \/ g_lst g + 8192 <= t) /\ rng RNG (g_lst g) 8192
                          else g_nb g = 0 /\ g_lst g = 0)
                      else qb + (n + 8192) <= Q_CACHE) end.
      { destruct (g_drain g); [|exact DK]. destruct DK as (Q1 & Q2 & DK). split; [exact Q1|]. split; [exact Q2|].
        destruct (g_full g); [|exact DK]. destruct DK as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9).
        split; [exact G1|]. split; [|split; [exact G3|]; split; [exact G4|]; split; [exact G5| exact G9]].
        eapply rw_cells_transport; [exact G2| exact MUh| exact WM|]. cbn [disjoint_from cells_size csize]. djs. }
      assert (DW : (dk_wlast g t = t + 80) \/ (dk_wlast g t = g_lst g /\ g_lst g = 0)
                   \/ (dk_wlast g t = g_lst g /\ 17594333495296 <= g_lst g /\ g_lst g + 8192 <= ATOP
                       /\ (t + 4096 <= g_lst g \/ g_lst g + 8192 <= t) /\ (hm + 16 <= g_lst g \/ g_lst g + 8 <= hm)
                       /\ (b + 8192 <= g_lst g \/ g_lst g + 8192 <= b))).
      { unfold dk_wlast. destruct (g_drain g); [|left; reflexivity]. right.
        destruct DK as (Q1 & Q2 & DK). destruct (g_full g); [right|left; split; [reflexivity| exact (proj2 DK)]].
        destruct DK as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9).
        split; [reflexivity|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. assumption. }
      clear MUh DK.
      destruct DW as [DW|[(DW & DW0)|(DW & DW1 & DW2 & DW3 & DW4 & DW6)]].
      * lazymatch goal with |- evtF ?segs _ _ (MS _ _ _ _ _ ?mc _) =>
          eapply evtF_cut; [ eapply (put_tail_restA g t 0 (nb + 1) b b (qb + (n + 8192)) lo RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a3 F fc)
                           | clear DMX DGC QKb; (match goal with H : rw_cells _ _ (t + 80) _ |- _ => clear H end); try clear POST; try clear PC;
                             (*                as in the full branch (no lst cells here) *)
                             box STJ1; box PC1; box POST0; box PC3; box PC4; box BJ1;
                             post_call_k segs mc ltac:(fun MUt WMt =>
                               carry STJ1 MUt WMt ltac:(first [ub ITb; lia_keep1 | djs]);
                               carry PC1 MUt WMt ltac:(first [ub ITb; lia_keep1 | djs]);
                               carry POST0 MUt WMt ltac:(first [ub TSb; lia_keep1 | djs]);
                               carry PC3 MUt WMt ltac:(first [ub DTB; lia_keep1 | djs]);
                               carry PC4 MUt WMt ltac:(first [cbn [length Z.of_nat Pos.of_succ_nat]; ub DTB; lia_keep1 | simpl_arr_sizes; djs]);
                               carry BJ1 MUt WMt ltac:(first [ub DTB; lia_keep1 | djs])) ] end.
        all: clsP AB.
        1: at_callP.
        unbox HDb. eapply rw_cells_transport in HDb; [| exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; djs].
        finish.
        all: try (eapply munch_weaken; [| exact MU]; unfold sub_fp, dk_wlast, dk_glst; destruct (g_drain g);
                  cbn [outside]; let xq := fresh "xq" in let Hxq := fresh "Hxq" in intros xq Hxq; repeat split; try exact I; first [lia_keep1 | lia]).
        (* the post's two existentials from their cell facts, matched by address (no local names: `all:` may have no goal) *)
        all: try (lazymatch goal with |- exists _ : word, rw_cells ?s ?mq ?a [C8 _] =>
                    match goal with H : rw_cells s mq a [C8 ?v] |- _ => exists v; exact H end end).
        all: try (lazymatch goal with |- exists _ : list byte, rw_cells ?s ?mq ?a [CB _ _] =>
                    match goal with H : rw_cells s mq ?a' [CB _ ?v] |- _ => exists v; replace a with a' by lia; exact H end end).
      * lazymatch goal with |- evtF ?segs _ _ (MS _ _ _ _ _ ?mc _) =>
          eapply evtF_cut; [ eapply (put_tail_restA g t 0 (nb + 1) b b (qb + (n + 8192)) lo RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a3 F fc)
                           | clear DMX DGC QKb; (match goal with H : rw_cells _ _ (t + 80) _ |- _ => clear H end); try clear POST; try clear PC;
                             (*                as in the full branch (no lst cells here) *)
                             box STJ1; box PC1; box POST0; box PC3; box PC4; box BJ1;
                             post_call_k segs mc ltac:(fun MUt WMt =>
                               carry STJ1 MUt WMt ltac:(first [ub ITb; lia_keep1 | djs]);
                               carry PC1 MUt WMt ltac:(first [ub ITb; lia_keep1 | djs]);
                               carry POST0 MUt WMt ltac:(first [ub TSb; lia_keep1 | djs]);
                               carry PC3 MUt WMt ltac:(first [ub DTB; lia_keep1 | djs]);
                               carry PC4 MUt WMt ltac:(first [cbn [length Z.of_nat Pos.of_succ_nat]; ub DTB; lia_keep1 | simpl_arr_sizes; djs]);
                               carry BJ1 MUt WMt ltac:(first [ub DTB; lia_keep1 | djs])) ] end.
        all: clsP AB.
        1: at_callP.
        unbox HDb. eapply rw_cells_transport in HDb; [| exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; djs].
        finish.
        all: try (eapply munch_weaken; [| exact MU]; unfold sub_fp, dk_wlast, dk_glst; destruct (g_drain g);
                  cbn [outside]; let xq := fresh "xq" in let Hxq := fresh "Hxq" in intros xq Hxq; repeat split; try exact I; first [lia_keep1 | lia]).
        (* the post's two existentials from their cell facts, matched by address (no local names: `all:` may have no goal) *)
        all: try (lazymatch goal with |- exists _ : word, rw_cells ?s ?mq ?a [C8 _] =>
                    match goal with H : rw_cells s mq a [C8 ?v] |- _ => exists v; exact H end end).
        all: try (lazymatch goal with |- exists _ : list byte, rw_cells ?s ?mq ?a [CB _ _] =>
                    match goal with H : rw_cells s mq ?a' [CB _ ?v] |- _ => exists v; replace a with a' by lia; exact H end end).
      * box DW3. box DW4. box DW6.
        lazymatch goal with |- evtF ?segs _ _ (MS _ _ _ _ _ ?mc _) =>
          eapply evtF_cut; [ eapply (put_tail_restA g t 0 (nb + 1) b b (qb + (n + 8192)) lo RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a3 F fc)
                           | clear DMX DGC QKb; (match goal with H : rw_cells _ _ (t + 80) _ |- _ => clear H end); try clear POST; try clear PC;
                             (*                as in the first case, plus the window's bands DW3 / DW6 *)
                             box STJ1; box PC1; box POST0; box PC3; box PC4; box BJ1;
                             post_call_k segs mc ltac:(fun MUt WMt =>
                               carry STJ1 MUt WMt ltac:(first [ub ITb; ub DW3; lia_keep2 | djs]);
                               carry PC1 MUt WMt ltac:(first [ub ITb; ub DW3; lia_keep2 | djs]);
                               carry POST0 MUt WMt ltac:(first [ub TSb; lia_keep1 | djs]);
                               carry PC3 MUt WMt ltac:(first [ub DTB; ub DW6; lia_keep2 | djs]);
                               carry PC4 MUt WMt ltac:(first [cbn [length Z.of_nat Pos.of_succ_nat]; ub DTB; ub DW6; lia_keep2 | simpl_arr_sizes; djs]);
                               carry BJ1 MUt WMt ltac:(first [ub DTB; ub DW6; lia_keep2 | djs])) ] end.
        all: clsP AB.
        1: at_callP.
        unbox HDb. eapply rw_cells_transport in HDb; [| exact MU | exact WM | cbn [disjoint_from]; simpl_sizes; djs].
        finish.
        all: try (eapply munch_weaken; [| exact MU]; unfold sub_fp, dk_wlast, dk_glst; destruct (g_drain g);
                  cbn [outside]; let xq := fresh "xq" in let Hxq := fresh "Hxq" in intros xq Hxq; repeat split; try exact I; first [lia_keep1 | lia]).
        (* the post's two existentials from their cell facts, matched by address (no local names: `all:` may have no goal) *)
        all: try (lazymatch goal with |- exists _ : word, rw_cells ?s ?mq ?a [C8 _] =>
                    match goal with H : rw_cells s mq a [C8 ?v] |- _ => exists v; exact H end end).
        all: try (lazymatch goal with |- exists _ : list byte, rw_cells ?s ?mq ?a [CB _ _] =>
                    match goal with H : rw_cells s mq ?a' [CB _ ?v] |- _ => exists v; replace a with a' by lia; exact H end end).
Qed.
Lemma put_tail_spec : forall (ek : enq_kind) (g : gqd) (t hm lst : Z) RNG
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (n nb fst0 qb b1 actx lo : Z) (sjunk : list byte),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 144 ->
  mem_inv asegs m ->
  a0 = Z_to_bv 64 (AddrAU.d__ZN6__asanL8instanceE + 0x2d8) -> a1 = Z_to_bv 64 (t + 80) -> a2 = Z_to_bv 64 (t + 208) -> a4 = Z_to_bv 64 hm -> a5 = Z_to_bv 64 n ->
  rw_cells asegs m (AddrAU.d__ZN6__asanL8instanceE + 0x318) [C8 (Z_to_bv 64 Q_MAX); C8 (Z_to_bv 64 Q_MIN); C8 (Z_to_bv 64 Q_CACHE)] ->
  rw_cells asegs m AddrAU.a__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_1 [C8 (Z_to_bv 64 AFLAGS)] ->
  rw_cells asegs m (AddrAU.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x2c) [C4 (Z_to_bv 64 0x1000); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0xbe)] ->
  poison_cells m ->
  rw_cells asegs m hm [C1 (Z_to_bv 8 3); C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 actx)] ->
  1 <= n <= Q_MAX -> 0 <= b1 < 256 -> hm mod 16 = 0 -> ablk hm (hm + 16 + rup n 8) -> hm + 16 + rup n 8 <= ATOP -> hm + 16 <= ATOP ->
  rw_cells asegs m (shad (hm + 16)) [CB (Z.to_nat (shlen (rup n 8))) sjunk] ->
  rw_cells asegs m (t + 80) [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst0); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 qb)] ->
  0 <= nb < 2^62 -> 0 <= qb -> qb + n + 8192 < 2^62 -> 0 <= fst0 < 2^64 -> 0 <= lst < 2^64 ->
  sclr t 4096 -> t + 4096 <= ATOP -> t mod 4096 = 0 -> (hm + 16 <= t \/ t + 4096 <= hm) ->
  ek_pre ek RNG t nb lst n hm m ->
  dk_pre ek g RNG t lst hm (qb + ek_delta ek n) m ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG t 4096 -> rng RNG hm 16 -> rng RNG (shad (hm + 16)) (shlen (rup n 8)) ->
  iclr t 4096 ->
  evtF asegs RNG (put_tail_post ek g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t hm n nb fst0 lst qb b1 actx lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrAU.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m) fc None m (seg_rom asegs)).
Proof.
  intros ek; destruct ek as [nx bsz cnt hs cnt24 maxc csz stj | [|] nx bsz cnt24 maxc csz stj idxw chunks spacebeg b hs].
  - exact (put_tail_specA nx bsz cnt hs cnt24 maxc csz stj).
  - exact (put_tail_specNF nx bsz cnt24 maxc csz stj idxw chunks spacebeg b hs).
  - exact (put_tail_specNE nx bsz cnt24 maxc csz stj idxw chunks spacebeg b hs).
Qed.
End CANSEC1.
