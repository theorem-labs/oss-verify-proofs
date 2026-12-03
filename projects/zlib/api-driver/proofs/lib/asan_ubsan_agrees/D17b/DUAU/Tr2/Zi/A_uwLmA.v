(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zi/A_uwLmA.v (b5 (                ), seat of             ,           ), handed in in
                          NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none.
   BOTH image (b5,           ): no statement differs from the template's. ONE PROOF differs, lmemA_coreA's: the laid
   both record Both/J6A/InflCtx6a.LMEMA has one more field, la_leftc (the frame's VAR cell of `left` at FA + 496),
   between la_retc and la_sh: one more name in the record's pattern and one more case, proved as the other four VAR
   cells. The 33 frame numbers are judged SAME (                                 updatewindow's frame 112 in both
   images, AM_STK 4096, IA_CSTK 16384 and four numbers made of them). *)
(*        (inflate() G6 cases G / D,           ; g-residue         lmemA_client is       's): LMEMA across a call that
   is framed by POINTWISE agreement, not by agree_out over a finite change set. The zalloc hook keeps every client
   address of the heap interface, and the allocator writes metadata only AHEAP knows. So lmemA_vgen does not apply, and
   lmemA_coreA is its pointwise twin.
   - Agreement on each range LMEMA reads through the frame: the z_stream, the input, the output, the slots frame, the
     hbuf frame, the state block past its scalars, the tables' shadow, the hbuf shadow, and the callees' stack shadow
     outside the callee's own window.
   - Restated: the state's scalars, the heap objects' shadow and asan_win (from AHEAP after the call), the window, and
     the callee's stack shadow window.
   - The result is at (vwinA W N), the call's constants with the window (W, N), so case G's new window and case D's
     unchanged one are the same lemma.
   Each agreement becomes agree_out over the range's complement (cplF), so every E1 / ShadowE1 agree_out lemma applies
   per range. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Arr Frame MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** ** pointwise agreement on a range, and its complement as an agree_out set *)
Definition agree_onA (M M' : word -> option byte) (a n : Z) : Prop :=
  forall x : word, a <= bv_unsigned x < a + n -> M' x = M x.
Definition cplF (a n : Z) : franges := [(0, a); (a + n, 2 ^ 64 - (a + n))].

Lemma agree_on_outA : forall M M' a n, 0 <= a -> a + n <= 2 ^ 64 -> agree_onA M M' a n -> agree_out (cplF a n) M M'.
Proof.
  intros M M' a n H0 H1 H x Hx. apply H. pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R.
  unfold cplF in Hx. cbn [in_franges] in Hx. lia.
Qed.

Lemma cplF_disjA : forall A N a n, A <= a -> a + n <= A + N -> disj_franges (cplF A N) a n.
Proof. intros A N a n H1 H2 x Hx. unfold cplF. cbn [in_franges]. lia. Qed.

Lemma agree_on_subA : forall M M' a n a' n', agree_onA M M' a n -> a <= a' -> a' + n' <= a + n -> agree_onA M M' a' n'.
Proof. intros M M' a n a' n' H H1 H2 x Hx. apply H. lia. Qed.

(** the E1 / ShadowE1 agree_out lemmas, per range *)
Lemma cell_onA : forall M M' A N a w v, agree_onA M M' A N -> 0 <= A -> A + N <= 2 ^ 64 ->
  A <= a -> a + Z.of_nat w <= A + N -> cell s6a_segs M a w v -> cell s6a_segs M' a w v.
Proof.
  intros M M' A N a w v H H0 H1 H2 H3 Hc.
  exact (cell_agree_out s6a_segs _ M M' a w v (agree_on_outA M M' A N H0 H1 H) (cplF_disjA A N a _ H2 H3)
           ltac:(lia) ltac:(lia) Hc).
Qed.

Lemma cells_onA : forall M M' A N P st w n f, agree_onA M M' A N -> 0 <= A -> A + N <= 2 ^ 64 ->
  A <= P -> P + st * n <= A + N -> Z.of_nat w <= st -> cells s6a_segs M P st w n f -> cells s6a_segs M' P st w n f.
Proof.
  intros M M' A N P st w n f H H0 H1 H2 H3 H4 Hc.
  exact (cells_agree_out s6a_segs _ M M' P st w n f (agree_on_outA M M' A N H0 H1 H) (cplF_disjA A N P _ H2 H3) H4
           ltac:(lia) ltac:(lia) Hc).
Qed.

Lemma u8ro_onA : forall M M' A bs, agree_onA M M' A (Z.of_nat (length bs)) -> 0 <= A ->
  A + Z.of_nat (length bs) <= 2 ^ 64 -> Arr.u8ro s6a_segs M A bs -> Arr.u8ro s6a_segs M' A bs.
Proof.
  intros M M' A bs H H0 H1 Hc.
  exact (u8ro_agree s6a_segs _ M M' A bs (agree_on_outA M M' A _ H0 H1 H)
           (cplF_disjA A (Z.of_nat (length bs)) A (Z.of_nat (length bs)) ltac:(lia) ltac:(lia)) Hc).
Qed.

Lemma shz0_onA : forall M M' P len, agree_onA M M' (shadow_of P) (Z.of_nat (nshz P len)) -> 0 <= shadow_of P ->
  shadow_of P + Z.of_nat (nshz P len) <= 2 ^ 64 -> shz0 s6a_segs M P len -> shz0 s6a_segs M' P len.
Proof.
  intros M M' P len H H0 H1 Hc. unfold shz0 in *. apply (u8ro_onA M M'); [rewrite repeat_length; exact H | exact H0
                                                                        | rewrite repeat_length; exact H1 | exact Hc].
Qed.

Lemma shz_onA : forall M M' P len, agree_onA M M' (shadow_of P) (Z.of_nat (nshz P len)) -> 0 <= P -> 0 < len ->
  0 <= shadow_of P -> shadow_of P + Z.of_nat (nshz P len) <= 2 ^ 64 -> shz s6a_segs M P len -> shz s6a_segs M' P len.
Proof.
  intros M M' P len H HP Hl H0 H1 Hc.
  exact (shz_agree s6a_segs _ M M' P len HP Hl (agree_on_outA M M' _ _ H0 H1 H)
           (cplF_disjA (shadow_of P) (Z.of_nat (nshz P len)) (shadow_of P) (Z.of_nat (nshz P len)) ltac:(lia) ltac:(lia))
           Hc).
Qed.

Lemma nth_error_repeatA : forall {X} (x : X) n i, (i < n)%nat -> nth_error (repeat x n) i = Some x.
Proof. intros X x n. induction n as [|n IH]; intros i Hi; [lia|]. destruct i; [reflexivity|]. cbn. apply IH. lia. Qed.

(** a run of equal bytes at M, a sub-run of them restated at M', and agreement on the rest *)
Lemma bytes_at_mixA : forall (M M' : word -> option byte) A (n : nat) B (k : nat) (z : byte),
  Mem.bytes_at s6a_segs M A (repeat z n) -> Mem.bytes_at s6a_segs M' B (repeat z k) ->
  A <= B -> B + Z.of_nat k <= A + Z.of_nat n ->
  agree_onA M M' A (B - A) -> agree_onA M M' (B + Z.of_nat k) (A + Z.of_nat n - (B + Z.of_nat k)) ->
  Mem.bytes_at s6a_segs M' A (repeat z n).
Proof.
  intros M M' A n B k z (HA0 & HA1 & HA) (HB0 & HB1 & HB) H1 H2 AG1 AG2.
  unfold Mem.bytes_at. rewrite !repeat_length in *. split; [lia|]. split; [lia|].
  intros i Hi. rewrite (nth_error_repeatA z n i Hi).
  assert (OUT : ~ (B <= A + Z.of_nat i < B + Z.of_nat k) ->
                Mem.mrd s6a_segs M' (Mem.wa (A + Z.of_nat i)) = Some z).
  { intros NI. specialize (HA i Hi). rewrite (nth_error_repeatA z n i Hi) in HA. rewrite <- HA. unfold Mem.mrd.
    assert (E : M' (Mem.wa (A + Z.of_nat i)) = M (Mem.wa (A + Z.of_nat i))).
    { destruct (Z_lt_dec (A + Z.of_nat i) B) as [Lo|Ge].
      - apply AG1. rewrite Mem.wa_unsigned by lia. lia.
      - apply AG2. rewrite Mem.wa_unsigned by lia. lia. }
    rewrite E. reflexivity. }
  destruct (Z_lt_dec (A + Z.of_nat i) B) as [Lo|Ge]; [apply OUT; lia|].
  destruct (Z_lt_dec (A + Z.of_nat i) (B + Z.of_nat k)) as [In|Hi2]; [|apply OUT; lia].
  specialize (HB (Z.to_nat (A + Z.of_nat i - B)) ltac:(lia)). rewrite nth_error_repeatA in HB by lia.
  replace (B + Z.of_nat (Z.to_nat (A + Z.of_nat i - B))) with (A + Z.of_nat i) in HB by lia. exact HB.
Qed.

(** the read-only image is None in any memory with mem_inv *)
Lemma roda_of_invA : forall M, Mem.mem_inv s6a_segs M -> roda_clear M.
Proof.
  intros M HI x Hx. destruct (M x) as [b|] eqn:E; [|reflexivity]. exfalso.
  pose proof (HI x b E) as R. unfold s6a_segs in R. rewrite DAUImg.p_ro_addr in R.
  apply andb_false_iff in R. unfold RODA_LO, RODA_HI in Hx.
  destruct R as [R|R]; [apply Z.leb_gt in R | apply Z.ltb_ge in R]; lia.
Qed.

(** the stack above the image is mapped where stk holds *)
Lemma mapped_of_stkA : forall M lo hi a n, Frame.stk s6a_segs M lo hi -> lo <= a -> a + n <= hi ->
  AddrAU.img_hi <= a -> mapped M a n.
Proof.
  intros M lo hi a n (S0 & S1 & H) H1 H2 H3 x Hx.
  pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R.
  destruct (H (bv_unsigned x) ltac:(lia)) as (W & _).
  unfold s6a_segs in W. rewrite DAUImg.ref_wview_overlay in W by (rewrite Mem.wa_unsigned by lia; lia).
  rewrite <- (MState.Z_to_bv_bv_unsigned x). exact W.
Qed.

(** ** zlib 1.4 (                 ): the window block is [S + 68, S + 96) (wbits, wsize, whave, wnext at 68 .. 84,
       4 bytes of padding, the window pointer at S + 88; J6S/ISLayout,       's A_updwinStmt.uw_blk) and the state is
       7176 bytes with lens at S + 168 (1.3.1: [S + 56, S + 80), 7160, S + 152).
    the state's scalars across a call that rewrites its window block (g-residue's
    InflA_UwE.isl_win_upd, here with pointwise agreement and a new window pointer: case G's grant) *)
Definition sholeF (S : Z) : franges := [(0, S); (S + 68, 28); (S + 7176, 2 ^ 64 - (S + 7176))].

Lemma shole_agreeA : forall M M' S, 0 <= S -> S + 7176 <= 2 ^ 64 ->
  agree_onA M M' S 68 -> agree_onA M M' (S + 96) 7080 -> agree_out (sholeF S) M M'.
Proof.
  intros M M' S H0 H1 A1 A2 x Hx. pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R.
  unfold sholeF in Hx. cbn [in_franges] in Hx.
  destruct (Z_lt_dec (bv_unsigned x) (S + 68)) as [L|G]; [apply A1; lia | apply A2; lia].
Qed.

Lemma isl_win_updA : forall M M' S zp w0 w s ws' wh' wn',
  isl_scalars s6a_segs IA_LENFIX IA_DISTFIX M S (ISP zp w0) s ->
  agree_onA M M' S 68 -> agree_onA M M' (S + 96) 7080 -> 0 <= S -> S + 7176 <= 2 ^ 64 ->
  cell s6a_segs M' (S + 68) 4 (is_wbits s) -> cell s6a_segs M' (S + 72) 4 ws' -> cell s6a_segs M' (S + 76) 4 wh' ->
  cell s6a_segs M' (S + 80) 4 wn' -> cell s6a_segs M' (S + 88) 8 w ->
  isl_scalars s6a_segs IA_LENFIX IA_DISTFIX M' S (ISP zp w) (iset_wnext (iset_whave (iset_wsize s ws') wh') wn').
Proof.
  intros M M' S zp w0 w s ws' wh' wn' H A1 A2 H0 H1 C56 C60 C64 C68 C72.
  pose proof (shole_agreeA M M' S H0 H1 A1 A2) as HA.
  unfold isl_scalars in *. destruct s. unfold isl_vals in *.
  cbn [fields isl_layout iset_wnext iset_whave iset_wsize q_strm q_window] in H |- *.
  repeat match goal with Hc : _ /\ _ |- _ => destruct Hc end.
  repeat split;
    first [ eassumption
          | eapply (cell_agree_out _ _ _ _ _ _ _ HA);
              [ intros y Hy; unfold sholeF; cbn [in_franges]; cbn in Hy; lia | cbn; lia | cbn; lia | eassumption ] ].
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Core.
  Variable v : icvA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation WB := (ca_WB v). Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation WN := (ca_WN v). Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

  (** the call's constants with the window (W, N) *)
  Definition vwinA (W N : Z) : icvA :=
    ICVA (ca_sp v) (ca_R0 v) (ca_ZP v) (ca_S v) (ca_I0 v) (ca_P0 v) W (ca_NI v) (ca_NO v) N (ca_flush v) (ca_TOT0 v)
         (ca_fa v) (ca_ff v) (ca_opq v) (ca_NF v) (ca_CSP v) (ca_SCR v) (ca_FK v) (ca_L v) (ca_LB v) (ca_hd v).
  Lemma vwinA_id : vwinA WB WN = v.
  Proof. unfold vwinA. destruct v; reflexivity. Qed.

  (* the projections of (vwinA W N) are v's: lia must see the same atoms *)
  Local Ltac vw := cbn [vwinA ca_sp ca_R0 ca_ZP ca_S ca_I0 ca_P0 ca_WB ca_NI ca_NO ca_WN ca_flush ca_TOT0 ca_fa ca_ff
                        ca_opq ca_NF ca_CSP ca_SCR ca_FK ca_hd] in *.
  Local Ltac zl := vw; try unfold IA_SAVE, IA_NFR in *; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *; lia.
  (* a closed bound on the tables' shadow *)
  Local Ltac zc := unfold shadow_of, SHB, nshz, IA_LENFIX, IA_DISTFIX, IA_ORDER; vm_compute; discriminate.
  (* a shadow address of a stack / heap object below 2^47 *)
  Local Ltac shb := try unfold IA_NFR, IA_CSTK in *; unfold shadow_of, SHB; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                    Z.to_euclidean_division_equations; lia.

  (** the core: LMEMA at (vwinA W N) for w' (same icall and C locals, same lens / work / codes) from LMEMA at v, by
      agreement on the ranges read through the frame and the rest restated *)
  Lemma lmemA_coreA : forall (W N lo : Z) (w w' : iw) (M M' : word -> option byte),
    ictxA v -> LMEMA v w M -> 0 <= ir_put (w_r w) <= NO ->
    w_c w' = w_c w -> w_r w' = w_r w ->
    is_lens (w_s w') = is_lens (w_s w) -> is_work (w_s w') = is_work (w_s w) -> is_codes (w_s w') = is_codes (w_s w) ->
    (* agreement *)
    agree_onA M M' ZP 112 -> agree_onA M M' I0 NI -> agree_onA M M' P0 NO -> agree_onA M M' FA (sp - FA) ->
    agree_onA M M' NF IA_NFR -> agree_onA M M' (S + 168) 6992 ->
    agree_onA M M' (shadow_of IA_LENFIX) (Z.of_nat (nshz IA_LENFIX 2048)) ->
    agree_onA M M' (shadow_of IA_DISTFIX) (Z.of_nat (nshz IA_DISTFIX 128)) ->
    agree_onA M M' (shadow_of IA_ORDER) (Z.of_nat (nshz IA_ORDER 38)) ->
    agree_onA M M' (shadow_of NF) 8 ->
    agree_onA M M' (shadow_of CS) (shadow_of (CSP - 112 - Callee6a.AM_STK) - shadow_of CS) ->
    agree_onA M M' (shadow_of (CSP - 112)) (shadow_of CSP - shadow_of (CSP - 112)) ->
    (* restated *)
    StackA.stk_shz0 s6a_segs M' (CSP - 112) Callee6a.AM_STK ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs M' -> RtCellsA.rt_cellsA M' ->
    Frame.stk s6a_segs M' lo CSP -> lo <= CS ->
    isl_scalars s6a_segs IA_LENFIX IA_DISTFIX M' S (ISP ZP W) (iset_head (w_s w') (ca_hd v)) ->
    (N <> 0 -> cells s6a_segs M' W 1 1 N (arr_get (is_window (w_s w')))) ->
    shz0 s6a_segs M' S 7176 -> shz0 s6a_segs M' ZP 112 -> (0 < NI -> shz s6a_segs M' I0 NI) ->
    (0 < NO -> shz s6a_segs M' P0 NO) -> (0 < N -> shz s6a_segs M' W N) ->
    (0 < N -> Callee6a.asan_win M' W N) -> (0 < NI -> Callee6a.asan_win M' I0 NI) ->
    (0 < NO -> Callee6a.asan_win M' P0 NO) ->
    mapped M' S 7176 -> (N <> 0 -> mapped M' W N) ->
    LMEMA (vwinA W N) w' M'.
  Proof.
    intros W N lo w w' M M' C HM Hput Ec Er Elens Ework Ecodes
      AZ AI AP AF AN AS AT1 AT2 AT3 AH AC1 AC2 Hstk Hinv Hrt Hst Hlo Csc Cwin Shs Shz Shi Shp Shw Awi Awin Awout MS MW.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (ia_S v C) as (CS1 & CS2 & CS3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_NF v C) as (CN1 & CN2 & CN3).
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). pose proof (ia_CShi v C) as CHi.
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    (* BOTH image: the both LMEMA has one more VAR cell of the frame, la_leftc (FA + 496: `left`): one more name
       here and one more case below *)
    destruct HM as [Mrod Msc Mlens Mwork Mcodes Mwin Min Mout Mzs Mfr Mputc Mnextc Moutc Mretc Mleftc Msh Mrt Minv Mawin
                    MmF MmN MmZ MmS MmP MmW Mmcs].
    assert (TZ : forall a (w0 : nat) v0, ZP <= a -> a + Z.of_nat w0 <= ZP + 112 ->
                 cell s6a_segs M a w0 v0 -> cell s6a_segs M' a w0 v0).
    { intros a w0 v0 H1 H2 Hc. eapply cell_onA; [exact AZ | lia | lia | exact H1 | exact H2 | exact Hc]. }
    assert (TF : forall a (w0 : nat) v0, FA <= a -> a + Z.of_nat w0 <= sp ->
                 cell s6a_segs M a w0 v0 -> cell s6a_segs M' a w0 v0).
    { intros a w0 v0 H1 H2 Hc. eapply cell_onA; [exact AF | lia | lia | exact H1 | lia | exact Hc]. }
    constructor.
    - exact (roda_of_invA M' Hinv).
    - exact Csc.
    - rewrite Elens. eapply cells_onA; [exact AS | zl | zl | zl | zl | zl | exact Mlens].
    - rewrite Ework. eapply cells_onA; [exact AS | zl | zl | zl | zl | zl | exact Mwork].
    - rewrite Ecodes. eapply cells_onA; [exact AS | zl | zl | zl | zl | zl | exact Mcodes].
    - exact Cwin.
    - rewrite Ec. eapply cells_onA; [exact AI | zl | zl | zl | zl | zl | exact Min].
    - rewrite Ec, Er. eapply cells_onA; [exact AP | zl | zl | zl | zl | zl | exact Mout].
    - rewrite Ec. destruct Mzs as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & (ma & Zm & Zmk) & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
      unfold izsA.
      split; [apply TZ; [zl | zl | exact Z0]|]. split; [apply TZ; [zl | zl | exact Z8]|].
      split; [apply TZ; [zl | zl | exact Z16]|]. split; [apply TZ; [zl | zl | exact Z24]|].
      split; [apply TZ; [zl | zl | exact Z32]|]. split; [apply TZ; [zl | zl | exact Z40]|].
      split; [exists ma; split; [apply TZ; [zl | zl | exact Zm] | exact Zmk]|].
      split; [apply TZ; [zl | zl | exact Z56]|].
      split; [apply TZ; [zl | zl | exact Z64]|]. split; [apply TZ; [zl | zl | exact Z72]|].
      split; [apply TZ; [zl | zl | exact Z80]|]. split; [apply TZ; [zl | zl | exact Z96]|].
      apply TZ; [zl | zl | exact Z88].
    - destruct Mfr as (Fsv & Fsl). split.
      + intros r o Hin. specialize (Fsv r o Hin). pose proof (ia_saved_rng r o Hin) as Ho.
        apply TF; [zl | zl | exact Fsv].
      + intros o c Hin. specialize (Fsl o c Hin). pose proof (ia_fslots_rngV v o c Hin) as Ho.
        apply TF; [zl | zl | exact Fsl].
    - rewrite Er. apply TF; [zl | zl | exact Mputc].
    - rewrite Er. apply TF; [zl | zl | exact Mnextc].
    - rewrite Er. apply TF; [zl | zl | exact Moutc].
    - rewrite Er. apply TF; [zl | zl | exact Mretc].
    - rewrite Er. apply TF; [zl | zl | exact Mleftc].   (* BOTH: la_leftc *)
    - destruct Msh as (Ss & Sz & Si & Sp & Sw & Slf & Sdf & Sor & Shb & Sstk).
      unfold iashA. cbn [ca_S ca_ZP ca_I0 ca_P0 ca_WB ca_NI ca_NO ca_WN ca_NF ca_CSP vwinA].
      split; [exact Shs|]. split; [exact Shz|]. split; [exact Shi|]. split; [exact Shp|]. split; [exact Shw|].
      split; [eapply shz0_onA; [exact AT1 | zc | zc | exact Slf]|].
      split; [eapply shz0_onA; [exact AT2 | zc | zc | exact Sdf]|].
      split; [eapply shz_onA; [exact AT3 | unfold IA_ORDER; lia | lia | zc | zc | exact Sor]|].
      split.
      { assert (AH' : agree_onA M M' (shadow_of NF) (Z.of_nat (length ia_hbuf_sh))) by exact AH.
        eapply u8ro_onA; [exact AH' | shb | change (Z.of_nat (length ia_hbuf_sh)) with 8; shb | exact Shb]. }
      (* the callees' stack shadow: the callee's window restated, the rest by agreement *)
      unfold StackA.stk_shz0, shz0, Arr.u8ro in Sstk, Hstk |- *.
      unfold Callee6a.AM_STK, IA_CSTK in *.
      assert (N1 : Z.of_nat (nshz (CSP - 16384) 16384) = 2048)
        by (rewrite nshz8S by (Z.to_euclidean_division_equations; lia); reflexivity).
      assert (N2 : Z.of_nat (nshz (CSP - 112 - 4096) 4096) = 512)
        by (rewrite nshz8S by (Z.to_euclidean_division_equations; lia); reflexivity).
      assert (SH1 : shadow_of (CSP - 112 - 4096) = shadow_of (CSP - 16384) + 1522).
      { unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.to_euclidean_division_equations; lia. }
      assert (SH2 : shadow_of (CSP - 112) = shadow_of (CSP - 16384) + 2034).
      { unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.to_euclidean_division_equations; lia. }
      assert (SH3 : shadow_of CSP = shadow_of (CSP - 16384) + 2048).
      { unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.to_euclidean_division_equations; lia. }
      replace (CSP - 112 - 4096) with (CSP - 4208) in * by lia.
      replace (CSP - 112 - 4096) with (CSP - 4208) in AC1 by lia.
      eapply (bytes_at_mixA M M' _ _ (shadow_of (CSP - 4208)) _ _ Sstk Hstk); [lia | lia | |].
      + eapply agree_on_subA; [exact AC1 | lia | lia].
      + eapply agree_on_subA; [exact AC2 | lia | lia].
    - exact Hrt.
    - exact Hinv.
    - cbn [ca_WB ca_WN ca_I0 ca_NI ca_P0 ca_NO vwinA]. split; [exact Awi|]. split; [exact Awin | exact Awout].
    - intros x Hx. rewrite (AF x Hx). exact (MmF x Hx).
    - intros x Hx. rewrite (AN x Hx). exact (MmN x Hx).
    - intros x Hx. rewrite (AZ x Hx). exact (MmZ x Hx).
    - exact MS.
    - intros x Hx. rewrite (AP x Hx). exact (MmP x Hx).
    - exact MW.
    - eapply mapped_of_stkA; [exact Hst | zl | zl | unfold HIGHMEM_LO, IA_CSTK in *; zl].
  Qed.
End Core.

(** ** the zalloc hook's frame gives the core's agreements *)
Section Client.
  Context {rc : runConstT}.
  Variable v : icvA.
  Variable CI : list (Z * Z).
  Variable LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).
  Local Notation aclient := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB).

  (** what the hook's frame keeps at updatewindow's sp (= CSP): a client address off the counters, the state's window
      block and the callee's stack shadow window *)
  Definition hk_okA (a : Z) : Prop :=
    aclient CSP a /\ ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a /\ ~ (S + 68 <= a < S + 96)
    /\ ~ (shadow_of (CSP - 112 - Callee6a.AM_STK) <= a < shadow_of (CSP - 112)).

  Lemma agree_of_okA : forall M M' a n,
    (forall a0, 0 <= a0 < 2 ^ 64 -> hk_okA a0 -> M' (Mem.wa a0) = M (Mem.wa a0)) ->
    (forall x, a <= x < a + n -> hk_okA x) -> agree_onA M M' a n.
  Proof.
    intros M M' a n H HX x Hx. pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R.
    rewrite <- (MState.Z_to_bv_bv_unsigned x). apply H; [lia | apply HX; lia].
  Qed.

  Lemma not_hookA : forall a, AddrAU.img_hi <= a -> ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a.
  Proof. intros a H [X|X]; unfold DAUImg.PAEF_BLOCK in X; lia. Qed.

  (** an application address (LowMem or HighMem) is outside the callee's shadow window *)
  Lemma ok_appA : forall x, ictxA v -> aclient CSP x -> AddrAU.img_hi <= x -> ~ (S + 68 <= x < S + 96) ->
    x < SHB \/ HIGHMEM_LO <= x -> hk_okA x.
  Proof.
    intros x C Hc Hi Hs Ha. pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). pose proof (ia_CShi v C) as CHi.
    split; [exact Hc|]. split; [exact (not_hookA x Hi)|]. split; [exact Hs|].
    unfold Callee6a.AM_STK, IA_CSTK, HIGHMEM_LO in *. unfold shadow_of, SHB in *.
    rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.to_euclidean_division_equations. lia.
  Qed.

  (** a shadow address of the stack, the client image or a fake block *)
  Lemma ok_shadowA : forall a', ictxA v ->
    (ATOP <= a' < 2 ^ 47 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a'
     \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_fake LB a') -> 0 <= a' < 2 ^ 47 ->
    ~ (shadow_of (CSP - 112 - Callee6a.AM_STK) <= shadow_of a' < shadow_of (CSP - 112)) -> hk_okA (shadow_of a').
  Proof.
    intros a' C Ha' Hr He. pose proof (ia_am v C) as (_ & _ & _ & _ & Am_S & _). pose proof (ia_S v C) as (CS1 & CS2 & CS3).
    assert (SR : SHB <= shadow_of a' < HIGHMEM_LO).
    { unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.to_euclidean_division_equations. lia. }
    split.
    - do 3 right. exists a'. split; [exact Ha'|].
      unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF. lia.
    - split; [apply not_hookA; unfold SHB in SR; lia|]. split; [|exact He].
      unfold amem_rng in Am_S. unfold SHB, HIGHMEM_LO in *. lia.
  Qed.

  (** every shadow byte x in [lo8, hi8) is shadow_of (8 * (x - SHB)) *)
  Lemma shadow_inv8A : forall x, SHB <= x -> shadow_of (8 * (x - SHB)) = x.
  Proof.
    intros x H. unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z.mul_comm, Z.div_mul by lia. lia.
  Qed.

  Lemma lmemA_agreeA : forall (M M' : word -> option byte) (lo : Z),
    ictxA v ->
    (forall a, 0 <= a < 2 ^ 64 -> hk_okA a -> M' (Mem.wa a) = M (Mem.wa a)) ->
    CSP <= FA -> ATOP + 4096 <= lo -> lo <= CS ->
    (exists cls k, In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cls) NF k) LB /\ IA_NFR <= k) ->
    (exists b, In b LB /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= ZP
               /\ ZP + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
                              + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b) ->
    (exists b, In b LB /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= I0
               /\ I0 + NI <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
                             + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b) ->
    (0 < NO -> exists b, In b LB /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= P0
               /\ P0 + NO <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
                             + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b) ->
    (exists b, In b LB /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= S
               /\ S + 7176 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
                              + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b) ->
    (exists iv, In iv CI /\ fst iv <= IA_ORDER /\ IA_DISTFIX + 128 <= snd iv) ->
    agree_onA M M' ZP 112 /\ agree_onA M M' I0 NI /\ agree_onA M M' P0 NO /\ agree_onA M M' FA (sp - FA)
    /\ agree_onA M M' NF IA_NFR /\ agree_onA M M' S 68 /\ agree_onA M M' (S + 96) 7080
    /\ agree_onA M M' (shadow_of IA_LENFIX) (Z.of_nat (nshz IA_LENFIX 2048))
    /\ agree_onA M M' (shadow_of IA_DISTFIX) (Z.of_nat (nshz IA_DISTFIX 128))
    /\ agree_onA M M' (shadow_of IA_ORDER) (Z.of_nat (nshz IA_ORDER 38))
    /\ agree_onA M M' (shadow_of NF) 8
    /\ agree_onA M M' (shadow_of CS) (shadow_of (CSP - 112 - Callee6a.AM_STK) - shadow_of CS)
    /\ agree_onA M M' (shadow_of (CSP - 112)) (shadow_of CSP - shadow_of (CSP - 112)).
  Proof.
    intros M M' lo C HF HFA HLO HCS (cls & kN & INF & KN) (bZ & INZ & BZ1 & BZ2) (bI & INI & BI1 & BI2) HPb
      (bS & INS & BS1 & BS2) (iv & INC & IV1 & IV2).
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (ia_S v C) as (CS1 & CS2 & CS3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_NF v C) as (CN1 & CN2 & CN3).
    pose proof (ia_CSP v C) as (CC1 & CC2 & CC3). pose proof (ia_CShi v C) as CHi.
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_I & Am_P & _).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2).
    pose proof (ia_o_Z v C) as OZ. pose proof (ia_o_S v C) as OS. pose proof (ia_d_NC v C) as DNC.
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    unfold IA_SAVE, IA_NFR, IA_CSTK, Callee6a.AM_STK in *. unfold amem_rng in Am_C, Am_F, Am_N, Am_Z, Am_S, Am_I.
    unfold ATOP_MAX, ATOP_MIN in *.
    (* the application ranges *)
    assert (OBJ : forall b P n, In b LB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= P ->
                  P + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
                           + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b ->
                  AddrAU.img_hi <= P -> (forall x, P <= x < P + n -> ~ (S + 68 <= x < S + 96)) ->
                  (P + n <= SHB \/ HIGHMEM_LO <= P) -> 0 <= P -> P + n <= 2 ^ 64 -> agree_onA M M' P n).
    { intros b P n Hb H1 H2 H3 H4 H5 H6 H7. apply (agree_of_okA M M' P n HF). intros x Hx.
      apply ok_appA; [exact C | | lia | exact (H4 x Hx) | unfold SHB in *; lia].
      do 2 right; left. exists b. split; [exact Hb | lia]. }
    split.
    { apply (OBJ bZ); [exact INZ | lia | lia | lia | | unfold SHB in *; lia | lia | lia].
      intros x Hx Hs. pose proof (ia_d_ZS v C) as D. unfold sep in D. lia. }
    split.
    { apply (OBJ bI); [exact INI | lia | lia | | | unfold SHB in *; lia | lia | lia].
      - apply (ia_o_I v C). lia.
      - intros x Hx Hs. pose proof (ia_d_SI v C ltac:(lia)) as D. unfold sep in D. lia. }
    split.
    { destruct (Z_lt_le_dec 0 NO) as [Hn|Hn].
      - destruct (HPb Hn) as (bP & INP & BP1 & BP2). specialize (Am_P Hn). unfold amem_rng in Am_P.
        apply (OBJ bP); [exact INP | lia | lia | apply (ia_o_P v C); lia | | unfold SHB in *; lia | lia | lia].
        intros x Hx Hs. pose proof (ia_d_SP v C Hn) as D. unfold sep in D. lia.
      - intros x Hx. exfalso. lia. }
    split.
    { apply (agree_of_okA M M' FA (sp - FA) HF). intros x Hx.
      apply ok_appA; [exact C | left; lia | lia | | unfold SHB, HIGHMEM_LO in *; lia].
      intros Hs. exact (proj1 (proj2 (ia_d_sS v C x ltac:(lia))) ltac:(lia)). }
    split.
    { apply (agree_of_okA M M' NF 64 HF). intros x Hx.
      apply ok_appA; [exact C | | lia | | unfold SHB, HIGHMEM_LO in *; lia].
      - do 2 right; left. exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cls) NF kN).
        split; [exact INF | cbn; lia].
      - intros Hs. exact (proj2 (proj2 (ia_d_sS v C x ltac:(lia))) ltac:(unfold IA_NFR; lia)). }
    split.
    { apply (OBJ bS); [exact INS | lia | lia | lia | intros x Hx Hs; lia | unfold SHB in *; lia | lia | lia]. }
    split.
    { apply (OBJ bS); [exact INS | lia | lia | lia | intros x Hx Hs; lia | unfold SHB in *; lia | lia | lia]. }
    (* the shadow ranges *)
    assert (SHR : forall lo8 n8, SHB <= lo8 -> lo8 + n8 <= HIGHMEM_LO ->
                  (forall x, lo8 <= x < lo8 + n8 ->
                     (ATOP <= 8 * (x - SHB) < 2 ^ 47 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI (8 * (x - SHB))
                      \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_fake LB (8 * (x - SHB)))
                     /\ ~ (shadow_of (CSP - 112 - 4096) <= x < shadow_of (CSP - 112))) ->
                  agree_onA M M' lo8 n8).
    { intros lo8 n8 H1 H2 H3. apply (agree_of_okA M M' lo8 n8 HF). intros x Hx.
      destruct (H3 x Hx) as (Hk & He).
      rewrite <- (shadow_inv8A x ltac:(lia)). apply ok_shadowA; [exact C | exact Hk | unfold SHB, HIGHMEM_LO in *; lia |].
      rewrite (shadow_inv8A x ltac:(lia)). exact He. }
    assert (SHO : forall P, 0 <= P -> shadow_of P = P / 8 + SHB)
      by (intros P HP; unfold shadow_of; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    assert (TAB : forall P len, IA_ORDER <= P -> P + len <= IA_DISTFIX + 128 -> 0 < len -> P mod 8 = 0 ->
                  agree_onA M M' (shadow_of P) (Z.of_nat (nshz P len))).
    { intros P len H1 H2 H3 H4. unfold IA_ORDER, IA_DISTFIX in *.
      assert (NZ : Z.of_nat (nshz P len) = (P + len - 1) / 8 - P / 8 + 1).
      { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        rewrite Z2Nat.id by (Z.to_euclidean_division_equations; lia). reflexivity. }
      rewrite NZ, SHO by lia. apply SHR; [unfold SHB; Z.to_euclidean_division_equations; lia
                                        | unfold SHB, HIGHMEM_LO; Z.to_euclidean_division_equations; lia|].
      intros x Hx. split.
      - right; left. exists iv. split; [exact INC|]. unfold SHB in *. Z.to_euclidean_division_equations. lia.
      - rewrite !SHO by lia. unfold SHB in *. Z.to_euclidean_division_equations. lia. }
    split; [apply TAB; unfold IA_LENFIX, IA_ORDER, IA_DISTFIX; first [reflexivity | lia]|].
    split; [apply TAB; unfold IA_LENFIX, IA_ORDER, IA_DISTFIX; first [reflexivity | lia]|].
    split; [apply TAB; unfold IA_LENFIX, IA_ORDER, IA_DISTFIX; first [reflexivity | lia]|].
    split.
    { rewrite SHO by lia. apply SHR; [unfold SHB; Z.to_euclidean_division_equations; lia
                                    | unfold SHB, HIGHMEM_LO; Z.to_euclidean_division_equations; lia|].
      intros x Hx. split.
      - do 2 right. exists cls, NF, kN. split; [exact INF|]. unfold SHB in *. Z.to_euclidean_division_equations. lia.
      - rewrite !SHO by lia. unfold SHB in *. Z.to_euclidean_division_equations. lia. }
    split.
    { rewrite !SHO by lia. apply SHR; [unfold SHB; Z.to_euclidean_division_equations; lia
                                     | unfold SHB, HIGHMEM_LO; Z.to_euclidean_division_equations; lia|].
      intros x Hx. split.
      - left. unfold SHB in *. Z.to_euclidean_division_equations. lia.
      - rewrite !SHO by lia. unfold SHB in *. Z.to_euclidean_division_equations. lia. }
    { rewrite !SHO by lia. apply SHR; [unfold SHB; Z.to_euclidean_division_equations; lia
                                     | unfold SHB, HIGHMEM_LO; Z.to_euclidean_division_equations; lia|].
      intros x Hx. split.
      - left. unfold SHB in *. Z.to_euclidean_division_equations. lia.
      - rewrite !SHO by lia. unfold SHB in *. Z.to_euclidean_division_equations. lia. }
  Qed.
End Client.
End FXG.
