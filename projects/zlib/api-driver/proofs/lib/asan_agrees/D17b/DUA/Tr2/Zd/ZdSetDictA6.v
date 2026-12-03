(*                        (              ; api r2         , ASan pin         , lps         ):
   D17b/DUA/Tr2/Zd/ZdSetDictA6.v =           's relabel_a1 + repath_a1 of the 11-15         D17b/DUA/Zd/ZdSetDictA6.v (0 replay lines;
   BYTECMP: the zlib functions of api-driver.asan are RELOC-UB, same size as 11-15), then            's substall
   hand rows (declines_a1's real rows),            and           ; the 11-15 AddrA sums are kept as written.
   No hand rows (declines_a1: none). Same names. *)
(*              (ASan deflate, deflateSetDictionary's whole call): the kit for the head's runtime calls (adler32 and
   __asan_memset): their contracts change the shadow of their own stack window as well as application memory, so the
   shadow facts move across such a write set by granule separation (shadow_sepA: an aligned window's shadow misses the
   shadow of any range apart from it; shz0_callA / shz_callA / dsk_shA_callA / slice_callA), and the window's shadow,
   zero before and after, drops out of the write set (munch_drop_shA). Also srep_defA_at across a write set that misses
   the stream entirely (srep_keepA, through ZdSetDictA3.srep_updA) and adler32 at a call site in the footprint form
   (adler_siteA, Ck6aProofF.adler32_run6aF_ok). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz FillWinModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require AdlerModel TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require PropExec Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CkP Require RegsFull.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel SymEx2Tac SymEx2Expr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import DSLayout ZSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a DS6a RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmt Ck6aStmtF Ck6aProofF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA ShadowKitA A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdDeflRepA ZdStmtA ZdSetDictA2 ZdSetDictA3 A_ckitF.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.
Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.
Module RF := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CkP.RegsFull.

(** ** granule separation *)

Lemma shadow_sepA : forall P len a n, 0 <= P -> 0 < len -> 0 <= a -> 0 < n -> a mod 8 = 0 -> n mod 8 = 0 ->
  (P + len <= a \/ a + n <= P) ->
  shadow_of P + Z.of_nat (nshz P len) <= shadow_of a \/ shadow_of a + Z.of_nat (nshz a n) <= shadow_of P.
Proof.
  intros P len a n P0 L0 A0 N0 A8 N8 D. unfold shadow_of, nshz. rewrite !Z.shiftr_div_pow2 by lia.
  change (2 ^ 3) with 8. rewrite !Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

(** the shadow interval of [a, a + n) *)
Definition sh_ivl (a n : Z) : Z * Z := (shadow_of a, shadow_of a + Z.of_nat (nshz a n)).

Lemma sh_outsideA : forall Wapp a n P len x,
  (forall y, SHB <= y < HIGHMEM_LO -> outside Wapp y) ->
  0 <= P -> P + len <= 2 ^ 47 -> 0 < len -> 0 <= a -> 0 < n -> a mod 8 = 0 -> n mod 8 = 0 ->
  (P + len <= a \/ a + n <= P) ->
  shadow_of P <= x < shadow_of P + Z.of_nat (nshz P len) -> outside (Wapp ++ [sh_ivl a n]) x.
Proof.
  intros Wapp a n P len x HW P0 P1 L0 A0 N0 A8 N8 D Hx.
  pose proof (shadow_sepA P len a n P0 L0 A0 N0 A8 N8 D) as SEP.
  apply ZdSetDictA2.outside_app_introA.
  - apply HW. clear - Hx P0 P1 L0. unfold shadow_of, nshz, SHB, HIGHMEM_LO in *. rewrite !Z.shiftr_div_pow2 in * by lia.
    change (2 ^ 3) with 8 in *. rewrite Z2Nat.id in Hx by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
  - unfold sh_ivl. cbn [outside]. split; [lia | exact I].
Qed.

Lemma shz0_callA : forall (m m' : mem) Wapp a n P len,
  shz0 psegs m P len -> munch (Wapp ++ [sh_ivl a n]) m m' -> (forall y, SHB <= y < HIGHMEM_LO -> outside Wapp y) ->
  0 <= P -> P + len <= 2 ^ 47 -> 0 < len -> 0 <= a -> 0 < n -> a mod 8 = 0 -> n mod 8 = 0 ->
  (P + len <= a \/ a + n <= P) -> shz0 psegs m' P len.
Proof.
  intros m m' Wapp a n P len H MU HW P0 P1 L0 A0 N0 A8 N8 D. unfold shz0, u8ro in *.
  eapply ShadowKitA.bytes_at_munch; [exact H | exact MU |].
  intros i Hi. rewrite repeat_length in Hi. apply (sh_outsideA Wapp a n P len); try assumption. lia.
Qed.

Lemma shz_callA : forall (m m' : mem) Wapp a n P len,
  shz psegs m P len -> munch (Wapp ++ [sh_ivl a n]) m m' -> (forall y, SHB <= y < HIGHMEM_LO -> outside Wapp y) ->
  0 <= P -> P + len <= 2 ^ 47 -> 0 < len -> 0 <= a -> 0 < n -> a mod 8 = 0 -> n mod 8 = 0 ->
  (P + len <= a \/ a + n <= P) -> shz psegs m' P len.
Proof.
  intros m m' Wapp a n P len (r & LAST & H) MU HW P0 P1 L0 A0 N0 A8 N8 D. exists r. split; [exact LAST|].
  unfold u8ro in *. eapply ShadowKitA.bytes_at_munch; [exact H | exact MU |].
  pose proof (nshz_pos P len P0 L0) as NP.
  intros i Hi. unfold shz_bytes in Hi. rewrite length_app, repeat_length in Hi. cbn [length] in Hi.
  apply (sh_outsideA Wapp a n P len); try assumption. lia.
Qed.

(** the zero shadow of the state's six ranges across a runtime call *)
Lemma dsk_shA_callA : forall (m m' : mem) Wapp a n ds ds' S p,
  ZdRepA.dsk_shA m ds S p -> munch (Wapp ++ [sh_ivl a n]) m m' -> (forall y, SHB <= y < HIGHMEM_LO -> outside Wapp y) ->
  0 <= a -> 0 < n -> a mod 8 = 0 -> n mod 8 = 0 ->
  (p_strm p + 112 <= a \/ a + n <= p_strm p) -> (S + 5968 <= a \/ a + n <= S) ->
  (p_window p + arr_len (ds_window ds) <= a \/ a + n <= p_window p) ->
  (p_prev p + 2 * arr_len (ds_prev ds) <= a \/ a + n <= p_prev p) ->
  (p_head p + 2 * arr_len (ds_head ds) <= a \/ a + n <= p_head p) ->
  (p_pending_buf p + arr_len (ds_pending_buf ds) <= a \/ a + n <= p_pending_buf p) ->
  ZdRepA.dsk_invA ds S p -> ZdRepA.dsizesA ds ->
  arr_len (ds_window ds') = arr_len (ds_window ds) -> arr_len (ds_prev ds') = arr_len (ds_prev ds) ->
  arr_len (ds_head ds') = arr_len (ds_head ds) -> arr_len (ds_pending_buf ds') = arr_len (ds_pending_buf ds) ->
  ZdRepA.dsk_shA m' ds' S p.
Proof.
  intros m m' Wapp a n ds ds' S p (H1 & H2 & H3 & H4 & H5 & H6) MU HW A0 N0 A8 N8 DV DS DW DP DH DB IV DZ LW LP LH LB.
  destruct IV as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & S47 & SAM & _ & _ & W47 & WAM & _ & _ & P47 & PAM
                  & _ & _ & H47 & HAM & _ & _ & B47 & BAM & _ & STA & _ & _).
  destruct DZ as (WB & HBr & EWS & _ & EHS & _ & _ & ELB & _ & DLW & DLP & DLH & DLB & _).
  assert (WS9 : 512 <= ds_w_size ds) by (rewrite EWS; change 512 with (2 ^ 9); apply Z.pow_le_mono_r; lia).
  assert (HS8 : 256 <= ds_hash_size ds) by (rewrite EHS; change 256 with (2 ^ 8); apply Z.pow_le_mono_r; lia).
  assert (LB0 : 0 < ds_lit_bufsize ds) by (rewrite ELB; apply Z.pow_pos_nonneg; lia).
  unfold ZdRepA.dsk_shA, ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in *. rewrite LW, LP, LH, LB.
  unfold amem_rng, SHB, HIGHMEM_LO in SAM, WAM, PAM, HAM, BAM, STA.
  split; [apply (shz0_callA m m' Wapp a n); [exact H1 | exact MU | exact HW | clear - STA; lia | clear - STA; lia
                                            | clear; lia | exact A0 | exact N0 | exact A8 | exact N8 | exact DV]|].
  split; [apply (shz0_callA m m' Wapp a n); [exact H2 | exact MU | exact HW | clear - SAM; lia | clear - SAM; lia
                                            | clear; lia | exact A0 | exact N0 | exact A8 | exact N8 | exact DS]|].
  split; [apply (shz0_callA m m' Wapp a n); [exact H3 | exact MU | exact HW | clear - WAM; lia | clear - WAM; lia
                                            | clear - DLW WS9; lia | exact A0 | exact N0 | exact A8 | exact N8 | exact DW]|].
  split; [apply (shz0_callA m m' Wapp a n); [exact H4 | exact MU | exact HW | clear - PAM; lia | clear - PAM; lia
                                            | clear - DLP WS9; lia | exact A0 | exact N0 | exact A8 | exact N8 | exact DP]|].
  split; [apply (shz0_callA m m' Wapp a n); [exact H5 | exact MU | exact HW | clear - HAM; lia | clear - HAM; lia
                                            | clear - DLH HS8; lia | exact A0 | exact N0 | exact A8 | exact N8 | exact DH]|].
  apply (shz0_callA m m' Wapp a n); [exact H6 | exact MU | exact HW | clear - BAM; lia | clear - BAM; lia
                                    | clear - DLB LB0; lia | exact A0 | exact N0 | exact A8 | exact N8 | exact DB].
Qed.

(** a slice's facts across a runtime call apart from it *)
Lemma slice_callA : forall RNG (m m' : mem) Wapp a n A k,
  ZdStmtA.slice_okA RNG m A k -> munch (Wapp ++ [sh_ivl a n]) m m' -> wmono psegs m m' ->
  (forall y, SHB <= y < HIGHMEM_LO -> outside Wapp y) -> 0 <= a -> 0 < n -> a mod 8 = 0 -> n mod 8 = 0 ->
  (A + k <= a \/ a + n <= A) -> ZdStmtA.slice_okA RNG m' A k.
Proof.
  intros RNG m m' Wapp a n A k H MU WM HW A0 N0 A8 N8 D P n' H1 H2 H3.
  destruct (H P n' H1 H2 H3) as (SZ & (AM & NB & RLO & RHI & R1 & R2 & R3 & R4 & SW) & RG & WS).
  assert (PB : 0 <= P /\ P + n' <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in AM; lia).
  split; [exact (shz_callA m m' Wapp a n P n' SZ MU HW ltac:(lia) ltac:(lia) H3 A0 N0 A8 N8 ltac:(lia))|].
  split; [| exact (conj RG WS)].
  split; [exact AM|]. split; [exact NB|]. exists RLO, RHI. split; [exact R1|]. split; [exact R2|]. split; [exact R3|].
  split; [exact R4|]. unfold ShadowWrA.shw in *. exact (wr_at_transport psegs m m' _ _ SW WM).
Qed.

(** the window's shadow, zero before and after, drops out of the write set *)
Lemma munch_drop_shA : forall W (m m' : mem) a n,
  munch (W ++ [sh_ivl a n]) m m' -> shz0 psegs m a n -> shz0 psegs m' a n -> 0 <= a -> a + n <= 2 ^ 47 -> 0 < n ->
  munch W m m'.
Proof.
  intros W m m' a n MU H H' A0 A1 N0 x Hx.
  assert (Z0 : forall mm, shz0 psegs mm a n -> shadow_of a <= bv_unsigned x < shadow_of a + Z.of_nat (nshz a n) ->
                 mm x = Some (Z_to_bv 8 0)).
  { intros mm (_ & _ & HR) Hin. unfold shadow_of in *.
    assert (SB : SHB <= Z.shiftr a 3 + SHB) by (rewrite Z.shiftr_div_pow2 by lia; pose proof (Z.div_pos a (2 ^ 3) A0 ltac:(lia)); lia).
    set (i := Z.to_nat (bv_unsigned x - (Z.shiftr a 3 + SHB))).
    rewrite repeat_length in HR.
    specialize (HR i ltac:(subst i; lia)). rewrite nth_error_repeat in HR by (subst i; lia).
    replace (Mem.wa (Z.shiftr a 3 + SHB + Z.of_nat i)) with x in HR
      by (subst i; unfold Mem.wa; rewrite Z2Nat.id by lia; replace (Z.shiftr a 3 + SHB + (bv_unsigned x - (Z.shiftr a 3 + SHB)))
            with (bv_unsigned x) by lia; rewrite Z_to_bv_bv_unsigned; reflexivity).
    unfold Mem.mrd in HR. destruct (mm x) as [b|] eqn:E; [exact HR|].
    rewrite ref_seg_rom_none in HR; [discriminate|]. right. unfold SHB in SB, Hin. clear - SB Hin. lia. }
  destruct (Z_lt_le_dec (bv_unsigned x) (shadow_of a)) as [L|L];
    [| destruct (Z_lt_le_dec (bv_unsigned x) (shadow_of a + Z.of_nat (nshz a n))) as [R|R]].
  - apply MU. apply ZdSetDictA2.outside_app_introA; [exact Hx|]. unfold sh_ivl. cbn [outside]. split; [lia | exact I].
  - rewrite (Z0 m' H' ltac:(lia)), (Z0 m H ltac:(lia)). reflexivity.
  - apply MU. apply ZdSetDictA2.outside_app_introA; [exact Hx|]. unfold sh_ivl. cbn [outside]. split; [lia | exact I].
Qed.

(** ** srep_defA_at across a write set that misses the stream entirely *)

Lemma fields_munchA : forall segs W (m m' : mem) A L vs size,
  MemRel.fields segs m A L vs -> MemRel.layout_within L size = true -> munch W m m' -> disjoint_from W A size ->
  0 <= A -> A + size <= 2 ^ 64 -> MemRel.fields segs m' A L vs.
Proof.
  intros segs W m m' A L. induction L as [|[o w] L' IH]; intros vs size Hf HL MU D HA HAs.
  - destruct vs; [exact I | destruct Hf].
  - destruct vs as [|v vs']; [destruct Hf|]. destruct Hf as [Hc Hf'].
    cbn [MemRel.layout_within] in HL. apply andb_prop in HL as [HL HL']. apply andb_prop in HL as [H0 H1].
    apply Z.leb_le in H0. apply Z.leb_le in H1.
    split; [| exact (IH vs' size Hf' HL' MU D HA HAs)].
    eapply ZdSetDictA3.cell_munchA; [exact Hc | exact MU | | lia | lia]. eapply ZdSetDictA3.disj_subA; [exact D | lia | lia].
Qed.

Lemma zsrep_munchA : forall mok za zf W (m m' : mem) pv S z,
  ZRepA.zsrepA mok za zf m pv S z -> munch W m m' -> wmono psegs m m' -> disjoint_from W pv 112 ->
  ZRepA.zsrepA mok za zf m' pv S z.
Proof.
  intros mok za zf W m m' pv S z ZS MU WM D. unfold ZRepA.zsrepA in *.
  destruct ZS as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & (ma & Ema & C9) & (ni & ai & no & ao & rs & D1 & D2 & D3 & D4 & D5) & R).
  assert (T : forall off cs, rw_cells psegs m (pv + off) cs -> 0 <= off -> off + Z.of_nat (cells_size cs) <= 112 ->
                 rw_cells psegs m' (pv + off) cs).
  { intros off cs H O1 O2. eapply rw_cells_transport; [exact H | exact MU | exact WM |].
    apply (ZdSetDictA3.disj_subA W pv 112); first [exact D | lia]. }
  split; [apply T; [exact C1| lia| cbn; lia]|].
  split; [apply T; [exact C2| lia| cbn; lia]|].
  split; [apply T; [exact C3| lia| cbn; lia]|].
  split; [apply T; [exact C4| lia| cbn; lia]|].
  split; [apply T; [exact C5| lia| cbn; lia]|].
  split; [apply T; [exact C6| lia| cbn; lia]|].
  split; [apply T; [exact C7| lia| cbn; lia]|].
  split; [apply T; [exact C8| lia| cbn; lia]|].
  split; [exists ma; split; [exact Ema| apply T; [exact C9| lia| cbn; lia]]|].
  split; [exists ni, ai, no, ao, rs; repeat match goal with |- _ /\ _ => split end; apply T;
          first [eassumption | lia | cbn; lia]|].
  exact R.
Qed.

Lemma srep_keepA : forall za zf hdr (m m' : mem) L HA pv z ds S p gh W,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z ds S p gh -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W pv 112 -> disjoint_from W S 5968 -> disjoint_from W (p_window p) (arr_len (ds_window ds)) ->
  disjoint_from W (p_prev p) (2 * arr_len (ds_prev ds)) -> disjoint_from W (p_head p) (2 * arr_len (ds_head ds)) ->
  disjoint_from W (p_pending_buf p) (arr_len (ds_pending_buf ds)) -> ZdRepA.dsk_shA m' ds S p ->
  ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z ds S p gh.
Proof.
  intros za zf hdr m m' L HA pv z ds S p gh W SA MU WM DV DS DW DP DH DB SH'.
  pose proof SA as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SL).
  pose proof DI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & S47 & _ & _ & _ & _ & _ & _ & _ & _ & _
                    & _ & HIH & H47 & _ & _ & _ & _ & _ & _ & _ & _ & _).
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47.
  apply (ZdSetDictA3.srep_updA za zf hdr m m' L HA pv z z ds ds S p gh W SA MU WM DW DP DB
           ltac:(apply (ZdSetDictA3.disj_subA W S 5968 _ _ DS); clear; lia) SH').
  - exact (zsrep_munchA _ za zf W m m' pv S z ZS MU WM DV).
  - unfold DS6a.ds6a_scalars in *.
    exact (fields_munchA _ W m m' S _ _ 5968 SC DS6a.ds6a_layout_within MU DS ltac:(clear - S0; lia) ltac:(clear - S47; lia)).
  - unfold DS6a.ds6a_headA in *.
    eapply ZdSetDictA3.cells_munchA; [exact HD | exact MU | exact DH | clear; lia | clear - HIH; lia | clear - H47; lia].
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - intros mm H. exact H.
  - exact TL.
  - exact RG.
  - exact DZ.
  - exact BY.
  - exact DI.
Qed.

(** ** adler32 at a call site, in the footprint form *)

Section Calls.
Context {rc : runConstT}.

Lemma adler_siteA : forall RNG (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32) (ra : word)
    (usp adler P : Z) (d : list byte)
    (x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  bytes_at psegs m P d -> 0 <= adler < 2 ^ 64 -> AdlerModel.adler_canon adler -> 1 <= P ->
  Z.of_nat (length d) < 2 ^ 32 -> HIGHMEM_LO + 160 <= usp -> usp <= 2 ^ 47 -> MemRel.mapped m (usp - 160) 160 ->
  amem_rng P (Z.of_nat (length d)) -> (P + Z.of_nat (length d) <= usp - 160 \/ usp <= P) ->
  mem_inv psegs m -> rt_cellsA m -> stk_shz0 psegs m usp 160 ->
  (1 <= Z.of_nat (length d) -> shz psegs m P (Z.of_nat (length d))) -> bv_unsigned ra mod 2 = 0 ->
  rng RNG Ck6aStmtF.IMG6A_RLO Ck6aStmtF.IMG6A_RLEN -> rng RNG (usp - 160) 160 -> rng RNG P (Z.of_nat (length d)) ->
  (1 <= Z.of_nat (length d) -> rng RNG (shadow_of P) (Z.of_nat (nshz P (Z.of_nat (length d))))) ->
  (forall (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
     munch [(usp - 160, usp); sh_ivl (usp - 160) 160] m m' -> (forall x, m x <> None -> m' x <> None) ->
     mem_inv psegs m' -> stk_shz0 psegs m' usp 160 ->
     evtF psegs RNG Q (MS (mkR ra (Z_to_bv 64 usp) x3 x4 t0 t1 t2 x8 x9
                              (Z_to_bv 64 (AdlerModel.adler32_z_spec adler P d)) a1 a2 a3 a4 a5 a6 a7
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                          F ra fc None m' (seg_rom psegs))) ->
  evtF psegs RNG Q
    (MS (mkR ra (Z_to_bv 64 usp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 adler) (Z_to_bv 64 P) (Z_to_bv 64 (Z.of_nat (length d)))
             x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrA.f_adler32) fc None m (seg_rom psegs)).
Proof.
  intros RNG Q m F fc ra usp adler P d x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
         x28 x29 x30 x31 BI AR AC P1 DL SPL SPH MAP AM SEP MI RTC SZ0 SZB RA2 RIMG RSTK RD RDS K.
  set (regs := mkR ra (Z_to_bv 64 usp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 adler) (Z_to_bv 64 P)
                   (Z_to_bv 64 (Z.of_nat (length d))) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
                   x30 x31).
  assert (RDN : rdn Segs6a.s6a_segs m (SymEx2Expr.zw P) (length d) = Some d).
  { pose proof (bytes_at_rdn psegs m P d 0 (length d) BI ltac:(lia)) as R. change (Z.of_nat 0) with 0 in R. rewrite Z.add_0_r in R.
    rewrite skipn_O, firstn_all in R. exact R. }
  destruct (@Ck6aProofF.adler32_run6aF_ok (OP.mkFP F fc) RNG m regs adler P d usp ra RDN AR AC P1 DL SPL SPH MAP AM SEP MI
              (proj1 RTC) SZ0 SZB ltac:(apply Hoare.ret_ok_even; exact RA2) eq_refl eq_refl eq_refl eq_refl eq_refl
              RIMG RSTK RD RDS)
    as (R' & m' & RUN & R10 & R2 & FR & AG & GR & MI' & SZ').
  eapply (A_ckitF.evtF_of_mstepsF_mkR psegs RNG Q regs F (Z_to_bv 64 AddrA.f_adler32) ra fc m m' (seg_rom psegs) R');
    [apply RF.rfull_mkR | exact RUN |].
  intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29
         y30 y31 ER.
  subst R'.
  assert (KEEP : forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2Tac.reg_in r Ck6aStmt.ck_clob6a = false ->
                   OP.getr (mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26
                              y27 y28 y29 y30 y31) r = OP.getr regs r) by exact FR.
  pose proof (KEEP 1%bv eq_refl) as K1. pose proof (KEEP 3%bv eq_refl) as K3. pose proof (KEEP 4%bv eq_refl) as K4.
  pose proof (KEEP 8%bv eq_refl) as K8. pose proof (KEEP 9%bv eq_refl) as K9.
  pose proof (KEEP 18%bv eq_refl) as K18. pose proof (KEEP 19%bv eq_refl) as K19. pose proof (KEEP 20%bv eq_refl) as K20.
  pose proof (KEEP 21%bv eq_refl) as K21. pose proof (KEEP 22%bv eq_refl) as K22. pose proof (KEEP 23%bv eq_refl) as K23.
  pose proof (KEEP 24%bv eq_refl) as K24. pose proof (KEEP 25%bv eq_refl) as K25. pose proof (KEEP 26%bv eq_refl) as K26.
  pose proof (KEEP 27%bv eq_refl) as K27.
  change (y1 = ra) in K1. change (y3 = x3) in K3. change (y4 = x4) in K4. change (y8 = x8) in K8. change (y9 = x9) in K9.
  change (y18 = x18) in K18. change (y19 = x19) in K19. change (y20 = x20) in K20. change (y21 = x21) in K21.
  change (y22 = x22) in K22. change (y23 = x23) in K23. change (y24 = x24) in K24. change (y25 = x25) in K25.
  change (y26 = x26) in K26. change (y27 = x27) in K27.
  change (y2 = SymEx2Expr.zw usp) in R2. change (y10 = SymEx2Expr.zw (AdlerModel.adler32_z_spec adler P d)) in R10.
  subst y1 y2 y3 y4 y8 y9 y10 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27.
  apply (K m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31).
  - intros x Hx. apply AG. unfold stk_out, sh_ivl, Ck6aStmt.ADLER_FR6A in *. cbn [outside] in Hx. cbn [MemRel.in_franges]. lia.
  - exact GR.
  - exact MI'.
  - exact SZ'.
Qed.

End Calls.
