(*         (Part D, the plain twins,           ): deflate_stored on the dsl PLAIN image (D6P), the callee kits at the DI
   level for any frame with FR + 32 <= K: [call_tsb_g] (_tr_stored_block with any buf / len / last, on D6P's
   TrStored6p contract, whose frame is 32), [call_mcw] (memcpy from the window to next_out), [aw_finish] (the copy's
   z_stream and block_start stores, DeflKit6p.fp_finish with the window as the source), [emit_finish], the window copy
   kit and the extra state cells. The P twin of                      (                   , then the tsb call by hand).
   NEW. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface ZChkAdl DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel RefDeflStored2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import DeflSlow6_1p DeflSlow6_4p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p Callee6p TreesRod6p TreesApi6p TrStored6p TrFlushBits6p DeflBlkApi6p DeflKit6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require TrStored6p.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Local Ltac lia_ap1 Hx Hin K1 K2 := first [ match goal with D : _ \/ _ |- _ => clear - Hx Hin D K1 K2; lia end | lia ].   (*                    p2: try each disjoint-regions fact alone; falls back to lia *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* tr_stored_block keeps the window, prev, head, strm and the sizes, for any buf / len / last *)
Lemma tsbg_window : forall s buf len last, ds_window (tr_stored_block s buf len last) = ds_window s.
Proof using . intros. exact (k_tr_stored_block ds_window true true keeps_window eq_refl s buf len last). Qed.
Lemma tsbg_prev : forall s buf len last, ds_prev (tr_stored_block s buf len last) = ds_prev s.
Proof using . intros. exact (k_tr_stored_block ds_prev true true DeflSlow6_1p.keeps_prev eq_refl s buf len last). Qed.
Lemma tsbg_head : forall s buf len last, ds_head (tr_stored_block s buf len last) = ds_head s.
Proof using . intros. exact (k_tr_stored_block ds_head true true DeflSlow6_1p.keeps_head eq_refl s buf len last). Qed.
Lemma tsbg_strm : forall s buf len last, ds_strm (tr_stored_block s buf len last) = ds_strm s.
Proof using . intros. exact (k_tr_stored_block ds_strm true true keeps_strm eq_refl s buf len last). Qed.
Lemma tsbg_sizes : forall s buf len last, DeflSlow6_1p.ds_sizes (tr_stored_block s buf len last) = DeflSlow6_1p.ds_sizes s.
Proof using . intros. exact (k_tr_stored_block DeflSlow6_1p.ds_sizes true true DeflSlow6_1p.keeps_sizes eq_refl s buf len last). Qed.

(* pointwise algebra of byte writes: P's code stores the same cells as U's in another order, and DI only looks at a
   memory pointwise, so a reordered store sequence keeps DI (DI_ptw below) *)
Lemma wbytes_ext : forall bs (m m' : word -> option byte) (a : word), (forall y, m y = m' y) ->
  forall x, wbytes m a bs x = wbytes m' a bs x.
Proof using .
  induction bs as [|b r IH]; intros m m' a E x; cbn [wbytes]; [apply E|].
  apply IH. intros y. destruct (bv_eqb y a); [reflexivity | apply E].
Qed.

Lemma wbytes_out : forall bs (m : word -> option byte) (a x : word),
  bv_unsigned a + Z.of_nat (length bs) <= 2 ^ 64 ->
  ~ (bv_unsigned a <= bv_unsigned x < bv_unsigned a + Z.of_nat (length bs)) -> wbytes m a bs x = m x.
Proof using .
  intros bs m a x Hn Hx. destruct (Z_lt_le_dec (bv_unsigned x) (bv_unsigned a)) as [L|L].
  - apply wbytes_below; lia.
  - apply wbytes_above; lia.
Qed.

Lemma wbytes_in_indep : forall bs (m m' : word -> option byte) (a x : word),
  bv_unsigned a + Z.of_nat (length bs) <= 2 ^ 64 -> bv_unsigned a <= bv_unsigned x < bv_unsigned a + Z.of_nat (length bs) ->
  wbytes m a bs x = wbytes m' a bs x.
Proof using .
  induction bs as [|b r IH]; intros m m' a x Hnw Hx; cbn [length] in *; [lia|].
  cbn [wbytes].
  destruct (Z.eq_dec (bv_unsigned x) (bv_unsigned a)) as [E|E].
  - assert (Hxa : bv_eqb x a = true) by (unfold bv_eqb; apply Z.eqb_eq; exact E).
    destruct r as [|b' r'].
    + cbn [wbytes]. rewrite Hxa. reflexivity.
    + cbn [length] in Hnw.
      assert (Hu1 : bv_unsigned (a + 1) = bv_unsigned a + 1) by (apply u_add1; lia).
      rewrite !wbytes_below by (cbn [length]; lia). rewrite Hxa. reflexivity.
  - pose proof (bv_unsigned_in_range 64 x) as Hxr. change (bv_modulus 64) with (2 ^ 64) in Hxr.
    assert (Hu1 : bv_unsigned (a + 1) = bv_unsigned a + 1) by (apply u_add1; lia).
    apply IH; lia.
Qed.

Lemma wbytes_swap : forall (m : word -> option byte) (a1 a2 : word) b1 b2 x,
  bv_unsigned a1 + Z.of_nat (length b1) <= 2 ^ 64 -> bv_unsigned a2 + Z.of_nat (length b2) <= 2 ^ 64 ->
  (bv_unsigned a1 + Z.of_nat (length b1) <= bv_unsigned a2 \/ bv_unsigned a2 + Z.of_nat (length b2) <= bv_unsigned a1) ->
  wbytes (wbytes m a1 b1) a2 b2 x = wbytes (wbytes m a2 b2) a1 b1 x.
Proof using .
  intros m a1 a2 b1 b2 x H1 H2 Hd.
  destruct (Z_lt_le_dec (bv_unsigned x) (bv_unsigned a2)) as [L2|L2];
    [| destruct (Z_lt_le_dec (bv_unsigned x) (bv_unsigned a2 + Z.of_nat (length b2))) as [U2|U2]].
  2: { (* x in the second range *)
       rewrite (wbytes_in_indep b2 (wbytes m a1 b1) m a2 x) by lia.
       rewrite (wbytes_out b1 (wbytes m a2 b2) a1 x) by lia. reflexivity. }
  all: rewrite (wbytes_out b2 (wbytes m a1 b1) a2 x) by lia.
  all: destruct (Z_lt_le_dec (bv_unsigned x) (bv_unsigned a1)) as [L1|L1];
    [| destruct (Z_lt_le_dec (bv_unsigned x) (bv_unsigned a1 + Z.of_nat (length b1))) as [U1|U1]].
  all: first [ rewrite (wbytes_in_indep b1 m (wbytes m a2 b2) a1 x) by lia; reflexivity
             | rewrite (wbytes_out b1 m a1 x) by lia; rewrite (wbytes_out b1 (wbytes m a2 b2) a1 x) by lia;
               rewrite (wbytes_out b2 m a2 x) by lia; reflexivity ].
Qed.

(* gp / tp (x3 / x4) are not in LZ_CLOB: the compositions carry them from the entry registers r0 *)
Definition K34 (r0 R : bvmap 5 word) : Prop := getr R 3 = getr r0 3 /\ getr R 4 = getr r0 4.

Lemma K34_via : forall r0 R R' (L : list reg), K34 r0 R -> (forall r : reg, reg_in r L = false -> getr R' r = getr R r) ->
  reg_in 3%bv L = false -> reg_in 4%bv L = false -> K34 r0 R'.
Proof using . intros r0 R R' L [A3 A4] Hfr H3 H4. split; [rewrite (Hfr _ H3); exact A3 | rewrite (Hfr _ H4); exact A4]. Qed.

Lemma K34_refl : forall R, K34 R R.
Proof using . intros R. split; reflexivity. Qed.

Lemma K34_trans : forall r0 R1 R2, K34 r0 R1 -> K34 R1 R2 -> K34 r0 R2.
Proof using . intros r0 R1 R2 [A B] [C D]. split; congruence. Qed.

Section Glue.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp K FR : Z).
Hypothesis MEMCPY : memcpy_run6p.
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation OUTB := (zp_out zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation lbs := (ds_lit_bufsize ds).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - FR).
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp K FR.
Hypothesis HK32 : FR + 32 <= K.
Hypothesis HFR0 : 0 < FR.
Local Abbreviation DI := (DeflKit6p.DI ROM mem S p zp ds sp K FR).
Local Abbreviation BRm := (BR DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.Fd S p zp ds sp K) mem S p PBL).
Local Abbreviation Fd := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.Fd S p zp ds sp K).
Local Abbreviation GD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.GD S p zp ds sp K FR).
Local Abbreviation GDo := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.GDo S p zp ds sp K FR).
Local Abbreviation RZ := (DeflKit6p.RZ ROM mem S p zp ds sp K FR).
Local Abbreviation RZmisc := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.RZmisc ROM mem S p zp ds sp K FR).
Local Abbreviation CST := (DeflKit6p.CST ds).
Local Abbreviation DI_eqst := (DeflKit6p.DI_eqst ROM mem S p zp ds sp K FR).
Local Abbreviation RZ_agree := (DeflKit6p.RZ_agree ROM mem S p zp ds flush ra sp K FR HH).
Local Abbreviation in_GDo := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.in_GDo S p zp ds sp K FR).
Local Abbreviation in_Fd := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.in_Fd S p zp ds sp K).

Let HL : ZRH6p K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6p ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.

Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6p_SIZE, dsl_SIZE, zsl_SIZE in H.
Local Ltac mappedF i H :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH i ltac:(lia)) as H; unfold ZRF in H; cbn [nth fst snd] in H; unfold ds6p_SIZE, dsl_SIZE, zsl_SIZE in H.

(* ------------------------------------------------------------------ *)
(* _tr_stored_block(s, buf, len, last) at the DI level                 *)
(* ------------------------------------------------------------------ *)

Definition Ftsb : franges := [(S, ds6p_SIZE); (PB, PBL); (SP - 32, 32)].

Lemma call_tsb_g : forall regs m1 m X (ra' : word) (buf : option Z) (bufp len last : Z),
  DI m1 m X -> ret_ok ra' -> BINV PBL X -> ds_pending (tr_stored_block X buf len last) <= PBL ->
  0 <= last <= 1 -> 0 <= len < 2 ^ 32 ->
  match buf with
  | None => bufp = 0 /\ len = 0
  | Some off => bufp = W + off /\ 0 <= off /\ off + len <= 2 * ws
                /\ (forall j, off <= j < off + len -> 0 <= arr_get (ds_window X) j < 256)
  end ->
  getr regs 10 = zw S -> getr regs 11 = zw bufp -> getr regs 12 = zw len -> getr regs 13 = zw last ->
  getr regs 2 = zw SP -> getr regs 1 = ra' ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f__tr_stored_block) : word) m s6p_rom) (mkst R ra' m' s6p_rom)
    /\ DI m1 m' (tr_stored_block X buf len last)
    /\ (forall a w v, cell DPImg.psegs m a w v -> SP <= a -> a + Z.of_nat w <= sp -> cell DPImg.psegs m' a w v)
    /\ (forall r : reg, reg_in r SB_CLOB = false -> getr R r = getr regs r).
Proof using HFR0 HK32 HWF MEMCPY.
  intros regs m1 m X ra' buf bufp len last HDI Hret HBI Hroom Hlast Hlen Hbuf P10 P11 P12 P13 P2 P1.
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  unfold mapped in MF.
  pose proof (BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (BA1 & BA2 & BA3 & _). pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof (DeflSlow6_1p.wf_wsz _ HWF) as Wws.
  apartF 0%nat 1%nat A01. apartF 0%nat 5%nat A05. apartF 1%nat 5%nat A15.
  apartF 0%nat 2%nat A02. apartF 1%nat 2%nat A12. apartF 2%nat 5%nat A25.
  assert (HBRH : BRH Ftsb S p PBL).
  { unfold BRH, Ftsb, ds6p_SIZE, dsl_SIZE. split; [lia|]. split; [lia|]. split; [lia|].
    split; [intros x Hx; cbn; lia|]. split; [intros x Hx; cbn; lia|]. split; [intros x Hx; cbn; lia|]. intros x Hx; cbn; lia. }
  assert (Hcf : call_frame Ftsb m S PB PBL SP 32).
  { unfold call_frame, Ftsb, ds6p_SIZE, dsl_SIZE. split; [lia|]. split; [intros x Hx; cbn; lia|].
    split; [intros x Hx; apply MF; lia|]. split; lia. }
  assert (Hsrc : tsb_src Ftsb m p X buf bufp len).
  { intros Hnz. destruct buf as [off|]; [| exfalso; destruct Hbuf as [_ E]; exact (Hnz E)].
    destruct Hbuf as (Hbp & Ho & Hol' & Hwb).
    exists off. split; [reflexivity|]. split; [exact Hbp|]. split; [exact Ho|]. split; [rewrite Lw; exact Hol'|].
    split; [exact Cw|]. split; [exact Hwb|]. split; [lia|]. split; [rewrite Lw; lia|].
    rewrite Lw. unfold Ftsb, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia_ap1 Hx Hin HK32 HFR0. }
  (* 1.4 (      ): _tr_stored_block stores bi_used (S + 5944, 4), so its 1.4 walk asks that the frame cover that cell
     (flush's 1.4 caller D6P/Defl6_5bp gives the same argument) *)
  destruct (TrStored6p.tr_stored_block_run6p_ok Ftsb m m S p PBL X ra' regs SP buf bufp len last MEMCPY HBRH
              ltac:(unfold Ftsb; apply sub_franges_here; unfold ds6p_SIZE, dsl_SIZE; lia) Hret
              (BR_self DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc _ Ftsb _ _ _ _ _ _ HB)
              HBI Hroom Hlast Hlen Hcf Hsrc P10 P11 P12 P13 P2 P1)
    as (R & m' & Hms & HB' & Hfr). unfold A6P_TR_STORED_BLOCK in Hms. symex_pc_lit_in Hms.
  destruct (BR_back DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStoredCall6p.FXG.Glue.Fd Ftsb mem S p PBL m m' X _ HB HB') as [HB2 Hag].
  { unfold Ftsb, ds6p_SIZE, dsl_SIZE. intros x [Hx|[Hx|[Hx|[]]]]; cbn in Hx; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStoredCall6p.FXG.Glue.in_Fd; lia. }
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB') as (_ & _ & _ & _ & _ & _ & _ & HGR').
  exists R, m'. split; [exact Hms|].
  assert (HFM : forall x : word, in_franges Ftsb (bv_unsigned x) -> m x <> None).
  { unfold Ftsb, ds6p_SIZE, dsl_SIZE. intros x [Hx|[Hx|[Hx|[]]]]; cbn in Hx; [apply MS; exact Hx | apply MP; exact Hx | apply MF; lia]. }
  split.
  { split; [exact HB2|].
    pose proof (tsbg_sizes X buf len last) as Esz. unfold DeflSlow6_1p.ds_sizes in Esz.
    assert (Esz1 : ds_w_size (tr_stored_block X buf len last) = ds_w_size X) by congruence.
    assert (Esz2 : ds_hash_size (tr_stored_block X buf len last) = ds_hash_size X) by congruence.
    assert (Esz3 : ds_lit_bufsize (tr_stored_block X buf len last) = ds_lit_bufsize X) by congruence.
    split; [| rewrite Esz1, Esz2, Esz3; exact (conj Ews (conj Ehs Elbs))].
    rewrite tsbg_window, tsbg_prev, tsbg_head, tsbg_strm.
    eapply (RZ_agree m1 m m' _ _ _ _ Ftsb HR Hag); try exact HGR'; try exact HFM.
    - unfold Ftsb, ds6p_SIZE, dsl_SIZE. intros x [Hx|[Hx|[Hx|[]]]]; cbn in Hx; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStoredCall6p.FXG.Glue.in_GDo; lia.
    - unfold Ftsb, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia_ap1 Hx Hin HK32 HFR0.
    - apartF 1%nat 3%nat A13. apartF 3%nat 5%nat A35. apartF 0%nat 3%nat A03. unfold Ftsb, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia_ap1 Hx Hin HK32 HFR0.
    - apartF 1%nat 4%nat A14. apartF 4%nat 5%nat A45. apartF 0%nat 4%nat A04. unfold Ftsb, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia_ap1 Hx Hin HK32 HFR0.
    - apartF 1%nat 6%nat A16. apartF 5%nat 6%nat A56. apartF 0%nat 6%nat A06. unfold Ftsb, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia_ap1 Hx Hin HK32 HFR0.
    - apartF 1%nat 8%nat A18. apartF 5%nat 8%nat A58. apartF 0%nat 8%nat A08. unfold Ftsb, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia_ap1 Hx Hin HK32 HFR0.
    - apartF 1%nat 7%nat A17. apartF 5%nat 7%nat A57. apartF 0%nat 7%nat A07. unfold Ftsb, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia_ap1 Hx Hin HK32 HFR0. }
  split; [| exact Hfr].
  intros a w v Hc Ha1 Ha2.
  apply (cell_agree_out DPImg.psegs Ftsb m m' a w v Hag); [| lia | lia | exact Hc].
  unfold Ftsb, ds6p_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia.
Qed.

(* ------------------------------------------------------------------ *)
(* memcpy(next_out, window + block_start, n) and the stores after it    *)
(* ------------------------------------------------------------------ *)

Lemma call_mcw : forall regs m1 m X (n : nat) (ra' : word),
  DI m1 m X -> ret_ok ra' ->
  let len := Z.of_nat n in
  let olen := Z.of_nat (length (cs_out_rev (ds_strm X))) in
  0 <= ds_block_start X -> ds_block_start X + len <= 2 * ws -> len <= cs_avail_out (ds_strm X) ->
  getr regs 1 = ra' -> getr regs 10 = zw (OUTB + olen) -> getr regs 11 = zw (W + ds_block_start X) -> getr regs 12 = zw len ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_memcpy) : word) m s6p_rom)
           (mkst R ra' (wbytes m (zw (OUTB + olen)) (fbytes (arr_get (ds_window X)) (ds_block_start X) n)) s6p_rom)
    /\ getr R 10 = zw (OUTB + olen)
    /\ (forall r : reg, reg_in r memcpy_clob = false -> getr R r = getr regs r).
Proof using HWF MEMCPY.
  intros regs m1 m X n ra' HDI Hret len olen Hbs0 Hbs1 Hla P1 P10 P11 P12.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (Cw & _ & _ & _ & _ & _ & HM & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol). pose proof HM as (_ & _ & _ & _ & HGR).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (DeflSlow6_1p.wf_wsz _ HWF) as Wws. mappedF 7%nat M7. apartF 2%nat 7%nat Ap27.
  rewrite Lw in Cw.
  destruct (MEMCPY m regs (OUTB + olen) (W + ds_block_start X) n (fbytes (arr_get (ds_window X)) (ds_block_start X) n) ra'
              ltac:(apply (cells_rdn DPImg.psegs m W (2 * ws)); [exact Cw | lia | fold len; lia | lia | lia])
              ltac:(lia) ltac:(fold len; lia) ltac:(lia) ltac:(fold len; lia) ltac:(fold len; lia)
              ltac:(intros x Hx; apply HGR; apply M7; fold len in Hx; lia) Hret P1 P10 P11 P12)
    as (R & Hms & R10 & Hfr). symex_pc_lit_in Hms.
  exists R. split; [exact Hms|]. split; [exact R10 | exact Hfr].
Qed.

Lemma aw_finish : forall m1 m X (n : nat) (vtot : Z),
  DI m1 m X ->
  let len := Z.of_nat n in
  let olen := Z.of_nat (length (cs_out_rev (ds_strm X))) in
  let l := arr_slice (ds_window X) (ds_block_start X) len in
  let M0 := wbytes m (zw (OUTB + olen)) (fbytes (arr_get (ds_window X)) (ds_block_start X) n) in
  let M1 := wbytes M0 (zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + len)) in
  let M2 := wbytes M1 (zw (strm + 32)) (Z_to_le_bytes 4 (cs_avail_out (ds_strm X) - len)) in
  let M3 := wbytes M2 (zw (strm + 40)) (Z_to_le_bytes 8 vtot) in
  let M4 := wbytes M3 (zw (S + 152)) (Z_to_le_bytes 8 (ds_block_start X + len)) in
  0 <= len -> len <= cs_avail_out (ds_strm X) -> 0 <= ds_block_start X -> ds_block_start X + len <= 2 * ws ->
  0 <= cs_total_out (ds_strm X) -> vtot mod 2 ^ 64 = (cs_total_out (ds_strm X) + len) mod 2 ^ 64 ->
  DI m1 M4 (awpost X len).
Proof using HWF.
  intros m1 m X n vtot HDI len olen l M0 M1 M2 M3 M4 Hlen0 Hla Hbs0 Hbs1 Htot Evt.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & Zo & HM & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  assert (Hl : Z.of_nat (length l) = len) by (subst l; unfold arr_slice; rewrite arr_slice_nat_length; lia).
  set (st' := cs_emit (ds_strm X) l).
  assert (Eol' : Z.of_nat (length (cs_out_rev st')) = olen + len).
  { subst st' olen. unfold cs_emit. dsred. rewrite List.rev_append_rev, length_app, length_rev. lia. }
  destruct (DeflKit6p.DI_out_write ROM mem S p zp ds flush ra sp K FR HH m1 m X (fbytes (arr_get (ds_window X)) (ds_block_start X) n) HDI
              ltac:(rewrite fbytes_length; fold len; lia)) as (HB0 & Cw0 & Cp0 & Ch0 & Zs0 & Zi0 & Zo0 & HMf & _).
  fold olen M0 in HB0, Cw0, Cp0, Ch0, Zs0, Zi0, Zo0, HMf.
  pose proof (HMf st' ltac:(rewrite Eol', fbytes_length; fold len; lia)) as HM0. clear HMf.
  pose proof (memcpy_dst_cells' m (OUTB + olen) (fbytes (arr_get (ds_window X)) (ds_block_start X) n)) as Cnew0. fold M0 in Cnew0.
  pose proof HM0 as (_ & _ & _ & _ & HGR0). mappedF 6%nat M6'. mappedF 7%nat M7.
  pose proof (zsl_upd_next_out_emit DPImg.psegs M0 strm zp S (ds_strm X) l Zs0 ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs1.
  rewrite Hl in Zs1. fold olen in Zs1. change (wbytes M0 (zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + len))) with M1 in Zs1.
  assert (HB1 : BRm M1 X) by (apply (DeflKit6p.BR_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB0 | lia | cbn; lia]).
  assert (HM1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStoredCall6p.FXG.Glue.RZmisc m1 M1 st').
  { apply (DeflKit6p.RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM0 | lia | cbn; lia | intros x Hx; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStoredCall6p.FXG.Glue.in_GDo; cbn in Hx; lia | lia | intros x Hx; apply HGR0; apply M6'; cbn in Hx; lia]. }
  pose proof (zsl_upd_avail_out DPImg.psegs M1 strm zp S (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len) Zs1 ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs2.
  change (wbytes M1 _ _) with M2 in Zs2.
  assert (HB2 : BRm M2 X) by (apply (DeflKit6p.BR_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB1 | lia | cbn; lia]).
  assert (HM2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStoredCall6p.FXG.Glue.RZmisc m1 M2 st').
  { apply (DeflKit6p.RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM1 | lia | cbn; lia | intros x Hx; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStoredCall6p.FXG.Glue.in_GDo; cbn in Hx; lia | lia | intros x Hx; apply wbytes_grows; apply HGR0; apply M6'; cbn in Hx; lia]. }
  assert (EM3 : M3 = wbytes M2 (zw (strm + 40)) (Z_to_le_bytes 8 (wrap64 (cs_total_out (ds_strm X) + len)))).
  { subst M3. f_equal. apply Z_to_le_bytes_mod_eq. change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64).
    rewrite Evt, wrap64_mod, Z.mod_mod by lia. reflexivity. }
  pose proof (zsl_upd_total_out DPImg.psegs M2 strm zp S (cset_avail_out (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len)) (wrap64 (cs_total_out (ds_strm X) + len)) Zs2 ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs3.
  rewrite <- EM3 in Zs3.
  assert (HB3 : BRm M3 X) by (apply (DeflKit6p.BR_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB2 | lia | cbn; lia]).
  assert (HM3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStoredCall6p.FXG.Glue.RZmisc m1 M3 st').
  { apply (DeflKit6p.RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM2 | lia | cbn; lia | intros x Hx; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStoredCall6p.FXG.Glue.in_GDo; cbn in Hx; lia | lia | intros x Hx; do 2 apply wbytes_grows; apply HGR0; apply M6'; cbn in Hx; lia]. }
  assert (OTH : forall P nn (f : Z -> Z) (w : nat), Z.of_nat w <= Z.of_nat w ->
            (P = W /\ nn = 2 * ws /\ (w = 1)%nat) \/ (P = PV /\ nn = ws /\ (w = 2)%nat) \/ (P = HD /\ nn = hs /\ (w = 2)%nat) \/ (P = INP /\ nn = ILEN /\ (w = 1)%nat) ->
            cells DPImg.psegs M0 P (Z.of_nat w) w nn f -> cells DPImg.psegs M3 P (Z.of_nat w) w nn f).
  { intros P nn f w _ HP Hc. pose proof (DeflSlow6_1p.wf_wsz _ HWF) as Wws. pose proof (wf_hsz _ HWF) as Whs.
    apartF 2%nat 6%nat Ap26. apartF 3%nat 6%nat Ap36. apartF 4%nat 6%nat Ap46. apartF 6%nat 8%nat Ap68.
    destruct HP as [(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]]; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *;
      (do 3 (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]); exact Hc). }
  pose proof Cw0 as Cw0'. pose proof Cp0 as Cp0'. pose proof Ch0 as Ch0'. pose proof Zi0 as Zi0'.
  rewrite Lw in Cw0'. rewrite Lp in Cp0'. rewrite Lh in Ch0'. unfold zsl_input in Zi0'. rewrite Ein in Zi0'.
  pose proof (OTH W (2 * ws) _ 1%nat ltac:(lia) ltac:(left; auto) Cw0') as Cw3.
  pose proof (OTH PV ws _ 2%nat ltac:(lia) ltac:(right; left; auto) Cp0') as Cp3.
  pose proof (OTH HD hs _ 2%nat ltac:(lia) ltac:(right; right; left; auto) Ch0') as Ch3.
  pose proof (OTH INP ILEN _ 1%nat ltac:(lia) ltac:(right; right; right; auto) Zi0') as Zi3.
  assert (Zo3 : cells DPImg.psegs M3 OUTB 1 1 (olen + len) (fun i => nth (Z.to_nat i) (cs_output (cs_emit (ds_strm X) l)) 0)).
  { assert (Zo0' : cells DPImg.psegs M0 OUTB 1 1 (olen + len) (fun i => nth (Z.to_nat i) (cs_output (cs_emit (ds_strm X) l)) 0)).
    { intros i Hi. rewrite DeflKit6p.cs_output_emit. cbn beta.
      destruct (Z_lt_le_dec i olen) as [Hlo|Hhi].
      - rewrite app_nth1 by (rewrite DeflKit6p.length_cs_output; lia). apply Zo0. lia.
      - rewrite app_nth2 by (rewrite DeflKit6p.length_cs_output; lia). rewrite DeflKit6p.length_cs_output.
        specialize (Cnew0 ltac:(lia) ltac:(rewrite fbytes_length; fold len; lia) (i - olen) ltac:(rewrite fbytes_length; fold len; lia)).
        cbn beta in Cnew0. rewrite DeflKit6p.fbytes_nth_mod in Cnew0 by lia.
        replace (Z.of_nat (Z.to_nat (i - olen))) with (i - olen) in Cnew0 by lia.
        replace (OUTB + olen + 1 * (i - olen)) with (OUTB + 1 * i) in Cnew0 by lia.
        replace (Z.to_nat i - length (cs_out_rev (ds_strm X)))%nat with (Z.to_nat (i - olen)) by lia.
        subst l. unfold arr_slice. rewrite arr_slice_nat_nth by lia.
        replace (ds_block_start X + Z.of_nat (Z.to_nat (i - olen))) with (ds_block_start X + (i - olen)) by lia.
        apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cell_mod DPImg.psegs _ _ _ _)). change (2 ^ (8 * Z.of_nat 1)) with (2 ^ 8). exact Cnew0. }
    apartF 6%nat 7%nat Ap67.
    do 3 (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]). exact Zo0'. }
  assert (HD3 : DI m1 M3 (set_strm X (cset_total_out (cset_avail_out (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len))
                                         (wrap64 (cs_total_out (ds_strm X) + len))))).
  { split; [exact HB3|]. split; [| dsred; exact HS3]. dsred. unfold RZ, DeflKit6p.RZ.
    rewrite Lw, Lp, Lh. split; [exact Cw3|]. split; [exact Cp3|]. split; [exact Ch3|]. split; [exact Zs3|].
    split; [unfold zsl_input; dsred; unfold cs_emit; dsred; rewrite Ein; exact Zi3|].
    split; [unfold zsl_outA; dsred; replace (Z.of_nat (length (cs_out_rev (cs_emit (ds_strm X) l)))) with (olen + len)
              by (unfold cs_emit; dsred; rewrite List.rev_append_rev, length_app, length_rev; lia); exact Zo3|].
    split; [eapply DeflKit6p.RZmisc_eqo; [exact HM3 | subst st'; dsred; reflexivity]|].
    unfold CST, DeflKit6p.CST. dsred. unfold cs_emit; dsred. rewrite List.rev_append_rev, length_app, length_rev.
    repeat split; try assumption; lia. }
  unfold awpost. cbv zeta. subst M4.
  eapply DI_eqst; [apply (DeflKit6p.DI_st_block_start _ _ _ _ _ _ _ _ _ _ _ HH); [exact HD3 | reflexivity]|].
  dsred. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* the emit after read_buf(strm, next_out, len): the bytes are already at next_out (ReadBuf6u.call_rbo); next_out +=
   len, avail_out -= len, total_out += len make them part of the output *)
(* ------------------------------------------------------------------ *)

(* a write that only touches a piece of the callee area keeps DI (D6U/ReadBuf6u's, on the P kit) *)
Lemma DI_agree_frame : forall m1 m m' X (a n : Z),
  DI m1 m X -> agree_out [(a, n)] m m' -> sp - K <= a -> a + n <= sp - FR -> 0 <= n ->
  (forall x, m x <> None -> m' x <> None) -> DI m1 m' X.
Proof using HWF.
  intros m1 m m' X a n HDI Hag Ha0 Ha1 Hn Hgr. clear HK32 HFR0 MEMCPY.
  pose proof HDI as (HB & HR & HS3).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HB as (_ & _ & _ & _ & Epbl & _).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (wf_lbs _ HWF) as Wlbs.
  unfold mapped in MF.
  apartF 0%nat 1%nat A01. apartF 0%nat 5%nat A05.
  split.
  { unfold BR.
    split; [eapply ds6p_scalars_agree; [exact Hsc | exact Hag | intros x Hx Hin; cbn in Hin; unfold ds6p_SIZE in Hx; lia | lia | unfold ds6p_SIZE; lia]|].
    split; [unfold ds6p_arrays in *; eapply DeflSlow6_4p.arrays_agree_out; [exact Har | exact Hag | intros x Hx; cbn in Hx; lia | lia | lia]|].
    split; [exact Hlens|].
    split; [unfold dsl_pendA in Hpend; rewrite Epbl in Hpend; eapply cells_agree_out; [exact Hag | intros x Hx Hin; cbn in Hin; lia | cbn; lia | lia | lia | exact Hpend]|].
    split; [exact Epbl|].
    split; [eapply agree_out_trans; [exact HagF | eapply agree_out_weaken; [exact Hag | intros x Hx; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStoredCall6p.FXG.Glue.in_Fd; cbn in Hx; lia]]|].
    split; [intros x Hx; apply Hgr; apply MS; exact Hx|]. split; [intros x Hx; apply Hgr; apply MP; exact Hx|].
    intros x Hx. apply Hgr. apply HGR0. exact Hx. }
  split; [| exact HS3].
  eapply (RZ_agree m1 m m' _ _ _ _ [(a, n)] HR Hag); try exact Hgr.
  - intros x Hx. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStoredCall6p.FXG.Glue.in_GDo. cbn in Hx. lia.
  - intros x Hx. cbn in Hx. destruct Hx as [Hx|[]]. apply MF. lia.
  - apartF 0%nat 2%nat A02. intros x Hx Hin; cbn in Hin; lia.
  - apartF 0%nat 3%nat A03. intros x Hx Hin; cbn in Hin; lia.
  - apartF 0%nat 4%nat A04. intros x Hx Hin; cbn in Hin; lia.
  - apartF 0%nat 6%nat A06. intros x Hx Hin; cbn in Hin; unfold zsl_SIZE in Hx; lia.
  - apartF 0%nat 8%nat A08. intros x Hx Hin; cbn in Hin; lia.
  - apartF 0%nat 7%nat A07. intros x Hx Hin; cbn in Hin; lia.
Qed.

(* DI only sees a memory pointwise *)
Lemma DI_ptw : forall m1 m m' X, DI m1 m X -> (forall x, m' x = m x) -> DI m1 m' X.
Proof using HWF.
  intros m1 m m' X HDI E. clear HK32 HFR0 MEMCPY.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  apply (DI_agree_frame m1 m m' X (sp - K) 0 HDI); [intros x _; apply E | lia | lia | lia | intros x Hx; rewrite E; exact Hx].
Qed.

(* aw_finish with P's store order: block_start first, then next_out, avail_out, total_out *)
Lemma aw_finishP : forall m1 m X (n : nat) (vtot : Z),
  DI m1 m X ->
  let len := Z.of_nat n in
  let olen := Z.of_nat (length (cs_out_rev (ds_strm X))) in
  let M0 := wbytes m (zw (OUTB + olen)) (fbytes (arr_get (ds_window X)) (ds_block_start X) n) in
  let M1 := wbytes M0 (zw (S + 152)) (Z_to_le_bytes 8 (ds_block_start X + len)) in
  let M2 := wbytes M1 (zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + len)) in
  let M3 := wbytes M2 (zw (strm + 32)) (Z_to_le_bytes 4 (cs_avail_out (ds_strm X) - len)) in
  let M4 := wbytes M3 (zw (strm + 40)) (Z_to_le_bytes 8 vtot) in
  0 <= len -> len <= cs_avail_out (ds_strm X) -> 0 <= ds_block_start X -> ds_block_start X + len <= 2 * ws ->
  0 <= cs_total_out (ds_strm X) -> vtot mod 2 ^ 64 = (cs_total_out (ds_strm X) + len) mod 2 ^ 64 ->
  DI m1 M4 (awpost X len).
Proof using HWF.
  intros m1 m X n vtot HDI len olen M0 M1 M2 M3 M4 Hlen0 Hla Hbs0 Hbs1 Htot Evt. clear HK32 HFR0.
  pose proof (aw_finish m1 m X n vtot HDI) as HA. cbv zeta in HA. specialize (HA Hlen0 Hla Hbs0 Hbs1 Htot Evt).
  apply (DI_ptw m1 _ _ _ HA).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apartF 1%nat 6%nat A16.
  assert (US : bv_unsigned (zw (S + 152)) = S + 152) by (apply u_zw_small; lia).
  assert (U24 : bv_unsigned (zw (strm + 24)) = strm + 24) by (apply u_zw_small; lia).
  assert (U32 : bv_unsigned (zw (strm + 32)) = strm + 32) by (apply u_zw_small; lia).
  assert (U40 : bv_unsigned (zw (strm + 40)) = strm + 40) by (apply u_zw_small; lia).
  intros x. subst M4 M3 M2 M1.
  set (bS := Z_to_le_bytes 8 (ds_block_start X + len)).
  set (b24 := Z_to_le_bytes 8 (OUTB + olen + len)).
  set (b32 := Z_to_le_bytes 4 (cs_avail_out (ds_strm X) - len)).
  set (b40 := Z_to_le_bytes 8 vtot).
  assert (LS : length bS = 8%nat) by (apply length_Z_to_le_bytes).
  assert (L24 : length b24 = 8%nat) by (apply length_Z_to_le_bytes).
  assert (L32 : length b32 = 4%nat) by (apply length_Z_to_le_bytes).
  assert (L40 : length b40 = 8%nat) by (apply length_Z_to_le_bytes).
  (* move the block_start write past next_out, avail_out, total_out *)
  rewrite (wbytes_ext b40 _ (wbytes (wbytes (wbytes M0 (zw (strm + 24)) b24) (zw (S + 152)) bS) (zw (strm + 32)) b32));
    [| intros y; apply wbytes_ext; intros y'; apply wbytes_swap; rewrite ?US, ?U24, ?LS, ?L24; cbn; lia].
  rewrite (wbytes_ext b40 _ (wbytes (wbytes (wbytes M0 (zw (strm + 24)) b24) (zw (strm + 32)) b32) (zw (S + 152)) bS));
    [| intros y; apply wbytes_swap; rewrite ?US, ?U32, ?LS, ?L32; cbn; lia].
  apply wbytes_swap; rewrite ?US, ?U40, ?LS, ?L40; cbn; lia.
Qed.

Lemma emit_finish : forall m1 m X (src : arr) (so : Z) (n : nat) (vtot : Z),
  DI m1 m X ->
  let len := Z.of_nat n in
  let olen := Z.of_nat (length (cs_out_rev (ds_strm X))) in
  let l := arr_slice src so len in
  cells DPImg.psegs m (OUTB + olen) 1 1 len (fun i => bnth (fbytes (arr_get src) so n) (Z.to_nat i)) ->
  let M1 := wbytes m (zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + len)) in
  let M2 := wbytes M1 (zw (strm + 32)) (Z_to_le_bytes 4 (cs_avail_out (ds_strm X) - len)) in
  let M3 := wbytes M2 (zw (strm + 40)) (Z_to_le_bytes 8 vtot) in
  0 < len -> len <= cs_avail_out (ds_strm X) -> 0 <= so ->
  0 <= cs_total_out (ds_strm X) -> vtot mod 2 ^ 64 = (cs_total_out (ds_strm X) + len) mod 2 ^ 64 ->
  DI m1 M3 (set_strm X (cset_total_out (cset_avail_out (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len))
                                       (wrap64 (cs_total_out (ds_strm X) + len)))).
Proof using HWF.
  intros m1 m X src so n vtot HDI len olen l Cnew0 M1 M2 M3 Hlen0 Hla Hso Htot Evt.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (Cw0 & Cp0 & Ch0 & Zs & Zi0 & Zo & HM & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  assert (Hl : Z.of_nat (length l) = len) by (subst l; unfold arr_slice; rewrite arr_slice_nat_length; lia).
  set (st' := cs_emit (ds_strm X) l).
  assert (Eol' : Z.of_nat (length (cs_out_rev st')) = olen + len).
  { subst st' olen. unfold cs_emit. dsred. rewrite List.rev_append_rev, length_app, length_rev. lia. }
  assert (HM0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStoredCall6p.FXG.Glue.RZmisc m1 m st') by (eapply DeflKit6p.RZmisc_mono; [exact HM | lia]).
  pose proof HM0 as (_ & _ & _ & _ & HGR0). mappedF 6%nat M6'. mappedF 7%nat M7.
  pose proof (zsl_upd_next_out_emit DPImg.psegs m strm zp S (ds_strm X) l Zs ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs1.
  rewrite Hl in Zs1. fold olen in Zs1. change (wbytes m (zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + len))) with M1 in Zs1.
  assert (HB1 : BRm M1 X) by (apply (DeflKit6p.BR_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | lia | cbn; lia]).
  assert (HM1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStoredCall6p.FXG.Glue.RZmisc m1 M1 st').
  { apply (DeflKit6p.RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM0 | lia | cbn; lia | intros x Hx; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStoredCall6p.FXG.Glue.in_GDo; cbn in Hx; lia | lia | intros x Hx; apply HGR0; apply M6'; cbn in Hx; lia]. }
  pose proof (zsl_upd_avail_out DPImg.psegs M1 strm zp S (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len) Zs1 ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs2.
  change (wbytes M1 _ _) with M2 in Zs2.
  assert (HB2 : BRm M2 X) by (apply (DeflKit6p.BR_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB1 | lia | cbn; lia]).
  assert (HM2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStoredCall6p.FXG.Glue.RZmisc m1 M2 st').
  { apply (DeflKit6p.RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM1 | lia | cbn; lia | intros x Hx; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStoredCall6p.FXG.Glue.in_GDo; cbn in Hx; lia | lia | intros x Hx; apply wbytes_grows; apply HGR0; apply M6'; cbn in Hx; lia]. }
  assert (EM3 : M3 = wbytes M2 (zw (strm + 40)) (Z_to_le_bytes 8 (wrap64 (cs_total_out (ds_strm X) + len)))).
  { subst M3. f_equal. apply Z_to_le_bytes_mod_eq. change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64).
    rewrite Evt, wrap64_mod, Z.mod_mod by lia. reflexivity. }
  pose proof (zsl_upd_total_out DPImg.psegs M2 strm zp S (cset_avail_out (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len)) (wrap64 (cs_total_out (ds_strm X) + len)) Zs2 ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs3.
  rewrite <- EM3 in Zs3.
  assert (HB3 : BRm M3 X) by (apply (DeflKit6p.BR_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB2 | lia | cbn; lia]).
  assert (HM3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStoredCall6p.FXG.Glue.RZmisc m1 M3 st').
  { apply (DeflKit6p.RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM2 | lia | cbn; lia | intros x Hx; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStoredCall6p.FXG.Glue.in_GDo; cbn in Hx; lia | lia | intros x Hx; do 2 apply wbytes_grows; apply HGR0; apply M6'; cbn in Hx; lia]. }
  assert (OTH : forall P nn (f : Z -> Z) (w : nat), Z.of_nat w <= Z.of_nat w ->
            (P = W /\ nn = 2 * ws /\ (w = 1)%nat) \/ (P = PV /\ nn = ws /\ (w = 2)%nat) \/ (P = HD /\ nn = hs /\ (w = 2)%nat) \/ (P = INP /\ nn = ILEN /\ (w = 1)%nat) ->
            cells DPImg.psegs m P (Z.of_nat w) w nn f -> cells DPImg.psegs M3 P (Z.of_nat w) w nn f).
  { intros P nn f w _ HP Hc. pose proof (DeflSlow6_1p.wf_wsz _ HWF) as Wws. pose proof (wf_hsz _ HWF) as Whs.
    apartF 2%nat 6%nat Ap26. apartF 3%nat 6%nat Ap36. apartF 4%nat 6%nat Ap46. apartF 6%nat 8%nat Ap68.
    destruct HP as [(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]]; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *;
      (do 3 (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]); exact Hc). }
  pose proof Cw0 as Cw0'. pose proof Cp0 as Cp0'. pose proof Ch0 as Ch0'. pose proof Zi0 as Zi0'.
  rewrite Lw in Cw0'. rewrite Lp in Cp0'. rewrite Lh in Ch0'. unfold zsl_input in Zi0'. rewrite Ein in Zi0'.
  pose proof (OTH W (2 * ws) _ 1%nat ltac:(lia) ltac:(left; auto) Cw0') as Cw3.
  pose proof (OTH PV ws _ 2%nat ltac:(lia) ltac:(right; left; auto) Cp0') as Cp3.
  pose proof (OTH HD hs _ 2%nat ltac:(lia) ltac:(right; right; left; auto) Ch0') as Ch3.
  pose proof (OTH INP ILEN _ 1%nat ltac:(lia) ltac:(right; right; right; auto) Zi0') as Zi3.
  assert (Zo3 : cells DPImg.psegs M3 OUTB 1 1 (olen + len) (fun i => nth (Z.to_nat i) (cs_output (cs_emit (ds_strm X) l)) 0)).
  { assert (Zo0' : cells DPImg.psegs m OUTB 1 1 (olen + len) (fun i => nth (Z.to_nat i) (cs_output (cs_emit (ds_strm X) l)) 0)).
    { intros i Hi. rewrite DeflKit6p.cs_output_emit. cbn beta.
      destruct (Z_lt_le_dec i olen) as [Hlo|Hhi].
      - rewrite app_nth1 by (rewrite DeflKit6p.length_cs_output; lia). apply Zo. lia.
      - rewrite app_nth2 by (rewrite DeflKit6p.length_cs_output; lia). rewrite DeflKit6p.length_cs_output.
        specialize (Cnew0 (i - olen) ltac:(lia)).
        cbn beta in Cnew0. rewrite DeflKit6p.fbytes_nth_mod in Cnew0 by lia.
        replace (Z.of_nat (Z.to_nat (i - olen))) with (i - olen) in Cnew0 by lia.
        replace (OUTB + olen + 1 * (i - olen)) with (OUTB + 1 * i) in Cnew0 by lia.
        replace (Z.to_nat i - length (cs_out_rev (ds_strm X)))%nat with (Z.to_nat (i - olen)) by lia.
        subst l. unfold arr_slice. rewrite arr_slice_nat_nth by lia.
        replace (so + Z.of_nat (Z.to_nat (i - olen))) with (so + (i - olen)) by lia.
        apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cell_mod DPImg.psegs _ _ _ _)). change (2 ^ (8 * Z.of_nat 1)) with (2 ^ 8). exact Cnew0. }
    apartF 6%nat 7%nat Ap67.
    do 3 (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]). exact Zo0'. }
  subst st'. split; [exact HB3|]. split; [| dsred; exact HS3]. dsred. unfold RZ, DeflKit6p.RZ.
  rewrite Lw, Lp, Lh. split; [exact Cw3|]. split; [exact Cp3|]. split; [exact Ch3|]. split; [exact Zs3|].
  split; [unfold zsl_input; dsred; unfold cs_emit; dsred; rewrite Ein; exact Zi3|].
  split; [unfold zsl_outA; dsred; replace (Z.of_nat (length (cs_out_rev (cs_emit (ds_strm X) l)))) with (olen + len)
            by (unfold cs_emit; dsred; rewrite List.rev_append_rev, length_app, length_rev; lia); exact Zo3|].
  split; [eapply DeflKit6p.RZmisc_eqo; [exact HM3 | dsred; reflexivity]|].
  unfold CST, DeflKit6p.CST. dsred. unfold cs_emit; dsred. rewrite List.rev_append_rev, length_app, length_rev.
  repeat split; try assumption; lia.
Qed.

(* ------------------------------------------------------------------ *)
(* memcpy into the window (deflate_stored's used / slide copies): any source the caller reads, any new window that
   agrees with the copied bytes on [off, off + n) and with the old window elsewhere *)
(* ------------------------------------------------------------------ *)

Lemma DI_st_win_f : forall m1 m X off (f : Z -> Z) a n (w' : arr),
  DI m1 m X -> 0 <= off -> 0 <= n -> off + n <= 2 * ws ->
  (forall j, a <= j < a + n -> 0 <= f j < 256) ->
  arr_len w' = arr_len (ds_window X) ->
  (forall i, 0 <= i < 2 * ws -> arr_get w' i = if (off <=? i) && (i <? off + n) then f (a + (i - off)) else arr_get (ds_window X) i) ->
  DI m1 (wbytes m (zw (W + off)) (fbytes f a (Z.to_nat n))) (set_window X w').
Proof using HWF.
  intros m1 m X off f a n w' HDI Hoff Hn Hon Hf Hlw Hw'.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & HM & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (DeflSlow6_1p.wf_wsz _ HWF) as Wws. pose proof (wf_hsz _ HWF) as Whs. pose proof (wf_lbs _ HWF) as Wlbs.
  set (bs := fbytes f a (Z.to_nat n)).
  assert (Hlb : length bs = Z.to_nat n) by (subst bs; apply fbytes_length).
  apartF 1%nat 2%nat A12. apartF 2%nat 5%nat A25. apartF 2%nat 3%nat A23. apartF 2%nat 4%nat A24.
  apartF 2%nat 6%nat A26. apartF 2%nat 7%nat A27. apartF 2%nat 8%nat A28. apartF 0%nat 2%nat A02.
  pose proof HM as (_ & _ & _ & _ & HGR).
  mappedF 2%nat M2.
  split.
  { apply (DeflKit6p.BR_st_far _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?Hlb; [exact HB | lia | lia | lia | lia |].
    intros x Hx. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflStoredCall6p.FXG.Glue.in_Fd. lia. }
  split; [| dsred; exact HS3].
  dsred. unfold DeflKit6p.RZ.
  split.
  { rewrite Hlw, Lw.
    pose proof (cells_wbytes_bytes DPImg.psegs m W (2 * ws) (arr_get (ds_window X)) off bs ltac:(rewrite <- Lw; exact Cw)
                  ltac:(lia) ltac:(rewrite Hlb; lia) ltac:(lia) ltac:(lia)) as Hc.
    refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc). intros i Hi. cbn beta. rewrite (Hw' i Hi), Hlb.
    destruct (Z.leb_spec off i), (Z.ltb_spec i (off + Z.of_nat (Z.to_nat n))), (Z.ltb_spec i (off + n)); cbn [andb];
      try reflexivity; try lia.
    subst bs. rewrite fbytes_nth by (try lia; intros j Hj; apply Hf; lia). f_equal; lia. }
  split; [apply cells_write_other; rewrite ?Hlb; [exact Cp | cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]|].
  split; [apply cells_write_other; rewrite ?Hlb; [exact Ch | cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]|].
  split; [apply zsl_scalars_frame; rewrite ?Hlb; unfold zsl_SIZE; [exact Zs | lia | lia | lia | lia | lia]|].
  split; [unfold zsl_input in *; rewrite Ein in *; apply cells_write_other; rewrite ?Hlb; [exact Zi | cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]|].
  split; [unfold zsl_outA in *; apply cells_write_other; rewrite ?Hlb; [exact Zo | cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]|].
  split.
  { apply (DeflKit6p.RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?Hlb; [exact HM | lia | lia | | lia |].
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.GDo. apply sub_franges_later. apply sub_franges_later. apply sub_franges_here; lia.
    - intros x Hx. apply HGR. apply M2. lia. }
  unfold DeflKit6p.CST in *. rewrite Hlw. exact HC.
Qed.

Lemma call_mcwin : forall regs m1 m X off srcA (f : Z -> Z) a n (ra' : word) (w' : arr),
  DI m1 m X -> ret_ok ra' -> getr regs 1 = ra' -> getr regs 10 = zw (W + off) -> getr regs 11 = zw srcA -> getr regs 12 = zw n ->
  rdn DPImg.psegs m (zw srcA) (Z.to_nat n) = Some (fbytes f a (Z.to_nat n)) ->
  0 <= srcA -> srcA + n < 2 ^ 64 -> (W + off + n <= srcA \/ srcA + n <= W + off) ->
  0 <= off -> 0 <= n -> off + n <= 2 * ws ->
  (forall j, a <= j < a + n -> 0 <= f j < 256) ->
  arr_len w' = arr_len (ds_window X) ->
  (forall i, 0 <= i < 2 * ws -> arr_get w' i = if (off <=? i) && (i <? off + n) then f (a + (i - off)) else arr_get (ds_window X) i) ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_memcpy) : word) m s6p_rom)
           (mkst R ra' (wbytes m (zw (W + off)) (fbytes f a (Z.to_nat n))) s6p_rom)
    /\ DI m1 (wbytes m (zw (W + off)) (fbytes f a (Z.to_nat n))) (set_window X w')
    /\ (forall r : reg, reg_in r memcpy_clob = false -> getr R r = getr regs r).
Proof using HWF MEMCPY.
  intros regs m1 m X off srcA f a n ra' w' HDI Hret P1 P10 P11 P12 Hrd Hs0 Hs1 Hdisj Hoff Hn Hon Hf Hlw Hw'.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & _ & _ & _ & HM & _).
  pose proof HM as (_ & _ & _ & _ & HGR).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & _).
  pose proof (DeflSlow6_1p.wf_wsz _ HWF) as Wws. mappedF 2%nat M2.
  destruct (MEMCPY m regs (W + off) srcA (Z.to_nat n) (fbytes f a (Z.to_nat n)) ra' Hrd
              ltac:(lia) ltac:(lia) Hs0 ltac:(lia) ltac:(lia)
              ltac:(intros x Hx; apply HGR; apply M2; lia) Hret P1 P10 P11 ltac:(rewrite Z2Nat.id by lia; exact P12))
    as (R & Hms & _ & Hfr). symex_pc_lit_in Hms.
  exists R. split; [exact Hms|]. split; [exact (DI_st_win_f m1 m X off f a n w' HDI Hoff Hn Hon Hf Hlw Hw') | exact Hfr].
Qed.

(* the two scalar stores deflate_stored makes that DeflKit6p has no DI_st_ for: matches (S + 5928), high_water
   (S + 5952); DeflKit6p's scalar_head / di_scalar pattern *)
Local Ltac other9 A :=
  apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A.

Local Ltac scalar_head6 UPD :=
  intros m s v HB; pose proof HB as (A & B & C & D & E & G & H & I & J);
  pose proof (DeflKit6p.BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (HS & HPB & Hdisj & _); unfold BitsLib.BR, ds6p_SIZE, dsl_SIZE in *;
  split; [apply UPD; unfold ds6p_SIZE, dsl_SIZE; try lia; exact A|];
  split; [unfold ds6p_arrays in *; apply arrays_write_gap; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B|];
  split; [exact C|];
  split; [dsred; other9 D|];
  split; [dsred; exact E|];
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia);
          [exact G | intros x Hx; apply DeflKit6p.HFS_d; cbn in Hx; unfold ds6p_SIZE, dsl_SIZE; lia]|];
  split; [apply mapped_wbytes; exact H|]; split; [apply mapped_wbytes; exact I|];
  intros x Hx; apply wbytes_grows; exact (J x Hx).

Lemma BR_st_matches6 : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 5928)) (Z_to_le_bytes 4 v)) (set_matches s v).
Proof using HH. scalar_head6 (dsl_upd_matches DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma BR_st_high_water6 : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 5952)) (Z_to_le_bytes 8 v)) (set_high_water s v).
Proof. scalar_head6 (dsl_upd_high_water DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

Local Ltac di_scalar6 BRL :=
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BRL; exact HB
  | split; [ dsred; eapply (DeflKit6p.RZ_st_S _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia]
           | dsred; exact HS3 ] ].

Lemma DI_st_matches : forall m1 m X v a, DI m1 m X -> a = S + 5928 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_matches X v).
Proof using HH. di_scalar6 BR_st_matches6. Qed.
Lemma DI_st_high_water : forall m1 m X v a, DI m1 m X -> a = S + 5952 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_high_water X v).
Proof. di_scalar6 BR_st_high_water6. Qed.

(* the two sources: the input (from any offset) and the window itself *)
Lemma rdn_input : forall m1 m X a n,
  DI m1 m X -> 0 <= a -> 0 <= n -> a + n <= arr_len (cs_input (ds_strm X)) ->
  rdn DPImg.psegs m (zw (INP + a)) (Z.to_nat n) = Some (fbytes (arr_get (cs_input (ds_strm X))) a (Z.to_nat n)).
Proof using HH.
  intros m1 m X a n HDI Ha Hn Han.
  pose proof HDI as (_ & (_ & _ & _ & _ & Zi & _ & _ & HC) & _). pose proof HC as (_ & _ & _ & Ein & _).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & _ & _ & HIN).
  unfold zsl_input in Zi. rewrite Ein in *.
  apply (cells_rdn DPImg.psegs m INP (arr_len (cs_input (ds_strm ds)))); [exact Zi | lia | lia | lia | lia].
Qed.

Lemma rdn_window : forall m1 m X a n,
  DI m1 m X -> 0 <= a -> 0 <= n -> a + n <= 2 * ws ->
  rdn DPImg.psegs m (zw (W + a)) (Z.to_nat n) = Some (fbytes (arr_get (ds_window X)) a (Z.to_nat n)).
Proof using HH.
  intros m1 m X a n HDI Ha Hn Han.
  pose proof HDI as (_ & (Cw & _ & _ & _ & _ & _ & _ & HC) & _). pose proof HC as (Lw & _).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & HW & _).
  rewrite Lw in Cw.
  apply (cells_rdn DPImg.psegs m W (2 * ws)); [exact Cw | lia | lia | lia | lia].
Qed.

End Glue.
End FXG.

(* K34 r0 R by walking back through the fr hypotheses (forall r, reg_in r L = false -> getr R r = getr Rp r) and the
   K34 facts of the compositions to r0 *)
Ltac k34_chain :=
  lazymatch goal with
  | |- K34 ?r0 ?R =>
      first [ exact (K34_refl R)
            | assumption
            | match goal with
              | Hfr : forall r : reg, reg_in r ?L = false -> getr R r = getr ?Rp r |- _ =>
                  apply (K34_via r0 Rp R L); [k34_chain | exact Hfr | reflexivity | reflexivity]
              | HK : K34 ?Rp R |- _ =>
                  apply (K34_trans r0 Rp R); [k34_chain | exact HK]
              end ]
  end.
