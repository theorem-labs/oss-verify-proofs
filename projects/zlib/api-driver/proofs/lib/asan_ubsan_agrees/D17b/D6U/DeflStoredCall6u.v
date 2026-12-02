(*                SPEED edition (             ,           ) of D17b/D6U/DeflStoredCall6u.v md5                                  (     's): proof-only: in call_tsb_g, the five apartF bullets' `intros x Hx [Hin|..]; cbn in Hin; lia` close each branch first by a lia over `clear -` Hx, Hin, the bullet's three apart facts and the Section's HK48 / HFR0, the old whole-context lia as the fallback; statements unchanged. *)
(*        (Part D, unit E, E3 route (iii),           ): deflate_stored on the dsl image (D6U), the callee kits at the
   DI level for any frame with FR + 48 <= K: [call_tsb_g] (_tr_stored_block with any buf / len / last, the generalisation
   of Defl6u_4b.call_tsb), [call_mcw] (memcpy from the window to next_out) and [aw_finish] (the copy's z_stream and
   block_start stores, DeflKit6u.fp_finish with the window as the source). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 DeflSlow6_1_free DeflSlow6_4_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u TreesRod6u TreesApi6u TrApi6u DeflBlkApi6u
  DeflKit6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require TrStored6u.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* tr_stored_block keeps the window, prev, head, strm and the sizes, for any buf / len / last *)
Lemma tsbg_window : forall s buf len last, ds_window (tr_stored_block s buf len last) = ds_window s.
Proof. intros. exact (k_tr_stored_block ds_window true true keeps_window eq_refl s buf len last). Qed.
Lemma tsbg_prev : forall s buf len last, ds_prev (tr_stored_block s buf len last) = ds_prev s.
Proof. intros. exact (k_tr_stored_block ds_prev true true DeflSlow6_1_free.keeps_prev eq_refl s buf len last). Qed.
Lemma tsbg_head : forall s buf len last, ds_head (tr_stored_block s buf len last) = ds_head s.
Proof. intros. exact (k_tr_stored_block ds_head true true DeflSlow6_1_free.keeps_head eq_refl s buf len last). Qed.
Lemma tsbg_strm : forall s buf len last, ds_strm (tr_stored_block s buf len last) = ds_strm s.
Proof. intros. exact (k_tr_stored_block ds_strm true true keeps_strm eq_refl s buf len last). Qed.
Lemma tsbg_sizes : forall s buf len last, DeflSlow6_1_free.ds_sizes (tr_stored_block s buf len last) = DeflSlow6_1_free.ds_sizes s.
Proof. intros. exact (k_tr_stored_block DeflSlow6_1_free.ds_sizes true true DeflSlow6_1_free.keeps_sizes eq_refl s buf len last). Qed.

(* gp / tp (x3 / x4) are not in LZ_CLOB: the compositions carry them from the entry registers r0 *)
Definition K34 (r0 R : bvmap 5 word) : Prop := getr R 3 = getr r0 3 /\ getr R 4 = getr r0 4.

Lemma K34_via : forall r0 R R' (L : list reg), K34 r0 R -> (forall r : reg, reg_in r L = false -> getr R' r = getr R r) ->
  reg_in 3%bv L = false -> reg_in 4%bv L = false -> K34 r0 R'.
Proof. intros r0 R R' L [A3 A4] Hfr H3 H4. split; [rewrite (Hfr _ H3); exact A3 | rewrite (Hfr _ H4); exact A4]. Qed.

Lemma K34_refl : forall R, K34 R R.
Proof. intros R. split; reflexivity. Qed.

Lemma K34_trans : forall r0 R1 R2, K34 r0 R1 -> K34 R1 R2 -> K34 r0 R2.
Proof. intros r0 R1 R2 [A B] [C D]. split; congruence. Qed.

Section Glue.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp K FR : Z).
Hypothesis MEMCPY : memcpy_run6u.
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
Hypothesis HK48 : FR + 48 <= K.
Hypothesis HFR0 : 0 < FR.
Local Abbreviation DI := (DeflKit6u.DI ROM mem S p zp ds sp K FR).
Local Abbreviation BRm := (BR s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc (DeflKit6u.Fd S p zp ds sp K) mem S p PBL).
Local Abbreviation Fd := (DeflKit6u.Fd S p zp ds sp K).
Local Abbreviation GD := (DeflKit6u.GD S p zp ds sp K FR).
Local Abbreviation GDo := (DeflKit6u.GDo S p zp ds sp K FR).
Local Abbreviation RZ := (DeflKit6u.RZ ROM mem S p zp ds sp K FR).
Local Abbreviation RZmisc := (DeflKit6u.RZmisc ROM mem S p zp ds sp K FR).
Local Abbreviation CST := (DeflKit6u.CST ds).
Local Abbreviation DI_eqst := (DeflKit6u.DI_eqst ROM mem S p zp ds sp K FR).
Local Abbreviation RZ_agree := (DeflKit6u.RZ_agree ROM mem S p zp ds flush ra sp K FR HH).
Local Abbreviation in_GDo := (DeflKit6u.in_GDo S p zp ds sp K FR).
Local Abbreviation in_Fd := (DeflKit6u.in_Fd S p zp ds sp K).

Let HL : ZRH6u K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6u ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.
Local Ltac mappedF i H :=
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH i ltac:(lia)) as H; unfold ZRF in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.

(* ------------------------------------------------------------------ *)
(* _tr_stored_block(s, buf, len, last) at the DI level                 *)
(* ------------------------------------------------------------------ *)

Definition Ftsb : franges := [(S, ds6_SIZE); (PB, PBL); (SP - 48, 48)].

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
    msteps s6u_segs (mkst regs ((waddr! AddrU.f__tr_stored_block) : word) m s6u_rom) (mkst R ra' m' s6u_rom)
    /\ DI m1 m' (tr_stored_block X buf len last)
    /\ (forall a w v, cell s6u_segs m a w v -> SP <= a -> a + Z.of_nat w <= sp -> cell s6u_segs m' a w v)
    /\ (forall r : reg, reg_in r SB_CLOB6u = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X ra' buf bufp len last HDI Hret HBI Hroom Hlast Hlen Hbuf P10 P11 P12 P13 P2 P1.
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  unfold mapped in MF.
  pose proof (BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (BA1 & BA2 & BA3 & _). pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  apartF 0%nat 1%nat A01. apartF 0%nat 5%nat A05. apartF 1%nat 5%nat A15.
  apartF 0%nat 2%nat A02. apartF 1%nat 2%nat A12. apartF 2%nat 5%nat A25.
  assert (HBRH : BRH Ftsb S p PBL).
  { unfold BRH, Ftsb, ds6_SIZE, dsl_SIZE. split; [lia|]. split; [lia|]. split; [lia|].
    split; [intros x Hx; cbn; lia|]. split; [intros x Hx; cbn; lia|]. split; [intros x Hx; cbn; lia|]. intros x Hx; cbn; lia. }
  assert (Hcf : call_frame Ftsb m S PB PBL SP SB_FRAME6u).
  { unfold call_frame, Ftsb, ds6_SIZE, dsl_SIZE, SB_FRAME6u. split; [lia|]. split; [intros x Hx; cbn; lia|].
    split; [intros x Hx; apply MF; lia|]. split; lia. }
  assert (Hsrc : tsb_src6u Ftsb m p X buf bufp len).
  { intros Hnz. destruct buf as [off|]; [| exfalso; destruct Hbuf as [_ E]; exact (Hnz E)].
    destruct Hbuf as (Hbp & Ho & Hol' & Hwb).
    exists off. split; [reflexivity|]. split; [exact Hbp|]. split; [exact Ho|]. split; [rewrite Lw; exact Hol'|].
    split; [exact Cw|]. split; [exact Hwb|]. split; [lia|]. split; [rewrite Lw; lia|].
    rewrite Lw. unfold Ftsb, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia. }
  (* 1.4 (      ): _tr_stored_block stores bi_used (S + 5944, 4), so its 1.4 walk asks that the frame cover that cell
     (flush's 1.4 caller D6U/Defl6u_4b gives the same argument) *)
  destruct (TrStored6u.tr_stored_block_run6u_ok Ftsb m m S p PBL X ra' regs SP buf bufp len last MEMCPY HBRH
              ltac:(unfold Ftsb; apply sub_franges_here; unfold ds6_SIZE, dsl_SIZE; lia) Hret
              (BR_self s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc _ Ftsb _ _ _ _ _ _ HB)
              HBI Hroom Hlast Hlen Hcf Hsrc (DeflKit6u.UBT_d _ _ _ _ _ _ _ _ _ _ _ HH) P10 P11 P12 P13 P2 P1)
    as (R & m' & Hms & HB' & Hfr). unfold A6U_TR_STORED_BLOCK in Hms. symex_pc_lit_in Hms.
  destruct (BR_back s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc Fd Ftsb mem S p PBL m m' X _ HB HB') as [HB2 Hag].
  { unfold Ftsb, ds6_SIZE, dsl_SIZE. intros x [Hx|[Hx|[Hx|[]]]]; cbn in Hx; apply in_Fd; lia. }
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB') as (_ & _ & _ & _ & _ & _ & _ & HGR').
  exists R, m'. split; [exact Hms|].
  assert (HFM : forall x : word, in_franges Ftsb (bv_unsigned x) -> m x <> None).
  { unfold Ftsb, ds6_SIZE, dsl_SIZE. intros x [Hx|[Hx|[Hx|[]]]]; cbn in Hx; [apply MS; exact Hx | apply MP; exact Hx | apply MF; lia]. }
  split.
  { split; [exact HB2|].
    pose proof (tsbg_sizes X buf len last) as Esz. unfold DeflSlow6_1_free.ds_sizes in Esz.
    assert (Esz1 : ds_w_size (tr_stored_block X buf len last) = ds_w_size X) by congruence.
    assert (Esz2 : ds_hash_size (tr_stored_block X buf len last) = ds_hash_size X) by congruence.
    assert (Esz3 : ds_lit_bufsize (tr_stored_block X buf len last) = ds_lit_bufsize X) by congruence.
    split; [| rewrite Esz1, Esz2, Esz3; exact (conj Ews (conj Ehs Elbs))].
    rewrite tsbg_window, tsbg_prev, tsbg_head, tsbg_strm.
    eapply (RZ_agree m1 m m' _ _ _ _ Ftsb HR Hag); try exact HGR'; try exact HFM.
    - unfold Ftsb, ds6_SIZE, dsl_SIZE. intros x [Hx|[Hx|[Hx|[]]]]; cbn in Hx; apply in_GDo; lia.
    - unfold Ftsb, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia.
    - apartF 1%nat 3%nat A13. apartF 3%nat 5%nat A35. apartF 0%nat 3%nat A03. unfold Ftsb, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; first [ clear - Hx Hin A13 A35 A03 HK48 HFR0; lia | lia ].
    - apartF 1%nat 4%nat A14. apartF 4%nat 5%nat A45. apartF 0%nat 4%nat A04. unfold Ftsb, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; first [ clear - Hx Hin A14 A45 A04 HK48 HFR0; lia | lia ].
    - apartF 1%nat 6%nat A16. apartF 5%nat 6%nat A56. apartF 0%nat 6%nat A06. unfold Ftsb, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; first [ clear - Hx Hin A16 A56 A06 HK48 HFR0; lia | lia ].
    - apartF 1%nat 8%nat A18. apartF 5%nat 8%nat A58. apartF 0%nat 8%nat A08. unfold Ftsb, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; first [ clear - Hx Hin A18 A58 A08 HK48 HFR0; lia | lia ].
    - apartF 1%nat 7%nat A17. apartF 5%nat 7%nat A57. apartF 0%nat 7%nat A07. unfold Ftsb, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; first [ clear - Hx Hin A17 A57 A07 HK48 HFR0; lia | lia ]. }
  split; [| exact Hfr].
  intros a w v Hc Ha1 Ha2.
  apply (cell_agree_out s6u_segs Ftsb m m' a w v Hag); [| lia | lia | exact Hc].
  unfold Ftsb, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia.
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
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_memcpy) : word) m s6u_rom)
           (mkst R ra' (wbytes m (zw (OUTB + olen)) (fbytes (arr_get (ds_window X)) (ds_block_start X) n)) s6u_rom)
    /\ getr R 10 = zw (OUTB + olen)
    /\ (forall r : reg, reg_in r memcpy_clob = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X n ra' HDI Hret len olen Hbs0 Hbs1 Hla P1 P10 P11 P12.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (Cw & _ & _ & _ & _ & _ & HM & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol). pose proof HM as (_ & _ & _ & _ & HGR).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. mappedF 7%nat M7. apartF 2%nat 7%nat Ap27.
  rewrite Lw in Cw.
  destruct (MEMCPY m regs (OUTB + olen) (W + ds_block_start X) n (fbytes (arr_get (ds_window X)) (ds_block_start X) n) ra'
              ltac:(apply (cells_rdn s6u_segs m W (2 * ws)); [exact Cw | lia | fold len; lia | lia | lia])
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
Proof.
  intros m1 m X n vtot HDI len olen l M0 M1 M2 M3 M4 Hlen0 Hla Hbs0 Hbs1 Htot Evt.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & Zo & HM & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  assert (Hl : Z.of_nat (length l) = len) by (subst l; unfold arr_slice; rewrite arr_slice_nat_length; lia).
  set (st' := cs_emit (ds_strm X) l).
  assert (Eol' : Z.of_nat (length (cs_out_rev st')) = olen + len).
  { subst st' olen. unfold cs_emit. dsred. rewrite List.rev_append_rev, length_app, length_rev. lia. }
  destruct (DeflKit6u.DI_out_write ROM mem S p zp ds flush ra sp K FR HH m1 m X (fbytes (arr_get (ds_window X)) (ds_block_start X) n) HDI
              ltac:(rewrite fbytes_length; fold len; lia)) as (HB0 & Cw0 & Cp0 & Ch0 & Zs0 & Zi0 & Zo0 & HMf & _).
  fold olen M0 in HB0, Cw0, Cp0, Ch0, Zs0, Zi0, Zo0, HMf.
  pose proof (HMf st' ltac:(rewrite Eol', fbytes_length; fold len; lia)) as HM0. clear HMf.
  pose proof (memcpy_dst_cells6u m (OUTB + olen) (fbytes (arr_get (ds_window X)) (ds_block_start X) n)) as Cnew0. fold M0 in Cnew0.
  pose proof HM0 as (_ & _ & _ & _ & HGR0). mappedF 6%nat M6'. mappedF 7%nat M7.
  pose proof (zsl_upd_next_out_emit s6u_segs M0 strm zp S (ds_strm X) l Zs0 ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs1.
  rewrite Hl in Zs1. fold olen in Zs1. change (wbytes M0 (zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + len))) with M1 in Zs1.
  assert (HB1 : BRm M1 X) by (apply (DeflKit6u.BR_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB0 | lia | cbn; lia]).
  assert (HM1 : RZmisc m1 M1 st').
  { apply (DeflKit6u.RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM0 | lia | cbn; lia | intros x Hx; apply in_GDo; cbn in Hx; lia | lia | intros x Hx; apply HGR0; apply M6'; cbn in Hx; lia]. }
  pose proof (zsl_upd_avail_out s6u_segs M1 strm zp S (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len) Zs1 ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs2.
  change (wbytes M1 _ _) with M2 in Zs2.
  assert (HB2 : BRm M2 X) by (apply (DeflKit6u.BR_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB1 | lia | cbn; lia]).
  assert (HM2 : RZmisc m1 M2 st').
  { apply (DeflKit6u.RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM1 | lia | cbn; lia | intros x Hx; apply in_GDo; cbn in Hx; lia | lia | intros x Hx; apply wbytes_grows; apply HGR0; apply M6'; cbn in Hx; lia]. }
  assert (EM3 : M3 = wbytes M2 (zw (strm + 40)) (Z_to_le_bytes 8 (wrap64 (cs_total_out (ds_strm X) + len)))).
  { subst M3. f_equal. apply Z_to_le_bytes_mod_eq. change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64).
    rewrite Evt, wrap64_mod, Z.mod_mod by lia. reflexivity. }
  pose proof (zsl_upd_total_out s6u_segs M2 strm zp S (cset_avail_out (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len)) (wrap64 (cs_total_out (ds_strm X) + len)) Zs2 ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs3.
  rewrite <- EM3 in Zs3.
  assert (HB3 : BRm M3 X) by (apply (DeflKit6u.BR_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB2 | lia | cbn; lia]).
  assert (HM3 : RZmisc m1 M3 st').
  { apply (DeflKit6u.RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM2 | lia | cbn; lia | intros x Hx; apply in_GDo; cbn in Hx; lia | lia | intros x Hx; do 2 apply wbytes_grows; apply HGR0; apply M6'; cbn in Hx; lia]. }
  assert (OTH : forall P nn (f : Z -> Z) (w : nat), Z.of_nat w <= Z.of_nat w ->
            (P = W /\ nn = 2 * ws /\ (w = 1)%nat) \/ (P = PV /\ nn = ws /\ (w = 2)%nat) \/ (P = HD /\ nn = hs /\ (w = 2)%nat) \/ (P = INP /\ nn = ILEN /\ (w = 1)%nat) ->
            cells s6u_segs M0 P (Z.of_nat w) w nn f -> cells s6u_segs M3 P (Z.of_nat w) w nn f).
  { intros P nn f w _ HP Hc. pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. pose proof (wf_hsz _ HWF) as Whs.
    apartF 2%nat 6%nat Ap26. apartF 3%nat 6%nat Ap36. apartF 4%nat 6%nat Ap46. apartF 6%nat 8%nat Ap68.
    destruct HP as [(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]]; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *;
      (do 3 (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]); exact Hc). }
  pose proof Cw0 as Cw0'. pose proof Cp0 as Cp0'. pose proof Ch0 as Ch0'. pose proof Zi0 as Zi0'.
  rewrite Lw in Cw0'. rewrite Lp in Cp0'. rewrite Lh in Ch0'. unfold zsl_input in Zi0'. rewrite Ein in Zi0'.
  pose proof (OTH W (2 * ws) _ 1%nat ltac:(lia) ltac:(left; auto) Cw0') as Cw3.
  pose proof (OTH PV ws _ 2%nat ltac:(lia) ltac:(right; left; auto) Cp0') as Cp3.
  pose proof (OTH HD hs _ 2%nat ltac:(lia) ltac:(right; right; left; auto) Ch0') as Ch3.
  pose proof (OTH INP ILEN _ 1%nat ltac:(lia) ltac:(right; right; right; auto) Zi0') as Zi3.
  assert (Zo3 : cells s6u_segs M3 OUTB 1 1 (olen + len) (fun i => nth (Z.to_nat i) (cs_output (cs_emit (ds_strm X) l)) 0)).
  { assert (Zo0' : cells s6u_segs M0 OUTB 1 1 (olen + len) (fun i => nth (Z.to_nat i) (cs_output (cs_emit (ds_strm X) l)) 0)).
    { intros i Hi. rewrite DeflKit6u.cs_output_emit. cbn beta.
      destruct (Z_lt_le_dec i olen) as [Hlo|Hhi].
      - rewrite app_nth1 by (rewrite DeflKit6u.length_cs_output; lia). apply Zo0. lia.
      - rewrite app_nth2 by (rewrite DeflKit6u.length_cs_output; lia). rewrite DeflKit6u.length_cs_output.
        specialize (Cnew0 ltac:(lia) ltac:(rewrite fbytes_length; fold len; lia) (i - olen) ltac:(rewrite fbytes_length; fold len; lia)).
        cbn beta in Cnew0. rewrite DeflKit6u.fbytes_nth_mod in Cnew0 by lia.
        replace (Z.of_nat (Z.to_nat (i - olen))) with (i - olen) in Cnew0 by lia.
        replace (OUTB + olen + 1 * (i - olen)) with (OUTB + 1 * i) in Cnew0 by lia.
        replace (Z.to_nat i - length (cs_out_rev (ds_strm X)))%nat with (Z.to_nat (i - olen)) by lia.
        subst l. unfold arr_slice. rewrite arr_slice_nat_nth by lia.
        replace (ds_block_start X + Z.of_nat (Z.to_nat (i - olen))) with (ds_block_start X + (i - olen)) by lia.
        apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cell_mod s6u_segs _ _ _ _)). change (2 ^ (8 * Z.of_nat 1)) with (2 ^ 8). exact Cnew0. }
    apartF 6%nat 7%nat Ap67.
    do 3 (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]). exact Zo0'. }
  assert (HD3 : DI m1 M3 (set_strm X (cset_total_out (cset_avail_out (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len))
                                         (wrap64 (cs_total_out (ds_strm X) + len))))).
  { split; [exact HB3|]. split; [| dsred; exact HS3]. dsred. unfold RZ, DeflKit6u.RZ.
    rewrite Lw, Lp, Lh. split; [exact Cw3|]. split; [exact Cp3|]. split; [exact Ch3|]. split; [exact Zs3|].
    split; [unfold zsl_input; dsred; unfold cs_emit; dsred; rewrite Ein; exact Zi3|].
    split; [unfold zsl_outA6u; dsred; replace (Z.of_nat (length (cs_out_rev (cs_emit (ds_strm X) l)))) with (olen + len)
              by (unfold cs_emit; dsred; rewrite List.rev_append_rev, length_app, length_rev; lia); exact Zo3|].
    split; [eapply DeflKit6u.RZmisc_eqo; [exact HM3 | subst st'; dsred; reflexivity]|].
    unfold CST, DeflKit6u.CST. dsred. unfold cs_emit; dsred. rewrite List.rev_append_rev, length_app, length_rev.
    repeat split; try assumption; lia. }
  unfold awpost. cbv zeta. subst M4.
  eapply DI_eqst; [apply (DeflKit6u.DI_st_block_start _ _ _ _ _ _ _ _ _ _ _ HH); [exact HD3 | reflexivity]|].
  dsred. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* the emit after read_buf(strm, next_out, len): the bytes are already at next_out (ReadBuf6u.call_rbo); next_out +=
   len, avail_out -= len, total_out += len make them part of the output *)
(* ------------------------------------------------------------------ *)

Lemma emit_finish : forall m1 m X (src : arr) (so : Z) (n : nat) (vtot : Z),
  DI m1 m X ->
  let len := Z.of_nat n in
  let olen := Z.of_nat (length (cs_out_rev (ds_strm X))) in
  let l := arr_slice src so len in
  cells s6u_segs m (OUTB + olen) 1 1 len (fun i => bnth (fbytes (arr_get src) so n) (Z.to_nat i)) ->
  let M1 := wbytes m (zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + len)) in
  let M2 := wbytes M1 (zw (strm + 32)) (Z_to_le_bytes 4 (cs_avail_out (ds_strm X) - len)) in
  let M3 := wbytes M2 (zw (strm + 40)) (Z_to_le_bytes 8 vtot) in
  0 < len -> len <= cs_avail_out (ds_strm X) -> 0 <= so ->
  0 <= cs_total_out (ds_strm X) -> vtot mod 2 ^ 64 = (cs_total_out (ds_strm X) + len) mod 2 ^ 64 ->
  DI m1 M3 (set_strm X (cset_total_out (cset_avail_out (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len))
                                       (wrap64 (cs_total_out (ds_strm X) + len)))).
Proof.
  intros m1 m X src so n vtot HDI len olen l Cnew0 M1 M2 M3 Hlen0 Hla Hso Htot Evt.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (Cw0 & Cp0 & Ch0 & Zs & Zi0 & Zo & HM & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  assert (Hl : Z.of_nat (length l) = len) by (subst l; unfold arr_slice; rewrite arr_slice_nat_length; lia).
  set (st' := cs_emit (ds_strm X) l).
  assert (Eol' : Z.of_nat (length (cs_out_rev st')) = olen + len).
  { subst st' olen. unfold cs_emit. dsred. rewrite List.rev_append_rev, length_app, length_rev. lia. }
  assert (HM0 : RZmisc m1 m st') by (eapply DeflKit6u.RZmisc_mono; [exact HM | lia]).
  pose proof HM0 as (_ & _ & _ & _ & HGR0). mappedF 6%nat M6'. mappedF 7%nat M7.
  pose proof (zsl_upd_next_out_emit s6u_segs m strm zp S (ds_strm X) l Zs ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs1.
  rewrite Hl in Zs1. fold olen in Zs1. change (wbytes m (zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + len))) with M1 in Zs1.
  assert (HB1 : BRm M1 X) by (apply (DeflKit6u.BR_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | lia | cbn; lia]).
  assert (HM1 : RZmisc m1 M1 st').
  { apply (DeflKit6u.RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM0 | lia | cbn; lia | intros x Hx; apply in_GDo; cbn in Hx; lia | lia | intros x Hx; apply HGR0; apply M6'; cbn in Hx; lia]. }
  pose proof (zsl_upd_avail_out s6u_segs M1 strm zp S (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len) Zs1 ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs2.
  change (wbytes M1 _ _) with M2 in Zs2.
  assert (HB2 : BRm M2 X) by (apply (DeflKit6u.BR_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB1 | lia | cbn; lia]).
  assert (HM2 : RZmisc m1 M2 st').
  { apply (DeflKit6u.RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM1 | lia | cbn; lia | intros x Hx; apply in_GDo; cbn in Hx; lia | lia | intros x Hx; apply wbytes_grows; apply HGR0; apply M6'; cbn in Hx; lia]. }
  assert (EM3 : M3 = wbytes M2 (zw (strm + 40)) (Z_to_le_bytes 8 (wrap64 (cs_total_out (ds_strm X) + len)))).
  { subst M3. f_equal. apply Z_to_le_bytes_mod_eq. change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64).
    rewrite Evt, wrap64_mod, Z.mod_mod by lia. reflexivity. }
  pose proof (zsl_upd_total_out s6u_segs M2 strm zp S (cset_avail_out (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len)) (wrap64 (cs_total_out (ds_strm X) + len)) Zs2 ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs3.
  rewrite <- EM3 in Zs3.
  assert (HB3 : BRm M3 X) by (apply (DeflKit6u.BR_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB2 | lia | cbn; lia]).
  assert (HM3 : RZmisc m1 M3 st').
  { apply (DeflKit6u.RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM2 | lia | cbn; lia | intros x Hx; apply in_GDo; cbn in Hx; lia | lia | intros x Hx; do 2 apply wbytes_grows; apply HGR0; apply M6'; cbn in Hx; lia]. }
  assert (OTH : forall P nn (f : Z -> Z) (w : nat), Z.of_nat w <= Z.of_nat w ->
            (P = W /\ nn = 2 * ws /\ (w = 1)%nat) \/ (P = PV /\ nn = ws /\ (w = 2)%nat) \/ (P = HD /\ nn = hs /\ (w = 2)%nat) \/ (P = INP /\ nn = ILEN /\ (w = 1)%nat) ->
            cells s6u_segs m P (Z.of_nat w) w nn f -> cells s6u_segs M3 P (Z.of_nat w) w nn f).
  { intros P nn f w _ HP Hc. pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. pose proof (wf_hsz _ HWF) as Whs.
    apartF 2%nat 6%nat Ap26. apartF 3%nat 6%nat Ap36. apartF 4%nat 6%nat Ap46. apartF 6%nat 8%nat Ap68.
    destruct HP as [(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]]; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *;
      (do 3 (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]); exact Hc). }
  pose proof Cw0 as Cw0'. pose proof Cp0 as Cp0'. pose proof Ch0 as Ch0'. pose proof Zi0 as Zi0'.
  rewrite Lw in Cw0'. rewrite Lp in Cp0'. rewrite Lh in Ch0'. unfold zsl_input in Zi0'. rewrite Ein in Zi0'.
  pose proof (OTH W (2 * ws) _ 1%nat ltac:(lia) ltac:(left; auto) Cw0') as Cw3.
  pose proof (OTH PV ws _ 2%nat ltac:(lia) ltac:(right; left; auto) Cp0') as Cp3.
  pose proof (OTH HD hs _ 2%nat ltac:(lia) ltac:(right; right; left; auto) Ch0') as Ch3.
  pose proof (OTH INP ILEN _ 1%nat ltac:(lia) ltac:(right; right; right; auto) Zi0') as Zi3.
  assert (Zo3 : cells s6u_segs M3 OUTB 1 1 (olen + len) (fun i => nth (Z.to_nat i) (cs_output (cs_emit (ds_strm X) l)) 0)).
  { assert (Zo0' : cells s6u_segs m OUTB 1 1 (olen + len) (fun i => nth (Z.to_nat i) (cs_output (cs_emit (ds_strm X) l)) 0)).
    { intros i Hi. rewrite DeflKit6u.cs_output_emit. cbn beta.
      destruct (Z_lt_le_dec i olen) as [Hlo|Hhi].
      - rewrite app_nth1 by (rewrite DeflKit6u.length_cs_output; lia). apply Zo. lia.
      - rewrite app_nth2 by (rewrite DeflKit6u.length_cs_output; lia). rewrite DeflKit6u.length_cs_output.
        specialize (Cnew0 (i - olen) ltac:(lia)).
        cbn beta in Cnew0. rewrite DeflKit6u.fbytes_nth_mod in Cnew0 by lia.
        replace (Z.of_nat (Z.to_nat (i - olen))) with (i - olen) in Cnew0 by lia.
        replace (OUTB + olen + 1 * (i - olen)) with (OUTB + 1 * i) in Cnew0 by lia.
        replace (Z.to_nat i - length (cs_out_rev (ds_strm X)))%nat with (Z.to_nat (i - olen)) by lia.
        subst l. unfold arr_slice. rewrite arr_slice_nat_nth by lia.
        replace (so + Z.of_nat (Z.to_nat (i - olen))) with (so + (i - olen)) by lia.
        apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cell_mod s6u_segs _ _ _ _)). change (2 ^ (8 * Z.of_nat 1)) with (2 ^ 8). exact Cnew0. }
    apartF 6%nat 7%nat Ap67.
    do 3 (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]). exact Zo0'. }
  subst st'. split; [exact HB3|]. split; [| dsred; exact HS3]. dsred. unfold RZ, DeflKit6u.RZ.
  rewrite Lw, Lp, Lh. split; [exact Cw3|]. split; [exact Cp3|]. split; [exact Ch3|]. split; [exact Zs3|].
  split; [unfold zsl_input; dsred; unfold cs_emit; dsred; rewrite Ein; exact Zi3|].
  split; [unfold zsl_outA6u; dsred; replace (Z.of_nat (length (cs_out_rev (cs_emit (ds_strm X) l)))) with (olen + len)
            by (unfold cs_emit; dsred; rewrite List.rev_append_rev, length_app, length_rev; lia); exact Zo3|].
  split; [eapply DeflKit6u.RZmisc_eqo; [exact HM3 | dsred; reflexivity]|].
  unfold CST, DeflKit6u.CST. dsred. unfold cs_emit; dsred. rewrite List.rev_append_rev, length_app, length_rev.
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
Proof.
  intros m1 m X off f a n w' HDI Hoff Hn Hon Hf Hlw Hw'.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & HM & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. pose proof (wf_hsz _ HWF) as Whs. pose proof (wf_lbs _ HWF) as Wlbs.
  set (bs := fbytes f a (Z.to_nat n)).
  assert (Hlb : length bs = Z.to_nat n) by (subst bs; apply fbytes_length).
  apartF 1%nat 2%nat A12. apartF 2%nat 5%nat A25. apartF 2%nat 3%nat A23. apartF 2%nat 4%nat A24.
  apartF 2%nat 6%nat A26. apartF 2%nat 7%nat A27. apartF 2%nat 8%nat A28. apartF 0%nat 2%nat A02.
  pose proof HM as (_ & _ & _ & _ & HGR).
  mappedF 2%nat M2.
  split.
  { apply (DeflKit6u.BR_st_far _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?Hlb; [exact HB | lia | lia | lia | lia |].
    intros x Hx. apply in_Fd. lia. }
  split; [| dsred; exact HS3].
  dsred. unfold DeflKit6u.RZ.
  split.
  { rewrite Hlw, Lw.
    pose proof (cells_wbytes_bytes s6u_segs m W (2 * ws) (arr_get (ds_window X)) off bs ltac:(rewrite <- Lw; exact Cw)
                  ltac:(lia) ltac:(rewrite Hlb; lia) ltac:(lia) ltac:(lia)) as Hc.
    refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc). intros i Hi. cbn beta. rewrite (Hw' i Hi), Hlb.
    destruct (Z.leb_spec off i), (Z.ltb_spec i (off + Z.of_nat (Z.to_nat n))), (Z.ltb_spec i (off + n)); cbn [andb];
      try reflexivity; try lia.
    subst bs. rewrite fbytes_nth by (try lia; intros j Hj; apply Hf; lia). f_equal; lia. }
  split; [apply cells_write_other; rewrite ?Hlb; [exact Cp | cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]|].
  split; [apply cells_write_other; rewrite ?Hlb; [exact Ch | cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]|].
  split; [apply zsl_scalars_frame; rewrite ?Hlb; unfold zsl_SIZE; [exact Zs | lia | lia | lia | lia | lia]|].
  split; [unfold zsl_input in *; rewrite Ein in *; apply cells_write_other; rewrite ?Hlb; [exact Zi | cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]|].
  split; [unfold zsl_outA6u in *; apply cells_write_other; rewrite ?Hlb; [exact Zo | cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]|].
  split.
  { apply (DeflKit6u.RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?Hlb; [exact HM | lia | lia | | lia |].
    - unfold DeflKit6u.GDo. apply sub_franges_later. apply sub_franges_later. apply sub_franges_here; lia.
    - intros x Hx. apply HGR. apply M2. lia. }
  unfold DeflKit6u.CST in *. rewrite Hlw. exact HC.
Qed.

Lemma call_mcwin : forall regs m1 m X off srcA (f : Z -> Z) a n (ra' : word) (w' : arr),
  DI m1 m X -> ret_ok ra' -> getr regs 1 = ra' -> getr regs 10 = zw (W + off) -> getr regs 11 = zw srcA -> getr regs 12 = zw n ->
  rdn s6u_segs m (zw srcA) (Z.to_nat n) = Some (fbytes f a (Z.to_nat n)) ->
  0 <= srcA -> srcA + n < 2 ^ 64 -> (W + off + n <= srcA \/ srcA + n <= W + off) ->
  0 <= off -> 0 <= n -> off + n <= 2 * ws ->
  (forall j, a <= j < a + n -> 0 <= f j < 256) ->
  arr_len w' = arr_len (ds_window X) ->
  (forall i, 0 <= i < 2 * ws -> arr_get w' i = if (off <=? i) && (i <? off + n) then f (a + (i - off)) else arr_get (ds_window X) i) ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_memcpy) : word) m s6u_rom)
           (mkst R ra' (wbytes m (zw (W + off)) (fbytes f a (Z.to_nat n))) s6u_rom)
    /\ DI m1 (wbytes m (zw (W + off)) (fbytes f a (Z.to_nat n))) (set_window X w')
    /\ (forall r : reg, reg_in r memcpy_clob = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X off srcA f a n ra' w' HDI Hret P1 P10 P11 P12 Hrd Hs0 Hs1 Hdisj Hoff Hn Hon Hf Hlw Hw'.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & _ & _ & _ & HM & _).
  pose proof HM as (_ & _ & _ & _ & HGR).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & _).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. mappedF 2%nat M2.
  destruct (MEMCPY m regs (W + off) srcA (Z.to_nat n) (fbytes f a (Z.to_nat n)) ra' Hrd
              ltac:(lia) ltac:(lia) Hs0 ltac:(lia) ltac:(lia)
              ltac:(intros x Hx; apply HGR; apply M2; lia) Hret P1 P10 P11 ltac:(rewrite Z2Nat.id by lia; exact P12))
    as (R & Hms & _ & Hfr). symex_pc_lit_in Hms.
  exists R. split; [exact Hms|]. split; [exact (DI_st_win_f m1 m X off f a n w' HDI Hoff Hn Hon Hf Hlw Hw') | exact Hfr].
Qed.

(* the two scalar stores deflate_stored makes that DeflKit6u has no DI_st_ for: matches (S + 5928), high_water
   (S + 5952); DeflKit6u's scalar_head / di_scalar pattern *)
Local Ltac other9 A :=
  apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A.

Local Ltac scalar_head6 UPD :=
  intros m s v HB; pose proof HB as (A & B & C & D & E & G & H & I & J);
  pose proof (DeflKit6u.BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (HS & HPB & Hdisj & _); unfold BitsLib.BR, ds6_SIZE, dsl_SIZE in *;
  split; [apply UPD; unfold ds6_SIZE, dsl_SIZE; try lia; exact A|];
  split; [unfold ds6u_arrays in *; apply arrays_write_gap; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B|];
  split; [exact C|];
  split; [dsred; other9 D|];
  split; [dsred; exact E|];
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia);
          [exact G | intros x Hx; apply DeflKit6u.HFS_d; cbn in Hx; unfold ds6_SIZE, dsl_SIZE; lia]|];
  split; [apply mapped_wbytes; exact H|]; split; [apply mapped_wbytes; exact I|];
  intros x Hx; apply wbytes_grows; exact (J x Hx).

Lemma BR_st_matches6 : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 5928)) (Z_to_le_bytes 4 v)) (set_matches s v).
Proof. scalar_head6 (dsl_upd_matches s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc). Qed.
Lemma BR_st_high_water6 : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 5952)) (Z_to_le_bytes 8 v)) (set_high_water s v).
Proof. scalar_head6 (dsl_upd_high_water s6u_segs AddrU.d_static_l_desc AddrU.d_static_d_desc AddrU.d_static_bl_desc). Qed.

Local Ltac di_scalar6 BRL :=
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BRL; exact HB
  | split; [ dsred; eapply (DeflKit6u.RZ_st_S _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia]
           | dsred; exact HS3 ] ].

Lemma DI_st_matches : forall m1 m X v a, DI m1 m X -> a = S + 5928 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_matches X v).
Proof. di_scalar6 BR_st_matches6. Qed.
Lemma DI_st_high_water : forall m1 m X v a, DI m1 m X -> a = S + 5952 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_high_water X v).
Proof. di_scalar6 BR_st_high_water6. Qed.

(* the two sources: the input (from any offset) and the window itself *)
Lemma rdn_input : forall m1 m X a n,
  DI m1 m X -> 0 <= a -> 0 <= n -> a + n <= arr_len (cs_input (ds_strm X)) ->
  rdn s6u_segs m (zw (INP + a)) (Z.to_nat n) = Some (fbytes (arr_get (cs_input (ds_strm X))) a (Z.to_nat n)).
Proof.
  intros m1 m X a n HDI Ha Hn Han.
  pose proof HDI as (_ & (_ & _ & _ & _ & Zi & _ & _ & HC) & _). pose proof HC as (_ & _ & _ & Ein & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & _ & _ & HIN).
  unfold zsl_input in Zi. rewrite Ein in *.
  apply (cells_rdn s6u_segs m INP (arr_len (cs_input (ds_strm ds)))); [exact Zi | lia | lia | lia | lia].
Qed.

Lemma rdn_window : forall m1 m X a n,
  DI m1 m X -> 0 <= a -> 0 <= n -> a + n <= 2 * ws ->
  rdn s6u_segs m (zw (W + a)) (Z.to_nat n) = Some (fbytes (arr_get (ds_window X)) a (Z.to_nat n)).
Proof.
  intros m1 m X a n HDI Ha Hn Han.
  pose proof HDI as (_ & (Cw & _ & _ & _ & _ & _ & _ & HC) & _). pose proof HC as (Lw & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & HW & _).
  rewrite Lw in Cw.
  apply (cells_rdn s6u_segs m W (2 * ws)); [exact Cw | lia | lia | lia | lia].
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
