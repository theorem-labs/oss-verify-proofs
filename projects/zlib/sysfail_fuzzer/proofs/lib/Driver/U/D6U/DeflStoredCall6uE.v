(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate DeflStoredCall6uE to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6U/DeflKit6u.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
 
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface ZChkAdl DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel RefDeflStored2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import DS6 DeflSlow6_1_free DeflSlow6_4_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u DS6u Callee6u TreesRod6u TreesApi6u TrApi6u DeflBlkApi6u DeflBlkApi6uE DeflKit6u DeflKit6uE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require TrStored6u.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DeflStoredCall6u.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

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
Hypothesis HH : DKHE ROM mem S p zp ds flush ra sp K FR.
Hypothesis HK48 : FR + 48 <= K.
Hypothesis HFR0 : 0 < FR.
Local Abbreviation DIE := (DeflKit6uE.DIE ROM mem S p zp ds sp K FR).
Local Abbreviation BRm := (BR s6u_segs AddrUS.d_static_l_desc AddrUS.d_static_d_desc AddrUS.d_static_bl_desc (DeflKit6uE.FdE S p zp ds sp K) mem S p PBL).
Local Abbreviation FdE := (DeflKit6uE.FdE S p zp ds sp K).
Local Abbreviation GDE := (DeflKit6uE.GDE S p zp ds sp K FR).
Local Abbreviation GDoE := (DeflKit6uE.GDoE S p zp ds sp K FR).
Local Abbreviation RZE := (DeflKit6uE.RZE ROM mem S p zp ds sp K FR).
Local Abbreviation RZmiscE := (DeflKit6uE.RZmiscE ROM mem S p zp ds sp K FR).
Local Abbreviation CSTE := (DeflKit6uE.CSTE ds).
Local Abbreviation DI_eqstE := (DeflKit6uE.DI_eqstE ROM mem S p zp ds sp K FR).
Local Abbreviation RZ_agreeE := (DeflKit6uE.RZ_agreeE ROM mem S p zp ds flush ra sp K FR HH).
Local Abbreviation in_GDoE := (DeflKit6uE.in_GDoE S p zp ds sp K FR).
Local Abbreviation in_FdE := (DeflKit6uE.in_FdE S p zp ds sp K).

Let HL : ZRH6uE K mem S sp p zp ds := dsh_LE _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wfE _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6u ROM := dsh_romlE _ _ _ _ _ _ _ _ _ _ _ HH.

Local Ltac apartFE i j H :=
  pose proof (apart_ijE _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, ZRF in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.
Local Ltac mappedFE i H :=
  pose proof (mapped_iE _ _ _ _ _ _ _ _ _ _ _ HH i ltac:(lia)) as H; unfold ZRF in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.

 
 
 

Definition FtsbE : franges := [(S, ds6_SIZE); (PB, PBL); (SP - 48, 48)].

Lemma call_tsb_gE : forall regs m1 m X (ra' : word) (buf : option Z) (bufp len last : Z),
  DIE m1 m X -> ret_ok ra' -> BINV PBL X -> ds_pending (tr_stored_block X buf len last) <= PBL ->
  0 <= last <= 1 -> 0 <= len < 2 ^ 32 ->
  match buf with
  | None => bufp = 0 /\ len = 0
  | Some off => bufp = W + off /\ 0 <= off /\ off + len <= 2 * ws
                /\ (forall j, off <= j < off + len -> 0 <= arr_get (ds_window X) j < 256)
  end ->
  getr regs 10 = zw S -> getr regs 11 = zw bufp -> getr regs 12 = zw len -> getr regs 13 = zw last ->
  getr regs 2 = zw SP -> getr regs 1 = ra' ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrUS.f__tr_stored_block) : word) m s6u_rom) (mkst R ra' m' s6u_rom)
    /\ DIE m1 m' (tr_stored_block X buf len last)
    /\ (forall a w v, cell s6u_segs m a w v -> SP <= a -> a + Z.of_nat w <= sp -> cell s6u_segs m' a w v)
    /\ (forall r : reg, reg_in r SB_CLOB6u = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X ra' buf bufp len last HDI Hret HBI Hroom Hlast Hlen Hbuf P10 P11 P12 P13 P2 P1.
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_factsE _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_KE _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  unfold mapped in MF.
  pose proof (BRH_dE _ _ _ _ _ _ _ _ _ _ _ HH) as (BA1 & BA2 & BA3 & _). pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  apartFE 0%nat 1%nat A01. apartFE 0%nat 5%nat A05. apartFE 1%nat 5%nat A15.
  apartFE 0%nat 2%nat A02. apartFE 1%nat 2%nat A12. apartFE 2%nat 5%nat A25.
  assert (HBRH : BRH FtsbE S p PBL).
  { unfold BRH, FtsbE, ds6_SIZE, dsl_SIZE. split; [lia|]. split; [lia|]. split; [lia|].
    split; [intros x Hx; cbn; lia|]. split; [intros x Hx; cbn; lia|]. split; [intros x Hx; cbn; lia|]. intros x Hx; cbn; lia. }
  assert (Hcf : call_frame FtsbE m S PB PBL SP SB_FRAME6u).
  { unfold call_frame, FtsbE, ds6_SIZE, dsl_SIZE, SB_FRAME6u. split; [lia|]. split; [intros x Hx; cbn; lia|].
    split; [intros x Hx; apply MF; lia|]. split; lia. }
  assert (Hsrc : tsb_src6u FtsbE m p X buf bufp len).
  { intros Hnz. destruct buf as [off|]; [| exfalso; destruct Hbuf as [_ E]; exact (Hnz E)].
    destruct Hbuf as (Hbp & Ho & Hol' & Hwb).
    exists off. split; [reflexivity|]. split; [exact Hbp|]. split; [exact Ho|]. split; [rewrite Lw; exact Hol'|].
    split; [exact Cw|]. split; [exact Hwb|]. split; [lia|]. split; [rewrite Lw; lia|].
    rewrite Lw. unfold FtsbE, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia. }
  

  destruct (TrStored6u.tr_stored_block_run6u_ok FtsbE m m S p PBL X ra' regs SP buf bufp len last MEMCPY HBRH
              ltac:(unfold FtsbE; apply sub_franges_here; unfold ds6_SIZE, dsl_SIZE; lia) Hret
              (BR_self s6u_segs AddrUS.d_static_l_desc AddrUS.d_static_d_desc AddrUS.d_static_bl_desc _ FtsbE _ _ _ _ _ _ HB)
              HBI Hroom Hlast Hlen Hcf Hsrc (DeflKit6uE.UBT_dE _ _ _ _ _ _ _ _ _ _ _ HH) P10 P11 P12 P13 P2 P1)
    as (R & m' & Hms & HB' & Hfr). unfold A6U_TR_STORED_BLOCK in Hms. symex_pc_lit_in Hms.
  destruct (BR_back s6u_segs AddrUS.d_static_l_desc AddrUS.d_static_d_desc AddrUS.d_static_bl_desc FdE FtsbE mem S p PBL m m' X _ HB HB') as [HB2 Hag].
  { unfold FtsbE, ds6_SIZE, dsl_SIZE. intros x [Hx|[Hx|[Hx|[]]]]; cbn in Hx; apply in_FdE; lia. }
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB') as (_ & _ & _ & _ & _ & _ & _ & HGR').
  exists R, m'. split; [exact Hms|].
  assert (HFM : forall x : word, in_franges FtsbE (bv_unsigned x) -> m x <> None).
  { unfold FtsbE, ds6_SIZE, dsl_SIZE. intros x [Hx|[Hx|[Hx|[]]]]; cbn in Hx; [apply MS; exact Hx | apply MP; exact Hx | apply MF; lia]. }
  split.
  { split; [exact HB2|].
    pose proof (tsbg_sizes X buf len last) as Esz. unfold DeflSlow6_1_free.ds_sizes in Esz.
    assert (Esz1 : ds_w_size (tr_stored_block X buf len last) = ds_w_size X) by congruence.
    assert (Esz2 : ds_hash_size (tr_stored_block X buf len last) = ds_hash_size X) by congruence.
    assert (Esz3 : ds_lit_bufsize (tr_stored_block X buf len last) = ds_lit_bufsize X) by congruence.
    split; [| rewrite Esz1, Esz2, Esz3; exact (conj Ews (conj Ehs Elbs))].
    rewrite tsbg_window, tsbg_prev, tsbg_head, tsbg_strm.
    eapply (RZ_agreeE m1 m m' _ _ _ _ FtsbE HR Hag); try exact HGR'; try exact HFM.
    - unfold FtsbE, ds6_SIZE, dsl_SIZE. intros x [Hx|[Hx|[Hx|[]]]]; cbn in Hx; apply in_GDoE; lia.
    - unfold FtsbE, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia.
    - apartFE 1%nat 3%nat A13. apartFE 3%nat 5%nat A35. apartFE 0%nat 3%nat A03. unfold FtsbE, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; first [ clear - Hx Hin A13 A35 A03 HK48 HFR0; lia | lia ].
    - apartFE 1%nat 4%nat A14. apartFE 4%nat 5%nat A45. apartFE 0%nat 4%nat A04. unfold FtsbE, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; first [ clear - Hx Hin A14 A45 A04 HK48 HFR0; lia | lia ].
    - apartFE 1%nat 6%nat A16. apartFE 5%nat 6%nat A56. apartFE 0%nat 6%nat A06. unfold FtsbE, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; first [ clear - Hx Hin A16 A56 A06 HK48 HFR0; lia | lia ].
    - apartFE 1%nat 7%nat A17. apartFE 5%nat 7%nat A57. apartFE 0%nat 7%nat A07. unfold FtsbE, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; first [ clear - Hx Hin A17 A57 A07 HK48 HFR0; lia | lia ]. }
  split; [| exact Hfr].
  intros a w v Hc Ha1 Ha2.
  apply (cell_agree_out s6u_segs FtsbE m m' a w v Hag); [| lia | lia | exact Hc].
  unfold FtsbE, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia.
Qed.

 
 
 

Lemma call_mcwE : forall regs m1 m X (n : nat) (ra' : word),
  DIE m1 m X -> ret_ok ra' ->
  let len := Z.of_nat n in
  let olen := Z.of_nat (length (cs_out_rev (ds_strm X))) in
  0 <= ds_block_start X -> ds_block_start X + len <= 2 * ws -> len <= cs_avail_out (ds_strm X) ->
  getr regs 1 = ra' -> getr regs 10 = zw (OUTB + olen) -> getr regs 11 = zw (W + ds_block_start X) -> getr regs 12 = zw len ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! AddrUS.f_memcpy) : word) m s6u_rom)
           (mkst R ra' (wbytes m (zw (OUTB + olen)) (fbytes (arr_get (ds_window X)) (ds_block_start X) n)) s6u_rom)
    /\ getr R 10 = zw (OUTB + olen)
    /\ (forall r : reg, reg_in r memcpy_clob = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X n ra' HDI Hret len olen Hbs0 Hbs1 Hla P1 P10 P11 P12.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (Cw & _ & _ & _ & _ & _ & HM & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol). pose proof HM as (_ & _ & _ & _ & HGR).
  pose proof (region_factsE _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. mappedFE 7%nat M7. apartFE 2%nat 7%nat Ap27.
  rewrite Lw in Cw.
  destruct (MEMCPY m regs (OUTB + olen) (W + ds_block_start X) n (fbytes (arr_get (ds_window X)) (ds_block_start X) n) ra'
              ltac:(apply (cells_rdn s6u_segs m W (2 * ws)); [exact Cw | lia | fold len; lia | lia | lia])
              ltac:(lia) ltac:(fold len; lia) ltac:(lia) ltac:(fold len; lia) ltac:(fold len; lia)
              ltac:(intros x Hx; apply HGR; apply M7; fold len in Hx; lia) Hret P1 P10 P11 P12)
    as (R & Hms & R10 & Hfr). symex_pc_lit_in Hms.
  exists R. split; [exact Hms|]. split; [exact R10 | exact Hfr].
Qed.

Lemma aw_finishE : forall m1 m X (n : nat) (vtot : Z),
  DIE m1 m X ->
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
  DIE m1 M4 (awpost X len).
Proof.
  intros m1 m X n vtot HDI len olen l M0 M1 M2 M3 M4 Hlen0 Hla Hbs0 Hbs1 Htot Evt.
  pose proof (region_factsE _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & Zo & HM & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  assert (Hl : Z.of_nat (length l) = len) by (subst l; unfold arr_slice; rewrite arr_slice_nat_length; lia).
  set (st' := cs_emit (ds_strm X) l).
  assert (Eol' : Z.of_nat (length (cs_out_rev st')) = olen + len).
  { subst st' olen. unfold cs_emit. dsred. rewrite List.rev_append_rev, length_app, length_rev. lia. }
  destruct (DeflKit6uE.DI_out_writeE ROM mem S p zp ds flush ra sp K FR HH m1 m X (fbytes (arr_get (ds_window X)) (ds_block_start X) n) HDI
              ltac:(rewrite fbytes_length; fold len; lia)) as (HB0 & Cw0 & Cp0 & Ch0 & Zs0 & Zi0 & Zo0 & HMf & _).
  fold olen M0 in HB0, Cw0, Cp0, Ch0, Zs0, Zi0, Zo0, HMf.
  pose proof (HMf st' ltac:(rewrite Eol', fbytes_length; fold len; lia)) as HM0. clear HMf.
  pose proof (memcpy_dst_cells6u m (OUTB + olen) (fbytes (arr_get (ds_window X)) (ds_block_start X) n)) as Cnew0. fold M0 in Cnew0.
  pose proof HM0 as (_ & _ & _ & _ & HGR0). mappedFE 6%nat M6'. mappedFE 7%nat M7.
  pose proof (zsl_upd_next_out_emit s6u_segs M0 strm zp S (ds_strm X) l Zs0 ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs1.
  rewrite Hl in Zs1. fold olen in Zs1. change (wbytes M0 (zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + len))) with M1 in Zs1.
  assert (HB1 : BRm M1 X) by (apply (DeflKit6uE.BR_st_strmE _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB0 | lia | cbn; lia]).
  assert (HM1 : RZmiscE m1 M1 st').
  { apply (DeflKit6uE.RZmisc_stE _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM0 | lia | cbn; lia | intros x Hx; apply in_GDoE; cbn in Hx; lia | lia | intros x Hx; apply HGR0; apply M6'; cbn in Hx; lia]. }
  pose proof (zsl_upd_avail_out s6u_segs M1 strm zp S (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len) Zs1 ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs2.
  change (wbytes M1 _ _) with M2 in Zs2.
  assert (HB2 : BRm M2 X) by (apply (DeflKit6uE.BR_st_strmE _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB1 | lia | cbn; lia]).
  assert (HM2 : RZmiscE m1 M2 st').
  { apply (DeflKit6uE.RZmisc_stE _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM1 | lia | cbn; lia | intros x Hx; apply in_GDoE; cbn in Hx; lia | lia | intros x Hx; apply wbytes_grows; apply HGR0; apply M6'; cbn in Hx; lia]. }
  assert (EM3 : M3 = wbytes M2 (zw (strm + 40)) (Z_to_le_bytes 8 (wrap64 (cs_total_out (ds_strm X) + len)))).
  { subst M3. f_equal. apply Z_to_le_bytes_mod_eq. change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64).
    rewrite Evt, wrap64_mod, Z.mod_mod by lia. reflexivity. }
  pose proof (zsl_upd_total_out s6u_segs M2 strm zp S (cset_avail_out (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len)) (wrap64 (cs_total_out (ds_strm X) + len)) Zs2 ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs3.
  rewrite <- EM3 in Zs3.
  assert (HB3 : BRm M3 X) by (apply (DeflKit6uE.BR_st_strmE _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB2 | lia | cbn; lia]).
  assert (HM3 : RZmiscE m1 M3 st').
  { apply (DeflKit6uE.RZmisc_stE _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM2 | lia | cbn; lia | intros x Hx; apply in_GDoE; cbn in Hx; lia | lia | intros x Hx; do 2 apply wbytes_grows; apply HGR0; apply M6'; cbn in Hx; lia]. }
  assert (OTH : forall P nn (f : Z -> Z) (w : nat), Z.of_nat w <= Z.of_nat w ->
            (P = W /\ nn = 2 * ws /\ (w = 1)%nat) \/ (P = PV /\ nn = ws /\ (w = 2)%nat) \/ (P = HD /\ nn = hs /\ (w = 2)%nat) ->
            cells s6u_segs M0 P (Z.of_nat w) w nn f -> cells s6u_segs M3 P (Z.of_nat w) w nn f).
  { intros P nn f w _ HP Hc. pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. pose proof (wf_hsz _ HWF) as Whs.
    apartFE 2%nat 6%nat Ap26. apartFE 3%nat 6%nat Ap36. apartFE 4%nat 6%nat Ap46.
    destruct HP as [(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *;
      (do 3 (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]); exact Hc). }
  pose proof Cw0 as Cw0'. pose proof Cp0 as Cp0'. pose proof Ch0 as Ch0'.
  rewrite Lw in Cw0'. rewrite Lp in Cp0'. rewrite Lh in Ch0'.
  pose proof (OTH W (2 * ws) _ 1%nat ltac:(lia) ltac:(left; auto) Cw0') as Cw3.
  pose proof (OTH PV ws _ 2%nat ltac:(lia) ltac:(right; left; auto) Cp0') as Cp3.
  pose proof (OTH HD hs _ 2%nat ltac:(lia) ltac:(right; right; auto) Ch0') as Ch3.
  assert (Zo3 : cells s6u_segs M3 OUTB 1 1 (olen + len) (fun i => nth (Z.to_nat i) (cs_output (cs_emit (ds_strm X) l)) 0)).
  { assert (Zo0' : cells s6u_segs M0 OUTB 1 1 (olen + len) (fun i => nth (Z.to_nat i) (cs_output (cs_emit (ds_strm X) l)) 0)).
    { intros i Hi. rewrite DeflKit6uE.cs_output_emitE. cbn beta.
      destruct (Z_lt_le_dec i olen) as [Hlo|Hhi].
      - rewrite app_nth1 by (rewrite DeflKit6uE.length_cs_outputE; lia). apply Zo0. lia.
      - rewrite app_nth2 by (rewrite DeflKit6uE.length_cs_outputE; lia). rewrite DeflKit6uE.length_cs_outputE.
        specialize (Cnew0 ltac:(lia) ltac:(rewrite fbytes_length; fold len; lia) (i - olen) ltac:(rewrite fbytes_length; fold len; lia)).
        cbn beta in Cnew0. rewrite DeflKit6uE.fbytes_nth_modE in Cnew0 by lia.
        replace (Z.of_nat (Z.to_nat (i - olen))) with (i - olen) in Cnew0 by lia.
        replace (OUTB + olen + 1 * (i - olen)) with (OUTB + 1 * i) in Cnew0 by lia.
        replace (Z.to_nat i - length (cs_out_rev (ds_strm X)))%nat with (Z.to_nat (i - olen)) by lia.
        subst l. unfold arr_slice. rewrite arr_slice_nat_nth by lia.
        replace (ds_block_start X + Z.of_nat (Z.to_nat (i - olen))) with (ds_block_start X + (i - olen)) by lia.
        apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.FillWinMem.cell_mod s6u_segs _ _ _ _)). change (2 ^ (8 * Z.of_nat 1)) with (2 ^ 8). exact Cnew0. }
    apartFE 6%nat 7%nat Ap67.
    do 3 (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]). exact Zo0'. }
  assert (HD3 : DIE m1 M3 (set_strm X (cset_total_out (cset_avail_out (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len))
                                         (wrap64 (cs_total_out (ds_strm X) + len))))).
  { split; [exact HB3|]. split; [| dsred; exact HS3]. dsred. unfold RZE, DeflKit6uE.RZE.
    rewrite Lw, Lp, Lh. split; [exact Cw3|]. split; [exact Cp3|]. split; [exact Ch3|]. split; [exact Zs3|].
    split; [unfold zsl_input; dsred; unfold cs_emit; dsred; rewrite Ein; apply cells_lenE; exact (zrh_ilenE _ _ _ _ _ _ _ HL)|].
    split; [unfold zsl_outA6u; dsred; replace (Z.of_nat (length (cs_out_rev (cs_emit (ds_strm X) l)))) with (olen + len)
              by (unfold cs_emit; dsred; rewrite List.rev_append_rev, length_app, length_rev; lia); exact Zo3|].
    split; [eapply DeflKit6uE.RZmisc_eqoE; [exact HM3 | subst st'; dsred; reflexivity]|].
    unfold CSTE, DeflKit6uE.CSTE. dsred. unfold cs_emit; dsred. rewrite List.rev_append_rev, length_app, length_rev.
    repeat split; try assumption; lia. }
  unfold awpost. cbv zeta. subst M4.
  eapply DI_eqstE; [apply (DeflKit6uE.DI_st_block_startE _ _ _ _ _ _ _ _ _ _ _ HH); [exact HD3 | reflexivity]|].
  dsred. reflexivity.
Qed.

 


 

Lemma emit_finishE : forall m1 m X (src : arr) (so : Z) (n : nat) (vtot : Z),
  DIE m1 m X ->
  let len := Z.of_nat n in
  let olen := Z.of_nat (length (cs_out_rev (ds_strm X))) in
  let l := arr_slice src so len in
  cells s6u_segs m (OUTB + olen) 1 1 len (fun i => bnth (fbytes (arr_get src) so n) (Z.to_nat i)) ->
  let M1 := wbytes m (zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + len)) in
  let M2 := wbytes M1 (zw (strm + 32)) (Z_to_le_bytes 4 (cs_avail_out (ds_strm X) - len)) in
  let M3 := wbytes M2 (zw (strm + 40)) (Z_to_le_bytes 8 vtot) in
  0 < len -> len <= cs_avail_out (ds_strm X) -> 0 <= so ->
  0 <= cs_total_out (ds_strm X) -> vtot mod 2 ^ 64 = (cs_total_out (ds_strm X) + len) mod 2 ^ 64 ->
  DIE m1 M3 (set_strm X (cset_total_out (cset_avail_out (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len))
                                       (wrap64 (cs_total_out (ds_strm X) + len)))).
Proof.
  intros m1 m X src so n vtot HDI len olen l Cnew0 M1 M2 M3 Hlen0 Hla Hso Htot Evt.
  pose proof (region_factsE _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (Cw0 & Cp0 & Ch0 & Zs & Zi0 & Zo & HM & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  assert (Hl : Z.of_nat (length l) = len) by (subst l; unfold arr_slice; rewrite arr_slice_nat_length; lia).
  set (st' := cs_emit (ds_strm X) l).
  assert (Eol' : Z.of_nat (length (cs_out_rev st')) = olen + len).
  { subst st' olen. unfold cs_emit. dsred. rewrite List.rev_append_rev, length_app, length_rev. lia. }
  assert (HM0 : RZmiscE m1 m st') by (eapply DeflKit6uE.RZmisc_monoE; [exact HM | lia]).
  pose proof HM0 as (_ & _ & _ & _ & HGR0). mappedFE 6%nat M6'. mappedFE 7%nat M7.
  pose proof (zsl_upd_next_out_emit s6u_segs m strm zp S (ds_strm X) l Zs ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs1.
  rewrite Hl in Zs1. fold olen in Zs1. change (wbytes m (zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + len))) with M1 in Zs1.
  assert (HB1 : BRm M1 X) by (apply (DeflKit6uE.BR_st_strmE _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | lia | cbn; lia]).
  assert (HM1 : RZmiscE m1 M1 st').
  { apply (DeflKit6uE.RZmisc_stE _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM0 | lia | cbn; lia | intros x Hx; apply in_GDoE; cbn in Hx; lia | lia | intros x Hx; apply HGR0; apply M6'; cbn in Hx; lia]. }
  pose proof (zsl_upd_avail_out s6u_segs M1 strm zp S (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len) Zs1 ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs2.
  change (wbytes M1 _ _) with M2 in Zs2.
  assert (HB2 : BRm M2 X) by (apply (DeflKit6uE.BR_st_strmE _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB1 | lia | cbn; lia]).
  assert (HM2 : RZmiscE m1 M2 st').
  { apply (DeflKit6uE.RZmisc_stE _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM1 | lia | cbn; lia | intros x Hx; apply in_GDoE; cbn in Hx; lia | lia | intros x Hx; apply wbytes_grows; apply HGR0; apply M6'; cbn in Hx; lia]. }
  assert (EM3 : M3 = wbytes M2 (zw (strm + 40)) (Z_to_le_bytes 8 (wrap64 (cs_total_out (ds_strm X) + len)))).
  { subst M3. f_equal. apply Z_to_le_bytes_mod_eq. change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64).
    rewrite Evt, wrap64_mod, Z.mod_mod by lia. reflexivity. }
  pose proof (zsl_upd_total_out s6u_segs M2 strm zp S (cset_avail_out (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len)) (wrap64 (cs_total_out (ds_strm X) + len)) Zs2 ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs3.
  rewrite <- EM3 in Zs3.
  assert (HB3 : BRm M3 X) by (apply (DeflKit6uE.BR_st_strmE _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB2 | lia | cbn; lia]).
  assert (HM3 : RZmiscE m1 M3 st').
  { apply (DeflKit6uE.RZmisc_stE _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM2 | lia | cbn; lia | intros x Hx; apply in_GDoE; cbn in Hx; lia | lia | intros x Hx; do 2 apply wbytes_grows; apply HGR0; apply M6'; cbn in Hx; lia]. }
  assert (OTH : forall P nn (f : Z -> Z) (w : nat), Z.of_nat w <= Z.of_nat w ->
            (P = W /\ nn = 2 * ws /\ (w = 1)%nat) \/ (P = PV /\ nn = ws /\ (w = 2)%nat) \/ (P = HD /\ nn = hs /\ (w = 2)%nat) ->
            cells s6u_segs m P (Z.of_nat w) w nn f -> cells s6u_segs M3 P (Z.of_nat w) w nn f).
  { intros P nn f w _ HP Hc. pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. pose proof (wf_hsz _ HWF) as Whs.
    apartFE 2%nat 6%nat Ap26. apartFE 3%nat 6%nat Ap36. apartFE 4%nat 6%nat Ap46.
    destruct HP as [(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *;
      (do 3 (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]); exact Hc). }
  pose proof Cw0 as Cw0'. pose proof Cp0 as Cp0'. pose proof Ch0 as Ch0'.
  rewrite Lw in Cw0'. rewrite Lp in Cp0'. rewrite Lh in Ch0'.
  pose proof (OTH W (2 * ws) _ 1%nat ltac:(lia) ltac:(left; auto) Cw0') as Cw3.
  pose proof (OTH PV ws _ 2%nat ltac:(lia) ltac:(right; left; auto) Cp0') as Cp3.
  pose proof (OTH HD hs _ 2%nat ltac:(lia) ltac:(right; right; auto) Ch0') as Ch3.
  assert (Zo3 : cells s6u_segs M3 OUTB 1 1 (olen + len) (fun i => nth (Z.to_nat i) (cs_output (cs_emit (ds_strm X) l)) 0)).
  { assert (Zo0' : cells s6u_segs m OUTB 1 1 (olen + len) (fun i => nth (Z.to_nat i) (cs_output (cs_emit (ds_strm X) l)) 0)).
    { intros i Hi. rewrite DeflKit6uE.cs_output_emitE. cbn beta.
      destruct (Z_lt_le_dec i olen) as [Hlo|Hhi].
      - rewrite app_nth1 by (rewrite DeflKit6uE.length_cs_outputE; lia). apply Zo. lia.
      - rewrite app_nth2 by (rewrite DeflKit6uE.length_cs_outputE; lia). rewrite DeflKit6uE.length_cs_outputE.
        specialize (Cnew0 (i - olen) ltac:(lia)).
        cbn beta in Cnew0. rewrite DeflKit6uE.fbytes_nth_modE in Cnew0 by lia.
        replace (Z.of_nat (Z.to_nat (i - olen))) with (i - olen) in Cnew0 by lia.
        replace (OUTB + olen + 1 * (i - olen)) with (OUTB + 1 * i) in Cnew0 by lia.
        replace (Z.to_nat i - length (cs_out_rev (ds_strm X)))%nat with (Z.to_nat (i - olen)) by lia.
        subst l. unfold arr_slice. rewrite arr_slice_nat_nth by lia.
        replace (so + Z.of_nat (Z.to_nat (i - olen))) with (so + (i - olen)) by lia.
        apply (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.FillWinMem.cell_mod s6u_segs _ _ _ _)). change (2 ^ (8 * Z.of_nat 1)) with (2 ^ 8). exact Cnew0. }
    apartFE 6%nat 7%nat Ap67.
    do 3 (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]). exact Zo0'. }
  subst st'. split; [exact HB3|]. split; [| dsred; exact HS3]. dsred. unfold RZE, DeflKit6uE.RZE.
  rewrite Lw, Lp, Lh. split; [exact Cw3|]. split; [exact Cp3|]. split; [exact Ch3|]. split; [exact Zs3|].
  split; [unfold zsl_input; dsred; unfold cs_emit; dsred; rewrite Ein; apply cells_lenE; exact (zrh_ilenE _ _ _ _ _ _ _ HL)|].
  split; [unfold zsl_outA6u; dsred; replace (Z.of_nat (length (cs_out_rev (cs_emit (ds_strm X) l)))) with (olen + len)
            by (unfold cs_emit; dsred; rewrite List.rev_append_rev, length_app, length_rev; lia); exact Zo3|].
  split; [eapply DeflKit6uE.RZmisc_eqoE; [exact HM3 | dsred; reflexivity]|].
  unfold CSTE, DeflKit6uE.CSTE. dsred. unfold cs_emit; dsred. rewrite List.rev_append_rev, length_app, length_rev.
  repeat split; try assumption; lia.
Qed.

 


 

Lemma DI_st_win_fE : forall m1 m X off (f : Z -> Z) a n (w' : arr),
  DIE m1 m X -> 0 <= off -> 0 <= n -> off + n <= 2 * ws ->
  (forall j, a <= j < a + n -> 0 <= f j < 256) ->
  arr_len w' = arr_len (ds_window X) ->
  (forall i, 0 <= i < 2 * ws -> arr_get w' i = if (off <=? i) && (i <? off + n) then f (a + (i - off)) else arr_get (ds_window X) i) ->
  DIE m1 (wbytes m (zw (W + off)) (fbytes f a (Z.to_nat n))) (set_window X w').
Proof.
  intros m1 m X off f a n w' HDI Hoff Hn Hon Hf Hlw Hw'.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & HM & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_factsE _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. pose proof (wf_hsz _ HWF) as Whs. pose proof (wf_lbs _ HWF) as Wlbs.
  set (bs := fbytes f a (Z.to_nat n)).
  assert (Hlb : length bs = Z.to_nat n) by (subst bs; apply fbytes_length).
  apartFE 1%nat 2%nat A12. apartFE 2%nat 5%nat A25. apartFE 2%nat 3%nat A23. apartFE 2%nat 4%nat A24.
  apartFE 2%nat 6%nat A26. apartFE 2%nat 7%nat A27. apartFE 0%nat 2%nat A02.
  pose proof HM as (_ & _ & _ & _ & HGR).
  mappedFE 2%nat M2.
  split.
  { apply (DeflKit6uE.BR_st_farE _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?Hlb; [exact HB | lia | lia | lia | lia |].
    intros x Hx. apply in_FdE. lia. }
  split; [| dsred; exact HS3].
  dsred. unfold DeflKit6uE.RZE.
  split.
  { rewrite Hlw, Lw.
    pose proof (cells_wbytes_bytes s6u_segs m W (2 * ws) (arr_get (ds_window X)) off bs ltac:(rewrite <- Lw; exact Cw)
                  ltac:(lia) ltac:(rewrite Hlb; lia) ltac:(lia) ltac:(lia)) as Hc.
    refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc). intros i Hi. cbn beta. rewrite (Hw' i Hi), Hlb.
    destruct (Z.leb_spec off i), (Z.ltb_spec i (off + Z.of_nat (Z.to_nat n))), (Z.ltb_spec i (off + n)); cbn [andb];
      try reflexivity; try lia.
    subst bs. rewrite fbytes_nth by (try lia; intros j Hj; apply Hf; lia). f_equal; lia. }
  split; [apply cells_write_other; rewrite ?Hlb; [exact Cp | cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]|].
  split; [apply cells_write_other; rewrite ?Hlb; [exact Ch | cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]|].
  split; [apply zsl_scalars_frame; rewrite ?Hlb; unfold zsl_SIZE; [exact Zs | lia | lia | lia | lia | lia]|].
  split; [unfold zsl_input in *; rewrite Ein in *; apply cells_lenE; exact (zrh_ilenE _ _ _ _ _ _ _ HL)|].
  split; [unfold zsl_outA6u in *; apply cells_write_other; rewrite ?Hlb; [exact Zo | cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]|].
  split.
  { apply (DeflKit6uE.RZmisc_stE _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?Hlb; [exact HM | lia | lia | | lia |].
    - unfold DeflKit6uE.GDoE. apply sub_franges_later. apply sub_franges_later. apply sub_franges_here; lia.
    - intros x Hx. apply HGR. apply M2. lia. }
  unfold DeflKit6uE.CSTE in *. rewrite Hlw. exact HC.
Qed.

Lemma call_mcwinE : forall regs m1 m X off srcA (f : Z -> Z) a n (ra' : word) (w' : arr),
  DIE m1 m X -> ret_ok ra' -> getr regs 1 = ra' -> getr regs 10 = zw (W + off) -> getr regs 11 = zw srcA -> getr regs 12 = zw n ->
  rdn s6u_segs m (zw srcA) (Z.to_nat n) = Some (fbytes f a (Z.to_nat n)) ->
  0 <= srcA -> srcA + n < 2 ^ 64 -> (W + off + n <= srcA \/ srcA + n <= W + off) ->
  0 <= off -> 0 <= n -> off + n <= 2 * ws ->
  (forall j, a <= j < a + n -> 0 <= f j < 256) ->
  arr_len w' = arr_len (ds_window X) ->
  (forall i, 0 <= i < 2 * ws -> arr_get w' i = if (off <=? i) && (i <? off + n) then f (a + (i - off)) else arr_get (ds_window X) i) ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! AddrUS.f_memcpy) : word) m s6u_rom)
           (mkst R ra' (wbytes m (zw (W + off)) (fbytes f a (Z.to_nat n))) s6u_rom)
    /\ DIE m1 (wbytes m (zw (W + off)) (fbytes f a (Z.to_nat n))) (set_window X w')
    /\ (forall r : reg, reg_in r memcpy_clob = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X off srcA f a n ra' w' HDI Hret P1 P10 P11 P12 Hrd Hs0 Hs1 Hdisj Hoff Hn Hon Hf Hlw Hw'.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & _ & _ & _ & HM & _).
  pose proof HM as (_ & _ & _ & _ & HGR).
  pose proof (region_factsE _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & _).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. mappedFE 2%nat M2.
  destruct (MEMCPY m regs (W + off) srcA (Z.to_nat n) (fbytes f a (Z.to_nat n)) ra' Hrd
              ltac:(lia) ltac:(lia) Hs0 ltac:(lia) ltac:(lia)
              ltac:(intros x Hx; apply HGR; apply M2; lia) Hret P1 P10 P11 ltac:(rewrite Z2Nat.id by lia; exact P12))
    as (R & Hms & _ & Hfr). symex_pc_lit_in Hms.
  exists R. split; [exact Hms|]. split; [exact (DI_st_win_fE m1 m X off f a n w' HDI Hoff Hn Hon Hf Hlw Hw') | exact Hfr].
Qed.



Local Ltac other9 A :=
  apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A.

Local Ltac scalar_head6 UPD :=
  intros m s v HB; pose proof HB as (A & B & C & D & E & G & H & I & J);
  pose proof (DeflKit6uE.BRH_dE _ _ _ _ _ _ _ _ _ _ _ HH) as (HS & HPB & Hdisj & _); unfold BitsLib.BR, ds6_SIZE, dsl_SIZE in *;
  split; [apply UPD; unfold ds6_SIZE, dsl_SIZE; try lia; exact A|];
  split; [unfold ds6u_arrays in *; apply arrays_write_gap; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B|];
  split; [exact C|];
  split; [dsred; other9 D|];
  split; [dsred; exact E|];
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia);
          [exact G | intros x Hx; apply DeflKit6uE.HFS_dE; cbn in Hx; unfold ds6_SIZE, dsl_SIZE; lia]|];
  split; [apply mapped_wbytes; exact H|]; split; [apply mapped_wbytes; exact I|];
  intros x Hx; apply wbytes_grows; exact (J x Hx).

Lemma BR_st_matches6E : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 5928)) (Z_to_le_bytes 4 v)) (set_matches s v).
Proof. scalar_head6 (dsl_upd_matches s6u_segs AddrUS.d_static_l_desc AddrUS.d_static_d_desc AddrUS.d_static_bl_desc). Qed.
Lemma BR_st_high_water6E : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 5952)) (Z_to_le_bytes 8 v)) (set_high_water s v).
Proof. scalar_head6 (dsl_upd_high_water s6u_segs AddrUS.d_static_l_desc AddrUS.d_static_d_desc AddrUS.d_static_bl_desc). Qed.

Local Ltac di_scalar6 BRL :=
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BRL; exact HB
  | split; [ dsred; eapply (DeflKit6uE.RZ_st_SE _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia]
           | dsred; exact HS3 ] ].

Lemma DI_st_matchesE : forall m1 m X v a, DIE m1 m X -> a = S + 5928 -> DIE m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_matches X v).
Proof. di_scalar6 BR_st_matches6E. Qed.
Lemma DI_st_high_waterE : forall m1 m X v a, DIE m1 m X -> a = S + 5952 -> DIE m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_high_water X v).
Proof. di_scalar6 BR_st_high_water6E. Qed.

 

Lemma rdn_windowE : forall m1 m X a n,
  DIE m1 m X -> 0 <= a -> 0 <= n -> a + n <= 2 * ws ->
  rdn s6u_segs m (zw (W + a)) (Z.to_nat n) = Some (fbytes (arr_get (ds_window X)) a (Z.to_nat n)).
Proof.
  intros m1 m X a n HDI Ha Hn Han.
  pose proof HDI as (_ & (Cw & _ & _ & _ & _ & _ & _ & HC) & _). pose proof HC as (Lw & _).
  pose proof (region_factsE _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & HW & _).
  rewrite Lw in Cw.
  apply (cells_rdn s6u_segs m W (2 * ws)); [exact Cw | lia | lia | lia | lia].
Qed.

End Glue.
End FXG.
