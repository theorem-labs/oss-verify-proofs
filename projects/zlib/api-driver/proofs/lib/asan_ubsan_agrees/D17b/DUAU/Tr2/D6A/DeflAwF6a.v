(*            (shared C5               , rules                ):                              ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    (ASan deflate kit, footprint form): deflate_stored's window copy and read_buf emit at the kit's DI
   level, for any frame: [aw_finish] (the copy's z_stream and block_start stores after __asan_memcpy from the window,
   DeflKit6a.fp_finish with the window as the source) and [emit_finish] (next_out / avail_out / total_out after read_buf
   put the bytes at next_out), both                                 ; [call_amcw6aF], __asan_memcpy(next_out,
   window + block_start, n), and [call_amci6aF], __asan_memcpy(next_out, next_in, n), in the footprint form
   (DeflKitF6a.call_amc6aF with the window / the input as the source). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface ZChkAdl DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel RefDeflStored2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 DeflSlow6_1_free DeflSlow6_4_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Arr Step Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section KitW.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp K FR : Z) (RNG : footprint).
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
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K FR.
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Local Abbreviation BRm := (BR s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc (DeflKit6a.Fd S p zp ds sp K) mem S p PBL).
Local Abbreviation Fd := (DeflKit6a.Fd S p zp ds sp K).
Local Abbreviation GDo := (DeflKit6a.GDo S p zp ds sp K FR).
Local Abbreviation RZ := (DeflKit6a.RZ ROM mem S p zp ds sp K FR).
Local Abbreviation RZmisc := (DeflKit6a.RZmisc ROM mem S p zp ds sp K FR).
Local Abbreviation CST := (DeflKit6a.CST ds).
Local Abbreviation DI_eqst := (DeflKit6a.DI_eqst ROM mem S p zp ds sp K FR).
Local Abbreviation in_GDo := (DeflKit6a.in_GDo S p zp ds sp K FR).

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.
Local Ltac mappedF i H :=
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH i ltac:(lia)) as H; unfold ZRF in H; cbn [nth fst snd] in H;
  unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.

(* ------------------------------------------------------------------ *)
(* the copy from the window: next_out, avail_out, total_out and block_start after __asan_memcpy *)
(* ------------------------------------------------------------------ *)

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
  destruct (DeflKit6a.DI_out_write ROM mem S p zp ds flush ra sp K FR HH m1 m X (fbytes (arr_get (ds_window X)) (ds_block_start X) n) HDI
              ltac:(rewrite fbytes_length; fold len; lia)) as (HB0 & Cw0 & Cp0 & Ch0 & Zs0 & Zi0 & Zo0 & HMf & _).
  fold olen M0 in HB0, Cw0, Cp0, Ch0, Zs0, Zi0, Zo0, HMf.
  pose proof (HMf st' ltac:(rewrite Eol', fbytes_length; fold len; lia)) as HM0. clear HMf.
  pose proof (memcpy_dst_cells6a m (OUTB + olen) (fbytes (arr_get (ds_window X)) (ds_block_start X) n)) as Cnew0. fold M0 in Cnew0.
  pose proof HM0 as (_ & _ & _ & _ & HGR0). mappedF 6%nat M6'. mappedF 7%nat M7.
  pose proof (zsl_upd_next_out_emit s6a_segs M0 strm zp S (ds_strm X) l Zs0 ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs1.
  rewrite Hl in Zs1. fold olen in Zs1. change (wbytes M0 (zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + len))) with M1 in Zs1.
  assert (HB1 : BRm M1 X) by (apply (DeflKit6a.BR_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB0 | lia | cbn; lia]).
  assert (HM1 : RZmisc m1 M1 st').
  { apply (DeflKit6a.RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM0 | lia | cbn; lia | intros x Hx; apply in_GDo; cbn in Hx; lia | lia | intros x Hx; apply HGR0; apply M6'; cbn in Hx; lia]. }
  pose proof (zsl_upd_avail_out s6a_segs M1 strm zp S (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len) Zs1 ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs2.
  change (wbytes M1 _ _) with M2 in Zs2.
  assert (HB2 : BRm M2 X) by (apply (DeflKit6a.BR_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB1 | lia | cbn; lia]).
  assert (HM2 : RZmisc m1 M2 st').
  { apply (DeflKit6a.RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM1 | lia | cbn; lia | intros x Hx; apply in_GDo; cbn in Hx; lia | lia | intros x Hx; apply wbytes_grows; apply HGR0; apply M6'; cbn in Hx; lia]. }
  assert (EM3 : M3 = wbytes M2 (zw (strm + 40)) (Z_to_le_bytes 8 (wrap64 (cs_total_out (ds_strm X) + len)))).
  { subst M3. f_equal. apply Z_to_le_bytes_mod_eq. change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64).
    rewrite Evt, wrap64_mod, Z.mod_mod by lia. reflexivity. }
  pose proof (zsl_upd_total_out s6a_segs M2 strm zp S (cset_avail_out (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len)) (wrap64 (cs_total_out (ds_strm X) + len)) Zs2 ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs3.
  rewrite <- EM3 in Zs3.
  assert (HB3 : BRm M3 X) by (apply (DeflKit6a.BR_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB2 | lia | cbn; lia]).
  assert (HM3 : RZmisc m1 M3 st').
  { apply (DeflKit6a.RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM2 | lia | cbn; lia | intros x Hx; apply in_GDo; cbn in Hx; lia | lia | intros x Hx; do 2 apply wbytes_grows; apply HGR0; apply M6'; cbn in Hx; lia]. }
  assert (OTH : forall P nn (f : Z -> Z) (w : nat), Z.of_nat w <= Z.of_nat w ->
            (P = W /\ nn = 2 * ws /\ (w = 1)%nat) \/ (P = PV /\ nn = ws /\ (w = 2)%nat) \/ (P = HD /\ nn = hs /\ (w = 2)%nat) \/ (P = INP /\ nn = ILEN /\ (w = 1)%nat) ->
            cells s6a_segs M0 P (Z.of_nat w) w nn f -> cells s6a_segs M3 P (Z.of_nat w) w nn f).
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
  assert (Zo3 : cells s6a_segs M3 OUTB 1 1 (olen + len) (fun i => nth (Z.to_nat i) (cs_output (cs_emit (ds_strm X) l)) 0)).
  { assert (Zo0' : cells s6a_segs M0 OUTB 1 1 (olen + len) (fun i => nth (Z.to_nat i) (cs_output (cs_emit (ds_strm X) l)) 0)).
    { intros i Hi. rewrite DeflKit6a.cs_output_emit. cbn beta.
      destruct (Z_lt_le_dec i olen) as [Hlo|Hhi].
      - rewrite app_nth1 by (rewrite DeflKit6a.length_cs_output; lia). apply Zo0. lia.
      - rewrite app_nth2 by (rewrite DeflKit6a.length_cs_output; lia). rewrite DeflKit6a.length_cs_output.
        specialize (Cnew0 ltac:(lia) ltac:(rewrite fbytes_length; fold len; lia) (i - olen) ltac:(rewrite fbytes_length; fold len; lia)).
        cbn beta in Cnew0. rewrite DeflKit6a.fbytes_nth_mod in Cnew0 by lia.
        replace (Z.of_nat (Z.to_nat (i - olen))) with (i - olen) in Cnew0 by lia.
        replace (OUTB + olen + 1 * (i - olen)) with (OUTB + 1 * i) in Cnew0 by lia.
        replace (Z.to_nat i - length (cs_out_rev (ds_strm X)))%nat with (Z.to_nat (i - olen)) by lia.
        subst l. unfold arr_slice. rewrite arr_slice_nat_nth by lia.
        replace (ds_block_start X + Z.of_nat (Z.to_nat (i - olen))) with (ds_block_start X + (i - olen)) by lia.
        apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cell_mod s6a_segs _ _ _ _)). change (2 ^ (8 * Z.of_nat 1)) with (2 ^ 8). exact Cnew0. }
    apartF 6%nat 7%nat Ap67.
    do 3 (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]). exact Zo0'. }
  assert (HD3 : DI m1 M3 (set_strm X (cset_total_out (cset_avail_out (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len))
                                         (wrap64 (cs_total_out (ds_strm X) + len))))).
  { split; [exact HB3|]. split; [| dsred; exact HS3]. dsred. unfold RZ, DeflKit6a.RZ.
    rewrite Lw, Lp, Lh. split; [exact Cw3|]. split; [exact Cp3|]. split; [exact Ch3|]. split; [exact Zs3|].
    split; [unfold zsl_input; dsred; unfold cs_emit; dsred; rewrite Ein; exact Zi3|].
    split; [unfold zsl_outA6a; dsred; replace (Z.of_nat (length (cs_out_rev (cs_emit (ds_strm X) l)))) with (olen + len)
              by (unfold cs_emit; dsred; rewrite List.rev_append_rev, length_app, length_rev; lia); exact Zo3|].
    split; [eapply DeflKit6a.RZmisc_eqo; [exact HM3 | subst st'; dsred; reflexivity]|].
    unfold CST, DeflKit6a.CST. dsred. unfold cs_emit; dsred. rewrite List.rev_append_rev, length_app, length_rev.
    repeat split; try assumption; lia. }
  unfold awpost. cbv zeta. subst M4.
  eapply DI_eqst; [apply (DeflKit6a.DI_st_block_start _ _ _ _ _ _ _ _ _ _ _ HH); [exact HD3 | reflexivity]|].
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
  cells s6a_segs m (OUTB + olen) 1 1 len (fun i => bnth (fbytes (arr_get src) so n) (Z.to_nat i)) ->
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
  assert (HM0 : RZmisc m1 m st') by (eapply DeflKit6a.RZmisc_mono; [exact HM | lia]).
  pose proof HM0 as (_ & _ & _ & _ & HGR0). mappedF 6%nat M6'. mappedF 7%nat M7.
  pose proof (zsl_upd_next_out_emit s6a_segs m strm zp S (ds_strm X) l Zs ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs1.
  rewrite Hl in Zs1. fold olen in Zs1. change (wbytes m (zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + len))) with M1 in Zs1.
  assert (HB1 : BRm M1 X) by (apply (DeflKit6a.BR_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | lia | cbn; lia]).
  assert (HM1 : RZmisc m1 M1 st').
  { apply (DeflKit6a.RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM0 | lia | cbn; lia | intros x Hx; apply in_GDo; cbn in Hx; lia | lia | intros x Hx; apply HGR0; apply M6'; cbn in Hx; lia]. }
  pose proof (zsl_upd_avail_out s6a_segs M1 strm zp S (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len) Zs1 ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs2.
  change (wbytes M1 _ _) with M2 in Zs2.
  assert (HB2 : BRm M2 X) by (apply (DeflKit6a.BR_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB1 | lia | cbn; lia]).
  assert (HM2 : RZmisc m1 M2 st').
  { apply (DeflKit6a.RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM1 | lia | cbn; lia | intros x Hx; apply in_GDo; cbn in Hx; lia | lia | intros x Hx; apply wbytes_grows; apply HGR0; apply M6'; cbn in Hx; lia]. }
  assert (EM3 : M3 = wbytes M2 (zw (strm + 40)) (Z_to_le_bytes 8 (wrap64 (cs_total_out (ds_strm X) + len)))).
  { subst M3. f_equal. apply Z_to_le_bytes_mod_eq. change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64).
    rewrite Evt, wrap64_mod, Z.mod_mod by lia. reflexivity. }
  pose proof (zsl_upd_total_out s6a_segs M2 strm zp S (cset_avail_out (cs_emit (ds_strm X) l) (cs_avail_out (ds_strm X) - len)) (wrap64 (cs_total_out (ds_strm X) + len)) Zs2 ltac:(lia) ltac:(unfold zsl_SIZE; lia)) as Zs3.
  rewrite <- EM3 in Zs3.
  assert (HB3 : BRm M3 X) by (apply (DeflKit6a.BR_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB2 | lia | cbn; lia]).
  assert (HM3 : RZmisc m1 M3 st').
  { apply (DeflKit6a.RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?length_Z_to_le_bytes; [exact HM2 | lia | cbn; lia | intros x Hx; apply in_GDo; cbn in Hx; lia | lia | intros x Hx; do 2 apply wbytes_grows; apply HGR0; apply M6'; cbn in Hx; lia]. }
  assert (OTH : forall P nn (f : Z -> Z) (w : nat), Z.of_nat w <= Z.of_nat w ->
            (P = W /\ nn = 2 * ws /\ (w = 1)%nat) \/ (P = PV /\ nn = ws /\ (w = 2)%nat) \/ (P = HD /\ nn = hs /\ (w = 2)%nat) \/ (P = INP /\ nn = ILEN /\ (w = 1)%nat) ->
            cells s6a_segs m P (Z.of_nat w) w nn f -> cells s6a_segs M3 P (Z.of_nat w) w nn f).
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
  assert (Zo3 : cells s6a_segs M3 OUTB 1 1 (olen + len) (fun i => nth (Z.to_nat i) (cs_output (cs_emit (ds_strm X) l)) 0)).
  { assert (Zo0' : cells s6a_segs m OUTB 1 1 (olen + len) (fun i => nth (Z.to_nat i) (cs_output (cs_emit (ds_strm X) l)) 0)).
    { intros i Hi. rewrite DeflKit6a.cs_output_emit. cbn beta.
      destruct (Z_lt_le_dec i olen) as [Hlo|Hhi].
      - rewrite app_nth1 by (rewrite DeflKit6a.length_cs_output; lia). apply Zo. lia.
      - rewrite app_nth2 by (rewrite DeflKit6a.length_cs_output; lia). rewrite DeflKit6a.length_cs_output.
        specialize (Cnew0 (i - olen) ltac:(lia)).
        cbn beta in Cnew0. rewrite DeflKit6a.fbytes_nth_mod in Cnew0 by lia.
        replace (Z.of_nat (Z.to_nat (i - olen))) with (i - olen) in Cnew0 by lia.
        replace (OUTB + olen + 1 * (i - olen)) with (OUTB + 1 * i) in Cnew0 by lia.
        replace (Z.to_nat i - length (cs_out_rev (ds_strm X)))%nat with (Z.to_nat (i - olen)) by lia.
        subst l. unfold arr_slice. rewrite arr_slice_nat_nth by lia.
        replace (so + Z.of_nat (Z.to_nat (i - olen))) with (so + (i - olen)) by lia.
        apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cell_mod s6a_segs _ _ _ _)). change (2 ^ (8 * Z.of_nat 1)) with (2 ^ 8). exact Cnew0. }
    apartF 6%nat 7%nat Ap67.
    do 3 (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]). exact Zo0'. }
  subst st'. split; [exact HB3|]. split; [| dsred; exact HS3]. dsred. unfold RZ, DeflKit6a.RZ.
  rewrite Lw, Lp, Lh. split; [exact Cw3|]. split; [exact Cp3|]. split; [exact Ch3|]. split; [exact Zs3|].
  split; [unfold zsl_input; dsred; unfold cs_emit; dsred; rewrite Ein; exact Zi3|].
  split; [unfold zsl_outA6a; dsred; replace (Z.of_nat (length (cs_out_rev (cs_emit (ds_strm X) l)))) with (olen + len)
            by (unfold cs_emit; dsred; rewrite List.rev_append_rev, length_app, length_rev; lia); exact Zo3|].
  split; [eapply DeflKit6a.RZmisc_eqo; [exact HM3 | dsred; reflexivity]|].
  unfold CST, DeflKit6a.CST. dsred. unfold cs_emit; dsred. rewrite List.rev_append_rev, length_app, length_rev.
  repeat split; try assumption; lia.
Qed.

(* ------------------------------------------------------------------ *)
(* __asan_memcpy(next_out, window + block_start, n) at the kit's DI level, in the footprint form *)
(* ------------------------------------------------------------------ *)

Hypothesis HF : DKF RNG K S sp p zp ds.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.

Lemma call_amcw6aF : forall regs m1 m X (n : nat) (ra' : word) (spc : Z),
  DI m1 m X -> AF m -> ret_ok ra' ->
  0 <= ds_block_start X -> ds_block_start X + Z.of_nat n <= 2 * ws ->
  Z.of_nat n <= cs_avail_out (ds_strm X) ->
  sp - K + AM_STK <= spc <= sp - FR ->
  getr regs 1 = ra' -> getr regs 2 = zw spc ->
  getr regs 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) ->
  getr regs 11 = zw (W + ds_block_start X) -> getr regs 12 = zw (Z.of_nat n) ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAU.f___asan_memcpy) : word) m s6a_rom) (mkst R ra' m' s6a_rom)
    /\ agree_out [(spc - AM_STK, AM_STK)]
         (wbytes m (zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))))
            (fbytes (arr_get (ds_window X)) (ds_block_start X) n)) m'
    /\ getr R 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) /\ getr R 2 = zw spc
    /\ (forall r : reg, reg_in r asan_mem_clob = false -> getr R r = getr regs r)
    /\ (forall x, m x <> None -> m' x <> None).
Proof.
  intros regs m1 m X n ra' spc HDI HAF Hret Hbs0 Hbs1 Hla Hspc P1 P2 P10 P11 P12.
  set (olen := Z.of_nat (length (cs_out_rev (ds_strm X)))) in *.
  set (bs := fbytes (arr_get (ds_window X)) (ds_block_start X) n).
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)). pose proof HR as (Cw & _ & _ & _ & _ & _ & HM & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol). pose proof HM as (_ & _ & _ & MF & HGR).
  rewrite Lw in Cw.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  pose proof HAF as (RTC & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & TB & HI & WW & WPB & WOUT & WIN).
  pose proof HR as (_ & _ & _ & _ & _ & _ & (_ & HRD & _) & _).
  pose proof (proj2 (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) m HRD) as HMI.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as M7. unfold ZRF in M7. cbn [nth fst snd] in M7.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (FI & FK & _ & FW & _ & _ & _ & _ & FO & _ & FWw & _ & _ & _ & _ & FOw & _).
  apartF 2%nat 7%nat Ap27. apartF 0%nat 7%nat Ap07. apartF 0%nat 2%nat Ap02.
  unfold amem_rng, SHB, HIGHMEM_LO in A0, A2, A7. unfold HIGHMEM_LO in HHI. unfold AM_STK in *.
  assert (HSW : stk_shz0 s6a_segs m spc 4096).
  { unfold stk_shz0 in *. eapply shz0_sub; [exact H8 | lia | lia | lia | lia]. }
  (* speed (    ;          , the placed ASan twin's form,          's edit there): the same call, its arguments in the
     same order, given in four sentences (pose proof + three specialize), then the destruct (one sentence took 2.51 s) *)
  pose proof (AMEMCPY RNG m regs (OUTB + olen) (W + ds_block_start X) n bs ra' spc
              ltac:(subst bs; apply (cells_rdn s6a_segs m W (2 * ws)); [exact Cw | lia | lia | lia | lia])
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(intros x Hx; apply HGR; apply M7; lia)) as KMC.
  specialize (KMC ltac:(intros Hn; split;
                      [ apply shz0_shz; [lia | lia | eapply shz0_sub; [exact H2 | lia | lia | lia | lia]]
                      | split; [apply H7; lia|]; split;
                        [ apply (asan_win_rwin m W (2 * ws)); [exact WW | lia | lia | lia | lia]
                        | apply (asan_win_rwin m OUTB (OLEN0 + AV0)); [exact WOUT | lia | lia | lia | lia] ] ])).
  specialize (KMC RTC HMI ltac:(unfold HIGHMEM_LO, AM_STK; lia) ltac:(lia) HSW ltac:(intros x Hx; apply MF; unfold AM_STK in Hx; lia)
              ltac:(unfold AM_STK; lia) ltac:(unfold AM_STK; lia) Hret P1 P2 P10 P11 P12).
  specialize (KMC FI ltac:(eapply rng_sub; [exact FK | unfold AM_STK; lia | unfold AM_STK; lia])
              ltac:(eapply rng_sub; [exact FW | lia | lia]) ltac:(eapply rng_sub; [exact FO | lia | lia])
              ltac:(intros Hn; split; [eapply wsr_subK; [exact FWw | lia | lia | lia]
                                      | eapply wsr_subK; [exact FOw | lia | lia | lia]])).
  destruct KMC as (R & m' & Hms & R10 & R2 & Hfr & Hag & HSW' & HGR' & HMI').
  replace (zw AddrAU.f___asan_memcpy) with ((waddr! AddrAU.f___asan_memcpy) : word) in Hms by (apply bv_eq; reflexivity).
  (* the window's shadow is zero before (memcpy writes outside it) and after, so only the window changed *)
  assert (HSW0 : stk_shz0 s6a_segs (wbytes m (zw (OUTB + olen)) bs) spc 4096).
  { unfold stk_shz0 in *.
    assert (LB : Z.of_nat (length bs) = Z.of_nat n) by (subst bs; rewrite fbytes_length; reflexivity).
    assert (AGW : agree_out [(OUTB + olen, Z.of_nat (length bs))] m (wbytes m (zw (OUTB + olen)) bs)).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia]. }
    eapply shz0_agree; [exact AGW | | exact HSW].
    apply nogap_apart_shadow; [ | lia | lia | lia].
    intros x [Hx|[]]. unfold SHB, HIGHMEM_LO. lia. }
  exists R, m'. split; [exact Hms|]. split.
  - apply (stk_out_tighten _ _ spc 4096 Hag HSW0 HSW'); lia.
  - split; [exact R10|]. split; [exact R2|]. split; [exact Hfr|].
    intros x Hx. apply HGR'. exact Hx.
Qed.

(* ------------------------------------------------------------------ *)
(* __asan_memcpy(next_out, next_in, n) (read_buf's copy, inline in deflate_stored), in the footprint form *)
(* ------------------------------------------------------------------ *)

Lemma call_amci6aF : forall regs m1 m X (n : nat) (ra' : word) (spc : Z),
  DI m1 m X -> AF m -> ret_ok ra' ->
  0 <= cs_next_in (ds_strm X) -> cs_next_in (ds_strm X) + Z.of_nat n <= ILEN ->
  Z.of_nat n <= cs_avail_out (ds_strm X) -> Z.of_nat n < 2 ^ 32 ->
  sp - K + AM_STK <= spc <= sp - FR ->
  getr regs 1 = ra' -> getr regs 2 = zw spc ->
  getr regs 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) ->
  getr regs 11 = zw (INP + cs_next_in (ds_strm X)) -> getr regs 12 = zw (Z.of_nat n) ->
  (* (B): the copy is never empty (read_buf returns before it at len = 0) *)
  0 < Z.of_nat n ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAU.f___asan_memcpy) : word) m s6a_rom) (mkst R ra' m' s6a_rom)
    /\ agree_out [(spc - AM_STK, AM_STK)]
         (wbytes m (zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))))
            (fbytes (arr_get (cs_input (ds_strm ds))) (cs_next_in (ds_strm X)) n)) m'
    /\ getr R 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) /\ getr R 2 = zw spc
    /\ (forall r : reg, reg_in r asan_mem_clob = false -> getr R r = getr regs r)
    /\ (forall x, m x <> None -> m' x <> None).
Proof.
  intros regs m1 m X n ra' spc HDI HAF Hret Hni0 Hni1 Hla Hn32 Hspc P1 P2 P10 P11 P12 Hn0.
  set (olen := Z.of_nat (length (cs_out_rev (ds_strm X)))) in *.
  set (bs := fbytes (arr_get (cs_input (ds_strm ds))) (cs_next_in (ds_strm X)) n).
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)). pose proof HR as (_ & _ & _ & _ & Zi & _ & HM & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol). pose proof HM as (_ & _ & _ & MF & HGR).
  unfold zsl_input in Zi. rewrite Ein in Zi.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof HAF as (RTC & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & TB & HI & WW & WPB & WOUT & WIN).
  assert (IL0 : 0 < ILEN) by (clear - Hni0 Hni1 Hn0; lia). specialize (WIN IL0).
  pose proof WIN as (AIN & _).
  pose proof HR as (_ & _ & _ & _ & _ & _ & (_ & HRD & _) & _).
  pose proof (proj2 (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) m HRD) as HMI.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as M7. unfold ZRF in M7. cbn [nth fst snd] in M7.
  pose proof (dkf_open _ _ _ _ _ _ _ HF)
    as (FI & FK & _ & _ & _ & _ & _ & _ & FO & _ & _ & _ & _ & _ & _ & FOw & FIN & FINw).
  specialize (FIN IL0). specialize (FINw IL0).
  apartF 7%nat 8%nat Ap78. apartF 0%nat 7%nat Ap07. apartF 0%nat 8%nat Ap08.
  unfold amem_rng, SHB, HIGHMEM_LO in A0, A7, AIN. unfold HIGHMEM_LO in HHI. unfold AM_STK in *.
  assert (HSW : stk_shz0 s6a_segs m spc 4096).
  { unfold stk_shz0 in *. eapply shz0_sub; [exact H8 | lia | lia | lia | lia]. }
  (* speed (    ;          , the placed ASan twin's form,          's edit there): as call one (one sentence took 2.27 s) *)
  pose proof (AMEMCPY RNG m regs (OUTB + olen) (INP + cs_next_in (ds_strm X)) n bs ra' spc
              ltac:(subst bs; apply (cells_rdn s6a_segs m INP ILEN); [exact Zi | lia | lia | lia | lia])
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(intros x Hx; apply HGR; apply M7; lia)) as KMC.
  specialize (KMC ltac:(intros Hn; split;
                      [ apply HI; lia
                      | split; [apply H7; lia|]; split;
                        [ apply (asan_win_rwin m INP ILEN); [exact WIN | lia | lia | lia | lia]
                        | apply (asan_win_rwin m OUTB (OLEN0 + AV0)); [exact WOUT | lia | lia | lia | lia] ] ])).
  specialize (KMC RTC HMI ltac:(unfold HIGHMEM_LO, AM_STK; lia) ltac:(lia) HSW ltac:(intros x Hx; apply MF; unfold AM_STK in Hx; lia)
              ltac:(unfold AM_STK; lia) ltac:(unfold AM_STK; lia) Hret P1 P2 P10 P11 P12).
  specialize (KMC FI ltac:(eapply rng_sub; [exact FK | unfold AM_STK; lia | unfold AM_STK; lia])
              ltac:(eapply rng_sub; [exact FIN | lia | lia]) ltac:(eapply rng_sub; [exact FO | lia | lia])
              ltac:(intros Hn; split; [eapply wsr_subK; [exact FINw | lia | lia | lia]
                                      | eapply wsr_subK; [exact FOw | lia | lia | lia]])).
  destruct KMC as (R & m' & Hms & R10 & R2 & Hfr & Hag & HSW' & HGR' & HMI').
  replace (zw AddrAU.f___asan_memcpy) with ((waddr! AddrAU.f___asan_memcpy) : word) in Hms by (apply bv_eq; reflexivity).
  assert (HSW0 : stk_shz0 s6a_segs (wbytes m (zw (OUTB + olen)) bs) spc 4096).
  { unfold stk_shz0 in *.
    assert (LB : Z.of_nat (length bs) = Z.of_nat n) by (subst bs; rewrite fbytes_length; reflexivity).
    assert (AGW : agree_out [(OUTB + olen, Z.of_nat (length bs))] m (wbytes m (zw (OUTB + olen)) bs)).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia]. }
    eapply shz0_agree; [exact AGW | | exact HSW].
    apply nogap_apart_shadow; [ | lia | lia | lia].
    intros x [Hx|[]]. unfold SHB, HIGHMEM_LO. lia. }
  exists R, m'. split; [exact Hms|]. split.
  - apply (stk_out_tighten _ _ spc 4096 Hag HSW0 HSW'); lia.
  - split; [exact R10|]. split; [exact R2|]. split; [exact Hfr|].
    intros x Hx. apply HGR'. exact Hx.
Qed.

End KitW.
End FXG.
