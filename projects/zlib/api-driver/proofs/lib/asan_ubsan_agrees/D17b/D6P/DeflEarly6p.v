(*         (Part D, deflate()'s early returns on P,           ;                              ): the P twin of
   D6U/DeflEarly6u (       's early-u-r1) on the dsl PLAIN image (D6P), over Defl6xApip.deflate_run6pg's form:
   - (a) flush > Z_BLOCK: +0x78's `li a4,5; bltu a4,a1` to +0xda4, a2 = -2 (set at +0x0), state untouched;
   - (b) FINISH_STATE with flush <> Z_FINISH: +0x80 .. +0xa4 to +0xa8, ERR_RETURN(Z_STREAM_ERROR): strm->msg :=
     z_errmsg[4] (through the GOT slot AddrP.a_deflate_2), a2 still -2;
   - (c) avail_out = 0: +0xd0's `lw a2,32(a0); beqz` to +0x190, ERR_RETURN(Z_BUF_ERROR): strm->msg := z_errmsg[7],
     a2 := -5.
   P has no UBSan checks: no alignment branches before +0x78 and no pointer-overflow compare on the GOT load. The entry
   walk to +0x78 is Defl6_1p.pro_a's (and Defl6w_4p.pro_a57p's) at every status deflateStateCheck passes, with the
   call's flush in a1 free (DFH's own flush f0 only feeds the kit); the epilogue is Defl6_1p.epi_blk, the post
   Defl6p_E8M.DI_fin's. dstat_any / dearly / SAFEE / early_core_g are DeflEarly6u's, word for word (image-free). The
   kit tactics are Defl6p_E8's, copied. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrEP.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout MemFill FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate DeflateGz LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Callee6p CalleeKits6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import TreesRod6p TreesApi6p DeflBlkApi6p DeflSlow6_1p DeflSlow6_2p DeflSlow6_4p DeflSlow6_6p DeflKit6p Defl6Apip Defl6_1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Defl6p_E8 Defl6p_E8M Defl6x_1p Defl6xApip.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** every status deflateStateCheck passes (INIT, GZIP, EXTRA, NAME, COMMENT, HCRC, BUSY, FINISH) *)
Definition dstat_any (st : Z) : Prop :=
  st = 42 \/ st = 57 \/ st = 69 \/ st = 73 \/ st = 91 \/ st = 103 \/ st = 113 \/ st = 666.

(** the three early returns' calls, with the input cursor the driver's calls have (dlive's: next_in = 0; dsafe6g's
    input length) *)
Definition dearly (ds : deflate_state) (f : Z) : Prop :=
  dstat_any (ds_status ds)
  /\ 0 <= cs_avail_in (ds_strm ds) < 2 ^ 31 /\ cs_next_in (ds_strm ds) = 0 /\ 0 <= arr_len (cs_input (ds_strm ds))
  /\ (   Z_BLOCK < f < 2 ^ 31                                                       (* (a) *)
      \/ (0 <= f <= Z_BLOCK /\ ds_status ds = FINISH_STATE /\ f <> Z_FINISH)       (* (b) *)
      \/ (0 <= f <= Z_BLOCK /\ (ds_status ds <> FINISH_STATE \/ f = Z_FINISH)
          /\ cs_avail_out (ds_strm ds) = 0)).                                       (* (c) *)

Definition SAFEE (gzh : gz_header) (ds : deflate_state) (f : Z) : Prop := DWF ds /\ dearly ds f.

(** Defl6xApip.deflate_run6pg word for word, with the two message pointers ERR_RETURN stores (z_errmsg[4], [7]) *)
Definition deflate_run6pge (ROM : (word -> option byte) -> Prop) (SAFEG : gz_header -> deflate_state -> Z -> Prop) : Prop :=
  forall (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state)
         (flush : Z) (ra : word) (sp : Z) (regs : bvmap 5 word) (gzh : gz_header) (E N C : Z),
    ZRH6p DEFL_K6p mem S sp p zp ds -> rom_clear mem AddrP.img_lo AddrP.a___init_ssp_1 -> DPTRS S p zp ->
    0 < zp_in zp \/ cs_avail_in (ds_strm ds) = 0 ->
    zp_msg zp (MSG_ERR Z_STREAM_ERROR) = AddrP.d_lit_zerr_stream_error ->
    zp_msg zp (MSG_ERR Z_BUF_ERROR) = AddrP.d_lit_zerr_buffer_error ->
    ret_ok ra -> ZR6p mem S p zp ds -> ROM mem ->
    (ds_gzhead ds <> 0 -> Defl6x_1p.gzx_cells mem (ds_gzhead ds) E N C gzh
                          /\ Defl6xApip.gzx_apart6p S p zp ds sp (ds_gzhead ds) E N C gzh
                          /\ 0 < p_pending_buf p) ->
    SAFEG gzh ds flush ->
    getr regs 10 = zw (p_strm p) -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
    exists R m',
      msteps DPImg.psegs (mkst regs (zw A6P_DEFLATE) mem s6p_rom) (mkst R ra m' s6p_rom)
      /\ ZR6p m' S p zp (fst (deflate_core_g gzh ds flush))
      /\ getr R 10 = zw (snd (deflate_core_g gzh ds flush))
      /\ getr R 2 = zw sp
      /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
      /\ agree_out (ZRFo DEFL_K6p S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (deflate_core_g gzh ds flush))))))) mem m'
      /\ rod6p m'
      /\ ROM m'
      /\ (forall x, mem x <> None -> m' x <> None)
      /\ lzk ds (fst (deflate_core_g gzh ds flush))
      /\ getr R 1 = ra.

(** the model at an early call: deflate_core_g's first three branches *)
Lemma early_core_g : forall gzh ds f, dearly ds f ->
  deflate_core_g gzh ds f =
    if Z_BLOCK <? f then (ds, Z_STREAM_ERROR)
    else if (ds_status ds =? FINISH_STATE) && negb (f =? Z_FINISH) then err_return ds Z_STREAM_ERROR
    else err_return ds Z_BUF_ERROR.
Proof using .
  intros gzh ds f (Hst & _ & _ & _ & Hc). unfold deflate_core_g.
  replace (deflateStateCheck ds) with false
    by (unfold deflateStateCheck; destruct Hst as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E; reflexivity).
  cbn [orb].
  destruct (Z.ltb_spec Z_BLOCK f) as [Hlt|Hge]; [reflexivity|].
  destruct (Z.ltb_spec f 0) as [Hn|Hn]; [exfalso; destruct Hc as [Ha|[Hb|Hc]]; unfold Z_BLOCK in *; lia|].
  cbn [orb]. destruct ((ds_status ds =? FINISH_STATE) && negb (f =? Z_FINISH)) eqn:EB; [reflexivity|].
  destruct Hc as [Ha|[(_ & Es & Ef)|(_ & _ & Eo)]]; [unfold Z_BLOCK in *; lia| |].
  - exfalso. rewrite Es, Z.eqb_refl in EB. cbn [andb] in EB. apply Bool.negb_false_iff, Z.eqb_eq in EB. exact (Ef EB).
  - rewrite Eo. reflexivity.
Qed.
End FXG.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* the GOT slot holds z_errmsg's address (Defl6p_E8.got_errmsg_cell); z_errmsg[2 - Z_STREAM_ERROR] is "stream error" *)
Lemma errmsg4_cell : forall m, rom_clear m AddrP.img_lo AddrP.a___init_ssp_1 -> cell DPImg.psegs m (0 + (AddrP.d_z_errmsg + 32)) 8 AddrP.d_lit_zerr_stream_error.
Proof using .
  intros m HR. unfold cell.
  rewrite (rdn_ext DPImg.psegs 8 m (fun _ => None) (zw (0 + (AddrP.d_z_errmsg + 32)))); [| rewrite u_zw_small by lia; lia |].
  - etransitivity; [vm_compute; reflexivity|]. f_equal. apply bytes_eq_of_unsigned'. vm_compute. reflexivity.
  - intros x Hx. rewrite u_zw_small in Hx by lia. apply HR. lia.
Qed.

(* the kit's bounds with the call's flush (var 34) up to 2 ^ 31: (a) is flush > 5 *)
Definition dVBe : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 31); (35%nat, 2 ^ 63)].

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (f0 : Z) (ra : word) (sp : Z).
Variable flush : Z.   (* the call's; f0 is the kit's *)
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
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 64).
Hypothesis HF : DFH ROM mem S p zp ds f0 ra sp.
Let HH : DKH ROM mem S p zp ds f0 ra sp DEFL_K6p DEFL_FR6p := dfh_K _ _ _ _ _ _ _ _ _ HF.
Let HP : DPTRS S p zp := dfh_P _ _ _ _ _ _ _ _ _ HF.
Local Abbreviation DI := (DeflKit6p.DI ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation BRm := (BR DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc (DeflKit6p.Fd S p zp ds sp DEFL_K6p) mem S p PBL).
Local Abbreviation RZ := (DeflKit6p.RZ ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation GD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.GD S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation DI_eqst := (DeflKit6p.DI_eqst ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation HREGS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HREGS S p flush sp).
Local Abbreviation FRM := (Defl6_1p.FRM sp).

Let HL : ZRH6p DEFL_K6p mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

Local Abbreviation dVB := dVBe.
Local Abbreviation FRM_keep := (Defl6_1p.FRM_keep ROM mem S p zp ds f0 ra sp HF).
Local Abbreviation mask_cell := Defl6_1p.mask_cell.
Local Abbreviation epi_blk := (Defl6_1p.epi_blk ROM mem S p zp ds f0 ra sp HF).
Local Abbreviation DI_st_msg := (Defl6p_E8.DI_st_msg ROM mem S p zp ds f0 ra sp HF).
Local Abbreviation got_errmsg_cell := Defl6p_E8.got_errmsg_cell.
Local Abbreviation errmsg7_cell := Defl6p_E8.errmsg7_cell.
Local Abbreviation DI_fin := (Defl6p_E8M.DI_fin ROM mem S p zp ds sp).
Local Abbreviation KEEP := Defl6p_E8M.KEEP.
Local Abbreviation reg_frame_fin := Defl6p_E8M.reg_frame_fin.

(* Defl6p_E8's kit tactics, lines 75 .. 282, copied *)
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HREGS_via S p flush sp _ _ _ HRG Hfr); reflexivity.

Local Ltac side_closer :=
  try solve [ assumption
            | first [ lia
                    | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : getr ?rs ?r = ?w |- getr ?rs ?r = ?w => exact H end
            | symex_read_auto
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia] ].

(* [comment removed for export] *)
Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs dfC fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run fuel dirs rds vbx pvx := run_gen HPINS fuel dirs rds vbx pvx.

(* [comment removed for export] *)
Local Ltac open_di HDI :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let Har := fresh "Har" in let MS := fresh "MS" in let MP := fresh "MP" in let Hpb := fresh "Hpb" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & Hpb & _ & MS & MP & _); unfold mapped, ds6p_SIZE, dsl_SIZE in MS, MP;
  unfold dsl_pendA in Hpb;
  let Cw := fresh "Cw" in let Cp := fresh "Cp" in let Ch := fresh "Ch" in let Zs := fresh "Zs" in
  let HRC := fresh "HRC" in let MF := fresh "MF" in let HC := fresh "HC" in
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped, DEFL_K6p in MF;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6p in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MZm := fresh "MZm" in let MOm := fresh "MOm" in let T := fresh "T" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MOm; cbv beta in MOm; clear T;
  let PS := fresh "PS" in let Pstrm := fresh "Pstrm" in let Pin := fresh "Pin" in let Pza := fresh "Pza" in let Pzf := fresh "Pzf" in
  pose proof (dp_S _ _ _ HP) as PS; pose proof (dp_strm _ _ _ HP) as Pstrm; pose proof (dp_in _ _ _ HP) as Pin;
  pose proof (dp_za _ _ _ HP) as Pza; pose proof (dp_zf _ _ _ HP) as Pzf;
  let FRI := fresh "FRI" in pose proof (frame_img _ _ _ _ _ _ _ _ _ HF) as FRI.

Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6p_SIZE, zsl_SIZE, DEFL_K6p in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P9 := fresh "P9" in let P20 := fresh "P20" in
  pose proof HRG as (P8 & P2 & P9 & P20).

Local Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 ].
Local Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].
Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].

(* [comment removed for export] *)
Local Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_rec HDI M1 rest;
          lazymatch goal with
          | H1 : DeflKit6p.DI _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KLastFlush => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_last_flush _ _ _ _ _ _ _ _ _ HF m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStatus => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_status _ _ _ _ _ _ _ _ _ HF m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KWrap => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_wrap _ _ _ _ _ _ _ _ _ HF m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPending => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_pending ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPendingOut ?off => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_pending_out ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X off a v H1 ltac:(lia) ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KAdler => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_adler _ _ _ _ _ _ _ _ _ HF m1 M1 X v a H1 ltac:(lia) ltac:(lia)) as H2 end
              | KFrame => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(unfold DEFL_K6p; lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; unfold DEFL_FR6p; lia)) as H2
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Local Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.

(* [comment removed for export] *)
Local Ltac di_top HDI M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      di_top HDI M1;
      lazymatch goal with
      | H1 : DeflKit6p.DI _ _ _ _ _ _ _ _ _ M1 M1 ?X |- _ =>
          let H2 := fresh "HDT" in
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.DI_st_top _ _ _ _ _ _ _ _ _ _ _ HH M1 X a bs H1 ltac:(unfold DEFL_FR6p; lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          clear H1
      end
  | _ => let H := fresh "HDT" in pose proof HDI as H
  end.

(* [comment removed for export] *)
Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

(* [comment removed for export] *)
Local Ltac di_fwd_ms HDI Hms ks := lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => di_fwd HDI M ks end.
Local Ltac di_top_ms HDI Hms := lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => di_top HDI M end.

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.
Local Ltac the_DI := lazymatch goal with H : DeflKit6p.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.

(* [comment removed for export] *)
Local Ltac sc_cell Hsc lem C := pose proof (lem _ _ _ _ Hsc) as C.
Local Ltac zs_cell Zs lem C := pose proof (lem DPImg.psegs _ _ _ _ _ Zs) as C.

(* [comment removed for export] *)
(*             speed (G01): the same-cell test b = a by `ring` first (cheap and context-free when it fails), then the
   write-other case, then the original lia same case as the fallback (an other-first order was slower, k1) *)
Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [ring | lia | cbn; lia]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ]
                | apply cell_write_same_at; [lia | lia | cbn; lia] ]);
  try assumption.

(* [comment removed for export] *)
Local Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Local Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Local Ltac st_close extra := dsred; st_peel extra.

(* [comment removed for export] *)
Local Ltac regback :=
  repeat (first
    [ reflexivity
    | assumption
    | symmetry; assumption
    | lazymatch goal with |- getr ?RA ?r = _ =>
        first [ match goal with H : forall x : reg, reg_in x _ = false -> getr RA x = getr _ x |- _ => rewrite (H r) by reflexivity end
              | match goal with H : forall x : reg, reg_in x _ = true -> getr RA x = getr _ x |- _ => rewrite (H r) by reflexivity end
              | match goal with H : getr RA r = _ |- _ => rewrite H end ]
      end
    | lazymatch goal with |- _ = getr ?RB ?r => match goal with H : getr RB r = _ |- _ => rewrite H end end ]).
(* [comment removed for export] *)
Local Ltac reg_frame :=
  let r := fresh "r" in let Hr := fresh "Hr" in let E := fresh "E" in
  intros r Hr; pose proof (CalleeKits6_free.reg_enum r) as E; unfold CalleeKits6_free.all_regs in E; cbn [In] in E;
  repeat (destruct E as [<-|E]; [first [discriminate Hr | solve [regback] | solve [unfold getr; cbn; reflexivity]] |]); destruct E.

(* [comment removed for export] *)
Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

(* [comment removed for export] *)
Local Ltac open_min :=
  let RF := fresh "RF" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN); unfold DEFL_K6p in Hsp;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let Pstrm := fresh "Pstrm" in pose proof (dp_strm _ _ _ HP) as Pstrm.



(* [comment removed for export] *)

(* Defl6_1p's agree_tower (Local there) *)
Local Ltac agree_tower :=
  lazymatch goal with
  | |- agree_out ?F ?m (wbytes ?M (zw ?b) ?bs) =>
      apply agree_out_wbytes;
      [ agree_tower | lia
      | rewrite ?length_Z_to_le_bytes; cbn [length Z.of_nat Pos.of_succ_nat Pos.succ Pos.add Pos.mul]; lia
      | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; cbn [length Z.of_nat Pos.of_succ_nat Pos.succ Pos.add Pos.mul]; lia ]
  | |- agree_out ?F ?m ?m => apply agree_out_refl
  end.

(* ===== +0x0 -> +0x78 at every status deflateStateCheck passes, any flush 0 .. 2^31 - 1 in a1 ===== *)

(* the bitmask statuses (57, 69, 73, 91, 103, 113): Defl6_1p.pro_a's 113 path (Defl6w_4p.pro_a57p's) *)
Local Ltac pro_m st :=
  run_gen [(10, EVar 35%nat); (11, EVar 34%nat); (2, EAdd (EVar 33%nat) (ELit 64))] 40%nat
    [false; false; false; false; false; false; false]
    [RVal (EVar 36); RVal (EVar 37); RVal (EVar 32); RVal (EVar 35); RVal (ELit st); RVal (ELit 0x100400400011001)]
    [(36%nat, 2 ^ 64); (37%nat, 2 ^ 64)] [zp_zalloc zp; zp_zfree zp].

(*             speed (G01): pro_e's finish after each status's run, as one tactic so that each case is two sentences
   (run, finish) instead of the 8 cases in one sentence (19.8 s u in               's p1). Context hypotheses are
   arguments (a Local Ltac cannot name them); the run's msteps fact is found by matching. *)
Local Ltac pro_fin A01 A06 HDI HIMG HR Hfr MF :=
  clear A01 A06;
  di_top HDI ltac:(lazymatch goal with H : msteps _ _ (mkst _ _ ?M _) |- _ => M end); ex2;
  (split; [lazymatch goal with H : msteps _ _ _ |- _ => exact H end|]); (split; [the_DI|]);
  (split; [unfold FRM; repeat split; frame_cells|]);
  (split; [repeat (apply rom_clear_wbytes; rewrite ?length_Z_to_le_bytes;
                   [| intros x Hx; cbn in Hx; repeat apply wbytes_grows; apply MF; lia | lia | cbn; lia]); exact HIMG|]);
  repeat (split; [reg1 HR Hfr|]); try (split; [fr_weak Hfr|]); try fr_weak Hfr; agree_tower.

(*             speed (G01): pro_e's 8 status cases as two lemmas of 4 (one Qed held all 8 engine runs:
   2.7-3.2 s u in k1 / k2); pro_e (statement unchanged) dispatches the cases to them *)
Lemma pro_e_lo : forall regs,
  (ds_status ds = 42 \/ ds_status ds = 57 \/ ds_status ds = 69 \/ ds_status ds = 73) -> 0 <= flush < 2 ^ 31 ->
  getr regs 10 = zw strm -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_deflate) : word) mem s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0x70)) : word) M s6p_rom)
    /\ DI M M ds /\ FRM M regs /\ rom_clear M AddrP.img_lo AddrP.a___init_ssp_1
    /\ getr R 8 = zw S /\ getr R 2 = zw SP /\ getr R 10 = zw strm /\ getr R 11 = zw flush
    /\ getr R 13 = zw (ds_status ds) /\ getr R 12 = zw (2 ^ 64 - 2) /\ getr R 1 = ra
    /\ (forall r : reg, reg_in r [2; 8; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r)
    /\ agree_out [(sp - 64, 64)] mem M.
Proof using HH HP.
  intros regs Hst Hfl0 P10 P11 P2 P1.
  pose proof (DI_init _ _ _ _ _ _ _ _ _ _ _ HH) as HDI. open_di HDI. pose proof (dfh_img _ _ _ _ _ _ _ _ _ HF) as HIMG.
  pose proof (u64_range (getr regs 1)) as U1. pose proof (u64_range (getr regs 8)) as U8. pose proof (u64_range (getr regs 9)) as U9.
  pose proof (u64_range (getr regs 18)) as U18. pose proof (u64_range (getr regs 19)) as U19. pose proof (u64_range (getr regs 20)) as U20.
  pose proof (u64_range (getr regs 21)) as U21. pose proof (u64_range (getr regs 22)) as U22. pose proof (u64_range (getr regs 23)) as U23.
  pose proof (u64_range (getr regs 24)) as U24.
  zs_cell Zs (@zsl_zalloc) C64. zs_cell Zs (@zsl_zfree) C72. zs_cell Zs (@zsl_state) C56.
  sc_cell Hsc ds6p_strm C0. rewrite Z.add_0_r in C0. sc_cell Hsc ds6p_status C8.
  pose proof (mask_cell mem (dfh_img _ _ _ _ _ _ _ _ _ HF)) as CM.
  assert (P2' : getr regs 2 = zw (SP + 64)) by (rewrite P2; f_equal; lia).
  apartF 0%nat 1%nat A01. apartF 0%nat 6%nat A06.
  destruct Hst as [E|[E|[E|E]]]; rewrite E in *.
  - run_gen [(10, EVar 35%nat); (11, EVar 34%nat); (2, EAdd (EVar 33%nat) (ELit 64))] 40%nat
      [false; false; false; false; false; true; false; true]
      [RVal (EVar 36); RVal (EVar 37); RVal (EVar 32); RVal (EVar 35); RVal (ELit 42)]
      [(36%nat, 2 ^ 64); (37%nat, 2 ^ 64)] [zp_zalloc zp; zp_zfree zp].
    pro_fin A01 A06 HDI HIMG HR Hfr MF.
  - pro_m 57.
    pro_fin A01 A06 HDI HIMG HR Hfr MF.
  - pro_m 69.
    pro_fin A01 A06 HDI HIMG HR Hfr MF.
  - pro_m 73.
    pro_fin A01 A06 HDI HIMG HR Hfr MF.
Qed.

Lemma pro_e_hi : forall regs,
  (ds_status ds = 91 \/ ds_status ds = 103 \/ ds_status ds = 113 \/ ds_status ds = 666) -> 0 <= flush < 2 ^ 31 ->
  getr regs 10 = zw strm -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_deflate) : word) mem s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0x70)) : word) M s6p_rom)
    /\ DI M M ds /\ FRM M regs /\ rom_clear M AddrP.img_lo AddrP.a___init_ssp_1
    /\ getr R 8 = zw S /\ getr R 2 = zw SP /\ getr R 10 = zw strm /\ getr R 11 = zw flush
    /\ getr R 13 = zw (ds_status ds) /\ getr R 12 = zw (2 ^ 64 - 2) /\ getr R 1 = ra
    /\ (forall r : reg, reg_in r [2; 8; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r)
    /\ agree_out [(sp - 64, 64)] mem M.
Proof using HH HP.
  intros regs Hst Hfl0 P10 P11 P2 P1.
  pose proof (DI_init _ _ _ _ _ _ _ _ _ _ _ HH) as HDI. open_di HDI. pose proof (dfh_img _ _ _ _ _ _ _ _ _ HF) as HIMG.
  pose proof (u64_range (getr regs 1)) as U1. pose proof (u64_range (getr regs 8)) as U8. pose proof (u64_range (getr regs 9)) as U9.
  pose proof (u64_range (getr regs 18)) as U18. pose proof (u64_range (getr regs 19)) as U19. pose proof (u64_range (getr regs 20)) as U20.
  pose proof (u64_range (getr regs 21)) as U21. pose proof (u64_range (getr regs 22)) as U22. pose proof (u64_range (getr regs 23)) as U23.
  pose proof (u64_range (getr regs 24)) as U24.
  zs_cell Zs (@zsl_zalloc) C64. zs_cell Zs (@zsl_zfree) C72. zs_cell Zs (@zsl_state) C56.
  sc_cell Hsc ds6p_strm C0. rewrite Z.add_0_r in C0. sc_cell Hsc ds6p_status C8.
  pose proof (mask_cell mem (dfh_img _ _ _ _ _ _ _ _ _ HF)) as CM.
  assert (P2' : getr regs 2 = zw (SP + 64)) by (rewrite P2; f_equal; lia).
  apartF 0%nat 1%nat A01. apartF 0%nat 6%nat A06.
  destruct Hst as [E|[E|[E|E]]]; rewrite E in *.
  - pro_m 91.
    pro_fin A01 A06 HDI HIMG HR Hfr MF.
  - pro_m 103.
    pro_fin A01 A06 HDI HIMG HR Hfr MF.
  - pro_m 113.
    pro_fin A01 A06 HDI HIMG HR Hfr MF.
  - run_gen [(10, EVar 35%nat); (11, EVar 34%nat); (2, EAdd (EVar 33%nat) (ELit 64))] 40%nat
      [false; false; false; false; false; true; true]
      [RVal (EVar 36); RVal (EVar 37); RVal (EVar 32); RVal (EVar 35); RVal (ELit 666)]
      [(36%nat, 2 ^ 64); (37%nat, 2 ^ 64)] [zp_zalloc zp; zp_zfree zp].
    pro_fin A01 A06 HDI HIMG HR Hfr MF.
Qed.

Lemma pro_e : forall regs,
  dstat_any (ds_status ds) -> 0 <= flush < 2 ^ 31 ->
  getr regs 10 = zw strm -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_deflate) : word) mem s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0x70)) : word) M s6p_rom)
    /\ DI M M ds /\ FRM M regs /\ rom_clear M AddrP.img_lo AddrP.a___init_ssp_1
    /\ getr R 8 = zw S /\ getr R 2 = zw SP /\ getr R 10 = zw strm /\ getr R 11 = zw flush
    /\ getr R 13 = zw (ds_status ds) /\ getr R 12 = zw (2 ^ 64 - 2) /\ getr R 1 = ra
    /\ (forall r : reg, reg_in r [2; 8; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r)
    /\ agree_out [(sp - 64, 64)] mem M.
Proof using HH HP.
  intros regs Hst Hfl0 P10 P11 P2 P1.
  destruct Hst as [E|[E|[E|[E|[E|[E|[E|E]]]]]]].
  - exact (pro_e_lo regs (or_introl E) Hfl0 P10 P11 P2 P1).
  - exact (pro_e_lo regs (or_intror (or_introl E)) Hfl0 P10 P11 P2 P1).
  - exact (pro_e_lo regs (or_intror (or_intror (or_introl E))) Hfl0 P10 P11 P2 P1).
  - exact (pro_e_lo regs (or_intror (or_intror (or_intror E))) Hfl0 P10 P11 P2 P1).
  - exact (pro_e_hi regs (or_introl E) Hfl0 P10 P11 P2 P1).
  - exact (pro_e_hi regs (or_intror (or_introl E)) Hfl0 P10 P11 P2 P1).
  - exact (pro_e_hi regs (or_intror (or_intror (or_introl E))) Hfl0 P10 P11 P2 P1).
  - exact (pro_e_hi regs (or_intror (or_intror (or_intror E))) Hfl0 P10 P11 P2 P1).
Qed.

(* ===== (a) +0x78: flush > Z_BLOCK, `li a4,5; bltu a4,a1` to +0xda4 (a2 = -2 stays) ===== *)
Lemma ea_blk : forall regs m,
  getr regs 2 = zw SP -> getr regs 11 = zw flush -> 5 < flush < 2 ^ 31 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x70)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0xda4)) : word) m s6p_rom)
    /\ getr R 2 = zw SP /\ getr R 12 = getr regs 12
    /\ (forall r : reg, reg_in r [14]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m P2 P11 Hf. open_min.
  run_gen [(2, EVar 33%nat); (11, EVar 34%nat)] 6%nat [true] NoReads NoBounds (@nil Z).
  ex1. split; [exact Hms|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

(* ===== (b) +0x78 -> +0xa8: FINISH_STATE, flush <> Z_FINISH: strm->msg := z_errmsg[4], a2 = -2 stays ===== *)
Lemma eb_blk : forall regs m1 m,
  DI m1 m ds -> rom_clear m AddrP.img_lo AddrP.a___init_ssp_1 ->
  getr regs 8 = zw S -> getr regs 2 = zw SP -> getr regs 10 = zw strm -> getr regs 11 = zw flush ->
  getr regs 13 = zw (ds_status ds) ->
  0 <= flush <= 5 -> flush <> 4 -> ds_status ds = 666 ->
  0 <= cs_avail_in (ds_strm ds) < 2 ^ 31 -> cs_next_in (ds_strm ds) = 0 -> 0 <= arr_len (cs_input (ds_strm ds)) ->
  (cs_avail_in (ds_strm ds) <> 0 -> 0 < INP) ->
  zp_msg zp (MSG_ERR Z_STREAM_ERROR) = AddrP.d_lit_zerr_stream_error ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x70)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0xda4)) : word) M s6p_rom)
    /\ DI m1 M (set_strm ds (cset_msg (ds_strm ds) (MSG_ERR Z_STREAM_ERROR)))
    /\ getr R 2 = zw SP /\ getr R 12 = getr regs 12
    /\ (forall r : reg, reg_in r [9; 10; 11; 14; 15]%bv = false -> getr R r = getr regs r).
Proof using HL HP.
  intros regs m1 m HDI HR0 P8 P2 P10 P11 P13 Hf Hf4 Hs Hai Hni Hil HIN0 HMSG. open_di HDI.
  assert (HI63 : INP < 2 ^ 63) by lia.
  zs_cell Zs (@zsl_next_out) C24. zs_cell Zs (@zsl_avail_in) C8. zs_cell Zs (@zsl_next_in) C0z. rewrite Z.add_0_r in C0z.
  rewrite Hni, Z.add_0_r in C0z.
  pose proof (got_errmsg_cell m HR0) as CG. pose proof (errmsg4_cell m HR0) as CE.
  let a' := eval vm_compute in (AddrP.d_z_errmsg + 32) in
  change (cell DPImg.psegs m (0 + a') 8 AddrP.d_lit_zerr_stream_error) in CE.
  pose proof (zrh_O _ _ _ _ _ _ _ HL) as HO.
  rewrite Hs in P13.
  Local Ltac eb_fin HDI HR Hfr Hms HMSG :=
    lazymatch type of Hms with
    | msteps _ _ (mkst _ _ (wbytes ?M0 (zw ?a) _) _) =>
        let HD1 := fresh "HD1" in
        pose proof (DI_st_msg _ M0 ds (MSG_ERR Z_STREAM_ERROR) a HDI ltac:(lia)) as HD1; rewrite HMSG in HD1
    end;
    ex2; split; [exact Hms|]; split; [the_DI|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr | fr_weak Hfr].
  destruct (Z.eq_dec (cs_avail_in (ds_strm ds)) 0) as [Hz|Hnz].
  - rewrite Hz in C8.
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (10, EVar 35%nat); (11, EVar 34%nat); (13, ELit 666)] 40%nat
      [false; false; true; false; false]
      [RVal (EVar 36); RVal (ELit 0); RVal (ELit AddrP.d_z_errmsg); RVal (ELit AddrP.d_lit_zerr_stream_error)]
      [(36%nat, 2 ^ 64)] [OUTB + Z.of_nat (length (cs_out_rev (ds_strm ds)))].
    eb_fin HDI HR Hfr Hms HMSG.
  - pose proof (HIN0 Hnz) as HI0.
    run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (10, EVar 35%nat); (11, EVar 34%nat); (13, ELit 666)] 40%nat
      [false; false; false; false; false; false]
      [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (ELit AddrP.d_z_errmsg); RVal (ELit AddrP.d_lit_zerr_stream_error)]
      [(36%nat, 2 ^ 64); (37%nat, 2 ^ 31); (38%nat, 2 ^ 63)]
      [OUTB + Z.of_nat (length (cs_out_rev (ds_strm ds))); cs_avail_in (ds_strm ds); INP].
    eb_fin HDI HR Hfr Hms HMSG.
Qed.

(* ===== (c) +0x78 -> +0xd0 -> +0x190: avail_out = 0: strm->msg := z_errmsg[7], a2 := -5 ===== *)
Lemma ec_blk : forall regs m1 m,
  DI m1 m ds -> rom_clear m AddrP.img_lo AddrP.a___init_ssp_1 ->
  getr regs 8 = zw S -> getr regs 2 = zw SP -> getr regs 10 = zw strm -> getr regs 11 = zw flush ->
  getr regs 13 = zw (ds_status ds) ->
  0 <= flush <= 5 -> (flush <> 4 -> ds_status ds <> 666) -> 0 <= ds_status ds < 2 ^ 31 ->
  cs_avail_out (ds_strm ds) = 0 ->
  0 <= cs_avail_in (ds_strm ds) < 2 ^ 31 -> cs_next_in (ds_strm ds) = 0 -> 0 <= arr_len (cs_input (ds_strm ds)) ->
  (cs_avail_in (ds_strm ds) <> 0 -> 0 < INP) ->
  zp_msg zp (MSG_ERR Z_BUF_ERROR) = AddrP.d_lit_zerr_buffer_error ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0x70)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_deflate + 0xda4)) : word) M s6p_rom)
    /\ DI m1 M (set_strm ds (cset_msg (ds_strm ds) (MSG_ERR Z_BUF_ERROR)))
    /\ getr R 2 = zw SP /\ getr R 12 = zw Z_BUF_ERROR
    /\ (forall r : reg, reg_in r [9; 10; 11; 12; 14; 15]%bv = false -> getr R r = getr regs r).
Proof using HL HP.
  intros regs m1 m HDI HR0 P8 P2 P10 P11 P13 Hf Hf4 Hst Hao0 Hai Hni Hil HIN0 HMSG. open_di HDI.
  assert (HI63 : INP < 2 ^ 63) by lia.
  zs_cell Zs (@zsl_next_out) C24. zs_cell Zs (@zsl_avail_in) C8. zs_cell Zs (@zsl_next_in) C0z. rewrite Z.add_0_r in C0z.
  rewrite Hni, Z.add_0_r in C0z.
  zs_cell Zs (@zsl_avail_out) C32. rewrite Hao0 in C32.
  pose proof (got_errmsg_cell m HR0) as CG. pose proof (errmsg7_cell m HR0) as CE.
  let a' := eval vm_compute in (AddrP.d_z_errmsg + 56) in
  change (cell DPImg.psegs m (0 + a') 8 AddrP.d_lit_zerr_buffer_error) in CE.
  pose proof (zrh_O _ _ _ _ _ _ _ HL) as HO.
  Local Ltac ec_fin HDI HR Hfr Hms HMSG :=
    lazymatch type of Hms with
    | msteps _ _ (mkst _ _ (wbytes ?M0 (zw ?a) _) _) =>
        let HD1 := fresh "HD1" in
        pose proof (DI_st_msg _ M0 ds (MSG_ERR Z_BUF_ERROR) a HDI ltac:(lia)) as HD1; rewrite HMSG in HD1
    end;
    ex2; split; [exact Hms|]; split; [the_DI|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr | fr_weak Hfr].
  destruct (Z.eq_dec (cs_avail_in (ds_strm ds)) 0) as [Hz|Hnz];
    [rewrite Hz in C8 | pose proof (HIN0 Hnz) as HI0];
    (destruct (Z.eq_dec flush 4) as [Ef|Ef]; [| pose proof (Hf4 Ef) as Hs6]).
  - run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (10, EVar 35%nat); (11, EVar 34%nat); (13, EVar 36%nat)] 40%nat
      [false; false; true; true; true]
      [RVal (EVar 37); RVal (ELit 0); RVal (ELit 0); RVal (ELit AddrP.d_z_errmsg); RVal (ELit AddrP.d_lit_zerr_buffer_error)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64)] [ds_status ds; OUTB + Z.of_nat (length (cs_out_rev (ds_strm ds)))].
    ec_fin HDI HR Hfr Hms HMSG.
  - run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (10, EVar 35%nat); (11, EVar 34%nat); (13, EVar 36%nat)] 40%nat
      [false; false; true; false; true; true]
      [RVal (EVar 37); RVal (ELit 0); RVal (ELit 0); RVal (ELit AddrP.d_z_errmsg); RVal (ELit AddrP.d_lit_zerr_buffer_error)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64)] [ds_status ds; OUTB + Z.of_nat (length (cs_out_rev (ds_strm ds)))].
    ec_fin HDI HR Hfr Hms HMSG.
  - run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (10, EVar 35%nat); (11, EVar 34%nat); (13, EVar 36%nat)] 40%nat
      [false; false; false; false; true; true]
      [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (ELit 0); RVal (ELit AddrP.d_z_errmsg);
       RVal (ELit AddrP.d_lit_zerr_buffer_error)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 31); (39%nat, 2 ^ 63)]
      [ds_status ds; OUTB + Z.of_nat (length (cs_out_rev (ds_strm ds))); cs_avail_in (ds_strm ds); INP].
    ec_fin HDI HR Hfr Hms HMSG.
  - run_gen [(8, EVar 32%nat); (2, EVar 33%nat); (10, EVar 35%nat); (11, EVar 34%nat); (13, EVar 36%nat)] 40%nat
      [false; false; false; false; false; true; true]
      [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (ELit 0); RVal (ELit AddrP.d_z_errmsg);
       RVal (ELit AddrP.d_lit_zerr_buffer_error)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 31); (39%nat, 2 ^ 63)]
      [ds_status ds; OUTB + Z.of_nat (length (cs_out_rev (ds_strm ds))); cs_avail_in (ds_strm ds); INP].
    ec_fin HDI HR Hfr Hms HMSG.
Qed.

(* ===== the whole call: pro_e, the class's block, epi_blk; the post by DI_fin ===== *)
Theorem early_run : forall regs (gzh : gz_header),
  dearly ds flush ->
  zp_msg zp (MSG_ERR Z_STREAM_ERROR) = AddrP.d_lit_zerr_stream_error ->
  zp_msg zp (MSG_ERR Z_BUF_ERROR) = AddrP.d_lit_zerr_buffer_error ->
  getr regs 10 = zw strm -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_deflate) : word) mem s6p_rom) (mkst R ra m' s6p_rom)
    /\ ZR6p m' S p zp (fst (deflate_core_g gzh ds flush))
    /\ getr R 10 = zw (snd (deflate_core_g gzh ds flush))
    /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
    /\ agree_out (ZRFo DEFL_K6p S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (deflate_core_g gzh ds flush))))))) mem m'
    /\ rod6p m' /\ ROM m'
    /\ (forall x, mem x <> None -> m' x <> None)
    /\ lzk ds (fst (deflate_core_g gzh ds flush))
    /\ getr R 1 = ra.
Proof using HL HP.
  intros regs gzh HE HMS HMB P10 P11 P2 P1.
  rewrite (early_core_g gzh ds flush HE).
  pose proof HE as (Hst & Hai & Hni & Hil & Hc).
  assert (Hfl : 0 <= flush < 2 ^ 31) by (destruct Hc as [Ha|[Hb|Hc]]; unfold Z_BLOCK in *; lia).
  assert (Hst31 : 0 <= ds_status ds < 2 ^ 31)
    by (destruct Hst as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E; lia).
  assert (HIN0 : cs_avail_in (ds_strm ds) <> 0 -> 0 < INP)
    by (intros Hnz; destruct (dfh_I _ _ _ _ _ _ _ _ _ HF) as [H|H]; [exact H | exfalso; exact (Hnz H)]).
  destruct (pro_e regs Hst Hfl P10 P11 P2 P1)
    as (R1 & M1 & Hms1 & HDI1 & HFRM & HR1 & A8 & A2 & A10 & A11 & A13 & A12 & A1 & Hfr1 & Hag1).
  assert (HK1 : KEEP regs R1) by (unfold KEEP; repeat split; apply Hfr1; reflexivity).
  (* one class: its block lands at +0xda4 with DI at X, KEEP, a2 = rc and sp - 64 *)
  assert (BLK : forall (X : deflate_state) (rc : Z),
             (exists R2 M2, msteps DPImg.psegs (mkst R1 ((waddr! (AddrP.f_deflate + 0x70)) : word) M1 s6p_rom)
                                   (mkst R2 ((waddr! (AddrP.f_deflate + 0xda4)) : word) M2 s6p_rom)
                            /\ DI M1 M2 X /\ KEEP regs R2 /\ getr R2 12 = zw rc /\ getr R2 2 = zw SP) ->
             exists R m',
               msteps DPImg.psegs (mkst regs ((waddr! AddrP.f_deflate) : word) mem s6p_rom) (mkst R ra m' s6p_rom)
               /\ ZR6p m' S p zp X /\ getr R 10 = zw rc /\ getr R 2 = zw sp
               /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
               /\ agree_out (ZRFo DEFL_K6p S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m'
               /\ rod6p m' /\ ROM m' /\ (forall x, mem x <> None -> m' x <> None) /\ lzk ds X /\ getr R 1 = ra).
  { intros X rc (R2 & M2 & Hms2 & HDI2 & HK2 & B12 & B2).
    destruct (epi_blk R2 regs M1 M2 X HDI2 (FRM_keep M1 M2 X regs HDI2 HFRM) P1 B2)
      as (R9 & Hms9 & C2 & C10 & Hrest & Hfr9).
    destruct (DI_fin M1 M2 X HDI2 Hag1) as (HZ & Hag & Hrc & Hrd & Hgr & Hk).
    exists R9, M2. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms9]|].
    split; [exact HZ|]. split; [rewrite C10; exact B12|]. split; [exact C2|].
    split; [apply (reg_frame_fin R9 R2 regs); [rewrite C2, P2; reflexivity | exact Hrest | exact Hfr9 | exact HK2]|].
    split; [exact Hag|]. split; [exact Hrc|]. split; [exact Hrd|]. split; [exact Hgr|].
    split; [exact Hk | rewrite Hrest by reflexivity; exact P1]. }
  destruct Hc as [Ha|[(Hb0 & Hbs & Hbf)|(Hc0 & Hcs & Hco)]].
  - (* (a) *)
    replace (Z_BLOCK <? flush) with true by (symmetry; apply Z.ltb_lt; exact (proj1 Ha)). cbn [fst snd].
    apply BLK.
    destruct (ea_blk R1 M1 A2 A11 ltac:(unfold Z_BLOCK in Ha; lia)) as (R2 & Hms2 & B2 & B12 & Hfr2).
    exists R2, M1. split; [exact Hms2|]. split; [exact HDI1|].
    split; [unfold KEEP in HK1 |- *; destruct HK1 as (K3 & K4 & K23 & K24 & K25 & K26 & K27);
            repeat split; (lazymatch goal with |- getr _ ?r = _ => rewrite (Hfr2 r eq_refl) end); assumption|].
    split; [rewrite B12, A12; apply bv_eq; vm_compute; reflexivity | exact B2].
  - (* (b) *)
    replace (Z_BLOCK <? flush) with false by (symmetry; apply Z.ltb_ge; exact (proj2 Hb0)).
    replace ((ds_status ds =? FINISH_STATE) && negb (flush =? Z_FINISH)) with true
      by (rewrite Hbs, Z.eqb_refl; cbn [andb]; symmetry; apply Bool.negb_true_iff, Z.eqb_neq; exact Hbf).
    unfold err_return. cbn [fst snd].
    apply BLK.
    destruct (eb_blk R1 M1 M1 HDI1 HR1 A8 A2 A10 A11 A13 ltac:(unfold Z_BLOCK in Hb0; lia)
                ltac:(unfold Z_FINISH in Hbf; exact Hbf) ltac:(unfold FINISH_STATE in Hbs; exact Hbs) Hai Hni Hil HIN0 HMS)
      as (R2 & M2 & Hms2 & HDI2 & B2 & B12 & Hfr2).
    exists R2, M2. split; [exact Hms2|]. split; [exact HDI2|].
    split; [unfold KEEP in HK1 |- *; destruct HK1 as (K3 & K4 & K23 & K24 & K25 & K26 & K27);
            repeat split; (lazymatch goal with |- getr _ ?r = _ => rewrite (Hfr2 r eq_refl) end); assumption|].
    split; [rewrite B12, A12; apply bv_eq; vm_compute; reflexivity | exact B2].
  - (* (c) *)
    replace (Z_BLOCK <? flush) with false by (symmetry; apply Z.ltb_ge; exact (proj2 Hc0)).
    replace ((ds_status ds =? FINISH_STATE) && negb (flush =? Z_FINISH)) with false
      by (destruct Hcs as [Hn|Hn];
          [ rewrite (proj2 (Z.eqb_neq _ _) Hn); reflexivity
          | rewrite Hn; cbn [negb]; destruct (ds_status ds =? FINISH_STATE); reflexivity ]).
    unfold err_return. cbn [fst snd].
    apply BLK.
    destruct (ec_blk R1 M1 M1 HDI1 HR1 A8 A2 A10 A11 A13 ltac:(unfold Z_BLOCK in Hc0; lia)
                ltac:(intros Hn4; destruct Hcs as [Hn|Hn]; [unfold FINISH_STATE in Hn; exact Hn | unfold Z_FINISH in Hn; exfalso; exact (Hn4 Hn)])
                Hst31 Hco Hai Hni Hil HIN0 HMB)
      as (R2 & M2 & Hms2 & HDI2 & B2 & B12 & Hfr2).
    exists R2, M2. split; [exact Hms2|]. split; [exact HDI2|].
    split; [unfold KEEP in HK1 |- *; destruct HK1 as (K3 & K4 & K23 & K24 & K25 & K26 & K27);
            repeat split; (lazymatch goal with |- getr _ ?r = _ => rewrite (Hfr2 r eq_refl) end); assumption|].
    split; [exact B12 | exact B2].
Qed.
End Walk.

(** the contract: deflate_run6pge at any local ROM, and at ROM6p (the instance DRG's twin) *)
Theorem deflate_run6pge_early : forall ROM, rom_local6p ROM -> deflate_run6pge ROM SAFEE.
Proof.
  intros ROM HRL. unfold deflate_run6pge.
  intros mem S p zp ds flush ra sp regs gzh E N C HL HROMC HP HI HMS HMB Hret HZR HROM _ [HWF HE] P10 P11 P2 P1.
  assert (HK6 : 0 <= DEFL_FR6p <= DEFL_K6p) by (unfold DEFL_K6p, DEFL_FR6p; lia).
  assert (Hf0 : 0 <= 0 <= 5) by lia.
  destruct (early_run ROM mem S p zp ds 0 ra sp flush
              {| dfh_K := {| dsh_L := HL; dsh_ret := Hret; dsh_zr := HZR; dsh_flush := Hf0; dsh_wf := HWF; dsh_rom := HROM;
                            dsh_roml := HRL; dsh_K := HK6 |};
                 dfh_P := HP; dfh_I := HI; dfh_img := HROMC |}
              regs gzh HE HMS HMB P10 P11 P2 P1)
    as (R & m' & Hms & HZ & A10 & A2 & Hfr & Hag & Hrc & Hrd & Hgr & Hk & Hra).
  exists R, m'. unfold A6P_DEFLATE. replace (zw AddrP.f_deflate) with ((waddr! AddrP.f_deflate) : word) by (apply bv_eq; reflexivity).
  split; [exact Hms|]. split; [exact HZ|]. split; [exact A10|]. split; [exact A2|]. split; [exact Hfr|].
  split; [exact Hag|]. split; [exact Hrc|]. split; [exact Hrd|]. split; [exact Hgr|]. split; [exact Hk | exact Hra].
Qed.

Theorem deflate_run6pge_P6 : deflate_run6pge ROM6p SAFEE.
Proof. exact (deflate_run6pge_early ROM6p rom_local6p_ok). Qed.
End FXG.
