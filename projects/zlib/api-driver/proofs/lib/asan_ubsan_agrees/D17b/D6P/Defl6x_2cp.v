(* mmap-port (Part D, unit E, E15 W4,           ): the P twin of COMMENT_STATE in        's              (W2) on the dsl
   PLAIN image (D6P), generated from my D6P/Defl6x_2np (NAME_STATE) by                 , as        's                
   makes COMMENT from NAME on U: the code is NAME's moved by +0x174 (the end by +0x160: no gzindex := 0), the comment
   pointer at gzhead + 56, status := HCRC_STATE at the end.
   - the inlined flush_pending: [cfa_blk] +0xbc0, [cfc_blk] +0xbcc, [cfd_blk] +0xbfc, [cm_flushp] all of it;
   - [cm_entryp] +0xb2c, [cm_headp] +0xb84, [cm_crcretp] +0xbb4, [cm_fretp] +0xb40, [cm_copyp] +0xb54, [cm_endp]
     +0xc4c, [cm_end2p] +0xc74, [cm_loopp];
   - [comment_blkp] COMMENT_STATE whole: from +0xb2c to HCRC's body +0xc88 or the early return +0xdf8, against        's
     gzx_comment, with a0 = strm at both ends (                D6P/Defl6x_2hp starts at +0xc88 with a0 = strm).
   The model and the pc-free lemmas are Defl6x_2np's (imported). NEW. *)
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
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateSetters RefDeflateHdr4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import TreesRod6p TreesApi6p DeflBlkApi6p DeflSlow6_1p DeflSlow6_2p DeflSlow6_6p DeflKit6p Defl6Apip Defl6_1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Crc6p Defl6w_4p Defl6x_1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Defl6x_2np.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

(* ===== COMMENT_STATE's model (       's D6U/Defl6x_2 text, over Defl6x_2np's str_loopm) ===== *)

Definition gzx_comment (h : gz_header) (X : deflate_state) : deflate_state * bool :=
  match gzh_comment h with
  | None => (set_status X HCRC_STATE, false)
  | Some l =>
      match str_loopm (Datatypes.S (length l)) h l X (ds_pending X) with
      | inl (s1, beg1) => (set_status (hcrc_update h s1 beg1) HCRC_STATE, false)
      | inr x => (x, true)
      end
  end.

Lemma gzx_comment_eq : forall h X, ds_status X = COMMENT_STATE ->
  deflate_comment_state h X = let '(st, b) := gzx_comment h X in if b then (set_last_flush st (-1), Some Z_OK) else (st, None).
Proof.
  intros h X Hs. unfold deflate_comment_state, gzx_comment. rewrite Hs, Z.eqb_refl. cbv [negb].
  destruct (gzh_comment h) as [l|]; [|reflexivity]. cbn [gz_str]. rewrite str_loopm_eq.
  destruct (str_loopm _ h l X (ds_pending X)) as [[s1 beg1]|x]; reflexivity.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp : Z).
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
Hypothesis HF : DFH ROM mem S p zp ds flush ra sp.
Let HH : DKH ROM mem S p zp ds flush ra sp DEFL_K6p DEFL_FR6p := dfh_K _ _ _ _ _ _ _ _ _ HF.
Let HP : DPTRS S p zp := dfh_P _ _ _ _ _ _ _ _ _ HF.
Local Abbreviation DI := (DeflKit6p.DI ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation DI_eqst := (DeflKit6p.DI_eqst ROM mem S p zp ds sp DEFL_K6p DEFL_FR6p).
Local Abbreviation HREGS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6_1p.HREGS S p flush sp).

Let HL : ZRH6p DEFL_K6p mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

Hypothesis MEMCPY : memcpy_run6p.
Hypothesis TFBITS : tr_flush_bits_run6p.

(* ===== the walk kit (Defl6x_1p's) ===== *)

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

Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); first [reflexivity | assumption | symmetry; assumption] end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | symmetry; assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Local Ltac sc_cell Hsc lem C := pose proof (lem _ _ _ _ Hsc) as C.
Local Ltac zs_cell Zs lem C := pose proof (lem DPImg.psegs _ _ _ _ _ Zs) as C.
Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.
Local Ltac frx Hfr := rewrite (Hfr _ ltac:(eapply reg_in_sub; [| eassumption]; reflexivity)).

(* the stops of the COMMENT runs: the loop's joins, the returns from its calls, COMMENT's body, the early return and the
   callees *)
Definition dfCx2cp : cfg :=
  CFG [] [] [EVar 1%nat; EVar 36%nat]
      [(addr! (AddrP.f_deflate + 0xae8)); (addr! (AddrP.f_deflate + 0xafc)); (addr! (AddrP.f_deflate + 0xb2c));
       (addr! (AddrP.f_deflate + 0xb5c)); (addr! (AddrP.f_deflate + 0xb68)); (addr! (AddrP.f_deflate + 0xb74));
       (addr! (AddrP.f_deflate + 0xb9c)); (addr! (AddrP.f_deflate + 0xbec)); (addr! (AddrP.f_deflate + 0xc14));
       (addr! (AddrP.f_deflate + 0xc28)); (addr! (AddrP.f_deflate + 0xd98));
       AddrP.f_crc32; AddrP.f_crc32_z; AddrP.f__tr_flush_bits; AddrP.f_memcpy; AddrP.f_flush_pending] [].

Local Ltac runn pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs dfCx2cp fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Abbreviation DI_put_byte := (Defl6w_4p.DI_put_byte ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_status := (Defl6_1p.DI_st_status ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_adler := (Defl6_1p.DI_st_adler ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_st_gzindex := (Defl6x_1p.DI_st_gzindex ROM mem S p zp ds flush ra sp HF).
Local Abbreviation DI_scratch6p := (Defl6x_1p.DI_scratch6p ROM mem S p zp ds flush ra sp HF).
Local Abbreviation gzx_cell_m := (Defl6x_1p.gzx_cell_m ROM mem S p zp ds sp).
Local Abbreviation gzx_apart := (Defl6x_1p.gzx_apart S p zp ds sp).
Local Abbreviation gzx_regions := (Defl6x_1p.gzx_regions S p zp ds sp).
Local Abbreviation gzx_apart3 := (Defl6x_1p.gzx_apart3 S p zp ds sp).
Local Abbreviation gzx_cell_ap := (Defl6x_1p.gzx_cell_ap S p zp ds sp).
Local Abbreviation gzx_apart_hull := (Defl6x_1p.gzx_apart_hull ROM mem S p zp ds flush ra sp HF).
Local Ltac rcin := cbn; repeat (first [left; reflexivity | right]).
Local Abbreviation SI := (Defl6x_2np.SI ds).
Local Abbreviation SI_copy := (Defl6x_2np.SI_copy ds).
Local Abbreviation SI_adler := (Defl6x_2np.SI_adler ds).
Local Abbreviation SI_flush0 := (Defl6x_2np.SI_flush0 ds).
Local Abbreviation SI_s := (Defl6x_2np.SI_s ds).
Local Abbreviation fp_pre6 := (Defl6x_2np.fp_pre6 ds).
Local Abbreviation fp_pre_HI := (Defl6x_2np.fp_pre_HI ds).
Local Abbreviation call_crc_pbop := (Defl6x_2np.call_crc_pbop ROM mem S p zp ds flush ra sp HF).
Local Abbreviation gz_str_byte := (Defl6x_2np.gz_str_byte ROM mem S p zp ds sp).


Local Abbreviation NM_CLOB := Defl6x_2np.NM_CLOB.

Local Ltac gx2sc :=
  first [ reflexivity | lia
        | rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm; lia
        | rewrite ?Z.shiftr_div_pow2 by lia; rewrite Defl6x_1p.land255_mod; reflexivity
        | match goal with |- ?g => fail 100 "SIDE" g end ].
Local Ltac gx2scd := first [ reflexivity | lia | dsred; lia | dsred; reflexivity | gx2sc ].

(* ===== the inlined flush_pending (+0xbc0 .. +0xc48) ===== *)

(** +0xbc0: s2 := strm->state, _tr_flush_bits(s2) (ra := +0xbcc) *)
Lemma cfa_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS regs -> getr regs 10 = zw strm ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xb68)) : word) m s6p_rom)
                       (mkst R ((waddr! AddrP.f__tr_flush_bits) : word) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS R /\ getr R 10 = zw S /\ getr R 18 = zw S /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0xb74)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 18]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m X HDI HRG P10. open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_state) Z56.
  runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 35%nat)] 20%nat
    (@nil bool) [RVal (EVar 32)] NoBounds (@nil Z).
  all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
  split; [(reg1 HR Hfr)|]. split; [(reg1 HR Hfr)|]. split; [(reg1 HR Hfr)|].
  (fr_weak Hfr).
Qed.

(** +0xbcc (s2 = state): a0 := strm, len := MIN(pending, avail_out) in s5; len = 0 -> +0xb40; else
    memcpy(next_out, pending_out, len) (ra := +0xbfc, s3 := len zero-extended) *)
Lemma cfc_blk : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS regs -> getr regs 18 = zw S ->
  0 <= ds_pending X < 2 ^ 31 -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 -> 0 <= ds_pending_out X <= PBL ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xb74)) : word) m s6p_rom)
                       (mkst R (fpa_pc X ((waddr! (AddrP.f_deflate + 0xae8)) : word) ((waddr! AddrP.f_memcpy) : word)) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS R /\ getr R 18 = zw S
    /\ (fp_len X = 0 -> getr R 10 = zw strm)
    /\ (fp_len X <> 0 ->
        getr R 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) /\ getr R 11 = zw (PB + ds_pending_out X)
        /\ getr R 12 = zw (fp_len X) /\ getr R 19 = zw (fp_len X)
        /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0xb9c)) : word))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 19; 21]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  (*                   , zlib 1.4 (plain listing deflate+0x57c ..): the shape of Defl6x_2np.nfc_blk at 1.4 (`bltu s3,a1` on
     pending < avail_out, avail_out by lwu, the length in s3 / a2 only) *)
  intros regs m1 m X HDI HRG P18 Hpd Hav Hpo. open_di HDI. open_hregs HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  sc_cell Hsc ds6p_pending C40. sc_cell Hsc ds6p_pending_out C32.
  zs_cell Zs (@zsl_avail_out) Z32. zs_cell Zs (@zsl_next_out) Z24.
  destruct (fp_len_eq X ltac:(lia) ltac:(lia)) as (Efl & Hfl1 & Hfl2).
  unfold fpa_pc.
  Local Ltac cfc_fin R Hms HRG HR Hfr :=
    exists R; split; [exact Hms|]; split; [hregs_via HRG Hfr|];
    split; [reg1 HR Hfr|];
    split; [first [intros Hc; exfalso; lia | intros _; reg1 HR Hfr]|];
    split; [first [intros Hc; exfalso; lia | intros _; repeat split; reg1 HR Hfr] | fr_weak Hfr].
  destruct (Z.ltb_spec (ds_pending X) (cs_avail_out (ds_strm X))) as [Hlt|Hge].
  - assert (EM : fp_len X = ds_pending X) by (rewrite Efl; destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia).
    rewrite EM in *.
    destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
    + runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 32%nat)] 30%nat
        [true; true] [RVal (EVar 36); RVal (EVar 37)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32)]
        [ds_pending X; cs_avail_out (ds_strm X)].
      cfc_fin R Hms HRG HR Hfr.
    + runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 32%nat)] 30%nat
        [true; false] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [ds_pending X; cs_avail_out (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X].
      cfc_fin R Hms HRG HR Hfr.
  - assert (EM : fp_len X = cs_avail_out (ds_strm X)) by (rewrite Efl; destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia).
    rewrite EM in *.
    destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz].
    + runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 32%nat)] 30%nat
        [false; true] [RVal (EVar 36); RVal (EVar 37)] [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32)]
        [ds_pending X; cs_avail_out (ds_strm X)].
      cfc_fin R Hms HRG HR Hfr.
    + runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 32%nat)] 30%nat
        [false; false] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [ds_pending X; cs_avail_out (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X].
      cfc_fin R Hms HRG HR Hfr.
Qed.

(** +0xb9c (back from memcpy; s2 = state, s3 = len): next_out / avail_out / total_out / pending_out / pending,
    pending_out := pending_buf when pending is left 0, a0 := strm, +0xae8 (1.4 read order as Defl6x_2np.nfd_blk) *)
Lemma cfd_blk : forall regs m1 M0 X len,
  DI m1 M0 X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS regs -> getr regs 18 = zw S -> getr regs 19 = zw len ->
  0 < len <= ds_pending X -> ds_pending X < 2 ^ 31 -> len <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  0 <= ds_pending_out X -> ds_pending_out X + len <= PBL -> 0 <= cs_total_out (ds_strm X) < 2 ^ 64 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xb9c)) : word) M0 s6p_rom)
                       (mkst R ((waddr! (AddrP.f_deflate + 0xae8)) : word) (fp_tower S p zp M0 X len) s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS R /\ getr R 10 = zw strm
    /\ (forall r : reg, reg_in r [10; 11; 12; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 M0 X len HDI HRG Q18 Q19 Hlen Hpd Hav Hpo0 Hpo1 Htot. open_di HDI. open_hregs HRG.
  pose proof (wf_lbs _ HWF) as Wlbs.
  sc_cell Hsc ds6p_pending C40. sc_cell Hsc ds6p_pending_out C32. sc_cell Hsc ds6p_pending_buf C16.
  zs_cell Zs (@zsl_avail_out) Z32. zs_cell Zs (@zsl_next_out) Z24. zs_cell Zs (@zsl_total_out) Z40.
  apartF 1%nat 6%nat A16.
  unfold fp_tower.
  Local Ltac cfd_fin R Hms HRG HR Hfr :=
    rewrite ?le_bytes_sx32 in Hms;
    exists R; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; split; [reg1 HR Hfr | fr_weak Hfr].
  destruct (Z.eqb_spec (ds_pending X - len) 0) as [Hz|Hnz].
  - runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 32%nat); (19, EVar 36%nat)] 30%nat [false]
      [RVal (EVar 38); RVal (EVar 37); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 31); (42%nat, 2 ^ 63)]
      [len; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X; cs_avail_out (ds_strm X); cs_total_out (ds_strm X); ds_pending X; PB].
    clear_aparts. cfd_fin R Hms HRG HR Hfr.
  - runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (18, EVar 32%nat); (19, EVar 36%nat)] 30%nat [true]
      [RVal (EVar 38); RVal (EVar 37); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 31); (42%nat, 2 ^ 63)]
      [len; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X; cs_avail_out (ds_strm X); cs_total_out (ds_strm X); ds_pending X; PB].
    clear_aparts. cfd_fin R Hms HRG HR Hfr.
Qed.

(** the inlined flush_pending from +0xbc0 to +0xb40, against the model's flush_pending (Defl6_4p.call_fpn's proof) *)
Lemma cm_flushp : forall regs m1 m X,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> fp_pre6 X ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xb68)) : word) m s6p_rom)
                       (mkst R ((waddr! (AddrP.f_deflate + 0xae8)) : word) M s6p_rom)
    /\ DI m1 M (flush_pending X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS R /\ getr R 10 = zw strm
    /\ (forall r : reg, reg_in r NM_CLOB = false -> getr R r = getr regs r).
Proof using HP HWF MEMCPY TFBITS.
  intros regs m1 m X HDI HRG P10 (HBI & Hp1 & Hp31 & Hpo0 & Hpo1 & Hav & Htot).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN). unfold DEFL_K6p in Hsp.
  pose proof (wf_lbs _ HWF) as Wlbs.
  destruct (cfa_blk regs m1 m X HDI HRG P10) as (R1 & Hms1 & HRG1 & A10 & A18 & A1 & Hfr1).
  destruct (call_bits _ _ _ _ _ _ _ _ _ _ _ TFBITS HH R1 m1 m X ((waddr! (AddrP.f_deflate + 0xb74)) : word) HDI
              ltac:(apply ret_ok_even; reflexivity) HBI ltac:(lia) A10 A1) as (R2 & M2 & Hms2 & HDI2 & Hfr2 & Hag2).
  set (X1 := tr_flush_bits X) in *.
  assert (HRG2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS R2) by (hregs_via HRG1 Hfr2).
  assert (B18 : getr R2 18 = zw S) by (rewrite (Hfr2 18%bv eq_refl); exact A18).
  pose proof (fp_len_eq X1 ltac:(lia) ltac:(lia)) as (_ & Hfl1 & Hfl2).
  destruct (cfc_blk R2 m1 M2 X1 HDI2 HRG2 B18 ltac:(lia) ltac:(lia) ltac:(lia))
    as (R3 & Hms3 & HRG3 & C18 & Hz3 & Hnz3 & Hfr3).
  rewrite DeflM.flush_pending_eq. cbv zeta. fold X1. unfold fpa_pc in Hms3.
  destruct (fp_len X1 =? 0) eqn:Efl.
  - apply Z.eqb_eq in Efl.
    exists R3, M2. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    split; [exact HDI2|]. split; [exact HRG3|]. split; [exact (Hz3 Efl)|].
    intros r Hr. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
  - apply Z.eqb_neq in Efl. destruct (Hnz3 Efl) as (B10 & B11 & B12 & B19 & B1).
    remember (Z.to_nat (fp_len X1)) as n eqn:En. assert (EL : fp_len X1 = Z.of_nat n) by lia. rewrite EL in *.
    destruct (call_mc _ _ _ _ _ _ _ _ _ _ _ MEMCPY HH R3 m1 M2 X1 n ((waddr! (AddrP.f_deflate + 0xb9c)) : word) HDI2
                ltac:(apply ret_ok_even; reflexivity) ltac:(lia) ltac:(lia) ltac:(lia) B1 B10 B11 B12) as (R4 & Hms4 & D10 & Hfr4).
    set (M3 := wbytes M2 _ _) in Hms4.
    assert (HDI3 : DI M3 M3 X1).
    { subst M3. apply (DI_out_self _ _ _ _ _ _ _ _ _ _ _ HH m1 M2 X1 _ HDI2). rewrite fbytes_length. lia. }
    assert (HRG4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS R4) by (hregs_via HRG3 Hfr4).
    destruct (cfd_blk R4 M3 M3 X1 (Z.of_nat n) HDI3 HRG4 ltac:(rewrite (Hfr4 18%bv eq_refl); exact C18)
                ltac:(rewrite (Hfr4 19%bv eq_refl); exact B19)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (R5 & Hms5 & HRG5 & E10 & Hfr5).
    assert (HDI5 : DI m1 (fp_tower S p zp M3 X1 (Z.of_nat n)) (fp_tail X1 (Z.of_nat n))).
    { pose proof (fp_finish _ _ _ _ _ _ _ _ _ _ _ HH m1 M2 X1 n (cs_total_out (ds_strm X1) + Z.of_nat n) HDI2
                    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(reflexivity)) as HD6.
      cbv zeta in HD6. subst M3. unfold fp_tower. cbv zeta. exact HD6. }
    exists R5, (fp_tower S p zp M3 X1 (Z.of_nat n)).
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|];
            eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [exact HDI5|]. split; [exact HRG5|]. split; [exact E10|].
    intros r Hr. frx Hfr5. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
Qed.

(* ===== HCRC_STATE's blocks ===== *)

(** the record's comment pointer cell (at 56) in DI's current memory *)
Local Ltac gz_ptr_cell GC GA HDI m1 m X CP which :=
  let G0 := fresh "G0" in let G1 := fresh "G1" in let G8 := fresh "G8" in let AG := fresh "AG" in
  pose proof GC as (G0 & G1 & G8 & _);
  pose proof GA as (AG & _);
  lazymatch which with
  | 40 => pose proof GC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CP & _)
  | 56 => pose proof GC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CP & _)
  end;
  apply (gzx_cell_m m1 m X) in CP; [| exact HDI | eapply (gzx_cell_ap _ _ _ _ _ which 8); [exact GA | rcin | lia] | lia | cbn; lia].

(** the record's hcrc cell in DI's current memory, with its unsigned value named *)
Local Ltac hcrc_cell GC GA HDI m1 m X h Chc hc32 Ehc32 Rhc32 :=
  let G0 := fresh "G0" in let G1 := fresh "G1" in let G8 := fresh "G8" in let Rhc := fresh "Rhc" in
  let AG := fresh "AG" in
  pose proof GC as (G0 & G1 & G8 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Chc & Rhc & _);
  pose proof GA as (AG & _);
  apply (gzx_cell_m m1 m X) in Chc; [| exact HDI | eapply (gzx_cell_ap _ _ _ _ _ 68 4); [exact GA | rcin | lia] | lia | cbn; lia];
  pose proof (Z.mod_pos_bound (gzh_hcrc h) (2 ^ 32) ltac:(lia)) as Rhc32;
  remember (gzh_hcrc h mod 2 ^ 32) as hc32 eqn:Ehc32.

(** +0xb2c: no comment -> status := HCRC_STATE, +0xc88; else a2 := pending (beg), the loop head +0xb84 *)
Definition cm_entry_pc (h : gz_header) : word :=
  match gzh_comment h with None => ((waddr! (AddrP.f_deflate + 0xc28)) : word) | Some _ => ((waddr! (AddrP.f_deflate + 0xb2c)) : word) end.

Lemma cm_entryp : forall regs m1 m X G E N C h,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS regs -> ds_gzhead X = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  0 <= ds_pending X < 2 ^ 62 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xad4)) : word) m s6p_rom) (mkst R (cm_entry_pc h) M s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS R
    /\ (gzh_comment h = None -> DI m1 M (set_status X HCRC_STATE))
    /\ (gzh_comment h <> None -> M = m /\ getr R 12 = zw (ds_pending X))
    /\ (forall r : reg, reg_in r [11; 12]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m X G E N C h HDI HRG EG GC GA Hp.
  gz_ptr_cell GC GA HDI m1 m X CN 56.
  pose proof GC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RN & _ & _ & _ & _ & SN).
  pose proof (Defl6x_1p.gzx_str_nz _ _ _ SN ltac:(lia)) as NZN.
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6p_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth DPImg.psegs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  sc_cell Hsc ds6p_pending C40.
  unfold cm_entry_pc. destruct (gzh_comment h) as [l|] eqn:EN.
  - apply Z.ltb_lt in NZN.
    runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat)] 100%nat
      [false] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38)]
      [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 64); (38%nat, 2 ^ 62)] [G; C; ds_pending X].
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros Hc; discriminate Hc|]. split; [intros _; split; [reflexivity | (reg1 HR Hfr)]|].
    (fr_weak Hfr).
  - apply Z.ltb_ge in NZN. replace C with 0 in * by lia.
    runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat)] 100%nat
      [true] [RVal (EVar 36); RVal (ELit 0)] [(36%nat, 2 ^ 64 - 79)] [G].
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros _; eapply DI_st_status; [exact HDI | reflexivity]|].
    split; [intros Hc; exfalso; exact (Hc eq_refl)|]. (fr_weak Hfr).
Qed.

(** +0xb84, the loop head (a2 = beg, a0 = strm): pending <> pending_buf_size -> the byte copy at +0xb54 (a1 = gzhead,
    a3 = pending); else HCRC_UPDATE(beg)'s crc32 call (ra := +0xbb4) or straight to the inlined flush at +0xbc0 *)
Definition cm_head_pc (h : gz_header) (Y : deflate_state) (beg : Z) : word :=
  if ds_pending Y =? ds_pending_buf_size Y then
    (if negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y) then ((waddr! AddrP.f_crc32_z) : word)
     else ((waddr! (AddrP.f_deflate + 0xb68)) : word))
  else ((waddr! (AddrP.f_deflate + 0xafc)) : word).

Lemma cm_headp : forall regs m1 m Y beg G E N C h,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS regs -> getr regs 12 = zw beg -> getr regs 10 = zw strm ->
  ds_gzhead Y = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  0 <= beg <= ds_pending Y -> ds_pending Y < 2 ^ 31 -> 0 <= ds_pending_buf_size Y < 2 ^ 31 ->
  0 <= cs_adler (ds_strm Y) < 2 ^ 64 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xb2c)) : word) m s6p_rom) (mkst R (cm_head_pc h Y beg) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS R
    /\ (ds_pending Y <> ds_pending_buf_size Y ->
        getr R 11 = zw G /\ getr R 12 = zw beg /\ getr R 13 = zw (ds_pending Y) /\ getr R 10 = zw strm)
    /\ (ds_pending Y = ds_pending_buf_size Y -> negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y) = true ->
        getr R 1 = ((waddr! (AddrP.f_deflate + 0xb5c)) : word) /\ getr R 10 = zw (cs_adler (ds_strm Y))
        /\ getr R 11 = zw (PB + beg) /\ getr R 12 = zw (ds_pending Y - beg))
    /\ (ds_pending Y = ds_pending_buf_size Y -> negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y) = false ->
        getr R 10 = zw strm)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m Y beg G E N C h HDI HRG P12 P10 EG GC GA Hb Hp Hpb Had.
  hcrc_cell GC GA HDI m1 m Y h Chc hc32 Ehc32 Rhc32.
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6p_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth DPImg.psegs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  sc_cell Hsc ds6p_pending C40. pose proof (fields_nth DPImg.psegs m S _ _ 3 24 8%nat _ Hsc eq_refl eq_refl) as C24.
  sc_cell Hsc ds6p_pending_buf C16. zs_cell Zs (@zsl_adler) Z96.
  unfold cm_head_pc. destruct (Z.eqb_spec (ds_pending Y) (ds_pending_buf_size Y)) as [Eq|Ne].
  2: { runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (12, EVar 39%nat); (10, EVar 35%nat)] 100%nat
         [true] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38)]
         [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 31)]
         [ds_pending_buf_size Y; ds_pending Y; G; beg].
       all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
       clear_aparts.
       eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
       split; [intros _; repeat split; (reg1 HR Hfr)|].
       split; [intros Hc; lia|]. split; [intros Hc; lia|]. (fr_weak Hfr). }
  destruct (Z.eqb_spec (gzh_hcrc h) 0) as [H0|H0]; cbn [negb andb].
  - assert (E0 : hc32 = 0) by (rewrite Ehc32, H0; reflexivity). rewrite E0 in Chc.
    runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (12, EVar 39%nat); (10, EVar 35%nat)] 100%nat
      [false; true] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (ELit 0)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 31)]
      [ds_pending_buf_size Y; ds_pending Y; G; beg].
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros Hc; lia|]. split; [intros _ Hc; discriminate Hc|].
    split; [intros _ _; (reg1 HR Hfr)|]. (fr_weak Hfr).
  - assert (E0 : hc32 <> 0) by (rewrite Ehc32; intros Hc; apply H0; Z.div_mod_to_equations; lia).
    assert (Hsz : szwrap 32 hc32 mod 2 ^ 64 <> 0)
      by (unfold szwrap; change (32 - 1) with 31; clear - Rhc32 E0; Z.div_mod_to_equations; lia).
    destruct (Z.ltb_spec beg (ds_pending Y)) as [Lb|Lb].
    + runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (12, EVar 39%nat); (10, EVar 35%nat)] 100%nat
        [false; false; false]
        [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 31); (40%nat, 2 ^ 32); (41%nat, 2 ^ 63);
         (42%nat, 2 ^ 64)]
        [ds_pending_buf_size Y; ds_pending Y; G; beg; hc32; PB; cs_adler (ds_strm Y)].
      all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      clear_aparts.
      eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros Hc; lia|]. split; [intros _ _; repeat split; (reg1 HR Hfr)|].
      split; [intros _ Hc; discriminate Hc|]. (fr_weak Hfr).
    + runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (12, EVar 39%nat); (10, EVar 35%nat)] 100%nat
        [false; false; true] [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 40)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 64 - 79); (39%nat, 2 ^ 31); (40%nat, 2 ^ 32)]
        [ds_pending_buf_size Y; ds_pending Y; G; beg; hc32].
      all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      clear_aparts.
      eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros Hc; lia|]. split; [intros _ Hc; discriminate Hc|].
      split; [intros _ _; (reg1 HR Hfr)|]. (fr_weak Hfr).
Qed.

(** +0xbb4 (back from the crc32 call with a0 = the crc): adler := a0, a0 := strm, the inlined flush at +0xbc0 *)
Lemma cm_crcretp : forall regs m1 m Y v,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS regs -> getr regs 10 = zw v -> 0 <= v < 2 ^ 64 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xb5c)) : word) m s6p_rom)
                       (mkst R ((waddr! (AddrP.f_deflate + 0xb68)) : word) M s6p_rom)
    /\ DI m1 M (set_strm Y (cset_adler (ds_strm Y) v)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS R /\ getr R 10 = zw strm
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m Y v HDI HRG P10 Hv.
  open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_adler) Z96. apartF 1%nat 6%nat A16.
  runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 36%nat)] 100%nat
    (@nil bool) NoReads [(36%nat, 2 ^ 64)] [v].
  all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _, _. split; [exact Hms|].
  split; [eapply DI_st_adler; [exact HDI | reflexivity | exact Hv]|].
  split; [(hregs_via HRG Hfr)|].
  split; [(reg1 HR Hfr)|]. (fr_weak Hfr).
Qed.

(** +0xb40 (after the flush): pending output left -> +0xdf8; else the byte copy at +0xb54 with a1 := gzhead,
    a2 := 0 (beg), a3 := 0 *)
Lemma cm_fretp : forall regs m1 m Y G,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS regs -> ds_gzhead Y = G -> 0 < G < 2 ^ 64 - 79 -> 0 <= ds_pending Y < 2 ^ 62 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xae8)) : word) m s6p_rom)
                       (mkst R (pend_pc Y ((waddr! (AddrP.f_deflate + 0xafc)) : word)) m s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS R /\ (ds_pending Y = 0 -> getr R 11 = zw G /\ getr R 12 = zw 0 /\ getr R 13 = zw 0)
    /\ (forall r : reg, reg_in r [11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m Y G HDI HRG EG HG Hp.
  open_di HDI. open_hregs HRG.
  sc_cell Hsc ds6p_pending C40.
  pose proof (fields_nth DPImg.psegs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  unfold pend_pc. destruct (Z.eqb_spec (ds_pending Y) 0) as [Hz|Hz].
  - rewrite Hz in C40.
    runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat)] 100%nat
      [false] [RVal (ELit 0); RVal (EVar 36)] [(36%nat, 2 ^ 64 - 79)] [G].
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros _; repeat split; (reg1 HR Hfr)|]. (fr_weak Hfr).
  - runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat)] 100%nat
      [true] [RVal (EVar 36)] [(36%nat, 2 ^ 62)] [ds_pending Y].
    all: match goal with |- exists _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    eexists _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros Hc; lia|]. (fr_weak Hfr).
Qed.

(** +0xb54, the byte copy (a1 = gzhead, a2 = beg, a3 = pending): gzindex++, put_byte(comment[gzindex]); a NUL ends the
    loop at +0xc4c, else back to the head +0xb84 *)
Definition cm_copy_pc (l : list Z) (Y : deflate_state) : word :=
  if buf_get l (ds_gzindex Y) =? 0 then ((waddr! (AddrP.f_deflate + 0xbec)) : word)
  else ((waddr! (AddrP.f_deflate + 0xb2c)) : word).

Lemma cm_copyp : forall regs m1 m Y beg G E N C h l,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS regs -> getr regs 11 = zw G -> getr regs 12 = zw beg -> getr regs 13 = zw (ds_pending Y) ->
  ds_gzhead Y = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h -> gzh_comment h = Some l ->
  0 <= ds_gzindex Y <= Z.of_nat (Defl6x_1p.nul_len l) -> 0 <= ds_pending Y -> ds_pending Y + 1 <= PBL ->
  0 <= beg < 2 ^ 31 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xafc)) : word) m s6p_rom) (mkst R (cm_copy_pc l Y) M s6p_rom)
    /\ DI m1 M (put_byte (set_gzindex Y (ds_gzindex Y + 1)) (buf_get l (ds_gzindex Y)))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS R /\ getr R 12 = zw beg
    /\ (forall r : reg, reg_in r [11; 13; 14; 15; 16]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m Y beg G E N C h l HDI HRG P11 P12 P13 EG GC GA EN Hgz Hp0 Hp1 Hb.
  gz_ptr_cell GC GA HDI m1 m Y CN 56.
  pose proof GC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RN & _ & _ & _ & _ & SN).
  pose proof GA as (_ & _ & _ & AN). rewrite EN in SN.
  destruct (gz_str_byte m1 m Y C l (ds_gzindex Y) HDI SN (AN l EN) Hgz) as (Cb & Rb & N0 & N1).
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6p_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  pose proof (gzx_apart3 C (Z.of_nat (Defl6x_1p.nul_len l) + 1) (AN l EN) ltac:(lia) ltac:(lia))
    as (ANS & ANP & ANZ). unfold ds6p_SIZE, zsl_SIZE in ANS, ANZ.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth DPImg.psegs m S _ _ 8 64 8%nat _ Hsc eq_refl eq_refl) as C64.
  sc_cell Hsc ds6p_pending C40. sc_cell Hsc ds6p_pending_buf C16.
  apartF 1%nat 5%nat A15.
  unfold cm_copy_pc. destruct (Z.eqb_spec (buf_get l (ds_gzindex Y)) 0) as [Z0|Z0].
  - runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (11, EVar 36%nat); (12, EVar 37%nat);
          (13, EVar 38%nat)] 200%nat
      [true]
      [RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 31); (38%nat, 2 ^ 62); (39%nat, 2 ^ 64 - 1); (40%nat, 2 ^ 64); (41%nat, 2 ^ 63);
       (42%nat, 2 ^ 8)]
      [G; beg; ds_pending Y; ds_gzindex Y; C; PB; buf_get l (ds_gzindex Y)].
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|].
    split; [eapply DI_put_byte; [eapply DI_st_gzindex; [exact HDI | reflexivity] | gx2scd | gx2scd | gx2scd | gx2scd | gx2scd]|].
    split; [(hregs_via HRG Hfr)|]. split; [(reg1 HR Hfr)|]. (fr_weak Hfr).
  - runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (11, EVar 36%nat); (12, EVar 37%nat);
          (13, EVar 38%nat)] 200%nat
      [false]
      [RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42)]
      [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 31); (38%nat, 2 ^ 62); (39%nat, 2 ^ 64 - 1); (40%nat, 2 ^ 64); (41%nat, 2 ^ 63);
       (42%nat, 2 ^ 8)]
      [G; beg; ds_pending Y; ds_gzindex Y; C; PB; buf_get l (ds_gzindex Y)].
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|].
    split; [eapply DI_put_byte; [eapply DI_st_gzindex; [exact HDI | reflexivity] | gx2scd | gx2scd | gx2scd | gx2scd | gx2scd]|].
    split; [(hregs_via HRG Hfr)|]. split; [(reg1 HR Hfr)|]. (fr_weak Hfr).
Qed.

(** +0xc4c, the loop's end (a2 = beg, a0 = strm): HCRC_UPDATE(beg)'s crc32 call (ra := +0xc74); else status := HCRC_STATE, +0xc88 *)
Definition cm_end_pc (h : gz_header) (Y : deflate_state) (beg : Z) : word :=
  if negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y) then ((waddr! AddrP.f_crc32_z) : word)
  else ((waddr! (AddrP.f_deflate + 0xc28)) : word).

Lemma cm_endp : forall regs m1 m Y beg G E N C h,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS regs -> getr regs 12 = zw beg -> getr regs 10 = zw strm ->
  ds_gzhead Y = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h ->
  0 <= beg <= ds_pending Y -> ds_pending Y < 2 ^ 31 -> 0 <= cs_adler (ds_strm Y) < 2 ^ 64 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xbec)) : word) m s6p_rom) (mkst R (cm_end_pc h Y beg) M s6p_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS R
    /\ (negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y) = false ->
        DI m1 M (set_status Y HCRC_STATE) /\ getr R 10 = zw strm)
    /\ (negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y) = true ->
        M = m /\ getr R 1 = ((waddr! (AddrP.f_deflate + 0xc14)) : word) /\ getr R 10 = zw (cs_adler (ds_strm Y))
        /\ getr R 11 = zw (PB + beg) /\ getr R 12 = zw (ds_pending Y - beg))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HP HWF.
  intros regs m1 m Y beg G E N C h HDI HRG P12 P10 EG GC GA Hb Hp Had.
  hcrc_cell GC GA HDI m1 m Y h Chc hc32 Ehc32 Rhc32.
  pose proof (wf_lbs _ HWF) as Wlbs0.
  pose proof (gzx_apart_hull _ _ _ _ _ GA) as (AGS & AGZ & AGP9). unfold ds6p_SIZE, zsl_SIZE in AGS, AGZ.
  try (pose proof (AGP9 ltac:(lia)) as AGP). clear AGP9.
  open_di HDI. open_hregs HRG.
  pose proof (fields_nth DPImg.psegs m S _ _ 7 56 8%nat _ Hsc eq_refl eq_refl) as C56. rewrite EG in C56.
  sc_cell Hsc ds6p_pending C40. sc_cell Hsc ds6p_pending_buf C16. zs_cell Zs (@zsl_adler) Z96.
  apartF 1%nat 6%nat A16.
  unfold cm_end_pc. destruct (Z.eqb_spec (gzh_hcrc h) 0) as [H0|H0]; cbn [negb andb].
  - assert (E0 : hc32 = 0) by (rewrite Ehc32, H0; reflexivity). rewrite E0 in Chc.
    runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (12, EVar 37%nat); (10, EVar 35%nat)] 100%nat
      [true] [RVal (EVar 36); RVal (ELit 0)] [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 31)] [G; beg].
    all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
    clear_aparts.
    eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
    split; [intros _; split; [eapply DI_st_status; [exact HDI | reflexivity]
                             | (reg1 HR Hfr)]|].
    split; [intros Hc; discriminate Hc|]. (fr_weak Hfr).
  - assert (E0 : hc32 <> 0) by (rewrite Ehc32; intros Hc; apply H0; Z.div_mod_to_equations; lia).
    assert (Hsz : szwrap 32 hc32 mod 2 ^ 64 <> 0)
      by (unfold szwrap; change (32 - 1) with 31; clear - Rhc32 E0; Z.div_mod_to_equations; lia).
    destruct (Z.ltb_spec beg (ds_pending Y)) as [Lb|Lb].
    + runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (12, EVar 37%nat); (10, EVar 35%nat)] 100%nat
        [false; false]
        [RVal (EVar 36); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41)]
        [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 31); (38%nat, 2 ^ 32); (39%nat, 2 ^ 31); (40%nat, 2 ^ 63); (41%nat, 2 ^ 64)]
        [G; beg; hc32; ds_pending Y; PB; cs_adler (ds_strm Y)].
      all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      clear_aparts.
      eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros Hc; discriminate Hc|].
      split; [intros _; split; [reflexivity|]; repeat split; (reg1 HR Hfr)|]. (fr_weak Hfr).
    + runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (12, EVar 37%nat); (10, EVar 35%nat)] 100%nat
        [false; true] [RVal (EVar 36); RVal (EVar 38); RVal (EVar 39)]
        [(36%nat, 2 ^ 64 - 79); (37%nat, 2 ^ 31); (38%nat, 2 ^ 32); (39%nat, 2 ^ 31)]
        [G; beg; hc32; ds_pending Y].
      all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
      clear_aparts.
      eexists _, _. split; [exact Hms|]. split; [(hregs_via HRG Hfr)|].
      split; [intros _; split; [eapply DI_st_status; [exact HDI | reflexivity]
                               | (reg1 HR Hfr)]|].
      split; [intros Hc; discriminate Hc|]. (fr_weak Hfr).
Qed.

(** +0xc74 (back from the crc32 call with a0 = the crc): adler := a0, a0 := strm, status := HCRC_STATE, +0xc88 *)
Lemma cm_end2p : forall regs m1 m Y v,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS regs -> getr regs 10 = zw v -> 0 <= v < 2 ^ 64 ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xc14)) : word) m s6p_rom)
                       (mkst R ((waddr! (AddrP.f_deflate + 0xc28)) : word) M s6p_rom)
    /\ DI m1 M (set_status (set_strm Y (cset_adler (ds_strm Y) v)) HCRC_STATE) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS R
    /\ getr R 10 = zw strm
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof using HH HP.
  intros regs m1 m Y v HDI HRG P10 Hv.
  open_di HDI. open_hregs HRG.
  zs_cell Zs (@zsl_adler) Z96. apartF 1%nat 6%nat A16.
  runn [(8, EVar 32%nat); (2, EVar 33%nat); (9, EVar 35%nat); (22, EVar 34%nat); (10, EVar 36%nat)] 100%nat
    (@nil bool) NoReads [(36%nat, 2 ^ 64)] [v].
  all: match goal with |- exists _ _, _ => idtac | |- ?g => fail 100 "SIDE GOAL" g end.
  clear_aparts.
  eexists _, _. split; [exact Hms|].
  split; [eapply DI_st_status; [eapply DI_st_adler; [exact HDI | reflexivity | exact Hv] | reflexivity]|].
  split; [(hregs_via HRG Hfr)|]. split; [(reg1 HR Hfr)|]. (fr_weak Hfr).
Qed.

(* ===== the COMMENT loop from its head +0xb84 ===== *)

Definition cstr_res_pc (r : (deflate_state * Z) + deflate_state) : word :=
  match r with inl _ => ((waddr! (AddrP.f_deflate + 0xbec)) : word) | inr _ => ((waddr! (AddrP.f_deflate + 0xd98)) : word) end.

Lemma cm_loopp : forall n regs m1 m Y beg G E N C h l,
  DI m1 m Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS regs -> getr regs 12 = zw beg -> getr regs 10 = zw strm ->
  ds_gzhead Y = G -> Defl6x_1p.gzx_cells m1 G E N C h -> gzx_apart G E N C h -> gzh_comment h = Some l ->
  SI Y beg -> PBL < 2 ^ 31 -> 0 < PB ->
  0 <= ds_gzindex Y <= Z.of_nat (Defl6x_1p.nul_len l) -> Z.of_nat (Defl6x_1p.nul_len l) - ds_gzindex Y < Z.of_nat n ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xb2c)) : word) m s6p_rom)
                       (mkst R (cstr_res_pc (str_loopm n h l Y beg)) M s6p_rom)
    /\ DI m1 M (str_res_st (str_loopm n h l Y beg))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS R
    /\ match str_loopm n h l Y beg with
       | inl (s1, beg1) => getr R 12 = zw beg1 /\ getr R 10 = zw strm /\ SI s1 beg1 /\ ds_gzhead s1 = G
       | inr _ => True
       end
    /\ (forall r : reg, reg_in r NM_CLOB = false -> getr R r = getr regs r).
Proof using HP HWF MEMCPY TFBITS.
  induction n as [|n IH]; intros regs m1 m Y beg G E N C h l HDI HRG P12 P10 EG GC GA EN HSI HPL UPB Hgz Hfu.
  { cbn in Hfu. lia. }
  pose proof GC as (G0 & G1 & _).
  (* the copy and what follows it, from +0xb54 *)
  assert (CP : forall regs' m' Y' beg', DI m1 m' Y' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS regs' -> getr regs' 11 = zw G -> getr regs' 12 = zw beg' ->
                 getr regs' 13 = zw (ds_pending Y') -> getr regs' 10 = zw strm -> ds_gzhead Y' = G -> SI Y' beg' ->
                 ds_pending Y' < PBL -> 0 <= ds_gzindex Y' <= Z.of_nat (Defl6x_1p.nul_len l) ->
                 Z.of_nat (Defl6x_1p.nul_len l) - ds_gzindex Y' < Z.of_nat (Datatypes.S n) ->
                 let r := (let val := buf_get l (ds_gzindex Y') in
                           let s2 := put_byte (set_gzindex Y' (ds_gzindex Y' + 1)) val in
                           if val =? 0 then inl (s2, beg') else str_loopm n h l s2 beg') in
                 exists R M,
                   msteps DPImg.psegs (mkst regs' ((waddr! (AddrP.f_deflate + 0xafc)) : word) m' s6p_rom)
                                      (mkst R (cstr_res_pc r) M s6p_rom)
                   /\ DI m1 M (str_res_st r) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS R
                   /\ match r with
                      | inl (s1, beg1) => getr R 12 = zw beg1 /\ getr R 10 = zw strm /\ SI s1 beg1 /\ ds_gzhead s1 = G
                      | inr _ => True
                      end
                   /\ (forall r0 : reg, reg_in r0 NM_CLOB = false -> getr R r0 = getr regs' r0)).
  { intros regs' m' Y' beg' HDI' HRG' Q11 Q12 Q13 Q10 EG' HSI' Hlt Hgz' Hfu' r.
    pose proof HSI' as (HY' & Hb' & Hp' & Hpbs' & Had' & Hby' & Hlen').
    destruct (cm_copyp regs' m1 m' Y' beg' G E N C h l HDI' HRG' Q11 Q12 Q13 EG' GC GA EN Hgz' ltac:(lia) ltac:(lia) ltac:(lia))
      as (R1 & M1 & Hms1 & HDI1 & HRG1 & A12 & Hfr1).
    assert (A10 : getr R1 10 = zw strm) by (rewrite (Hfr1 10%bv eq_refl); exact Q10).
    set (s2 := put_byte (set_gzindex Y' (ds_gzindex Y' + 1)) (buf_get l (ds_gzindex Y'))) in *.
    assert (SI2 : SI s2 beg') by (subst s2; apply SI_copy; [exact HSI' | lia]).
    assert (EG2 : ds_gzhead s2 = G) by (subst s2; rewrite DeflateSetters.gzhead_put_byte; dsred; exact EG').
    assert (Gz2 : ds_gzindex s2 = ds_gzindex Y' + 1) by (subst s2; unfold put_byte; dsred; reflexivity).
    unfold cm_copy_pc in Hms1. subst r. cbv zeta.
    destruct (Z.eqb_spec (buf_get l (ds_gzindex Y')) 0) as [Z0|Z0].
    - exists R1, M1. cbn [cstr_res_pc str_res_st]. split; [exact Hms1|]. split; [exact HDI1|]. split; [exact HRG1|].
      split; [split; [exact A12 | split; [exact A10 | split; [exact SI2 | exact EG2]]]|].
      intros r0 Hr. frx Hfr1. reflexivity.
    - pose proof (buf_nz_lt l (ds_gzindex Y') Hgz' Z0) as Hlt'.
      destruct (IH R1 m1 M1 s2 beg' G E N C h l HDI1 HRG1 A12 A10 EG2 GC GA EN SI2 HPL UPB ltac:(lia) ltac:(lia))
        as (R2 & M2 & Hms2 & HDI2 & HRG2 & Hpost & Hfr2).
      exists R2, M2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HDI2|]. split; [exact HRG2|].
      split; [exact Hpost|]. intros r0 Hr. frx Hfr2. frx Hfr1. reflexivity. }
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  change (str_loopm (Datatypes.S n) h l Y beg) with
    (let '(s1, beg1, stop) :=
       if ds_pending Y =? ds_pending_buf_size Y then
         let x := flush_pending (hcrc_update h Y beg) in
         if negb (ds_pending x =? 0) then (x, beg, true) else (x, 0, false)
       else (Y, beg, false) in
     if stop then inr s1
     else
       let val := buf_get l (ds_gzindex s1) in
       let s2 := put_byte (set_gzindex s1 (ds_gzindex s1 + 1)) val in
       if val =? 0 then inl (s2, beg1) else str_loopm n h l s2 beg1).
  destruct (cm_headp regs m1 m Y beg G E N C h HDI HRG P12 P10 EG GC GA Hb ltac:(lia) ltac:(lia) Had)
    as (R1 & Hms1 & HRG1 & Hne & Hcr & Hfl & Hfr1).
  unfold cm_head_pc in Hms1.
  destruct (Z.eqb_spec (ds_pending Y) (ds_pending_buf_size Y)) as [Eq|Ne].
  2: { destruct (Hne Ne) as (A11 & A12 & A13 & A10).
       cbv beta iota zeta.
       destruct (CP R1 m Y beg HDI HRG1 A11 A12 A13 A10 EG HSI ltac:(lia) Hgz ltac:(lia))
         as (R2 & M2 & Hms2 & HDI2 & HRG2 & Hpost & Hfr2).
       exists R2, M2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HDI2|]. split; [exact HRG2|].
       split; [exact Hpost|]. intros r0 Hr. frx Hfr2. frx Hfr1. reflexivity. }
  (* pending_buf full: HCRC_UPDATE(beg) and the inlined flush, back at +0xb40 *)
  assert (FL : exists R3 M3,
             msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xb2c)) : word) m s6p_rom)
                                (mkst R3 ((waddr! (AddrP.f_deflate + 0xae8)) : word) M3 s6p_rom)
             /\ DI m1 M3 (flush_pending (hcrc_update h Y beg)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS R3 /\ getr R3 10 = zw strm
             /\ SI (hcrc_update h Y beg) beg
             /\ ds_gzhead (hcrc_update h Y beg) = G /\ ds_gzindex (hcrc_update h Y beg) = ds_gzindex Y
             /\ (forall r0 : reg, reg_in r0 NM_CLOB = false -> getr R3 r0 = getr regs r0)).
  { unfold hcrc_update. destruct (negb (gzh_hcrc h =? 0) && (beg <? ds_pending Y)) eqn:Ec.
    - destruct (Hcr Eq eq_refl) as (A1 & A10 & A11 & A12).
      apply andb_prop in Ec as (_ & Ec2). apply Z.ltb_lt in Ec2.
      destruct (call_crc_pbop R1 m1 m Y beg _ HDI HRG1 A1 ltac:(apply ret_ok_even; reflexivity) UPB A10 A11 A12
                  ltac:(lia) ltac:(lia) Had Hby)
        as (R2 & M2 & Hms2 & HDI2 & HRG2 & B10 & Hfr2 & Rcr).
      destruct (cm_crcretp R2 m1 M2 Y _ HDI2 HRG2 B10 ltac:(lia)) as (R3 & M3 & Hms3 & HDI3 & HRG3 & C10 & Hfr3).
      assert (Ecp : set_strm Y (cset_adler (ds_strm Y) (cs_adler (ds_strm (crc_pending Y beg)))) = crc_pending Y beg).
      { unfold crc_pending. dsred. destruct (ds_strm Y). reflexivity. }
      rewrite Ecp in HDI3.
      assert (SIc : SI (crc_pending Y beg) beg) by (rewrite <- Ecp; apply SI_adler; [exact HSI | lia]).
      pose proof SIc as (HYc & Hbc & Hpc & _).
      destruct (cm_flushp R3 m1 M3 (crc_pending Y beg) HDI3 HRG3 C10 (fp_pre_HI _ HYc ltac:(lia) HPL))
        as (R4 & M4 & Hms4 & HDI4 & HRG4 & D10 & Hfr4).
      exists R4, M4.
      split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|];
              eapply msteps_trans; [exact Hms3 | exact Hms4]|].
      split; [exact HDI4|]. split; [exact HRG4|]. split; [exact D10|]. split; [exact SIc|].
      split; [unfold crc_pending; dsred; exact EG|]. split; [unfold crc_pending; dsred; reflexivity|].
      intros r0 Hr. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
    - pose proof (Hfl Eq eq_refl) as A10.
      destruct (cm_flushp R1 m1 m Y HDI HRG1 A10 (fp_pre_HI _ HY ltac:(lia) HPL))
        as (R4 & M4 & Hms4 & HDI4 & HRG4 & D10 & Hfr4).
      exists R4, M4. split; [eapply msteps_trans; [exact Hms1 | exact Hms4]|].
      split; [exact HDI4|]. split; [exact HRG4|]. split; [exact D10|]. split; [exact HSI|]. split; [exact EG|].
      split; [reflexivity|].
      intros r0 Hr. frx Hfr4. frx Hfr1. reflexivity. }
  destruct FL as (R3 & M3 & Hms3 & HDI3 & HRG3 & F10 & SIu & EGu & Gzu & Hfr3).
  set (u := hcrc_update h Y beg) in *.
  pose proof SIu as (HYu & Hbu & Hpu & _).
  pose proof (fp_counts u HYu ltac:(lia)) as (Fp & _).
  pose proof (fp_keeps u HYu) as (_ & _ & Kg & Kz).
  destruct (cm_fretp R3 m1 M3 (flush_pending u) G HDI3 HRG3 ltac:(rewrite Kg; exact EGu) ltac:(lia) ltac:(lia))
    as (R4 & Hms4 & HRG4 & Hz & Hfr4).
  assert (G10 : getr R4 10 = zw strm) by (rewrite (Hfr4 10%bv eq_refl); exact F10).
  unfold pend_pc in Hms4. cbv beta iota zeta.
  destruct (Z.eqb_spec (ds_pending (flush_pending u)) 0) as [Z0|Z0]; cbn [negb].
  - destruct (Hz Z0) as (A11 & A12 & A13).
    pose proof (SI_flush0 u beg SIu HPL Z0) as SIx.
    pose proof (wf_lbs _ HWF) as Wlbs0.
    destruct (CP R4 M3 (flush_pending u) 0 HDI3 HRG4 A11 A12 ltac:(rewrite Z0; exact A13) G10 ltac:(rewrite Kg; exact EGu) SIx
                ltac:(lia) ltac:(rewrite Kz, Gzu; exact Hgz) ltac:(rewrite Kz, Gzu; lia))
      as (R5 & M5 & Hms5 & HDI5 & HRG5 & Hpost & Hfr5).
    exists R5, M5. split; [eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [exact HDI5|]. split; [exact HRG5|]. split; [exact Hpost|].
    intros r0 Hr. frx Hfr5. frx Hfr4. frx Hfr3. reflexivity.
  - exists R4, M3. cbn [cstr_res_pc str_res_st].
    split; [eapply msteps_trans; [exact Hms3 | exact Hms4]|]. split; [exact HDI3|]. split; [exact HRG4|].
    split; [exact I|]. intros r0 Hr. frx Hfr4. frx Hfr3. reflexivity.
Qed.

(* ===== COMMENT_STATE whole, from its body +0xb2c ===== *)

(** COMMENT_STATE against [gzx_comment]: HCRC's body +0xc88 or, with output still pending after a flush, +0xdf8 *)
Lemma comment_blkp : forall regs m1 m X G E N C h,
  DI m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS regs -> getr regs 10 = zw strm -> ds_gzhead X = G -> Defl6x_1p.gzx_cells m1 G E N C h ->
  gzx_apart G E N C h -> SI X (ds_pending X) -> PBL < 2 ^ 31 -> 0 < PB ->
  (forall l, gzh_comment h = Some l -> 0 <= ds_gzindex X <= Z.of_nat (Defl6x_1p.nul_len l)) ->
  exists R M,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate + 0xad4)) : word) m s6p_rom)
                       (mkst R (ret_pc (snd (gzx_comment h X)) ((waddr! (AddrP.f_deflate + 0xc28)) : word)) M s6p_rom)
    /\ DI m1 M (fst (gzx_comment h X)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.Defl6x_2cp.FXG.Walk.HREGS R
    /\ (snd (gzx_comment h X) = false ->
        SI (fst (gzx_comment h X)) (ds_pending (fst (gzx_comment h X))) /\ ds_gzhead (fst (gzx_comment h X)) = G
        /\ getr R 10 = zw strm)
    /\ (forall r : reg, reg_in r NM_CLOB = false -> getr R r = getr regs r).
Proof using HP HWF MEMCPY TFBITS.
  intros regs m1 m X G E N C h HDI HRG P10 EG GC GA HSI HPL UPB Hgz.
  pose proof HSI as (HX & Hb & Hp & Hpbs & Had & Hby & Hlen).
  destruct (cm_entryp regs m1 m X G E N C h HDI HRG EG GC GA ltac:(lia)) as (R1 & M1 & Hms1 & HRG1 & Hno & Hso & Hfr1).
  assert (A10 : getr R1 10 = zw strm) by (rewrite (Hfr1 10%bv eq_refl); exact P10).
  unfold gzx_comment, cm_entry_pc in *. destruct (gzh_comment h) as [l|] eqn:EN.
  2: { exists R1, M1. cbn [fst snd ret_pc]. split; [exact Hms1|]. split; [exact (Hno eq_refl)|]. split; [exact HRG1|].
       split; [intros _; split; [eapply SI_s; exact HSI|]; split; [dsred; exact EG | exact A10]|].
       intros r0 Hr. frx Hfr1. reflexivity. }
  destruct (Hso ltac:(discriminate)) as (EM & P12). subst M1.
  pose proof (Hgz l eq_refl) as Hgz0. pose proof (nul_len_le l) as Hnl.
  destruct (cm_loopp (Datatypes.S (length l)) R1 m1 m X (ds_pending X) G E N C h l HDI HRG1 P12 A10 EG GC GA EN HSI HPL UPB
              Hgz0 ltac:(lia)) as (R2 & M2 & Hms2 & HDI2 & HRG2 & Hpost & Hfr2).
  destruct (str_loopm (Datatypes.S (length l)) h l X (ds_pending X)) as [[s1 beg1]|x] eqn:Er.
  2: { exists R2, M2. cbn [fst snd ret_pc cstr_res_pc str_res_st] in Hms2, HDI2 |- *.
       split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HDI2|].
       split; [exact HRG2|]. split; [intros Hc; discriminate Hc|]. intros r0 Hr. frx Hfr2. frx Hfr1. reflexivity. }
  destruct Hpost as (Q12 & Q10 & SI1 & EG1).
  pose proof SI1 as (HY1 & Hb1 & Hp1 & Hpbs1 & Had1 & Hby1 & Hlen1).
  cbn [fst snd ret_pc cstr_res_pc str_res_st] in Hms2, HDI2 |- *.
  destruct (cm_endp R2 m1 M2 s1 beg1 G E N C h HDI2 HRG2 Q12 Q10 EG1 GC GA Hb1 ltac:(lia) Had1)
    as (R3 & M3 & Hms3 & HRG3 & Hnc & Hc & Hfr3).
  unfold cm_end_pc, hcrc_update in *.
  destruct (negb (gzh_hcrc h =? 0) && (beg1 <? ds_pending s1)) eqn:Ec.
  - destruct (Hc eq_refl) as (EM & C1 & C10 & C11 & C12). subst M3.
    apply andb_prop in Ec as (_ & Ec2). apply Z.ltb_lt in Ec2.
    destruct (call_crc_pbop R3 m1 M2 s1 beg1 _ HDI2 HRG3 C1 ltac:(apply ret_ok_even; reflexivity) UPB C10 C11 C12
                ltac:(lia) ltac:(lia) Had1 Hby1)
      as (R4 & M4 & Hms4 & HDI4 & HRG4 & D10 & Hfr4 & Rcr).
    destruct (cm_end2p R4 m1 M4 s1 _ HDI4 HRG4 D10 ltac:(lia)) as (R5 & M5 & Hms5 & HDI5 & HRG5 & E10 & Hfr5).
    assert (Ecp : set_strm s1 (cset_adler (ds_strm s1) (cs_adler (ds_strm (crc_pending s1 beg1)))) = crc_pending s1 beg1).
    { unfold crc_pending. dsred. destruct (ds_strm s1). reflexivity. }
    rewrite Ecp in HDI5.
    assert (SIc : SI (crc_pending s1 beg1) beg1) by (rewrite <- Ecp; apply SI_adler; [exact SI1 | lia]).
    exists R5, M5.
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|];
            eapply msteps_trans; [exact Hms3|]; eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [exact HDI5|]. split; [exact HRG5|].
    split; [intros _; split; [eapply SI_s; exact SIc|]; split; [unfold crc_pending; dsred; exact EG1 | exact E10]|].
    intros r0 Hr. frx Hfr5. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
  - destruct (Hnc eq_refl) as (HDI3 & F10). exists R3, M3.
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
    split; [exact HDI3|]. split; [exact HRG3|].
    split; [intros _; split; [eapply SI_s; exact SI1|]; split; [dsred; exact EG1 | exact F10]|].
    intros r0 Hr. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
Qed.

End Walk.
End FXG.
