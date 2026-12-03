(*         (Part D, unit E, E15 W3,           ): deflate() with a gzip header in progress on the dsl image (D6U), the
   header part instantiated: Defl6x_H's chain over        's W1 (D6U/Defl6x_1.gzx_hdr_blk) and W2 (D6U/Defl6x_3:
   extra_blk; D6U/Defl6x_2: name_blk, comment_blk, hcrc_blk), then Defl6x_M.deflate_runx with its header hypothesis
   discharged, and the whole call (Defl6xApi.deflate_run6ug), with Defl6u_E8M outside the header case. Model facts:
   D6U/Defl6x_T0.
   - [gzx_cells_agree]: the record's cells read the same in a memory that agrees outside ranges apart from them.
   - Section Walk: the walks' preconditions [PG] .. [PH] over the record's cells, the five steps in Defl6x_H's shape
     ([SG_ok], [SE_ok], [SN_ok], [SC_ok], [SH_ok]), the header part [HCH_ok], and [deflate_run_hdr].
   - [SAFEGx] (deflate()'s precondition) and [deflate_run6u_okgx], over the block contracts and T0.CORE_NULL
     (            's ZdDeflGzU.deflate_core_g_null) as premises. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free Defl6_1_free Defl6_2_free Defl6_3_free Defl6_5_free Defl6_5b_free Defl6_6_free Defl6_M_free DeflSlow6_M_free.  (* [comment removed for export] *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel RefDeflateHdr3
  RefDeflateHdr4 RefDeflateTrl1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateSetters DslModelEq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import DS6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Callee6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import CalleeKits6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import TreesRod6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import TreesApi6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import TrApi6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import FillWin6uA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import DeflBlkApi6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import DeflKit6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import FlushPend6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import DeflSlow6u_8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import DeflSlow6u_9. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Defl6uApi. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Defl6u_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Defl6u_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Defl6u_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Defl6u_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Defl6u_4b. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import Defl6g_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Defl6u_calls. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import TrAlign6u. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import Defl6h_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Defl6w_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Defl6w_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Defl6w_3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Defl6u_E8M Defl6x_1 Defl6x_2 Defl6x_3 Defl6x_H Defl6x_M Defl6xApi.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import Defl6x_G. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Defl6x_B.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Defl6x_T0.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* ===================================================================== *)
(** ** The record's cells in a memory that agrees outside ranges apart from them *)
(* ===================================================================== *)

Local Ltac rcin := cbn; repeat (first [left; reflexivity | right]).

(* r2: the read cells' offsets and widths lie in [0, 72) *)
Lemma rcells_bnd : forall o w, In (o, w) Defl6x_1.gzx_rcells -> 0 <= o /\ o + w <= 72.
Proof.
  intros o w H. unfold Defl6x_1.gzx_rcells in H. cbn [In] in H.
  repeat (destruct H as [H|H]; [injection H as H1 H2; subst; lia|]). destruct H.
Qed.

Lemma gzx_cells_agree : forall F m m' G E N C h,
  agree_out F m m' -> (forall o w, In (o, w) Defl6x_1.gzx_rcells -> disj_franges F (G + o) w) -> (E <> 0 -> disj_franges F E (Z.land (gzh_extra_len h) 65535)) ->
  (forall l, gzh_name h = Some l -> disj_franges F N (Z.of_nat (Defl6x_1.nul_len l) + 1)) ->
  (forall l, gzh_comment h = Some l -> disj_franges F C (Z.of_nat (Defl6x_1.nul_len l) + 1)) ->
  Defl6x_1.gzx_cells m G E N C h -> Defl6x_1.gzx_cells m' G E N C h.
Proof.
  intros F m m' G E N C h Hag DG DE DN DC
    (G0 & G1 & G8 & Ct & Rt & Cti & Rti & Cos & Ce & Re & Cel & Rel & Cn & Rn & Cc & Rc & Chc & Rhc & Bx & Sn & Sc).
  assert (CA : forall a o (w : nat) v, In (o, Z.of_nat w) Defl6x_1.gzx_rcells -> a = G + o ->
                 cell s6u_segs m a w v -> cell s6u_segs m' a w v).
  { intros a o w v Hin -> Hc. pose proof (rcells_bnd o (Z.of_nat w) Hin) as Hb.
    apply (cell_agree_out s6u_segs F m m' (G + o) w v Hag); [| lia | lia | exact Hc].
    eapply Defl6x_1.disj_sub; [exact (DG o (Z.of_nat w) Hin) | lia | lia]. }
  unfold Defl6x_1.gzx_cells.
  refine (conj G0 (conj G1 (conj G8 (conj (CA G 0 4%nat _ ltac:(rcin) ltac:(lia) Ct) (conj Rt
          (conj (CA (G + 8) 8 8%nat _ ltac:(rcin) ltac:(lia) Cti) (conj Rti
          (conj (CA (G + 20) 20 4%nat _ ltac:(rcin) ltac:(lia) Cos)
          (conj (CA (G + 24) 24 8%nat _ ltac:(rcin) ltac:(lia) Ce) (conj Re
          (conj (CA (G + 32) 32 4%nat _ ltac:(rcin) ltac:(lia) Cel) (conj Rel
          (conj (CA (G + 40) 40 8%nat _ ltac:(rcin) ltac:(lia) Cn) (conj Rn
          (conj (CA (G + 56) 56 8%nat _ ltac:(rcin) ltac:(lia) Cc) (conj Rc
          (conj (CA (G + 68) 68 4%nat _ ltac:(rcin) ltac:(lia) Chc) (conj Rhc
          (conj _ (conj _ _)))))))))) )))))))))).
  - unfold Defl6x_1.gzx_buf in *. destruct (gzh_extra h) as [l|]; [|exact Bx].
    destruct Bx as (E0 & E1 & Ec & Eb). refine (conj E0 (conj E1 (conj _ Eb))).
    apply (cells_agree_out s6u_segs F m m' E 1 1 (Z.land (gzh_extra_len h) 65535) (buf_get l) Hag);
      [| lia | lia | lia | exact Ec].
    replace (1 * Z.land (gzh_extra_len h) 65535) with (Z.land (gzh_extra_len h) 65535) by lia. apply DE. lia.
  - unfold Defl6x_1.gzx_str in *. destruct (gzh_name h) as [l|] eqn:El; [|exact Sn].
    destruct Sn as (N0 & N1 & Nc & Nb). refine (conj N0 (conj N1 (conj _ Nb))).
    apply (cells_agree_out s6u_segs F m m' N 1 1 (Z.of_nat (Defl6x_1.nul_len l) + 1) (buf_get l) Hag);
      [| lia | lia | lia | exact Nc].
    replace (1 * (Z.of_nat (Defl6x_1.nul_len l) + 1)) with (Z.of_nat (Defl6x_1.nul_len l) + 1) by lia. exact (DN l eq_refl).
  - unfold Defl6x_1.gzx_str in *. destruct (gzh_comment h) as [l|] eqn:El; [|exact Sc].
    destruct Sc as (C0 & C1 & Cc' & Cb). refine (conj C0 (conj C1 (conj _ Cb))).
    apply (cells_agree_out s6u_segs F m m' C 1 1 (Z.of_nat (Defl6x_1.nul_len l) + 1) (buf_get l) Hag);
      [| lia | lia | lia | exact Cc'].
    replace (1 * (Z.of_nat (Defl6x_1.nul_len l) + 1)) with (Z.of_nat (Defl6x_1.nul_len l) + 1) by lia. exact (DC l eq_refl).
Qed.

(* ===================================================================== *)
(** ** The header part of deflate() over the walks *)
(* ===================================================================== *)

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp : Z).
Local Abbreviation strm := (p_strm p).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Hypothesis HF : DFH ROM mem S p zp ds flush ra sp.
Let HH : DKH ROM mem S p zp ds flush ra sp DEFL_K6u DEFL_FR6u := dfh_K _ _ _ _ _ _ _ _ _ HF.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Local Abbreviation DI := (DeflKit6u.DI ROM mem S p zp ds sp DEFL_K6u DEFL_FR6u).
Local Abbreviation HREGS := (Defl6u_1.HREGS S p flush sp).
Local Abbreviation REACH := (Defl6u_E8M.REACH ROM mem S p zp ds sp).
Local Abbreviation KEEP := Defl6u_E8M.KEEP.
Local Abbreviation STEP := (Defl6x_H.STEP ROM mem S p zp ds flush sp).

Hypothesis MEMCPY : memcpy_run6u.
Hypothesis TFBITS : tr_flush_bits_run6u.
Variables (STS FAS SLS HUS RLS : deflate_state -> Z -> Prop).
Hypothesis AST : lz_arm6u ROM AddrU.f_deflate_stored deflate_stored STS.
Hypothesis AFA : lz_arm6u ROM AddrU.f_deflate_fast deflate_fast FAS.
Hypothesis ASL : lz_arm6u ROM AddrU.f_deflate_slow deflate_slow SLS.
Hypothesis AHU : lz_arm6u ROM AddrU.f_deflate_huff deflate_huff HUS.
Hypothesis ARL : lz_arm6u ROM AddrU.f_deflate_rle deflate_rle RLS.
Local Abbreviation SSAFE := (strat_safe STS FAS SLS HUS RLS).
Hypothesis MEMSET : memset_run6u.
Hypothesis TSB : tr_stored_block_run6u.
Hypothesis TALIGN : tr_align_run6u.

(* the record: its cells at the call, apart from what deflate() writes (Defl6xApi's premise when gzhead <> 0) *)
Variables (gzh : gz_header) (E N C : Z).
Local Abbreviation G := (ds_gzhead ds).
Hypothesis GC : Defl6x_1.gzx_cells mem G E N C gzh.
Hypothesis GA6 : Defl6xApi.gzx_apart6u S p zp ds sp G E N C gzh.
(* deflate()'s precondition at a header status *)
Hypothesis HS : dsafe6x SSAFE gzh ds flush.
Hypothesis HPRE : hpre gzh ds flush.

Lemma HPL31 : PBL < 2 ^ 31.
Proof. pose proof (wf_lbs _ HWF) as W. lia. Qed.

Lemma regions_sub : forall x, in_franges (Defl6x_1.gzx_regions S p zp ds sp) x -> in_franges (Defl6xApi.gzx_regions6u S p zp ds sp) x.
Proof.
  intros x Hx. unfold Defl6x_1.gzx_regions, Defl6xApi.gzx_regions6u in *. cbn [in_franges] in Hx |- *.
  unfold DEFL_K6u, DEFL_FR6u, ds6_SIZE, ds6u_SIZE in *. lia.
Qed.

Lemma GAa : Defl6x_1.gzx_apart S p zp ds sp G E N C gzh.
Proof.
  destruct GA6 as (A1 & A2 & A3 & A4). unfold Defl6x_1.gzx_apart.
  split; [intros o w Hin; exact (disj_franges_weaken _ _ _ _ (A1 o w Hin) regions_sub)|].
  split; [intros H; exact (disj_franges_weaken _ _ _ _ (A2 H) regions_sub)|].
  split; [intros l H; exact (disj_franges_weaken _ _ _ _ (A3 l H) regions_sub)|].
  intros l H; exact (disj_franges_weaken _ _ _ _ (A4 l H) regions_sub).
Qed.

(* the memory after the prologue differs from the call's only in deflate()'s 64-byte frame *)
Lemma cells_frame : forall M, agree_out [(sp - 64, 64)] mem M -> Defl6x_1.gzx_cells M G E N C gzh.
Proof.
  intros M Hag. destruct GA6 as (A1 & A2 & A3 & A4).
  assert (Hs : forall x, in_franges [(sp - 64, 64)] x -> in_franges (Defl6xApi.gzx_regions6u S p zp ds sp) x).
  { intros x Hx. unfold Defl6xApi.gzx_regions6u. cbn [in_franges] in Hx |- *. unfold DEFL_K6u. lia. }
  apply (gzx_cells_agree [(sp - 64, 64)] mem M G E N C gzh Hag (fun o w Hin => disj_franges_weaken _ _ _ _ (A1 o w Hin) Hs)
           (fun H => disj_franges_weaken _ _ _ _ (A2 H) Hs) (fun l H => disj_franges_weaken _ _ _ _ (A3 l H) Hs)
           (fun l H => disj_franges_weaken _ _ _ _ (A4 l H) Hs) GC).
Qed.

(* ===== each walk's precondition, over DI's reference memory ===== *)
Definition RECF (m1 : word -> option byte) (X : deflate_state) : Prop :=
  ds_gzhead X = G /\ Defl6x_1.gzx_cells m1 G E N C gzh.
Definition PG (m1 : word -> option byte) (X : deflate_state) : Prop :=
  RECF m1 X /\ (0 <= ds_level X <= 9) /\ (0 <= ds_strategy X <= 4) /\ ds_pending X = 0 /\ 12 <= PBL.
Definition PE (m1 : word -> option byte) (X : deflate_state) : Prop :=
  RECF m1 X /\ Defl6x_2.SI ds X (ds_pending X) /\ hext_okx gzh (ds_gzindex X).
Definition PN (m1 : word -> option byte) (X : deflate_state) : Prop :=
  RECF m1 X /\ Defl6x_2.SI ds X (ds_pending X) /\ hstr_okx (gzh_name gzh) (ds_gzindex X).
Definition PC (m1 : word -> option byte) (X : deflate_state) : Prop :=
  RECF m1 X /\ Defl6x_2.SI ds X (ds_pending X) /\ hstr_okx (gzh_comment gzh) (ds_gzindex X).
Definition PH (m1 : word -> option byte) (X : deflate_state) : Prop :=
  RECF m1 X /\ Defl6x_2.SI ds X (ds_pending X).

(* ===== W1 and W2's steps in Defl6x_H's shape ===== *)
(* EXTRA_STATE hands on to NAME_STATE when it does not return *)
Lemma gzx_extra_st : forall h X, snd (Defl6x_3.gzx_extra h X) = false ->
  ds_status (fst (Defl6x_3.gzx_extra h X)) = NAME_STATE.
Proof.
  intros h X Hb. unfold Defl6x_3.gzx_extra in *.
  destruct (gzh_extra h) as [l|]; [|apply status_set_status_x].
  cbv zeta in *.
  lazymatch goal with |- context [Defl6x_3.extra_loopm ?n ?a ?b ?c ?d] =>
    destruct (Defl6x_3.extra_loopm n a b c d) as [[[s1 beg1] lft1]|x] end;
    cbn [fst snd] in Hb |- *; [apply status_set_status_x | discriminate Hb].
Qed.

Lemma SE_ok : STEP ((waddr! (AddrU.f_deflate + 0x864)) : word) ((waddr! (AddrU.f_deflate + 0xa9c)) : word)
  (Defl6x_3.gzx_extra gzh) PE PN EXTRA_STATE.
Proof.
  intros regs m1 m X HDI HRG Hst ((EG & GC1) & HSI & Hgz).
  destruct (Defl6x_3.extra_blk ROM mem S p zp ds flush ra sp HF MEMCPY TFBITS regs m1 m X G E N C gzh
              HDI HRG EG GC1 GAa HSI HPL31
              ltac:(intros Hn; unfold hext_okx in Hgz; destruct (gzh_extra gzh); [exact Hgz | exfalso; exact (Hn eq_refl)]))
    as (R & M & Hms & HDI' & HRG' & Hpo & Hfr).
  exists R, M. split; [exact Hms|]. split; [exact HDI'|]. split; [exact HRG'|]. split.
  - intros Hb. destruct (Hpo Hb) as (HSI' & EG' & Egi). refine (conj (conj EG' GC1) (conj HSI' _)).
    rewrite Egi. unfold hext_okx, hstr_okx in *.
    destruct (gzh_extra gzh); [destruct (gzh_name gzh); lia | rewrite Hgz; destruct (gzh_name gzh); lia].
  - intros r Hr. apply Hfr. eapply reg_in_sub; [| exact Hr]. reflexivity.
Qed.

Lemma SG_ok : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 13 = zw 57 -> getr regs 10 = zw strm -> PG m1 X ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate + 0x260)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate + 0x864)) : word) M s6u_rom)
    /\ DI m1 M (Defl6x_1.gzx_st gzh X) /\ HREGS R
    /\ (forall r : reg, reg_in r (1%bv :: 19%bv :: c_clob) = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HRG P13 P10 ((EG & GC1) & Hlv & Hst & Hp0 & H20).
  exact (Defl6x_1.gzx_hdr_blk ROM mem S p zp ds flush ra sp HF regs m1 m X G E N C gzh HDI HRG P13 P10 EG GC1 GAa
           Hlv Hst Hp0 H20).
Qed.

Lemma SN_ok : STEP ((waddr! (AddrU.f_deflate + 0xa9c)) : word) ((waddr! (AddrU.f_deflate + 0xc04)) : word)
  (Defl6x_2.gzx_name gzh) PN PC NAME_STATE.
Proof.
  intros regs m1 m X HDI HRG Hst ((EG & GC1) & HSI & Hgz).
  destruct (Defl6x_2.name_blk ROM mem S p zp ds flush ra sp HF MEMCPY TFBITS regs m1 m X G E N C gzh
              HDI HRG EG GC1 GAa HSI HPL31
              ltac:(intros l El; unfold hstr_okx in Hgz; rewrite El in Hgz; exact Hgz))
    as (R & M & Hms & HDI' & HRG' & Hpo & Hfr).
  exists R, M. split; [exact Hms|]. split; [exact HDI'|]. split; [exact HRG'|]. split.
  - intros Hb. destruct (Hpo Hb) as (HSI' & EG' & Egi). refine (conj (conj EG' GC1) (conj HSI' _)).
    rewrite Egi. unfold hstr_okx in *.
    destruct (gzh_name gzh); [destruct (gzh_comment gzh); lia | rewrite Hgz; destruct (gzh_comment gzh); lia].
  - intros r Hr. apply Hfr. eapply reg_in_sub; [| exact Hr]. reflexivity.
Qed.

Lemma SC_ok : STEP ((waddr! (AddrU.f_deflate + 0xc04)) : word) ((waddr! (AddrU.f_deflate + 0xd50)) : word)
  (Defl6x_2.gzx_comment gzh) PC PH COMMENT_STATE.
Proof.
  intros regs m1 m X HDI HRG Hst ((EG & GC1) & HSI & Hgz).
  destruct (Defl6x_2.comment_blk ROM mem S p zp ds flush ra sp HF MEMCPY TFBITS regs m1 m X G E N C gzh
              HDI HRG EG GC1 GAa HSI HPL31
              ltac:(intros l El; unfold hstr_okx in Hgz; rewrite El in Hgz; exact Hgz))
    as (R & M & Hms & HDI' & HRG' & Hpo & Hfr).
  exists R, M. split; [exact Hms|]. split; [exact HDI'|]. split; [exact HRG'|]. split.
  - intros Hb. destruct (Hpo Hb) as (HSI' & EG'). exact (conj (conj EG' GC1) HSI').
  - intros r Hr. apply Hfr. eapply reg_in_sub; [| exact Hr]. reflexivity.
Qed.

Lemma SH_ok : STEP ((waddr! (AddrU.f_deflate + 0xd50)) : word) ((waddr! (AddrU.f_deflate + 0xe2c)) : word)
  (Defl6x_2.gzx_hcrc gzh) PH (fun _ _ => True) HCRC_STATE.
Proof.
  intros regs m1 m X HDI HRG Hst ((EG & GC1) & HSI).
  pose proof HSI as (HI & Hb & Hp & Hs & Ha & _ & _).
  destruct (Defl6x_2.hcrc_blk ROM mem S p zp ds flush ra sp HF MEMCPY TFBITS regs m1 m X G E N C gzh
              HDI HRG EG GC1 GAa HI ltac:(lia) Hs HPL31 Ha)
    as (R & M & Hms & HDI' & HRG' & Hfr).
  exists R, M. split; [exact Hms|]. split; [exact HDI'|]. split; [exact HRG'|]. split.
  - intros _. exact I.
  - intros r Hr. apply Hfr. eapply reg_in_sub; [| exact Hr]. reflexivity.
Qed.

(* ===== the header part from +0x154 (Defl6x_M's HCH), over the record's facts in the memory after the prologue ===== *)
Definition RECM (M0 : word -> option byte) : Prop :=
  G3 ds flush -> Defl6x_H.HOK gzh PG PE PN PC PH M0 (X3 ds flush).

Lemma RECM_pro : forall M, agree_out [(sp - 64, 64)] mem M -> RECM M.
Proof.
  intros M Hag HG3. destruct (HPRE HG3) as (H20 & HSI & HEx & HNm & HCm).
  assert (RF : forall Y, ds_gzhead Y = G -> RECF M Y) by (intros Y EY; exact (conj EY (cells_frame M Hag))).
  pose proof (gzhead_X3 ds flush) as EG3.
  unfold Defl6x_H.HOK. split; [|split; [|split; [|split]]].
  - intros E57. pose proof HS as (HL & Hf2 & _). pose proof HL as (_ & _ & _ & _ & _ & _ & _ & Hlv & Hstg & _).
    (* finding 4: pending may be nonzero on entry; past the entry flush (G3) X3 has none *)
    pose proof (pend_X3 _ ds flush HG3 (fun Hq => proj1 (Hf2 Hq))) as Hp3.
    pose proof (X3_keeps ds flush) as (_ & _ & _ & _ & El3 & Es3 & _).
    split.
    + refine (conj (RF _ EG3) _). rewrite El3, Es3. split; [exact Hlv|]. split; [exact Hstg|]. split; [exact Hp3 | exact H20].
    + refine (conj (RF _ ltac:(rewrite gzhead_gzx_st; exact EG3)) _). split.
      * rewrite Hp3 in HSI. exact (SI_gzx_st ds gzh (X3 ds flush) HSI Hp3 ltac:(lia)).
      * rewrite gzindex_gzx_st. unfold hext_okx. destruct (gzh_extra gzh); [|reflexivity].
        split; [lia|]. apply Z.land_nonneg. right. lia.
  - intros Ex. exact (conj (RF _ EG3) (conj HSI (HEx Ex))).
  - intros Ex. exact (conj (RF _ EG3) (conj HSI (HNm Ex))).
  - intros Ex. exact (conj (RF _ EG3) (conj HSI (HCm Ex))).
  - intros _. exact (conj (RF _ EG3) HSI).
Qed.

Lemma HCH_ok : forall regs0 R M0 M X,
  G3 ds flush -> DI M0 M X -> X = X3 ds flush ->
  HREGS R -> KEEP regs0 R -> getr R 13 = zw (ds_status ds) -> getr R 10 = zw strm -> getr R 11 = zw flush ->
  rom_clear M0 AddrU.img_lo AddrU.a___init_ssp_1 -> RECM M0 ->
  REACH regs0 R ((waddr! (AddrU.f_deflate + 0x150)) : word) M M0 (Defl6x_M.HXR ds flush gzh).
Proof.
  intros regs0 R M0 M X HG3 HDI EX HRG HK P13 P10 P11 HR0 HRC. subst X.
  pose proof HS as (HL & _ & Hbs & _). pose proof HL as (_ & Hst & _ & _ & _ & _ & (_ & Hgz) & _).
  rewrite <- (status_X3 ds flush) in P13, Hst.
  exact (Defl6x_H.reach_hdr ROM mem S p zp ds flush ra sp HF MEMCPY TFBITS STS FAS SLS HUS RLS AST AFA ASL AHU ARL
           MEMSET TSB TALIGN gzh (Defl6x_3.gzx_extra gzh) (Defl6x_2.gzx_name gzh) (Defl6x_2.gzx_comment gzh)
           (Defl6x_2.gzx_hcrc gzh)
           (Defl6x_3.gzx_extra_eq gzh) (Defl6x_2.gzx_name_eq gzh) (Defl6x_2.gzx_comment_eq gzh) (Defl6x_2.gzx_hcrc_eq gzh)
           (fun X _ => gzx_extra_st gzh X) (fun X _ => gzx_name_st gzh X) (fun X _ => gzx_comment_st gzh X)
           PG PE PN PC PH SG_ok SE_ok SN_ok SC_ok SH_ok
           regs0 R M0 M (X3 ds flush) HDI HRG HK P13 P10 Hst
           (fun _ => ltac:(rewrite gzhead_X3; exact Hgz)) (HRC HG3) Hbs HR0).
Qed.

(* ===== deflate() at a gzip header in progress, entry to return ===== *)
Theorem deflate_run_hdr : forall regs,
  getr regs 10 = zw strm -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_deflate) : word) mem s6u_rom) (mkst R ra m' s6u_rom)
    /\ ZR6u m' S p zp (fst (deflate_core_g gzh ds flush))
    /\ getr R 10 = zw (snd (deflate_core_g gzh ds flush))
    /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
    /\ agree_out (ZRFo DEFL_K6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (deflate_core_g gzh ds flush))))))) mem m'
    /\ rod6u m' /\ ROM m'
    /\ (forall x, mem x <> None -> m' x <> None)
    /\ lzk ds (fst (deflate_core_g gzh ds flush))
    /\ getr R 1 = ra.
Proof.
  intros regs P10 P11 P2 P1.
  exact (Defl6x_M.deflate_runx ROM mem S p zp ds flush ra sp HF MEMCPY TFBITS STS FAS SLS HUS RLS gzh
           RECM RECM_pro HCH_ok regs HS P10 P11 P2 P1).
Qed.

End Walk.

(* ===================================================================== *)
(** ** The whole call: Defl6xApi.deflate_run6ug *)
(* ===================================================================== *)

(* deflate()'s precondition for deflate_run6ug: in the header case dsafe6x and the header walks' state facts (hpre),
   otherwise Defl6u_E8M's dsafe6uh *)
Definition SAFEGx (STS FAS SLS HUS RLS : deflate_state -> Z -> Prop) (gzh : gz_header) (ds : deflate_state) (f : Z) : Prop :=
  DWF ds
  /\ (hcase ds -> dsafe6x (strat_safe STS FAS SLS HUS RLS) gzh ds f /\ hpre gzh ds f)
  /\ (~ hcase ds -> Defl6u_E8M.dsafe6uh (strat_safe STS FAS SLS HUS RLS) ds f).

Section Top.
(* deflate_core_g = deflate_core with no record outside the header states (            's ZdDeflGzU.deflate_core_g_null) *)
Hypothesis NULLG : CORE_NULL.

Theorem deflate_run6u_okgx :
  forall (ROM : (word -> option byte) -> Prop) (STS FAS SLS HUS RLS : deflate_state -> Z -> Prop),
    memcpy_run6u -> tr_flush_bits_run6u -> adler32_null_run6u ->
    lz_arm6u ROM AddrU.f_deflate_stored deflate_stored STS ->
    lz_arm6u ROM AddrU.f_deflate_fast deflate_fast FAS ->
    lz_arm6u ROM AddrU.f_deflate_slow deflate_slow SLS ->
    lz_arm6u ROM AddrU.f_deflate_huff deflate_huff HUS ->
    lz_arm6u ROM AddrU.f_deflate_rle deflate_rle RLS ->
    rom_local6u ROM ->
    memset_run6u -> tr_stored_block_run6u -> tr_align_run6u ->
    Defl6xApi.deflate_run6ug ROM (SAFEGx STS FAS SLS HUS RLS).
Proof.
  intros ROM STS FAS SLS HUS RLS MEMCPY TFBITS ADLN AST AFA ASL AHU ARL HRL MEMSET TSB TALIGN.
  unfold Defl6xApi.deflate_run6ug.
  intros mem S p zp ds flush ra sp regs gzh E N C HL HROMC HP HI Hret HZR HROM HREC [HWF [HH HN]] P10 P11 P2 P1.
  destruct (hcase_dec ds) as [Hc|Hc].
  - destruct (HH Hc) as [HS HPRE].
    pose proof HS as (HLv & _). pose proof HLv as (_ & _ & _ & _ & _ & _ & (_ & Hgz) & _).
    destruct (HREC Hgz) as [GC GA].
    assert (Hfl : 0 <= flush <= 5) by (destruct HS as ((Hf & _) & _); lia).
    assert (HK6 : 0 <= DEFL_FR6u <= DEFL_K6u) by (unfold DEFL_K6u, DEFL_FR6u; lia).
    pose (HF := {| dfh_K := {| dsh_L := HL; dsh_ret := Hret; dsh_zr := HZR; dsh_flush := Hfl; dsh_wf := HWF;
                               dsh_rom := HROM; dsh_roml := HRL; dsh_K := HK6 |};
                   dfh_P := HP; dfh_I := HI; dfh_img := HROMC |}).
    destruct (deflate_run_hdr ROM mem S p zp ds flush ra sp HF MEMCPY TFBITS STS FAS SLS HUS RLS AST AFA ASL AHU ARL
                MEMSET TSB TALIGN gzh E N C GC GA HS HPRE regs P10 P11 P2 P1)
      as (R & m' & Hms & HZ & A10 & A2 & Hfr & Hag & Hrc & Hrd & Hgr & Hk & Hra).
    exists R, m'. unfold A6U_DEFLATE.
    replace (zw AddrU.f_deflate) with ((waddr! AddrU.f_deflate) : word) by (apply bv_eq; reflexivity).
    split; [exact Hms|]. split; [exact HZ|]. split; [exact A10|]. split; [exact A2|]. split; [exact Hfr|].
    split; [exact Hag|]. split; [exact Hrc|]. split; [exact Hrd|]. split; [exact Hgr|]. split; [exact Hk | exact Hra].
  - rewrite (core_g_nohdr NULLG gzh ds flush Hc).
    exact (Defl6u_E8M.deflate_run6u_okh ROM STS FAS SLS HUS RLS MEMCPY TFBITS ADLN AST AFA ASL AHU ARL HRL MEMSET TSB
             TALIGN mem S p zp ds flush ra sp regs HL HROMC HP HI Hret HZR HROM (conj HWF (HN Hc)) P10 P11 P2 P1).
Qed.

End Top.
End FXG.
