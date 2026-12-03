(*                    (ASan deflate side, footprint form;           item 3): the longest_match call at any lz
   strategy frame in the DI form, call_lm6aF, the twin of                         from DI / AF at a DKHA frame
   (K, FR) with FR + LM_FRAME6a <= K, through LmatchApi6a.longest_match_run6aF (its LM_FRAME6a-byte frame, 160 on both, below SP = sp - FR
   lies in the kit's stack window), to DI at set_match_start X ms (longest_match's one store, match_start at S + 176)
   and AF (DeflKitA6a.AF_agree_gen: the run changed only its frame and those 4 bytes). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface ZChkAdl DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require BoundInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 DeflSlow6_1_free DeflSlow6_4_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Arr Step Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require LmatchApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ArrAgreeF6a.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
(* DeflCall6u's lia helper *)
Local Ltac lia_min :=
  first [ solve [ repeat match goal with H : _ \/ _ |- _ => clear H end; lia ]
        | match goal with D : _ \/ _ |- _ =>
            solve [ repeat match goal with H : _ \/ _ |- _ => tryif constr_eq H D then fail else clear H end; lia ] end
        | lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.ds_ptrs) (zp : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zs_ptrs) (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (flush : Z) (ra : word) (sp K FR : Z)
          (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint).
Local Abbreviation W := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_window p).
Local Abbreviation PV := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p).
Local Abbreviation HD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p).
Local Abbreviation PB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p).
Local Abbreviation strm := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p).
Local Abbreviation INP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zp_in zp).
Local Abbreviation OUTB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zp_out zp).
Local Abbreviation ws := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size ds).
Local Abbreviation hs := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_size ds).
Local Abbreviation lbs := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lit_bufsize ds).
Local Abbreviation PBL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lit_bufsize ds * 4).
Local Abbreviation ILEN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm ds))).
Local Abbreviation OLEN0 := (Z.of_nat (length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_out_rev (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm ds)))).
Local Abbreviation AV0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm ds)).
Local Abbreviation SP := (sp - FR).
Hypothesis HA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.DKHA ROM mem S p zp ds flush ra sp K FR.
(* the frame: own frame FR, then longest_match's LM_FRAME6a bytes (160 on both, 144 on ASan) inside the callee area *)
Hypothesis HKF : FR + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.LmatchApi6a.LM_FRAME6a <= K.
Hypothesis HFR0 : 0 < FR.
Hypothesis LMR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.LmatchApi6a.longest_match_run6aF.
Hypothesis HF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitF6a.DKF RNG K S sp p zp ds.
Local Abbreviation DI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.AF6a S p zp ds sp K FR).
Local Abbreviation GD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.GD S p zp ds sp K FR).
Local Abbreviation GDo := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.GDo S p zp ds sp K FR).

Let HH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DKH ROM mem S p zp ds flush ra sp K FR := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Let HL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflBlkApi6a.ZRH6a K mem S sp p zp ds := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.DWF ds := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.apart, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflBlkApi6_free.zr_regions in H; cbn [nth fst snd] in H; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE in H.

Let GDI : forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges GD x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI -> False := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.GD_img _ _ _ _ _ _ _ _ _ _ _ HH.

Local Abbreviation in_GDo := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.in_GDo S p zp ds sp K FR).
Local Abbreviation in_Fd := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.in_Fd S p zp ds sp K).
Local Abbreviation in_GD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.in_GD S p zp ds sp K FR).
Local Abbreviation RZ_agree := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.RZ_agree ROM mem S p zp ds flush ra sp K FR HH).

(* what longest_match writes: its frame and match_start *)
Local Notation LMF := [(sp - FR - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.LmatchApi6a.LM_FRAME6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.LmatchApi6a.LM_FRAME6a); (S + 176, 4)].

Lemma call_lm6aF : forall regs m1 m X cur (ra' : word),
  DI m1 m X -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok ra' ->
  (forall i, 0 <= i < 2 * ws -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window X) i < 256) ->
  (forall i, 0 <= i < ws -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev X) i < 65536) ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X + 258 < 2 * ws ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask X = ws - 1 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev_length X <= 258 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_nice_match X <= 258 ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead X < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_good_match X < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_max_chain_length X < 2 ^ 31 ->
  1 <= cur < 2 ^ 31 -> Forall (fun c => 0 <= c < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.lm_visited X cur) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = ra' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cur ->
  exists R m' ms,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ra' m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.longest_match X cur) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_match_start X ms
    /\ DI m1 m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_match_start X ms) /\ AF m'
    /\ (forall a (w : nat) v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a w v -> SP <= a -> a + Z.of_nat w <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' a w v)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.longest_match X cur))
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.LmatchApi6a.LM_CLOB6a = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using fx ROM mem S p zp ds flush ra sp K FR RNG HA HKF HFR0 LMR HF.
  intros regs m1 m X cur ra' HDI HAF Hret Hwb Hpb Hs0 Hs258 Hwm Hpl Hnice Hlook Hgood Hchain Hcur Hvis P1 P2 P10 P11.
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HB as (_ & _ & _ & _ & Epbl & _). unfold dsl_pendA in Hpend. rewrite Epbl in Hpend.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (wf_wsz _ HWF) as Wws. pose proof (wf_hsz _ HWF) as Whs. pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof HAF as (RTC & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & TB & HI & WW & WPB & WOUT & WIN).
  pose proof (dkf_open _ _ _ _ _ _ _ HF)
    as (FI & FK & FS & FW & FP & FH & _ & FZ & _ & FSw & FWw & FPw & FHw & _ & FZw & _ & FN & FNw).
  unfold LmatchApi6a.LM_FRAME6a in HKF. unfold HIGHMEM_LO in HHI.
  (* LMF is written with the laid name: its value, for lia, read from the definition *)
  pose proof (eq_refl LmatchApi6a.LM_FRAME6a) as ELM. unfold LmatchApi6a.LM_FRAME6a in ELM at 2.
  pose proof (zrh_PV _ _ _ _ _ _ _ HL) as HPV2.
  apartF 0%nat 1%nat A01. apartF 0%nat 2%nat A02. apartF 0%nat 3%nat A03. apartF 1%nat 2%nat A12. apartF 1%nat 3%nat A13.
  destruct (BoundInv.longest_match_shape X cur) as [ms Ems].
  destruct (LMR RNG m S SP p X ra' regs cur Hret Hsc
              ltac:(unfold ds6a_windowA; exact Cw) ltac:(unfold ds6a_prevA; exact Cp)
              ltac:(rewrite Lw; exact Hwb) ltac:(rewrite Lp; exact Hpb)
              ltac:(cbv [ds6a_SIZE]; lia_min)
              ltac:(rewrite Lw; lia_min) ltac:(rewrite Lp; lia_min)
              (zrh_S8 _ _ _ _ _ _ _ HL) (zrh_PV2 _ _ _ _ _ _ _ HL)
              ltac:(cbv [ds6a_SIZE LmatchApi6a.LM_FRAME6a]; lia_min)
              ltac:(rewrite Lw; cbv [LmatchApi6a.LM_FRAME6a]; lia_min)
              ltac:(rewrite Lp; cbv [LmatchApi6a.LM_FRAME6a]; lia_min)
              ltac:(cbv [ds6a_SIZE]; rewrite Lw; lia_min) ltac:(cbv [ds6a_SIZE]; rewrite Lp; lia_min)
              ltac:(cbv [LmatchApi6a.LM_FRAME6a]; intros x Hx; apply MF; lia_min) ltac:(unfold ds6a_SIZE; exact MS)
              ltac:(rewrite Lw; lia_min) ltac:(rewrite Lp, Hwm; lia_min) Hpl Hnice Hlook Hgood Hchain
              ltac:(rewrite Ews; lia_min) RTC H1 ltac:(rewrite Lw; exact H2) ltac:(rewrite Lp; exact H3)
              A1 ltac:(rewrite Lw; exact A2) ltac:(rewrite Lp; exact A3)
              ltac:(cbv [LmatchApi6a.LM_FRAME6a HIGHMEM_LO]; lia_min) ltac:(lia_min)
              P1 P2 P10 P11 Hcur Hvis FI
              ltac:(cbv [LmatchApi6a.LM_FRAME6a]; eapply rng_sub; [exact FK | lia_min | lia_min])
              FS ltac:(exact (wsr_shzK RNG S ds6_SIZE ltac:(lia) ltac:(unfold ds6_SIZE; lia) FSw))
              ltac:(rewrite Lw; exact FW)
              ltac:(rewrite Lw; exact (wsr_shzK RNG W (2 * ws) ltac:(lia) ltac:(lia) FWw))
              ltac:(rewrite Lp; exact FP)
              ltac:(rewrite Lp; exact (wsr_shzK RNG PV (2 * ws) ltac:(lia) ltac:(lia) FPw)))
    as (R & m' & Hms & R10 & Hfr & Hsc' & Hag & HGR').
  replace (zw LmatchApi6a.A6A_LONGEST_MATCH) with ((waddr! AddrAU.f_longest_match) : word) in Hms
    by (apply bv_eq; reflexivity).
  unfold LmatchApi6a.LM_FRAME6a in Hag.
  exists R, m', ms. split; [exact Hms|]. split; [exact Ems|].
  rewrite Ems in Hsc'.
  assert (HFG : forall x, in_franges LMF x -> in_franges (GDo (ds_strm X)) x).
  { intros x Hx. apply in_GDo. cbn in Hx. lia_min. }
  assert (HFM : forall x : word, in_franges LMF (bv_unsigned x) -> m x <> None).
  { intros x Hx. cbn in Hx. destruct Hx as [Hx|[Hx|[]]];
      [apply MF; lia_min | apply MS; unfold ds6_SIZE, dsl_SIZE; lia_min]. }
  assert (HFI : forall x, in_franges LMF x -> IMG6A_LO <= x < IMG6A_HI -> False).
  { intros x Hx. apply GDI. apply in_GD. cbn in Hx. lia_min. }
  split.
  { split.
    { unfold BR. split; [exact Hsc'|].
      split.
      { eapply (ArrAgreeF6a.arrays_agree_out6aF LMF m m'); [exact Har | exact Hag | | lia_min | lia_min].
        intros x Hx. cbn in Hx. lia_min. }
      split; [exact Hlens|].
      split.
      { eapply cells_agree_out; [exact Hag | | cbn; lia_min | lia_min | lia_min | exact Hpend].
        intros x Hx Hin. cbn in Hin. apartF 1%nat 5%nat A15. apartF 0%nat 5%nat A05. lia_min. }
      split; [exact Epbl|].
      split; [eapply agree_out_trans; [exact HagF | eapply agree_out_weaken; [exact Hag |]];
              intros x Hx; apply in_Fd; cbn in Hx; lia_min|].
      split; [intros x Hx; apply HGR'; apply MS; exact Hx|]. split; [intros x Hx; apply HGR'; apply MP; exact Hx|].
      intros x Hx. apply HGR'. apply HGR0. exact Hx. }
    split; [| exact (conj Ews (conj Ehs Elbs))].
    eapply (RZ_agree m1 m m' _ _ _ _ LMF HR Hag HFG HFM); try exact HGR'.
    - intros x Hx Hin; cbn in Hin; lia_min.
    - intros x Hx Hin; cbn in Hin; lia_min.
    - apartF 0%nat 4%nat A04. apartF 1%nat 4%nat A14. intros x Hx Hin; cbn in Hin; lia_min.
    - apartF 0%nat 6%nat A06. apartF 1%nat 6%nat A16. intros x Hx Hin; cbn in Hin; unfold zsl_SIZE in *; lia_min.
    - apartF 0%nat 8%nat A08. apartF 1%nat 8%nat A18. intros x Hx Hin; cbn in Hin; lia_min.
    - apartF 0%nat 7%nat A07. apartF 1%nat 7%nat A17. intros x Hx Hin; cbn in Hin; lia_min. }
  split.
  { (* AF: the run changed only LMF, which lies in LowMem / HighMem and outside the image *)
    apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA LMF m m' HAF Hag).
    - intros x Hx. cbn in Hx. unfold amem_rng, SHB, HIGHMEM_LO in A1. unfold SHB, HIGHMEM_LO.
      unfold ds6_SIZE in *. destruct Hx as [Hx|[Hx|[]]]; lia_min.
    - exact HFI. }
  split.
  { intros a w v Hc Ha1 Ha2.
    apply (cell_agree_out s6a_segs LMF m m' a w v Hag); [| lia_min | lia_min | exact Hc].
    intros x Hx Hin. cbn in Hin. lia_min. }
  split; [exact R10 | exact Hfr].
Qed.

End Walk.
End FXG.
