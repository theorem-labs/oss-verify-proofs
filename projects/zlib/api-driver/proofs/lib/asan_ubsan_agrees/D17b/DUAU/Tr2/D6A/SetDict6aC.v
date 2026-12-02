(*                      (helper for             ,                    ;     speed edition of the draft
                                   , proof only, statements unchanged): ALIGNED with            's ASan speed edition
                                                                (over the ASan twin                                 ):
   its forms word for word where this text has the same tactic: the #[local] zify line; the OPEN-ASSERT split (symexF_open,
   ob_sc .. ob_acc, runC_tail, acc_open, sc_open, runC_open); the obligations as (ob_x; runC_tail); one sweep sentence per
   side goal, the main goal not swept (here it was 13-24 s of failing sc_close per run). AU-only, from this run's counts:
   the 40-step run's access goals, fb goals and side conditions in goal ranges; side goals 10 / 7 / 5 / 5. *)
(*            (shared C5               , rules                ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                              3 border Require(s) re-pointed at the twin's D17b/ texts, 6 line(s) changed; nothing else differs *)
(*                   (seat of the Both/ layer): deflateSetDictionary on the dsl BOTH image, part C, made by                              from the ASan text D6A/SetDict6aC.v          (            's; its header follows; its Require sentences moved to the Both tree). On both the pieces are deflateSetDictionary + 0x500 .. + 0x554 (the head of a pass), + 0x6d0 .. the second fill_window call (ra = + 0x6f8), + 0x6f8 .. + 0x500 or + 0x788 (both-patched.dis          l.96870-     ), and they are NOT the ASan code moved: the head spills what the ASan body spilled for the tail, so TSL is the body's two slots 40 and 64; the pass's head reads four slots and the second return a fifth (LSL), and reads back three cells of the head (160, 168, 176: the Section's H160 / H168 / H176 for the ASan H192); the state pointer, the strstart cell's address and its shadow, and lookahead's shadow live in ra, s2, s1, t5 (KREGS:       's SREGS does not hold them), and s2 carries lookahead's shadow address across the second fill_window call. Two UBSan traps at the pass's head (hash_shift above 31; a null window) are excluded by IINV's bound and by the Section's HUBT. Statement rows:                                      The kit tactics and the other comments are the ASan text's. *)
(*              (ASan deflate, deflateSetDictionary part 2): part C, setdict's fill and insert loops on the dsl ASan
   image from the first fill_window call's entry to the exits into the tail (+ 0x694 when the first fill left fewer than
   MIN_MATCH bytes, + 0x698 from the loop):
     fill_window(s); while (s->lookahead >= MIN_MATCH) { <insert loop, SetDict6aB.is_loopA>; s->strstart = str;
       s->lookahead = MIN_MATCH - 1; fill_window(s); }
   is Deflate.setdict_outer (Z.to_nat (avail_in + 2)) (fill_window ds), in the footprint form. The twin of        's
   D6U/SetDict6uC (whose model side, SetDict6uC.OI and SetDict6uM / SetDict6uN, is image-free and reused). What the
   ASan code adds: after the first fill it spills S + 5932, shadow(S + 48), the saved wrap and S + 48 (zlib 1.4: slots
   88 .. 112, which the tail reads back; 1.3.1: pv + 8 first, slots 72 .. 96) and &lookahead (slot 184; 1.3.1 168);
   before the loop it spills the fields' addresses and their shadow addresses (slots 120 .. 176; 1.3.1 104 .. 160),
   read at each pass's head) and the partial-granule limits (slots 8 .. 40; 1.3.1 0 .. 32, read only
   on the not-taken slow paths); every field access is behind its shadow check. *)
(*     SPEED (            , proof only;                    ):            's     speed edition of the placed ASan r2 twin
   D17b/DUA/Tr2/D6A/SetDict6aC (                                      ) carried word for word where this text has the same
   11-15 tactic: keep_arith before the whole-context lia (fwa_lia / div_lia / sc_close; the 11-15 tactics stay the fallback
   of each first [..]), frame_aparts as four facts in prepC, keep_arith in oh_entryA's two IINV bounds, and oh_exitA's SC goal
   closed after `clear - HK` (the twin's form). Statements unchanged. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem TreeMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require FillWin6uA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require SetDict6uB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require SetDict6uC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import SetDict6uM SetDict6uN.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWin6aA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWinF6aK.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require SetDict6aA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ReadBufB6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import SetDict6aB.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).   (*              #[local], GLOBAL REDEFINITIONS class A *)
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
(* an access in setdict's frame (the window sp .. sp + 184 on both), else fill_window's footprint's placement *)
Local Ltac sd_frame_acc :=
  lazymatch goal with
  | |- acc_in _ (zw ?E, _) => match goal with H : rng _ ?b 184 |- _ => lazymatch E with context [b] => fwf_acc_by H end end
  end.
Local Ltac symexF_acc_hook0 ::= first [ sd_frame_acc | fwf_hook ].

(** two nonempty ranges with no common byte lie one below the other *)
Lemma disj_iv : forall a n b k, 0 < n -> 0 < k -> (forall x, b <= x < b + k -> ~ (a <= x < a + n)) ->
  a + n <= b \/ b + k <= a.
Proof.
  intros a n b k Hn Hk H. destruct (Z.le_gt_cases (a + n) b) as [L|L]; [left; exact L|].
  destruct (Z.le_gt_cases (b + k) a) as [L2|L2]; [right; exact L2|].
  exfalso. apply (H (Z.max a b)); lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section SDC.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state).
Variable ROM : (word -> option byte) -> Prop.
Variable RNG : footprint.
Hypothesis HFW : fw_pre s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc FW_STK mem S sp p zp ds.
Hypothesis HF : FWF RNG S sp p zp ds.
Hypothesis HD2 : 2 <= p_head p.
Hypothesis PV2 : 2 <= p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : rom_local6a ROM.
Hypothesis HUB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.ub_pre S p zp.
Hypothesis HSHW : SHW S p zp ds sp mem.
Hypothesis HAM : FWAM S p zp ds sp.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Hypothesis AMEMSET : asan_memset_run6aFk.
Hypothesis HUBT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrApi6a.UBT S p.
Hypothesis HINP : 0 < zp_in zp \/ arr_len (cs_input (ds_strm ds)) = 0.
Hypothesis RBUF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufB6a.read_buf_run6aF.
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation LFW := (FillWin6aA.LF S sp p ds).
Hypothesis HLFimg : forall x, in_franges LFW x -> IMG6A_LO <= x < IMG6A_HI -> False.
Hypothesis HFRimg : forall x, sp <= x < sp + 184 -> IMG6A_LO <= x < IMG6A_HI -> False.
Hypothesis HFRap : disj_franges (SetDict6aA.RGS S p zp ds) sp 184.
Hypothesis HFRb : sp + 288 <= 2 ^ 47.
Hypothesis HFR : rng RNG sp 184.
Hypothesis H160 : cell s6a_segs mem (sp + 160) 8 strm.
Hypothesis H168 : cell s6a_segs mem (sp + 168) 8 S.
Hypothesis H176 : cell s6a_segs mem (sp + 176) 8 (S + 172).

Local Abbreviation SRI := (SetDict6aA.SRI mem S sp p zp ds ROM).
Local Abbreviation SC := (SetDict6aA.SC ds).
Local Abbreviation OI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SetDict6uC.OI ds).
Local Abbreviation IINV := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SetDict6uB.IINV ds).
Local Abbreviation IREGSA := (SetDict6aB.IREGSA p).
Local Abbreviation sslots := (SetDict6aA.sslots sp).
Local Abbreviation SHW_SRI := (SetDict6aA.SHW_SRI mem S sp p zp ds ROM HFW HSHW HAM HLFimg HFRimg).
Local Abbreviation SRI_strstart := (SetDict6aA.SRI_strstart mem S sp p zp ds ROM HFW HD2 PV2 ROM_local HLFimg HFRimg).
Local Abbreviation SRI_lookahead := (SetDict6aA.SRI_lookahead mem S sp p zp ds ROM HFW HD2 PV2 ROM_local HLFimg HFRimg).
Local Abbreviation SRI_frame :=
  (SetDict6aA.SRI_frame mem S sp p zp ds ROM HFW HD2 PV2 ROM_local HLFimg HFRimg HFRap HFRb).
Local Abbreviation sslots_agree := (SetDict6aA.sslots_agree mem S sp p zp ds HFW HFRb).
Local Abbreviation LFW_frame := (SetDict6aA.LFW_frame mem S sp p zp ds HFW HFRap).
Local Abbreviation is_loopA :=
  (SetDict6aB.is_loopA mem S sp p zp ds ROM RNG HFW HF HD2 PV2 ROM_local HUB HSHW HAM HLFimg HFRimg).

(* both: FW_STK is a sum of named frames; unfold them all, so lia sees numerals (      's Both/D6A/SetDict6aB) *)
Local Ltac open_fw := open_fwpre HFW;
  unfold FW_STK, FW_FRAME, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_STK6A,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ReadBufK6a.RB_FR6A, AM_STK in *.
Local Ltac apart i j := apart_of HFW i j.
Local Ltac regkeep Hfr := lazymatch goal with |- getr _ ?r = _ => rewrite (Hfr r eq_refl) end.

(**       , the both image.  TSL: the two slots this body spills FOR THE TAIL behind the first fill_window call
    (l.96823 `sd s3,40(sp)`, l.96824 `sd s0,64(sp)`; read back at l.97047-     ); the tail's other slots are cells
    of the head, kept by SRI.  LSL: the slots a pass's head reads (120 .. 144: l.96870-     ) and the second return
    reads (152: l.96999) *)
Definition TSL : list (Z * Z) := [(40, strm / 2 ^ 3 + 2147450880); (64, strm + 8)].
Definition LSL : list (Z * Z) :=
  [(120, (S + 96) / 2 ^ 3 + 2147450880); (128, S + 96); (136, (S + 144) / 2 ^ 3 + 2147450880); (144, S + 144);
   (152, S + 180)].
(** the values the body keeps outside       's SREGS: the state pointer in ra (l.96829), the strstart cell's shadow
    address in s1 (l.96838, l.96844), its address in s2 (l.96845), lookahead's shadow address in t5 (l.96820); a
    pass writes none of them (SetDict6aB.is_clobA) *)
Definition KREGS (R : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 172) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 172)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 180) / 2 ^ 3 + 2147450880).

(** the frame lies apart from the state and the z_stream, and below 2^47 *)
Lemma frame_aparts : (S + 5968 <= sp \/ sp + 184 <= S) /\ (strm + 112 <= sp \/ sp + 184 <= strm)
  /\ (PV + 2 * ws <= sp \/ sp + 184 <= PV) /\ (HD + 2 * hs <= sp \/ sp + 184 <= HD).
Proof using HFW HF HD2 PV2 HROM ROM_local HUB HSHW HAM AMEMCPY AMEMSET HUBT HINP RBUF HLFimg HFRimg HFRap HFRb HFR
            H160 H168 H176.
  open_fw.
  split; [apply disj_iv; [lia | lia | intros x Hx Hi; apply (HFRap x Hx); unfold SetDict6aA.RGS, dsl_SIZE; cbn; lia]|].
  split; [apply disj_iv; [lia | lia | intros x Hx Hi; apply (HFRap x Hx); unfold SetDict6aA.RGS, zsl_SIZE; cbn; lia]|].
  split; [apply disj_iv; [lia | lia | intros x Hx Hi; apply (HFRap x Hx); unfold SetDict6aA.RGS; cbn; lia]|].
  apply disj_iv; [lia | lia | intros x Hx Hi; apply (HFRap x Hx); unfold SetDict6aA.RGS; cbn; lia].
Qed.

(**       , the both image: the head's three cells the loop reads back, on any memory SRI relates to mem (they
    lie outside SetDict6aA's both LFF: (sp, 32), (sp + 40, 8), (sp + 64, 8), (sp + 120, 40)) *)
Local Ltac slot_keep H :=
  let Hag := fresh "Hag" in
  intros m s (_ & Hag & _); open_fw;
  eapply (cell_agree_out s6a_segs (SetDict6aA.LFF S sp p ds) mem m); [exact Hag | | lia | cbn; lia | exact H];
  let x := fresh "x" in let Hx := fresh "Hx" in let HL := fresh "HL" in
  intros x Hx HL; unfold SetDict6aA.LFF in HL; cbn [in_franges] in HL;
  destruct HL as [HL|[HL|[HL|[HL|HL]]]];
    [cbn in Hx; lia | cbn in Hx; lia | cbn in Hx; lia | cbn in Hx; lia | exact (LFW_frame x ltac:(cbn in Hx; lia) HL)].
Lemma slot160 : forall m s, SRI m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sp + 160) 8 strm.
Proof using HFW HF HD2 PV2 HROM ROM_local HUB HSHW HAM AMEMCPY AMEMSET HUBT HINP RBUF HLFimg HFRimg HFRap HFRb HFR
            H160 H168 H176.
  slot_keep H160.
Qed.
Lemma slot168 : forall m s, SRI m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sp + 168) 8 S.
Proof using HFW HF HD2 PV2 HROM ROM_local HUB HSHW HAM AMEMCPY AMEMSET HUBT HINP RBUF HLFimg HFRimg HFRap HFRb HFR
            H160 H168 H176.
  slot_keep H168.
Qed.
Lemma slot176 : forall m s, SRI m s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (sp + 176) 8 (S + 172).
Proof using HFW HF HD2 PV2 HROM ROM_local HUB HSHW HAM AMEMCPY AMEMSET HUBT HINP RBUF HLFimg HFRimg HFRap HFRb HFR
            H160 H168 H176.
  slot_keep H176.
Qed.

(* the frame slots' cells as read facts *)
Local Ltac open_sl H :=
  let H' := fresh "HSl" in pose proof H as H';
  unfold TSL, LSL in H'; cbn [SetDict6aA.sslots] in H';
  repeat match type of H' with
         | ?A /\ ?B => let C := fresh "SL" in destruct H' as [C H']; unfold cell in C
         end.

(* lia through the shadow divisions, with the facts that carry a division of their own set aside *)
(*             (    speed edition): keep only the Z-arithmetic facts before a whole-context lia / div_mod_to_equations
   (           's speedfix_d6a form,                ); the 11-15 tactics stay the fallback of each first [..] *)
Local Ltac is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZ A; is_arithZ B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arith :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithZ T then fail else clear H
         end.
Local Ltac fwa_lia ::=
  first [ (keep_arith; first [lia | Z.div_mod_to_equations; lia])
        | lia
        | Z.div_mod_to_equations; lia
        | match goal with H : hidden ?P |- _ =>
            solve [ let H' := fresh "UH" in pose proof (H : P) as H'; first [lia | Z.div_mod_to_equations; lia] ] end ].
Local Ltac div_lia :=
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           repeat match goal with H : hidden ((0 <= _ /\ _ <= 2147450880) \/ _) |- _ => unfold hidden in H end;
           Z.div_mod_to_equations; lia) ].

(* a symex side goal *)
Local Ltac sc_close :=
  lazymatch goal with
  | |- acc_in _ _ => symexF_acc
  | _ =>
  cbn [fam] in *; change (2 ^ 1) with 2 in *;
  first [ assumption | (keep_arith; first [lia | Z.div_mod_to_equations; lia]) | fam_bounds | sh_rd | symex_read_auto | fwa_rd | symex_sok_auto | symex_store_auto | zcond_close
        | (keep_arith; rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia;
           repeat (rewrite Z.mod_small by lia); lia)
        | rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia; repeat (rewrite Z.mod_small by lia); lia
        | div_lia
        | fwa_unhide; lia
        | fwa_lia ]
  end.

Local Ltac runC s fuel dirs rdv0 pins0 vb pvx :=
  let pins := eval vm_compute in pins0 in
  let rdv := eval vm_compute in rdv0 in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fwf_ensure HF HFW; symexF s6a_segs sdCA fuel dirs rdv pins vb NoRegions
      (S :: sp :: W :: PV :: HD :: strm :: INP :: ws :: hs :: pvx) NoVals
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) F0'
      RNG (mkst regs pc m s6a_rom) R HR Hfr Hms; lazymatch goal with |- acc_in _ _ => idtac | _ => fwf_clear end
  end.
(*             (    speed, ENGINE rows: the OPEN-ASSERT split of                      ): symexF_open and ob_sc .. ob_acc
   word for word from the placed                             (             's r2 port of E1.SymEx2F's symexF);
   runC_open = runC with symexF_open; runC_tail = runC's own tail *)
Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    let accs := eval vm_compute in (run_accs segs C fuel true dirs rds ss0) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hacc := fresh "Hacc" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | assert (Hacc : accs_ok RNG EE accs);
                [ idtac
                | let Haccs := fresh "Haccs" in
                  assert (Haccs : run_accs segs C fuel true dirs rds (entry_state pcz pins vbx (length pvals) sok)
                                  = accs) by (vm_compute; reflexivity);
                  destruct (symexF_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                            ss1 scs RNG
                            ltac:(vm_compute; reflexivity)
                            ltac:(reflexivity)
                            ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                            Hsc Hpins Hvb Hfb Hsok
                            ltac:(rewrite Haccs; exact Hacc))
                  as (R & HR & Hfr & Hinv & Hms);
                clear Hsc Hpins Hvb Hfb Hsok Hacc Haccs;
                let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
                change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
                cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
                symex_cbn_in Hms; symex_pc_lit_in Hms
              ] ] ] ] ] ]
    end
  end.
Local Ltac ob_sc :=
  unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac ob_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_vb :=
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac ob_rg :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac ob_acc :=
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac runC_tail := lazymatch goal with |- acc_in _ _ => idtac | _ => fwf_clear end.
(*             (    speed,       sdcp1b): ob_acc / ob_sc cut after their symex_cbn (which makes the goals) *)
Local Ltac acc_open := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn.
Local Ltac sc_open := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn.
Local Ltac sc_closeC := lazymatch goal with |- context [_ / 2 ^ 3] => idtac | |- _ => symex_auto end.
Local Ltac runC_open s fuel dirs rdv0 pins0 vb pvx :=
  let pins := eval vm_compute in pins0 in
  let rdv := eval vm_compute in rdv0 in
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fwf_ensure HF HFW; symexF_open s6a_segs sdCA fuel dirs rdv pins vb NoRegions
      (S :: sp :: W :: PV :: HD :: strm :: INP :: ws :: hs :: pvx) NoVals
      (fam (ds_window s) (ds_head s) (ds_prev s) (cs_input (ds_strm s))) F0'
      RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.


(* the opening of a walk at the state s: bounds, the shadow facts, the bands *)
Local Ltac prepC m s HRI :=
  open_fw; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.FillWin6uA.open_ub HUB;
  let Hz := fresh "Hz" in let Hgr := fresh "Hgr" in let MS0 := fresh "MS0" in let MZ0 := fresh "MZ0" in
  pose proof HRI as (Hz & _ & Hgr & _);
  pose proof (fp_mapS _ _ _ _ _ _ _ _ _ _ _ HFW) as MS0;
  pose proof (fp_mapZ _ _ _ _ _ _ _ _ _ _ _ HFW) as MZ0;
  assert (MS : mapped m S dsl_SIZE) by (intros x Hx; apply Hgr, MS0, Hx);
  assert (MZ : mapped m strm zsl_SIZE) by (intros x Hx; apply Hgr, MZ0, Hx); clear MS0 MZ0;
  unfold mapped, dsl_SIZE, zsl_SIZE in MS, MZ;
  let SH := fresh "SH" in pose proof (SHW_SRI m s HRI) as SH;
  let RTC := fresh "RTC" in let TB := fresh "TB" in let SSS := fresh "SSS" in let SSW := fresh "SSW" in
  let SSP := fresh "SSP" in let SSH := fresh "SSH" in let SSZ := fresh "SSZ" in
  destruct SH as (RTC & TB & SSS & SSW & SSP & SSH & SSZ & _); unfold dsl_SIZE, zsl_SIZE in SSS, SSZ;
  clear RTC TB;
  let AMB := fresh "AMB" in pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB;
  let AMS := fresh "AMS" in let AMW := fresh "AMW" in let AMP := fresh "AMP" in let AMH := fresh "AMH" in
  let AMZ := fresh "AMZ" in
  pose proof HAM as (AMS & AMW & AMP & AMH & AMZ & _);
  unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE, zsl_SIZE in AMS, AMW, AMP, AMH, AMZ;
  (*             (   ): the four frame disjunctions as separate facts, so fwa_hide hides them during the runs *)
  let FA1 := fresh "FA" in let FA2 := fresh "FA" in let FA3 := fresh "FA" in let FA4 := fresh "FA" in
  pose proof frame_aparts as (FA1 & FA2 & FA3 & FA4).

(* the shadow address form symex writes, as an expression of S (EVar 32) *)
Local Abbreviation shE k := (EAdd (EShr (EAdd (EVar 32) (ELit k)) 3) (ELit 2147450880)) (only parsing).
Local Abbreviation SE k := (EAdd (EVar 32) (ELit k)) (only parsing).

(*       , the both image: KREGS as pins, and across a run that writes none of its registers *)
Definition KPA : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) := [(1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32); (9, shE 172); (18, SE 172); (30, shE 180)].
Lemma KREGS_via : forall (regs R : bvmap 5 word) (l : list reg),
  KREGS regs -> (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r l = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r) ->
  forallb (fun r : reg => negb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r l)) [1; 9; 18; 30]%bv = true -> KREGS R.
Proof using .   (*            pinned (           ), the Section names this proof uses *)
  intros regs R l (A1 & A9 & A18 & A30) Hfr Hl.
  cbn [forallb] in Hl. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in Hl.
  destruct Hl as (X1 & X9 & X18 & X30 & _).
  unfold KREGS. rewrite !Hfr by assumption. repeat split; assumption.
Qed.

(* a closer for a run's side goals only, never the main goal: UBSan's comparisons' ifs split, then arithmetic
   (      's Both/D6A/SetDict6aB.ubs_close) *)
Local Ltac side_only tac := lazymatch goal with _ : regs_ok _ _ _ |- _ => idtac | |- _ => tac end.
Local Ltac ubs_close :=
  side_only ltac:(repeat match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end;
                  first [ lia | cbn; lia | rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; lia
                        | Z.div_mod_to_equations; lia ]).

(* the registers the head of a pass writes on its clean path (l.96870-     ): a0, a2, a3, a4, a5, a6, a7 *)
Definition oe_clob : list reg := [10; 12; 13; 14; 15; 16; 17]%bv.

(** + 0x500 .. + 0x554, the head of a pass (l.96870-     ): the shadow checks through the slots 136, 120 and through
    s1, s9; hash_shift (UBSan: at most 31, by IINV's bound), the window pointer (UBSan: not null, by HUBT),
    str = strstart (through s2), ins_h, n = lookahead - 2, a6 = the window pointer's complement *)
Lemma oh_entryA : forall regs m s,
  SRI m s -> SC s -> OI s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.SetDict6aB.SREGS S sp regs -> KREGS regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s) -> sslots m LSL ->
  3 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateSetDictionary + 0x500)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateSetDictionary + 0x554)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.SetDict6aB.SREGS S sp R /\ IREGSA R s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s - 2)
    /\ IINV s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s - 2)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r oe_clob = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HFW HF HD2 PV2 HROM ROM_local HUB HSHW HAM AMEMCPY AMEMSET HUBT HINP RBUF HLFimg HFRimg HFRap HFRb HFR
            H160 H168 H176.
  intros regs m s HRI HK (HW & Hih & Hbs & Hq & _) HSR HKR H15 HSL H3. prepC m s HRI. open_wf HW.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  pose proof HSR as (P2 & P22 & P23 & P26 & P27 & P19 & P21 & P25 & P20 & P24 & P8).
  pose proof HKR as (Q1 & Q9 & Q18 & Q30).
  pose proof HUBT as [UT1 UT2 UT3 UTW UT5 UT6].
  assert (HIV : IINV s (ds_strstart s) (ds_lookahead s - 2)).
  { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.SetDict6uB.IINV.
    split; [exact Vhshift|]. split; [exact Vhmask|]. split; [exact Vwmask|]. split; [first [(keep_arith; lia) | lia]|]. split; [first [(keep_arith; lia) | lia]|].
    split; [exact Hih|]. split; [exact (wf_wb _ _ _ HW)|]. split; [exact (wf_pb _ _ _ HW) | exact (wf_hb _ _ _ HW)]. }
  cellS Hz dsl_strstart C172. cellS Hz dsl_hash_shift C144. cellS Hz dsl_window C96. cellS Hz dsl_ins_h C128.
  unfold cell in C172, C144, C96, C128.
  open_sl HSL.
  fwa_hide.
  runC_open s 40%nat [false; false; false; false; false; false]
    [RVal (shE 144); RVal (ELit 0); RVal (SE 144); RVal (EVar 44); RVal (ELit 0); RVal (shE 96); RVal (ELit 0);
     RVal (SE 96); RVal (EVar 34); RVal (EVar 41); RVal (ELit 0); RVal (EVar 43)]
    (SPA ++ KPA ++ [(15, EVar 42)])
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
     (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537); (41%nat, 65537); (42%nat, 65537); (43%nat, 65536);
     (44%nat, 32)]
    [ds_strstart s; ds_lookahead s; ds_ins_h s; ds_hash_shift s].
  (*               (AU-only layout; this run,        sdc1 / sdc3: 12 access goals, 6 range goals, 4 fb goals,
     26 vb goals, 18 side conditions; ob_rg / ob_fb / ob_vb / ob_sc as their prefix, then goal ranges) *)
  6: acc_open. 15-17: (try symexF_acc; runC_tail). 12-14: (try symexF_acc; runC_tail).
  9-11: (try symexF_acc; runC_tail). 6-8: (try symexF_acc; runC_tail).
  5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
      unfold rg_goal; cbn [fst snd]; symex_cbn;
      repeat match goal with |- context [Z.to_nat ?e] =>
        let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n end).
  8-10: (try (split; [lia|]); try (split; [lia|]); symex_auto; runC_tail). 5-7: (try (split; [lia|]); try (split; [lia|]); symex_auto; runC_tail).
  4: (cbn [fb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I).
  6-7: (try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto; runC_tail).
  4-5: (try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto; runC_tail).
  3: (cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I).
  20-28: (symex_auto; runC_tail). 12-19: (symex_auto; runC_tail). 3-11: (symex_auto; runC_tail).
  2: (ob_pins; runC_tail).
  1: sc_open. 18: (symex_auto; runC_tail). 17: (symex_auto; runC_tail). 16: (symex_auto; runC_tail).
  15: (symex_auto; runC_tail). 14: (symex_auto; runC_tail). 13: (symex_auto; runC_tail).
  12: (symex_auto; runC_tail). 11: (symex_auto; runC_tail). 10: (symex_auto; runC_tail).
  9: (symex_auto; runC_tail). 8: (symex_auto; runC_tail). 7: (symex_auto; runC_tail).
  6: (symex_auto; runC_tail). 5: (symex_auto; runC_tail). 4: (symex_auto; runC_tail).
  3: (symex_auto; runC_tail). 2: (symex_auto; runC_tail). 1: (symex_auto; runC_tail).
  all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => runC_tail end).
  (*             (   ): one sentence per side goal (10), in the original order; the main goal is not swept *)
  1: try solve [sc_close].
  1: try solve [sc_close].
  1: try solve [sc_close].
  1: try solve [sc_close].
  1: try solve [sc_close].
  1: try solve [sc_close].
  1: try solve [sc_close].
  1: try solve [sc_close].
  1: try solve [sc_close].
  1: try solve [sc_close].
  all: try solve [ubs_close].
  fwa_unhide.
  lazymatch goal with HR : regs_ok _ _ ?R, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|];
    split; [eapply SREGS_via; [exact HSR | exact Hfr | reflexivity]|];
    split;
    [ unfold SetDict6aB.IREGSA; repeat match goal with |- _ /\ _ => split end;
      let Ax := fresh "Ax" in lazymatch goal with |- getr _ ?r = _ => symex_reg HR r as Ax end;
      rewrite Ax; rewrite ?szwrap32_small by lia; first [reflexivity | f_equal; lia]
    | split; [exact HIV | fr_weak Hfr] ]
  end.
Qed.

(** + 0x6d0 .. fill_window (l.96986-     ): strstart = str (through s2), lookahead = 2 (through ra), each behind its
    shadow check (s1, t5); s2 := t5 (lookahead's shadow address, kept across the call); a0 = s; the call
    (ra = + 0x6f8) *)
Lemma oh_exitA : forall regs m s v,
  SRI m s -> SC s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.SetDict6aB.SREGS S sp regs -> KREGS regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v -> 0 <= v <= 65536 ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateSetDictionary + 0x6d0)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fill_window) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ SRI m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_lookahead (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_strstart s v) 2)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateSetDictionary + 0x6f8)) : word) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 180) / 2 ^ 3 + 2147450880)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 10; 18]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(S + 172, 4); (S + 180, 4)] m m'.
Proof using HFW HF HD2 PV2 HROM ROM_local HUB HSHW HAM AMEMCPY AMEMSET HUBT HINP RBUF HLFimg HFRimg HFRap HFRb HFR
            H160 H168 H176.
  intros regs m s v HRI HK HSR HKR O13 Hv. prepC m s HRI.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  pose proof HSR as (P2 & P22 & P23 & P26 & P27 & P19 & P21 & P25 & P20 & P24 & P8).
  pose proof HKR as (Q1 & Q9 & Q18 & Q30).
  fwa_hide.
  runC_open s 16%nat [false; false] [RVal (ELit 0); RVal (ELit 0)]
    (SPA ++ KPA ++ [(13, EVar 41)])
    [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
       (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537); (41%nat, 65537)]
    [v].
  (*               (AU-only: ob_sc as sc_open, then goal ranges; this run: 5 side conditions) *)
  6: (ob_acc; runC_tail). 5: (ob_rg; runC_tail). 4: (ob_fb; runC_tail). 3: (ob_vb; runC_tail).
  2: (ob_pins; runC_tail). 1: sc_open. 4-5: (symex_auto; runC_tail). 1-3: (symex_auto; runC_tail).
  all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => runC_tail end).
  (*             (   ): one sentence per side goal (7), in the original order; the main goal is not swept *)
  1: try solve [sc_close].
  1: try solve [sc_close].
  1: try solve [sc_close].
  1: try solve [sc_close].
  1: try solve [sc_close].
  1: try solve [sc_close].
  1: try solve [sc_close].
  all: try solve [ubs_close].
  fwa_unhide.
  lazymatch goal with HR : regs_ok _ _ ?R, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    eexists R, _; split; [exact Hms|];
    split;
    [ apply SRI_lookahead; [apply SRI_strstart; [exact HRI | exact HK]|];
      unfold SetDict6aA.SC, FillWin6aA.CSTL in HK |- *; dsred; clear - HK; tauto |];   (*     speed: the twin's clear - HK (whole-context tauto was the 68.7 s sentence) *)
    let A1 := fresh "A1" in let A10 := fresh "A10" in let A18 := fresh "A18" in
    symex_reg HR (1%bv : reg) as A1; symex_reg HR (10%bv : reg) as A10; symex_reg HR (18%bv : reg) as A18;
    split; [rewrite A1; apply bv_eq; vm_compute; reflexivity|]; split; [exact A10|];
    split; [rewrite A18; first [reflexivity | f_equal; lia]|];
    split; [fr_weak Hfr|];
    repeat (apply agree_out_wbytes; [| rewrite ?length_Z_to_le_bytes; cbn; lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                     | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat];
                                       repeat first [apply sub_franges_here; lia | apply sub_franges_later]]);
    apply agree_out_refl
  end.
Qed.

(** + 0x6f8 (behind the second fill_window, l.96996-     ): lookahead's shadow check through s2, t5 := s2,
    a5 = lookahead (through slot 152), a0 = strm (slot 160), s2 = the strstart cell's address (slot 176), ra = s
    (slot 168); loop again (+ 0x500) while lookahead > 2, else on to the tail (+ 0x788) *)
Local Ltac check_fin Q9 :=
  lazymatch goal with HR : regs_ok _ _ ?R, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|];
    let A15 := fresh "A15" in let A10 := fresh "A10" in let A1 := fresh "A1" in let A18 := fresh "A18" in
    let A30 := fresh "A30" in
    symex_reg HR (15%bv : reg) as A15; symex_reg HR (10%bv : reg) as A10; symex_reg HR (1%bv : reg) as A1;
    symex_reg HR (18%bv : reg) as A18; symex_reg HR (30%bv : reg) as A30;
    split; [rewrite A15; rewrite ?szwrap32_small by lia; reflexivity|];
    split; [rewrite A10; reflexivity|];
    split;
    [ unfold KREGS; split; [rewrite A1; first [reflexivity | f_equal; lia]|];
      split; [rewrite (Hfr 9%bv eq_refl); exact Q9|];
      split; [rewrite A18; first [reflexivity | f_equal; lia] | rewrite A30; first [reflexivity | f_equal; lia]]
    | fr_weak Hfr ]
  end.

Lemma oh_checkA : forall regs m s,
  SRI m s -> SC s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.FillWinModel.fw_wf ws hs s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.SetDict6aB.SREGS S sp regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 172) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 180) / 2 ^ 3 + 2147450880) ->
  sslots m LSL ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateSetDictionary + 0x6f8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if 3 <=? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateSetDictionary + 0x500)) : word)
                       else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateSetDictionary + 0x788)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead s) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm /\ KREGS R
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 10; 11; 15; 18; 30]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HFW HF HD2 PV2 HROM ROM_local HUB HSHW HAM AMEMCPY AMEMSET HUBT HINP RBUF HLFimg HFRimg HFRap HFRb HFR
            H160 H168 H176.
  intros regs m s HRI HK HW HSR Q9 Q18 HSL. prepC m s HRI. open_wf HW.
  pose proof HSR as (P2 & P22 & P23 & P26 & P27 & P19 & P21 & P25 & P20 & P24 & P8).
  cellS Hz dsl_lookahead C180. unfold cell in C180.
  pose proof (slot160 m s HRI) as S160. pose proof (slot168 m s HRI) as S168. pose proof (slot176 m s HRI) as S176.
  unfold cell in S160, S168, S176.
  open_sl HSL.
  fwa_hide.
  destruct (Z.leb_spec 3 (ds_lookahead s)) as [L3|L3].
  - runC_open s 16%nat [false; true]
      [RVal (ELit 0); RVal (SE 180); RVal (EVar 41); RVal (EVar 37); RVal (SE 172); RVal (EVar 32)]
      (SPA ++ [(9, shE 172); (18, shE 180)])
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
       (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537); (41%nat, 65537)]
      [ds_lookahead s].
    (*               (AU-only: ob_fb / ob_sc as their prefix, then goal ranges; this run: 4 fb goals, 8 side
       conditions) *)
    6: (ob_acc; runC_tail). 5: (ob_rg; runC_tail).
    4: (cbn [fb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I).
    6-7: (try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto; runC_tail).
    4-5: (try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto; runC_tail).
    3: (ob_vb; runC_tail). 2: (ob_pins; runC_tail).
    1: sc_open. 7-8: (symex_auto; runC_tail). 5-6: (symex_auto; runC_tail). 3-4: (symex_auto; runC_tail).
    1-2: (symex_auto; runC_tail).
    all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => runC_tail end).
    (*             (   ): one sentence per side goal (5), in the original order; the main goal is not swept *)
    1: try solve [sc_close].
    1: try solve [sc_close].
    1: try solve [sc_close].
    1: try solve [sc_close].
    1: try solve [sc_close].
    all: try solve [ubs_close].
    fwa_unhide.
    check_fin Q9.
  - runC_open s 16%nat [false; false]
      [RVal (ELit 0); RVal (SE 180); RVal (EVar 41); RVal (EVar 37); RVal (SE 172); RVal (EVar 32)]
      (SPA ++ [(9, shE 172); (18, shE 180)])
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 63); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
       (38%nat, 2 ^ 63); (39%nat, 32769); (40%nat, 65537); (41%nat, 65537)]
      [ds_lookahead s].
    (*               (AU-only: ob_fb / ob_sc as their prefix, then goal ranges; this run: 4 fb goals, 8 side
       conditions) *)
    6: (ob_acc; runC_tail). 5: (ob_rg; runC_tail).
    4: (cbn [fb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I).
    6-7: (try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto; runC_tail).
    4-5: (try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto; runC_tail).
    3: (ob_vb; runC_tail). 2: (ob_pins; runC_tail).
    1: sc_open. 7-8: (symex_auto; runC_tail). 5-6: (symex_auto; runC_tail). 3-4: (symex_auto; runC_tail).
    1-2: (symex_auto; runC_tail).
    all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => runC_tail end).
    (*             (   ): one sentence per side goal (5), in the original order; the main goal is not swept *)
    1: try solve [sc_close].
    1: try solve [sc_close].
    1: try solve [sc_close].
    1: try solve [sc_close].
    1: try solve [sc_close].
    all: try solve [ubs_close].
    fwa_unhide.
    check_fin Q9.
Qed.

End SDC.
End FXG.
