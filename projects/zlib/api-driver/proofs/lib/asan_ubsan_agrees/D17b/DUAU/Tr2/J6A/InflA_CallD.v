(*                      (                          helper;                      ;            row): AU twin by the 11-15 Both
   route (port_r4 +            , retarget_r5 +            ;                          ,                   ), then                 
   (REVIEW decisions / fixed-table aliases / AddrAUo struct names / comment addresses): {}. Dis compare AU r2 vs 17b Both:
   EQUAL up to addresses (                   ,          ; data objects EQUAL). *)
(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                               2 border Require(s) re-pointed at the twin's D17b/ texts, 2 line(s) changed; nothing else differs *)
(* s5 (                ), seat of the Both/ layer,             the BOTH image's twin of                   (template md5
   2a0fcdd9), a MIDDLE text (no machine step of its own: it chains seat A2's lv_tailA, lv_T6okA, lv_T6fA and
   lv_T7A_fake). DRAFT. The Require lines were pointed at the Both texts by                            
   WHAT CHANGES AGAINST THE TEMPLATE (each from the both heads of seat A2's InflA_LvR7a / LvR4a / LvR8a and the both
   LFIXLA / LVARSA of Both.J6A.InflCtx6a):
   - tail_uwA: no stale next (`exists R' M4 rt`, the record `irset_ret r rt`); at updatewindow's entry the both code
     has have in s5 (x21: the template had the shadow base there and have in x27), flush in s3 (x19: the template had
     left there), NF in s11 (x27: the template x25), ret in s10 (x26: the template x23); no register holds left or
     the shadow base;
   - uw_ret_okA: the register premises are lv_T6okA's and lv_T7A_fake's: x8 sp, x9 FA, x24 the shadow of NF, x27 NF,
     x10 = 0, x21 have, x19 flush, x26 ret;
   - uw_ret_failA: the bound is on have (the template: on left), and the register premises are x8, x9, x24, x27 NF,
     x10 = rv, x21 have.
   The posts of the two return legs are the template's word for word (a0 at the return is the ABI's register).
   The template's header follows. *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_CallD.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G6 case R and the UWC socket (g-residue,           ): the legs around updatewindow on the
   fake-frame path, for the shared top (      's        cut, note uwc-cut-1853):
   - tail_uwA: the loop left (SLeave) and the model's leave_need is true: lv_tailA's uw branch, to updatewindow's entry,
     with every register the call and the legs after it read;
   - uw_ret_okA: updatewindow returned 0 at lv5_RU: lv_T6okA, then the return block (lv_T7A_fake), a0 = retvA;
   - uw_ret_failA: it returned nonzero: lv_T6fA (mode := MEM), then the return block, a0 = Z_MEM_ERROR.
   r1 (case D,           ): uw_ret_failA's post also keeps gp / tp, as uw_ret_okA's (r2). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Infl6B. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Infl6C.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Lv5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Lv6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Lv7a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR7a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_CallB.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section CallD.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Hypothesis ADLER : adler32_run6aF_any.
  Hypothesis CRC : crc32_run6aF.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation R0 := (ca_R0 v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation P0 := (ca_P0 v). Local Abbreviation NI := (ca_NI v).
  Local Abbreviation NO := (ca_NO v). Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v). Local Abbreviation FK := (ca_FK v).

  (** the loop left and updatewindow is called: to its entry *)
  Lemma tail_uwA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (w0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs)
                          (R2 : bvmap 5 word) (M2 : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.loop_postA v w0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.SLeave (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) R2 M2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 M2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallB.lv_bndA v s c r ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LvR3a.needvA v s r = true ->
    (* THE BOTH IMAGE (s5): no stale next: the witnesses are R', M4 and rt (the template: R' M4 n0 rt) and the leave's
       record is `irset_ret r rt` (the template: `irset_ret (irset_next r n0) rt`) *)
    exists R' M4 rt,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_leave) M2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_updatewindow) M4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.sL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR s r) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR c r) r) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LvR6a.cLA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR s r) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR c r) r)
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_ret r rt)) M4
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out CSP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK ++ [(ZP, 112); (S, 7176)]) M2 M4 /\ (forall x, M2 x <> None -> M4 x <> None)
      (* THE BOTH IMAGE (s5; seat A2's lv_tailA): the call's ra is x1; after the call the leave reads s1 (FA), s5
         (x21: have: the both code saves have there before the call), s3 (x19: flush), s10 (x26: ret) and, for the
         return block, s0 / s8 (the shadow of NF) / s11 (x27: NF). No register holds left, out or the shadow base.
         The template (zlib 1.4 on ASan): s3 = left, s11 = have, s5 = SHB, s7 (x23) = ret, s9 (x25) = NF *)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lv5a.lv5_RU /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw CSP /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ZP /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ZP /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw NF /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_flush v)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 4.
  Proof.
    intros RNG w0 s c r R2 M2 FP HLP TABS B Hnv.
    destruct HLP as ((rt & HM) & _ & _ & HRL).
    cbn [wset_r w_s w_c w_r] in HM.
    pose proof HRL as (LF & LV & H26). cbn [w_r] in H26.
    (* the both LFIXLA: x2 CSP, x8 sp, x9 FA, x18 ZP, x21 SHB, x27 NF, x24 the shadow of NF, x3, x4, x1 FK *)
    destruct LF as (G2 & G8 & G9 & G18 & G21 & G27 & G24 & G3 & G4 & G1).
    destruct B as (Hput & Hnx & Hhv & Hlo & Hn & Hout & Hhd & Hbt & Htin & Htout & Htot & Hw & Hfl' & Hck & Hla & Hmd
                   & Hob & Hhv4 & Hret & Hws).
    destruct (lv_tailA v ADLER CRC RNG s c r rt R2 M2 C FP HM HRL TABS Hput Hnx Hhv Hlo Hn Hout Hhd Hbt Htin Htout
                Htot Hw Hfl' Hck Hla Hmd Hob Hhv4 Hret Hws)
      as (M4 & HM4 & AG4 & GR4 & TU & _).
    (* lv_tailA's call branch: x1 = lv5_RU, x10 = ZP, x11, x12, x21 = have, x19 = flush, x20 = out - left, and the
       frame lv_call_frame (2, 3, 4, 8, 9, 18, 24, 26, 27 are outside it) *)
    destruct (TU Hnv) as (R' & MS & U1 & U10 & U11 & U12 & U21 & U19 & U20 & Fr).
    exists R', M4, rt. split; [exact MS|]. split; [exact HM4|]. split; [exact AG4|]. split; [exact GR4|].
    split; [exact U1|]. split; [rewrite (Fr 2%bv eq_refl); exact G2|]. split; [exact U10|]. split; [exact U11|].
    split; [exact U12|].
    split; [rewrite (Fr 8%bv eq_refl); exact G8|]. split; [rewrite (Fr 9%bv eq_refl); exact G9|].
    split; [rewrite (Fr 18%bv eq_refl); exact G18|]. split; [exact U21|].
    split; [rewrite (Fr 24%bv eq_refl); exact G24|]. split; [rewrite (Fr 27%bv eq_refl); exact G27|].
    split; [exact U19|].
    split; [rewrite (Fr 26%bv eq_refl); exact H26|].
    split; [rewrite (Fr 3%bv eq_refl); exact G3 | rewrite (Fr 4%bv eq_refl); exact G4].
  Qed.

  (** updatewindow returned 0 *)
  Lemma uw_ret_okA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs) (rtw : Z) (R : bvmap 5 word)
                            (M : word -> option byte) (flagp : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_ret r rtw)) M -> FK = NF -> sp < 2 ^ 47 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallB.fkfA v M flagp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallB.fkpA v RNG flagp ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r <= NI -> - 2 ^ 31 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r < 2 ^ 31 ->
    (* THE BOTH IMAGE (s5; seat A2's lv_T6okA and lv_T7A_fake): NF in x27, have in x21 (no shadow base premise: x21
       is have at updatewindow's return), flush in x19, ret in x26. The template: x25 NF, x21 SHB, x19 left, x27
       have, x23 ret *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw NF ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_flush v) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r) ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lv5a.lv5_RU) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.land (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 (Z_to_bv 5 1))) (-2))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lv7a.lv_memEF M NF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF) flagp) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LvR4a.retvA v r)
      /\ (forall q o, In (q, o) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_saved -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' (Z_to_bv 5 q) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 (Z_to_bv 5 q))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 4.   (* r2: gp / tp kept *)
  Proof.
    intros RNG s c r rtw R M flagp FP HM HK Hsp (WNs & C56 & WF) (Hfl & DFS & DFN & AmL & Rfl) Hlo Hout Hhv Hret
      G8 G9 G24 G27 G10 G21 G19 G26.
    (* lv_T6okA (both): x26 = retvA, x1 = FK, every register outside [1; 10; 11; 12; 17; 26] kept *)
    destruct (lv_T6okA v RNG s c r rtw R M C FP HM Hlo Hout Hhv Hret G9 G10 G21 G19 G26)
      as (R1 & MS1 & B26 & B1 & Fr1).
    destruct (lv_T7A_fake v RNG s c (irset_ret r rtw) R1 M (retvA v r mod 2 ^ 64) flagp C FP HM HK Hsp WNs C56 Hfl DFS DFN AmL WF Rfl
                ltac:(rewrite (Fr1 8%bv eq_refl); exact G8) ltac:(rewrite (Fr1 24%bv eq_refl); exact G24)
                ltac:(rewrite (Fr1 27%bv eq_refl); exact G27) B1 ltac:(rewrite zw_mod; exact B26)
                ltac:(apply Z.mod_pos_bound; lia))
      as (R' & MS & D2 & D10 & Dsv & DF).
    exists R'. split; [eapply mstepsF_trans; [exact MS1 | exact MS]|].
    split; [exact D2|]. split; [rewrite D10, zw_mod; reflexivity|]. split; [exact Dsv|].
    split; [rewrite (DF 3%bv eq_refl), (Fr1 3%bv eq_refl); reflexivity | rewrite (DF 4%bv eq_refl), (Fr1 4%bv eq_refl); reflexivity].
  Qed.

  (** updatewindow returned nonzero: state->mode := MEM, Z_MEM_ERROR *)
  Lemma uw_ret_failA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs) (R : bvmap 5 word)
                              (M : word -> option byte) (flagp rv : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M -> FK = NF -> sp < 2 ^ 47 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallB.fkfA v M flagp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_CallB.fkpA v RNG flagp ->
    (* THE BOTH IMAGE (s5; seat A2's lv_T6fA): the bound is on have (the template: `0 <= ir_left r < 2 ^ 31`); NF in
       x27, have in x21. The template: x25 NF, x21 SHB, x19 left *)
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r <= NO -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r < 2 ^ 31 -> 0 <= rv < 2 ^ 64 -> rv <> 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw NF ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw rv -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r) ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lv5a.lv5_RU) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.land (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 (Z_to_bv 5 1))) (-2)))
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lv7a.lv_memEF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.MEM)) NF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF) flagp) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode s OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.MEM) c r) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.MEM))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_MEM_ERROR mod 2 ^ 64)
      /\ (forall q o, In (q, o) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_saved -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' (Z_to_bv 5 q) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 (Z_to_bv 5 q))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 4.   (* r1 (case D,           ): gp / tp kept, as uw_ret_okA *)
  Proof.
    intros RNG s c r R M flagp rv FP HM HK Hsp (WNs & C56 & WF) (Hfl & DFS & DFN & AmL & Rfl) Hput Hl Hrv Hrv0
      G8 G9 G24 G27 G10 G21.
    (* lv_T6fA (both): x26 = Z_MEM_ERROR, x1 = FK, every register outside [1; 10; 11; 17; 26] kept *)
    destruct (lv_T6fA v RNG s c r R M rv C FP HM Hput Hl Hrv Hrv0 G9 G10 G21)
      as (R1 & MS1 & HM1 & B26 & B1 & Fr1).
    pose proof (ia_S v C) as (CS1 & CS2 & CS3). pose proof (ia_NF v C) as (CN1 & CN2 & CN3).
    pose proof (ia_d_sS v C) as DSS.
    assert (AG : agree_out [(S + 8, 4)] M (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 MEM))).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; lia |].
      rewrite length_Z_to_le_bytes'. intros x Hx. cbn [in_franges]. left. cbn in Hx. lia. }
    assert (C56' : cell s6a_segs (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 MEM)) (NF + 56) 8 flagp).
    { apply (cell_agree_out _ _ _ _ _ _ _ AG); [| lia | unfold IA_NFR in CN2; lia | exact C56].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]]. cbn in Hy.
      destruct (DSS y ltac:(lia)) as (_ & _ & N). apply N. unfold IA_NFR. lia. }
    destruct (lv_T7A_fake v RNG (iset_mode s MEM) c r R1 (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 MEM))
                (Z_MEM_ERROR mod 2 ^ 64) flagp C FP HM1 HK Hsp
                ltac:(intros x Hx; apply wbytes_grows; exact (WNs x Hx)) C56' Hfl DFS DFN AmL
                ltac:(intros x Hx; apply wbytes_grows; exact (WF x Hx)) Rfl
                ltac:(rewrite (Fr1 8%bv eq_refl); exact G8) ltac:(rewrite (Fr1 24%bv eq_refl); exact G24)
                ltac:(rewrite (Fr1 27%bv eq_refl); exact G27) B1 ltac:(rewrite zw_mod; exact B26)
                ltac:(apply Z.mod_pos_bound; lia))
      as (R' & MS & D2 & D10 & Dsv & DF).
    exists R'. split; [eapply mstepsF_trans; [exact MS1 | exact MS]|].
    split; [exact HM1|]. split; [exact D2|]. split; [exact D10|]. split; [exact Dsv|].
    split; [rewrite (DF 3%bv eq_refl), (Fr1 3%bv eq_refl); reflexivity | rewrite (DF 4%bv eq_refl), (Fr1 4%bv eq_refl); reflexivity].
  Qed.
End CallD.
End FXG.
