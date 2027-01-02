(*                      (                          helper;                      ;            row): AU twin by the 11-15 Both
   route (port_r4 +            , retarget_r5 +            ;                          ,                   ), then                 
   (REVIEW decisions / fixed-table aliases / AddrAUo struct names / comment addresses): {}. Dis compare AU r2 vs 17b Both:
   EQUAL up to addresses (                   ,          ; data objects EQUAL). *)
(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* A2 (             )            (RELEASE work,             's cut                                 ): the BOTH image's
   twin of                  , a MIDDLE text (no machine step of its own: it chains                              and the
   loop statement). WHAT CHANGES AGAINST THE TEMPLATE: the Requires of bound texts take `.Both.`; the premise on flush's
   register is `getr R 19 = zw flush` (the template: `getr R 22`), as the both ia_entry takes it. The both ia_entry's
   two last entry facts are a frame cell (FA + 512) and a register (x29) where the template had two frame cells: the
   proof takes them by position and builds the both ENTRYA from them, so its text is unchanged. *)
(*                    driver (unpadded) world, second mechanical pass: 0 range pairs, 0 lower bounds, 0 guards *)
(*                    driver (unpadded) world, mechanical part: the InflateNoUnder Require dropped; ivar_ref -> ivar_16 (2) *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_CallA.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G6 case R (g-residue,           ): the machine whole call, the twin of           's Section Call.
   call_loopA (Infl6C.call_loop's twin): from __asan_stack_malloc_0's return (en_SMRET) through the entry
   (InflA_En7a.ia_entry) and the arms' loop (InflCtx6a.loop_stmtA, a Section hypothesis until every arm lands) to the
   loop's stop: inf_leave or the return block, with loop_postA.
   rT (            ,           ,                  (1); g-residue's item 4): the loop is InflArmT6a.loop_stmtAT, the
   crc tables' T-variant. Its KEEP premise at the entry's memory M1 comes from a premise on M: the tables' zero shadow
   in every memory reached from M by the entry's change (en_F, the mode word) then a loop frame with put <= NO.
   rH (g-residue,           ,              (c)): the loop is InflLoopTH6a.loop_stmtATH HPS, the read-through heap
   fact HPS next to the tables' shadow; its premise HPK is CKK's twin (                         at the instance). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate InflateInvApi
  InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_En1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_En5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_En6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_En7a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflArmT6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflLoopTH6a.
(*                  , driver world: the loop is InflLoopTH6a.loop_stmtATH (no input-pad NU premise), as in the lead
   tree's text; my minigzip edition used HNE-2 A7's InflLoopTHN6a with NU *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section CallA.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable HPS : icvA -> footprint -> (word -> option byte) -> Prop.
  Hypothesis LOOPTH : InflLoopTH6a.loop_stmtATH HPS.   (* rH: the T-variant loop with the heap fact read through *)
  Hypothesis HD0 : ca_hd v = 0.   (* InflCtx6a r10: no gz_header, as the loop statement asks *)
  Local Abbreviation sp := (ca_sp v). Local Abbreviation R0 := (ca_R0 v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation WN := (ca_WN v). Local Abbreviation TOT0 := (ca_TOT0 v). Local Abbreviation flush := (ca_flush v).
  Local Abbreviation ZA := (ca_fa v). Local Abbreviation ZF := (ca_ff v). Local Abbreviation NF := (ca_NF v).
  Local Abbreviation CSP := (ca_CSP v). Local Abbreviation FK := (ca_FK v). Local Abbreviation FA := (fa_ofA (ca_sp v)).

  (** from stack_malloc's return, the entry and the loop, to the loop's stop (Infl6C.call_loop's twin) *)
  Lemma call_loopA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (R : bvmap 5 word)
                            (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.CMEMA v s c M ->
    (forall r o, In (r, o) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_saved -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_SAVE + o) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 (Z_to_bv 5 r)))) ->
    (forall x : word, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF <= bv_unsigned x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF + 8 -> M x <> None) ->
    (* the both image (A2           ): flush in s3 (x19), as Both/J6A/InflA_En7a.ia_entry takes it; the template had
       flush in s6 (x22) *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ZP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FK -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 3 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 4 ->
    (FK = 0 /\ NF = FA - 64 /\ CSP = FA - 64 \/ 0 < FK /\ NF = FK /\ CSP = FA) ->
    0 < ZA -> 0 < ZF -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.HEAD <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.MEM -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_hold s < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_bits s < 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_in c = 4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out c = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_in c = NI - 4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_out c = NO ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s c) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvC.pinvc NI NO WN TOT0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s c) ->
    (* rT: the tables' zero shadow across the entry's change and a loop frame with put <= NO *)
    (forall (M1 M2 : word -> option byte) (p : Z), p <= NO ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En6a.en_F v ++ [(S + 8, 4)]) M M1 -> (forall x, M x <> None -> M1 x <> None) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.MFRAMEA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s c))) p M1 M2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 M2) ->
    (* rH: the heap fact across the same change *)
    (forall (M1 M2 : word -> option byte) (p : Z), p <= NO ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En6a.en_F v ++ [(S + 8, 4)]) M M1 -> (forall x, M x <> None -> M1 x <> None) ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.MFRAMEA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s c))) p M1 M2 -> HPS v RNG M2) ->
    let '(stop, w') := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.inf_loop OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 flush (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s c) in
    exists R2 M2,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En1a.en_SMRET) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.stop_pcA stop)) M2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.loop_postA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s c) stop w' R2 M2
      /\ exists M1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En6a.en_F v ++ [(S + 8, 4)]) M M1 /\ (forall x, M x <> None -> M1 x <> None)
                    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.MFRAMEA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En5a.W1A s c))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w')) M1 M2.
  Proof.
    intros RNG s c R M FP HM Csv WSH G2 G8 G9 G18 G21 G25 G10 G3 G4 HK HZA HZF Hm Hhold Hbits Hni Hno Hai Hao HX HP
      CKK HPK.
    destruct (ia_entry v RNG s c R M C FP HM Csv WSH G2 G8 G9 G18 G21 G25 G10 G3 G4 HK HZA HZF Hm Hhold Hbits
                Hni Hno Hai Hao)
      as (R1 & M1 & MS1 & HM1 & HR1 & C488 & C504 & AG1 & GR1).
    assert (HE1 : ENTRYA v (W1A s c) R1 M1).
    { split; [exact HM1|]. split; [exact HX|]. split; [exact HR1|]. split; [exact C488 | exact C504]. }
    pose proof (LOOPTH v RNG (W1A s c) R1 M1 (fun p M2 Hp HMF => CKK M1 M2 p Hp AG1 GR1 HMF)
                  (fun p M2 Hp HMF => HPK M1 M2 p Hp AG1 GR1 HMF) HD0 C FP HE1 HP) as L.
    destruct (inf_loop ivar_16 flush (W1A s c)) as [stop w'].
    destruct L as (R2 & M2 & MS2 & HLP & HMF).
    exists R2, M2. split; [eapply mstepsF_trans; [exact MS1 | exact MS2]|].
    split; [exact HLP|]. exists M1. split; [exact AG1|]. split; [exact GR1 | exact HMF].
  Qed.
End CallA.
End FXG.
