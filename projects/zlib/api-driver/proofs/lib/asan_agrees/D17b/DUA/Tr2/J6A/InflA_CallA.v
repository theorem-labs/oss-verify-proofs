(*            (shared C5               , rules               ):                               ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate InflateInvApi
  InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbLib6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_En1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_En5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_En6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_En7a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmT6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflLoopTH6a.
(*                  , driver world: the loop is InflLoopTH6a.loop_stmtATH (no input-pad NU premise), as in the lead
   tree's text; my minigzip edition used HNE-2 A7's InflLoopTHN6a with NU *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmt.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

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
  Lemma call_loopA : forall (RNG : footprint) (s : inflate_state) (c : icall) (R : bvmap 5 word)
                            (M : word -> option byte),
    IAFP v RNG -> CMEMA v s c M ->
    (forall r o, In (r, o) ia_saved -> cell s6a_segs M (sp - IA_SAVE + o) 8 (bv_unsigned (getr R0 (Z_to_bv 5 r)))) ->
    (forall x : word, shadow_of NF <= bv_unsigned x < shadow_of NF + 8 -> M x <> None) ->
    (* zlib 1.4 (                 ): flush in s6 (x22) *)
    getr R 2 = zw FA -> getr R 8 = zw sp -> getr R 9 = zw FA -> getr R 18 = zw ZP -> getr R 22 = zw flush ->
    getr R 21 = zw SHB -> getr R 10 = zw FK -> getr R 3 = getr R0 3 -> getr R 4 = getr R0 4 ->
    (FK = 0 /\ NF = FA - 64 /\ CSP = FA - 64 \/ 0 < FK /\ NF = FK /\ CSP = FA) ->
    0 < ZA -> 0 < ZF -> HEAD <= is_mode s <= MEM -> 0 <= is_hold s < 2 ^ 64 -> 0 <= is_bits s < 64 ->
    ic_next_in c = 4 -> ic_next_out c = 0 -> ic_avail_in c = NI - 4 -> ic_avail_out c = NO ->
    LXA v (W1A s c) -> pinvc NI NO WN TOT0 (W1A s c) ->
    (* rT: the tables' zero shadow across the entry's change and a loop frame with put <= NO *)
    (forall (M1 M2 : word -> option byte) (p : Z), p <= NO ->
       agree_out (en_F v ++ [(S + 8, 4)]) M M1 -> (forall x, M x <> None -> M1 x <> None) ->
       MFRAMEA v (ir_put (w_r (W1A s c))) p M1 M2 -> Ck6aStmt.ck_tabs_shz0 M2) ->
    (* rH: the heap fact across the same change *)
    (forall (M1 M2 : word -> option byte) (p : Z), p <= NO ->
       agree_out (en_F v ++ [(S + 8, 4)]) M M1 -> (forall x, M x <> None -> M1 x <> None) ->
       MFRAMEA v (ir_put (w_r (W1A s c))) p M1 M2 -> HPS v RNG M2) ->
    let '(stop, w') := inf_loop ivar_16 flush (W1A s c) in
    exists R2 M2,
      mstepsF s6a_segs RNG (mkst R (zw en_SMRET) M s6a_rom) (mkst R2 (zw (stop_pcA stop)) M2 s6a_rom)
      /\ loop_postA v (W1A s c) stop w' R2 M2
      /\ exists M1, agree_out (en_F v ++ [(S + 8, 4)]) M M1 /\ (forall x, M x <> None -> M1 x <> None)
                    /\ MFRAMEA v (ir_put (w_r (W1A s c))) (ir_put (w_r w')) M1 M2.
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
