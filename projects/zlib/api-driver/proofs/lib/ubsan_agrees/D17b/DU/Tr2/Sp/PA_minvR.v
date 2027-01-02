(*                         for        (claim              ,            ,    ): D17b/DU/Tr2/Sp/PA_minvR.v =       's
   D17b/DP/Tr2/Sp/PA_minvR.v (pre-C1 md5             ; the C1 text              differs only by the 7th pactx_ok name, and
   the UBSan pactx_ok keeps 6 conjuncts) carried to the r2 UBSan vocabulary D17b/DU/Tr2/{PSpFrame, ArmStmtP},
   D17b/DU/Sp/USpPres, the DU Tr2/Sp twins PA_fr_lib / PA_minv (         ,              /             ), PA_lib
   (            ) and the UBSan image modules (AddrU, DUImg, DU RMalloc* / StdioFiles / RDriver_kit / RDriver_iface), by
                                     
   CHANGED STATEMENTS (UBSan frame values): armX's V window [sp + 520, sp + 1168) -> [sp + 504, sp + 1152)
   (DU P_V_OFF = 504, VSIZE 648), and armX_V_r2 : 504 = P_V_OFF /\ 1152 = P_V_OFF + 648. Every other statement as DP. *)
(*                          (api r2         , lps         ): D17b/DP/Tr2/Sp/PA_minvR.v = the 11-15 D17b/DP/Sp/PA_minvR.v (md5                                 ) RETARGETED to the r2 vocabulary
   D17b/DP/Tr2/{PSpFrame, ArmStmtP, PSpInv} (and the Tr2/Sp twins of the retargeted library) by                         ;
   every proof change after the import swap is marked (*         ... *) in place. *)
(* mmap-port             P ({02,13,14} plain, dsl_step a real function) twin of A_minvR.v (md5         ), by                  
   (U -> P names; frame facts V 448 -> 496, dsl_step frame 320 -> 304, junk 216 -> 200, target_run 1200 -> 1248, saves 1096 -> 1144). *)
(*                       Orig r1 (inlined design, V = SPF + 536): (1) armX: the V window is [sp + 536, sp + 1184) = [P_V_OFF, P_V_OFF + 648) (the twin had the patched 496 / 1144); (2) minvc_close_lib takes ONE more premise, PCONSTS_any F m-prime, LAST (ArmStmtP r1 MemInvPc has the constant band after vm_wf; appended last, unit-d A_closeXP form). *)
(* [comment removed for export]






 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RMallocRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RMallocTree. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_kit. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_lib PA_minv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_PA_minvR () := KReplay.lz_vm "##T'I99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4Spec5Stdio9stdout_st00C:!sqVD17b2DU:!st$Files;!sy&fileI47Corelib4Init5Logic2ex00I45stdpp9bitvector;definitions2bv00K!sc+7Numbers7BinNums1N02!sD=8positive!sKI3!ts29Datatypes4list00!u;83and00C!wDV3Lib4Step8rw_cells!w?_5DUImg5psegs!vO>Z!v&I1!xrj:file!uS%!v|=bool!v|/!u'6!w#X!{E0o_activeC56Stdlib6ZArith6BinInt1Z3add!vW@1!tR\6Prelim7zlength!uBb6so_buf!slb8so_first!vxflbf_nl!~B:q00!w:<4landC!~`@;bv_unsigne!we-!}W82I!}<Z5Cells4cell00K!skf5!tx<3nat!}9/!sE71!u^B1C!sF+5Lists7ListDef6!x?$nC!se;6!z>h8to_bytes!xE<2leK!~LA!ux3!#8_+1K!#6d;1C>!#4C\3Tr22Sp8PA_minvR6AMinvR;TransportsR?!#7-&!sa%'!uV>t!sB<6of_natC!y\`:!tU%size!#9P_>!uH+bound!#5R<pow!v{~rtsR6pr_imgC4!tQ&9micromega;ZifyClasses7rew_iff!sMB9and_morph!sOB6eq_iff!z+:q01!sfB5mkrelC!se78iff_refl!tQCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#3e?!#75<>pow_pos_nonneg!#7w74True!sj>:pow!sf9!tU,:comparison!sp>7!sL%eI!ui5:ZM!ut,!s\$!zo$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#AE<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#;i<!v>%!t8J5!t8E3!t8<6option02!x9<8B!v;&C!zb@CZ!sT$Checker_sound!#;gA1!sxA=!sx0C!{><4find!xuF3!sJF7!sJF6!#D38or!#MT95False00!#6`73not!#KN^=RMalloc_iface=r!s3%static!#N%d:PAEF_BLOCK".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** the exclusion set of a library-calling arm: stack below / V window of target_run's frame, scratch payload intervals, the tick counter *)
Definition armX (lo sp : Z) (S : list (Z * Z)) (a : Z) : Prop :=
  (lo <= a < sp \/ sp + 504 <= a < sp + 1152) \/ (exists iv, In iv S /\ fst iv <= a < snd iv) \/ (PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12).
(*              (DU): the V window at r2 UBSan values: [sp + P_V_OFF, sp + P_V_OFF + 648) = [sp + 504, sp + 1152)
   (r2 plain: [sp + 520, sp + 1168); 11-15: [sp + 536, sp + 1184)) *)
Lemma armX_V_r2 : 504 = P_V_OFF /\ 1152 = P_V_OFF + 648. Proof. split; reflexivity. Qed.

Section AMinvR.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME_S : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.

  Section TransportsR.
    Variables (lo hi sp : Z) (S : list (Z * Z)) (st : PState) (LB LA LBL : list block) (m m' : mem).
    Let L := LB ++ LA ++ LBL.
    Hypothesis HP : RHEAP st L m.
    Hypothesis SI : scr_ivs LA S.
    Hypothesis CE : ATOP <= lo.
    Hypothesis LOHI : lo <= hi.
    Hypothesis PR : rpres L sp (armX lo hi S) m m'.

    Let SF := scr_facts_of st LB LA LBL S m HP SI.

    (** image data outside the allocator statics and the tick counter rides through *)
    Lemma pr_img : forall a, AddrU.img_lo <= a < AddrU.img_hi -> AddrU.seg2_lo <= a -> ~ ralloc_static a -> ~ (PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12) ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
    Proof.
      intros a Ha H35 NS NP. pose proof ATOP_lo as AL. apply PR; [Lia.lia| right; left; split; [Lia.lia| exact NS]|].
      intros [X|[X|X]]; [Lia.lia| | exact (NP X)].
      destruct X as (iv & Hiv & R). destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). Lia.lia.
    Qed.

    (** a block of L outside the scratch tail rides through *)
    Lemma pr_blk : forall b a, In b L -> ~ In b (scr_tail LA) -> blk_addr b <= a < blk_addr b + blk_size b ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
    Proof.
      intros b a Hb NT Ha. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (R1 & R2 & R3 & R4 & R5).
      apply PR; [Lia.lia| right; right; exists b; split; [exact Hb| exact Ha]|].
      intros [X|[X|X]]; [Lia.lia| | unfold PAEF_BLOCK in X; Lia.lia].
      destruct X as (iv & Hiv & R). destruct (sf_blk _ _ _ SF iv b Hiv Hb NT). all: Lia.lia.
    Qed.

    (** the 16-byte header of any arena block rides through *)
    Lemma pr_hdr : forall b a, In b LA -> blk_addr b <= a < blk_addr b + 16 -> 16 <= blk_size b ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
    Proof.
      intros b a Hb Ha SZ. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      assert (HbL : In b L) by (unfold L; apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (R1 & R2 & R3 & R4 & R5).
      apply PR; [Lia.lia| right; right; exists b; split; [exact HbL| Lia.lia]|].
      intros [X|[X|X]]; [Lia.lia| | unfold PAEF_BLOCK in X; Lia.lia].
      destruct X as (iv & Hiv & R). destruct (sf_hdr _ _ _ SF iv b Hiv Hb); Lia.lia.
    Qed.

    Lemma rw_cells_agree' : forall A cs,
      rw_cells psegs m A cs ->
      (forall a, A <= a < A + Z.of_nat (cells_size cs) -> m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None)) ->
      rw_cells psegs m' A cs.
    Proof.
      intros A cs [[Hwf HB] HW] AG. split; [split; [exact Hwf|]|].
      - destruct HB as (B0 & B1 & BB). split; [exact B0|]. split; [exact B1|]. intros i Hi. rewrite <- (BB i Hi). unfold mrd.
        rewrite cells_bytes_length in Hi by assumption. destruct (AG (A + Z.of_nat i) ltac:(Lia.lia)) as [E _]. rewrite E. reflexivity.
      - destruct HW as (W0 & W1 & WW). split; [exact W0|]. split; [exact W1|]. intros i Hi. destruct (AG (A + i) ltac:(Lia.lia)) as [_ W]. apply W, WW, Hi.
    Qed.

    Lemma bytes_at_agree' : forall A bs,
      bytes_at psegs m A bs -> (forall a, A <= a < A + Z.of_nat (length bs) -> m' (wa a) = m (wa a)) -> bytes_at psegs m' A bs.
    Proof.
      intros A bs (H0 & H1 & HB) AG. split; [exact H0|]. split; [exact H1|]. intros i Hi. rewrite <- (HB i Hi). unfold mrd.
      rewrite (AG (A + Z.of_nat i) ltac:(Lia.lia)). reflexivity.
    Qed.

    Lemma arena_chain_R : forall head ar LA', arena_chain psegs m head ar LA' -> (forall b, In b LA' -> In b LA) -> arena_chain psegs m' head ar LA'.
    Proof.
      intros head ar. revert head. induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA'] CH SUB; cbn in CH |- *; try exact CH.
      destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
      exists next. split.
      - eapply rw_cells_agree'; [exact CELLS|]. cbn [cells_size csize Nat.add]. intros a Ha.
        apply (pr_hdr (b', A, sz)); [apply SUB; left; reflexivity| cbn; Lia.lia| cbn; Lia.lia].
      - apply IH; [exact CH'|]. intros b0 Hb0. apply SUB. right. exact Hb0.
    Qed.

    Lemma librep_R : forall d ps, librep m d ps LA LBL -> arena_blocks_of d LA -> librep m' d ps LA LBL.
    Proof.
      intros d ps LR ABO. pose proof ATOP_lo as AL. apply (LR_FRAME_S m m' d ps LA LBL LR); [| exact ABO]. intros a Ha.
      destruct Ha as [Ha|[Ha|Ha]].
      - destruct Ha as (b & Hb & Hr). apply (pr_blk b); [unfold L; apply in_or_app; right; apply in_or_app; right; exact Hb| exact (lbl_not_tail st LB LA LBL m b HP Hb)| exact Hr].
      - destruct Ha as (b & Hb & Hr). apply (pr_blk b); [unfold L; apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb| exact (lib_arena_not_tail st LB LA LBL m b HP Hb)| exact Hr].
      - unfold PDSL_STATICS in Ha. apply pr_img; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK; Lia.lia.
    Qed.

    Lemma statics_ptrs_R : forall cs, rw_cells psegs m (PDSL_STATICS + 8) cs -> Z.of_nat (cells_size cs) <= 80 -> rw_cells psegs m' (PDSL_STATICS + 8) cs.
    Proof.
      intros cs RW SZ. eapply rw_cells_agree'; [exact RW|]. intros a Ha. unfold PDSL_STATICS in Ha.
      apply pr_img; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK; Lia.lia.
    Qed.

    Lemma stdout_ptr_cells_R : stdout_ptr_cells m -> stdout_ptr_cells m'.
    Proof.
      intros [U1 U2]. split.
      - eapply rw_cells_agree'; [exact U1|]. cbn [cells_size csize Nat.add]. intros a Ha. unfold PGOT_STDOUT in Ha.
        apply pr_img; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK; Lia.lia.
      - eapply rw_cells_agree'; [exact U2|]. cbn [cells_size csize Nat.add]. intros a Ha. unfold PSTDOUT_CONST in Ha.
        apply pr_img; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK; Lia.lia.
    Qed.

    Lemma prelro_cells0_R : prelro_cells0 m -> prelro_cells0 m'.
    Proof.
      intros UR a Ha. unfold PRELRO_LO, PRELRO_HI in *.
      destruct (pr_img a ltac:(Lia.lia) ltac:(Lia.lia) ltac:(unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia) ltac:(unfold PAEF_BLOCK; Lia.lia)) as [E _].
      unfold wa in E. unfold wz in UR |- *. rewrite E. apply UR. exact Ha.
    Qed.

    Lemma bytes_at_blk_R : forall b A bs, In b L -> ~ In b (scr_tail LA) -> blk_addr b <= A -> A + Z.of_nat (length bs) <= blk_addr b + blk_size b ->
      bytes_at psegs m A bs -> bytes_at psegs m' A bs.
    Proof.
      intros b A bs Hb NT LOb HIb BA. eapply bytes_at_agree'; [exact BA|]. intros a Ha. apply (pr_blk b); [exact Hb| exact NT| Lia.lia].
    Qed.

    Lemma rw_cells_blk_R : forall b A cs, In b L -> ~ In b (scr_tail LA) -> blk_addr b <= A -> A + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b ->
      rw_cells psegs m A cs -> rw_cells psegs m' A cs.
    Proof.
      intros b A cs Hb NT LOb HIb RW. eapply rw_cells_agree'; [exact RW|]. intros a Ha. apply (pr_blk b); [exact Hb| exact NT| Lia.lia].
    Qed.

    Lemma stdout_file_R : forall so, stdout_file m so -> stdout_file m' so.
    Proof.
      ltac2:(KReplay.run1z (kr_t_PA_minvR ()) [] "#%g,p%1p%2p%3p'2g0000g001;S10p,1mf0O2g002NS11g002hS12g003KS13g003iS14Q!s%1g004NS15O1O1S16O1S17O1!s4%8O1S19O1S1:Q1:Q11Q!s/'g0053S1;Q12Q13Q!sY%S1<O1S1=Q1=!sR$=Q1=g005SS1>g005nS1?g0074S1@p,1mg008<S1A!t`58ZS1BQ1B!s:'B!s+'B!s51!u+&CO1S1DO1S1E!u1%!s$9S1Fg009?S1Gf3g00:QS1Hg00;1S1Ig00;OS1Jf5O1g00<XS1KQ!tj3!t_/B!s>1!s%%D!t6%L!tUAM!t#48!sC,NO1S1OO2S1Pg00=5S1Qn010!s#$20100Q1HQ1IQ!ty%Q1KQ1Mg00=SS1RQ!u>$>[S1Sf5O1O2S1TO2Q!sh00!sh4M!sG:g00?aS1U!sL%!v%;!s22!v+/4!wh+VO1S1W!v2=!sL%X!t41B!sq1B!s84!swDY!uM3MQ1O!t3$5O1f2!u]+@iS1Z!u]/V!sf%[!s6$B!s%~!v?'\!uAA!s$AS1]!u_01f1O;O4Q!},$B2S1^!u]%BLS1_g00BjS1`Q19f3O2!w94!~a$a!t%,b!yW$O3S1cQ1>Q1?Q!}t%!z5%CTS1dg00D4S1eg00E9S1fg00F>S1gQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%Dg00F]O1!s$~!s$~!s$~!s$~!s$~!s$&S1h!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~1O1S1i!#nU%G<S1jQ1eO1O3S1kO4S1lQ1>Q1^!#m?$G\S1mQ1<g00H;S1nQ1IQ!#i?&f0O3g00H[S1o!s;'1O3!#ci$IcS1pQ1TQ1OO2!su$HQ!#l8'J?S1qO3!s=$;Q1IO1Q1Sf6O1Q1j!s5$O3pB1000O2!s$'i208bufbytespB0120O2i214tail!s6$1O2i224mode!s6$!sZ$35flag!sW%3Q10p,2m'f2O2f0!#pL1Q!#p20!#e,1FQ1Gf3!#kj+7O1Q1PQ!#lu<7!#lu&Q1R!vR&7!#lk$r!#lk?7!#lk>Q1U!sG%XQ!#jeHQ1Z!sW%[Q!#h];Q!#gj%!xe,Q!x`$Q!x[+7!x['Q!xV%7!xV+Q1pQ1r!xQ2!t?$!xL58!xL?!x@'!x8'!x0'!whR4!vg,8!whC8!wh58!wh%s!wh@8!whC8!whS8!whD^!sP$_Q!#m8$4O2Q!#lq'!x&B8!x&28!x&1s!x&28!x&99!x&U!|{+6!|{/!x0D6!w/,:!x0C:!x05:!x0%t!x0@:!x0C:!x0S:!x0R6!x0N:!x02:!x01t!x02:!x09;!x0O!wqI7!vp,;!wqC;!wq5;!wq%u!wq@;!wqC;!wqH!#7`'Z!sW%!wqN7!wqN;!wq2;!wq1u!wq2;!wq9<!wqM!|s+:!|s%!wwA9!vv,=!wwC=!ww5=!ww%v!ww@=!wwC=!wwH5!ww,=!wwR9!wwN=!ww2=!ww1v!ww2=!ww9>!wwG!w`@:!v_,>!w`C>!w`5>!w`%w!w`@>!w`C>!w`H!#7G'Z!sW%!w`62!w`::!w`N>!w`2>!w`1w!w`2>!w`9?!w`E!|Q+>!|Q+!wf5<!ve,@!wfC@!wf5@!wf%x!wf@@!wfC@!wfH8!wf,@!wf:4!wf:<!wfN@!wf2@!wf1x!wf2@!wf9A!wf?!wO7=!vN,A!wOCA!wO5A!wO%y!wO@A!wOCA!wOH!#6l'Z!sW%!wO65!wO:=!wO4!$1W,Q1dQ1eQ1fQ1if1O2Q!#N~'!sr,!wu4!uo$f1!wu+A!wu1y!wu2A!wu9B!wu=!|U+B!|U%!w~2?!v},C!w~CC!w~5CO1!t3%!w{<C!w{CC!w{H;!w{,C!w{:7!w{:@!w{L4!w{JD!w{$4!w{+D!w{1R!sM/!x/2D!x/9E!x/?!uH4A!uHL5!uHJE!uH$5!uH+E!uH9E!uH6E!uH9F!uH;!zO+F!zO%!uQ1C!uQL8!uQJH!uQ$8!uQ+H!uQ9H!uQ6H!uQ9I!uQ=!t~>9!t~JI!t~$9!t~+I!t~9I!t~6I!t~9J!t~9!wO+J!~x3!u/1;!u/JL!u/$<!u/+L!u/9L!u/6L!u/9M!u/;!tP:M!tP$=!tP+M!tP9M!tP6M!tP9N!tP7!vW+N!{$+!tY4O!tY$?!tY+O!tY9P!tY6P!tY9Q!tY9!sv1Q!sv6Q!sv9R!sv5!uO+R!uO%!t#-S!t#6T!t#9U!t#5g00J_S1zQ!$R:3!#HI&!#HR42m'!#`m4YO!#:BA!sG$!#:B0YO1O2S1{O!#:E>!s^$!#:E>!sG$!#VyN!sW$!#`mE!ud-MQ!#fg$|!{H<!uB$!#Cd,Y!ym1{!wh2Y!wh9ZO!#[|S!s-&3fQQ!x50!x+ET!w',X!x+CX!x+5X!x+%}!x+@X!x+CX!x+SXO!#R;PTO!#:V2!x3=X!x32X!x31}!x32X!x39Y!x3UfM!x'$!wzES!vy,W!wz9S1~!sJ2!w}1W!w}$!#Sf$!w\2S21!sa2!x$5S2!wR+U!sJ%!x'5S23!x-2O!x-,W!x-9S24!x1<S!x1NW!x12W!x1020!x12W!x19X!x1MfI!x%-!wx6R!vq,V!|tCV!wu5V!wu%5!|t@V!|tCV!|tHN!wl,V!|t:JO;S26!wl8R!wlNV!wl2V!wl15!wl2V!wl9W!wlEfEg00K9S27!w`5Q!v_,U!w`CU!w`5U!w`%8!w`@U!w`CU!w`HM!w`,U!w`:IO;S29!w`8Q!w`/S2:!zf3!#E+0EO!#E+,S2;O4S2<!x8<!u|$fE!x8+U!x8%S2=!x;'8!x;$S2>!x>,U!x>9V!x>5S2?O2S2@O2S2AO2S2BO2g00KTS2CQ1FQ29fA!tX$!#7H$Ff0O2S2Dg00MCS2Ef0!w|$Fg00M_S2Fg00N?S2GQ26!tv$!y@$g00OH!#T'0SQ1~Q21Q22Q!#4z524fKO;S2HfCO5!tI'QQ1FO2S2I!s4$K!tk$FQ2GQ2!#LF$2g00PT!$bF&!$cv$2J!s6$8O1S2KO2S2L!t^&Q1S2Mf2g00RWS2NQ1>Q!t#21hO1S2!vw$PQ2LO2S2!xU$!sO11!$c\14Q1\O1S2R!ta$!tQ$SO1S2TO2S2U!sn$O2S2Vg00S>S2WQ2IQ2Q!sy1If0i241x!|o$4Q2TO1S2XO2S2Y!sg$g00SgS2Z!sb$Ig00TMS2[p-0Q2I!~3$!s1%Q2IO3eO3g00TgS2\!x4$!t6%If0!t'&!s4$!$f4$ULS2]Q1pf1f0O2O1i251y!sM$5!tX'PQ2Yg00UjS2^!su'!s%/K!t%0!s19K!sS&2[!tE%VP!tP+W3Q1K!tM&4O2i261m!s]$6i271n!s1$7S2_!vD$F!sh%!y'$Q2OQ2Xg00WWS2`g00X<S2a!tg,2!x@%!t_82a!so&2Ff0O!#>o&4S2bQ1hQ2T!sD'TO2O<OBS2cQ2L!s%$!s>%L!#6F%I!s=%O3eO<O6f0O4S2dQ2VQ!yt%!|K%3O2S2eQ2Ef3Q2PO2S2f!yj&!s;'U!y7%gQ2W!s;$f!sA,YO2Q2Z!s6$eQ!x_&e!x_,eQ2e!x_$Q!xZ+2E!u`0E!s=']Q2E!xU'!xP/S2hf3f3!uQ%f3O2!xa%Q2c!uJ$2O4S2iQ2gg00X[Q2JQ!|c%j!t%$QQ2JO2S2k!}d&2KO2!s?'LO2!#3u&l!s/'m!sN'!s\$ng00YCS2og00Y_!t&%f1O3pB0000i282Ha!ts$8S2pQ2nQ2o!sf'!t'+pB1!sF$qf1Q2[g00ZCg00Zi!t4'O2Q2keO1S2rQ2l!v'$jg00[JS2sO1Q1;Q2sO1g00\6Q1If1O2S2tg00\TS2uQ1I!sB$]2S2vg00]VS2w!s;'^AS2xg00^`S2yQ2yg00_@S2zg00_`S2{Q!sQ&Q2xQ!sG$Q!sB$`DS2|!sB;hS2}!{~%aSS2~!{R'S30g00b6S31g00b]!s>$5O2S32O4g00c@S33O7S34Q!t&9Q!s}$Q32g00c`S35g00dGS36!s<$0Q!t9%!{V$3O4Q!ss%7O7S38g00djS39Q2yO1Q!uM9!tDA!u>&!$|z2!s%$N!#62&!#68%3:O2Q31Q32!tU&!uGCQ35!t/@!s%=!#7V+!s$;S3;O!tV'O7S3<O8g00eL!t_,zO2S3=g00enf0f2!|S$Hg00f`S3>!#BK&g00g@f0f2O2Q3>O3dg00g!zI%Qf1O3O4S3?i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x!~$%<!sr$>Q2DQ2Ef0Q2UO2S3@O2S3A!#46%3:f1!}Q$f1Q!uL$2S3B!|P-<f0f8f4O2i2=7__arith!t8$=i2>6__sat7!s6$>i2?!s6%6!s6$?!s<'@3Ha0!s3$@i2A2B!s2%!tN-!}A$Ef2!tN&eQ!#6%%iQ2gQ2jQ2mQ2pQ2qQ!}`$p-0!}c%Q!}^/Q2tQ!}M&Q2v!y/9!z`934g00hKS3C!sE7f3O6S3DO7Q!{O+!{8[!s%8EO1S3!%+o=S3F!{^2S3GO8Q3=Q3!w$%9!xu%!xl%!xd%i2B4__p!xr%B!vO'>Q2D!#qF$pQ3Ff1O2S3H!xX/!s+$Bf0Q2Ef8!yB$!xh$3!x]%!x=%!xI/!xB%!x<'!s{$!x,H!s%+!x6Y38!wR'g00hoS3I!#639iSS3J!xyO!xIVB!s+7!s/%!%0^,S3KO1S3!%0p3S3M!#5+2!z&%!u,}!%/i:B!u61a!ty5N!s95OO2S3P!u72!|V94O6S3Q!uR~!u@4!w57RO2S3S!u#H5O6S3TO7!#3>;!s]96O6S3U!#:;F!#<R$!ymK!s/$!#30@VO2!su-7O1S3WO2S3X!#=Q,YO7!s$&6!#3LB!#3D$i2C4__p!#G/$Ci2D4__p3!s4$Di2E4__p4!s4$E!~833Ag00j7S3Z!#89&Mf1O2!#;4$!s:+O!s:$3!s:0R!s:$4O2Q1>f5!#::$1KQ3VQ3W!#:@$[!#Vv&g00jQS3\!#4v'!#4|1!s+$C!s+$D!s+$E!#l?$3Vf8!#9m$8!t%$R!t%$S3]!s;/!#Q<$6O1S3^O2S3_!sC-!#OR5!z:'3K!wd7`!sY,2S!s;'aO2S3b!#6g%6!#6gFg00jnS3cg00kGS3df2O1O1!#6sG!#;}pDQ37!#;],!#7+8!~5X!|#?!s%'!#4<6eO2S3fQ3XO3!~@2Q!{VM!{N%!vO->f1Q3@O!#si'KQ3e!yC&g!zz,!z?B!#<C&!sd%!uK&C!u,%hO2S3i!#=-$1Ff8!x|&4!x|GQ3c!tf+g00l_S3j!tk&k!#B6+1KQ3jQ!t7%l!|F$1eO5i2F1B!sm$F!#Mb$i2G1!#Mm$GO4Q27Q2:Q2Bf=!s1$<Q2AQ2CQ1MQ2;f9!v9%!tG$Mf0O2S3mQ!#[G'M!#Z&%!#]~-F!#]~-!wx$!}v$Q2Mf1!#Rt,M!#?~$n!~S+!ss%1iO1S3oO2S3pO2S3q!wV%!sN+P!~u%rQ2WQ3nQ3qQ!si1!#UD-OO1S3sO2S3t!#SJ$3n!sT$[p-0Q3n!#SJ'!s=$!#SJB2hf1f1!#S&%1O2Q3pQ3tQ!#X`^2_!u$$M!#Wy&MO2Q3oQ3sQ2`Q!#WoKbQ1iQ1O!sk'O!#WW$!#W4'3uQ3rQ!~oo!#=@FMO2S3v!#FM1w!#;sL3v!sp'O!#QG,!#44-<!~DC!sd$>Q!zm+!yP$Q!#La33f1O2!}8-@Q3BeQ!vT$!#6HswQ3DO7S3x!u=,G!#4[I!#IQ'3m!|G%yQ!#IJ<3!ud$S3z!uT$3!uT1H!uT,!#Hqex!#8fB!#D4P3Q!#B/R3`!#AC'3a!yB2!tIQT!z]NP!tA'^!tA`!#DmM3SQ!#Cf,!#F+S7O6Q!#DBT!#;j%B012D!s+$Ei2H4__p!#ap$H!yZ63y!#Cf$f3!#Vi%bO!#D6'f4!s:&_!s:-!#C}%3]!s:$1>f6Q!#C|+Q!#CwN!s+$H!#C}'3!#R`%R!s0+O!s0+M!#=c$!|/%7!|/1cQ3df1!#BK$!|8-!|/{!{pf3f!zM'h!zM0!#AAZ3y!x//i!wOH!w=&g!vw/4!vw3!#Im%k!#\x,!#@5+!tT$8!s+$!#?}&=Q2@f5!s1$>Q2?f1f0O4!s$3i2I2F6!s^$Ii2J2F!sp%J!#ia$n20!#ww&12!s/&i2K1H!sK$Ki2L2F!#LF$L!sW=!sR'M2F!#M$$M!sR'11!sR;N2F!#Mb$N!s~+!sR<O2F!#Zb$O!s~C!s+$0!sx7124!sL11!sLH2!sLH3!sLCi2P2so!s2$Po").
Qed.
  End TransportsR.

  (** closing [MemInvPc] after a library-calling arm segment *)
  Lemma minvc_close_lib : forall F (d d' : DS) st st' m m' S (c c' : vmc) LA LBL errv',
    (* the opened invariant at m *)
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> librep m d (pws c) LA LBL ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    stdout_ptr_cells m -> prelro_cells0 m -> stdout_file m (ps_so st) ->
    pactx_ok F ->
    (* the segment *)
    rpres (ac_lb F ++ LA ++ LBL) (ac_sp F) (armX (ac_lo F) (ac_sp F) S) m m' -> scr_ivs LA S ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> ps_so st' = ps_so st ->
    RHEAP st' (ac_lb F ++ LA ++ LBL) m' -> allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' -> rw_cells psegs m' RERRNO [C4 errv'] -> rauxv_ok m' (ac_ab F) ->
    scratch_ok m' d' LA ->
    VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d ->
    PCONSTS_any F m' ->   (* Orig r1: the constant band at m-prime, LAST *)
    MemInvPc librep hp F d' st' m' c'.
  Proof.
    intros F d d' st st' m m' S c c' LA LBL errv' V REL WF CH HP LR PAY CFG IB1 IB2 IB3 UP UR SO
           AOK PR SI MI' ST' HSO HP' ALLOCINJ' ERR' AUX' SCR' V' REL' WF' EAR EHV EA EH ET EB EP EC BAND'.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (lb_not_tail st (ac_lb F) LA LBL m (ac_buf F) HP INB) as BNT.
    assert (INBL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    exists LA, LBL, errv'.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|]. split; [exact BAND'|].
    split. { rewrite EAR, EA. eapply (arena_chain_R (ac_lo F) (ac_sp F) (ac_sp F) S st (ac_lb F) LA LBL m m' HP SI CE ltac:(Lia.lia) PR); [exact CH| intros b Hb; exact Hb]. }
    split; [exact SCR'|].
    split; [exact HP'|].
    split. { unfold pws. rewrite EHV. apply (LR_VM m' d d' (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             eapply (librep_R (ac_lo F) (ac_sp F) (ac_sp F) S st (ac_lb F) LA LBL m m' HP SI CE ltac:(Lia.lia) PR); [exact LR| eapply arena_chain_blocks_of; exact CH]. }
    split; [exact ALLOCINJ'|].
    split; [rewrite HSO; eapply (stdout_file_R (ac_lo F) (ac_sp F) (ac_sp F) S st (ac_lb F) LA LBL m m' HP SI CE ltac:(Lia.lia) PR); exact SO|].
    split. { rewrite EP. eapply (bytes_at_blk_R (ac_lo F) (ac_sp F) (ac_sp F) S st (ac_lb F) LA LBL m m' HP SI CE ltac:(Lia.lia) PR (ac_buf F));
               [exact INBL| exact BNT| unfold zlength in *; Lia.lia| unfold zlength in *; rewrite to_bytes_length; Lia.lia| exact PAY]. }
    split. { rewrite EC. eapply (bytes_at_blk_R (ac_lo F) (ac_sp F) (ac_sp F) S st (ac_lb F) LA LBL m m' HP SI CE ltac:(Lia.lia) PR (ac_buf F));
               [exact INBL| exact BNT| exact IB1| unfold zlength in *; rewrite to_bytes_length; Lia.lia| exact CFG]. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [exact ERR'|].
    split; [eapply (stdout_ptr_cells_R (ac_lo F) (ac_sp F) (ac_sp F) S st (ac_lb F) LA LBL m m' HP SI CE ltac:(Lia.lia) PR); exact UP|].
    split; [eapply (prelro_cells0_R (ac_lo F) (ac_sp F) (ac_sp F) S st (ac_lb F) LA LBL m m' HP SI CE ltac:(Lia.lia) PR); exact UR|].
    split; [exact MI'|]. split; [exact ST'|]. exact AUX'.
  Qed.

  (** [presP F (winVP F)] from the arm's client preservation *)
  Lemma presP_armR : forall F st LA LBL m m' S,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> rpres (ac_lb F ++ LA ++ LBL) (ac_sp F) (armX (ac_lo F) (ac_sp F) S) m m' ->
    scr_ivs LA S -> (forall iv, In iv S -> True) ->
    presP F (winVP F) m m'.
  Proof.
    intros F st LA LBL m m' S HP AOK PR SI _ a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    pose proof (scr_facts_of st (ac_lb F) LA LBL S m HP SI) as SF.
    unfold pclient, winVP, plib_w, GLOBALS_TOP, PRELRO_LO, P_V_OFF, PLIB_W_LO, PLIB_W_HI in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply PR; [exact Ha| left; Lia.lia|]. intros [X|[X|X]]; [Lia.lia| | unfold PAEF_BLOCK in X; Lia.lia].
      destruct X as (iv & Hiv & R). destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). Lia.lia.
    - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5).
      apply PR; [exact Ha| right; right; exists b; split; [exact HbL| exact Hr]|]. intros [X|[X|X]]; [Lia.lia| | unfold PAEF_BLOCK in X; Lia.lia].
      destruct X as (iv & Hiv & R). destruct (sf_blk _ _ _ SF iv b Hiv HbL (lb_not_tail st (ac_lb F) LA LBL m b HP Hb)); Lia.lia.
    - apply PR; [exact Ha| right; left; split; [Lia.lia| intros R; apply NU; right; left; exact R]|].
      intros [X|[X|X]]; [Lia.lia| | apply NU; left; unfold PAEF_BLOCK in X; Lia.lia].
      destruct X as (iv & Hiv & R). destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). Lia.lia.
  Qed.
End AMinvR.
