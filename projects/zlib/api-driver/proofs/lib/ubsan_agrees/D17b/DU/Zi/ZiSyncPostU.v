(*                      (G11,                 ): A_close (11-15 U-frame kit, unbuilt on r2) -> D17b/DU/Sp/A_closeL (      , the same pure list lemmas under the same names): the Require and 1 qualified uses. *)
(*                  , zlib 1.4: the heap / hook side of inflateSync's POST on the UBSan image (ZiStmt2DU.zi_hook_post), the U twin of                   (its text with U's names),
   apart from the walk (DU/Zi/ZiSyncU) so the three build side by side.
   [sync_post_nohook]: the paths that run no hook (Z_BUF_ERROR, Z_DATA_ERROR): the memory moved in the frame, the
   state struct and the z_stream only.
   [sync_post_hit]: the found path: the walk's prefix (a munch), then the hooked inflateReset's own post (taken as its
   opened conjuncts), then the tail's six stores (a munch); the D-state and the block lists are the reset's. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq Prog.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZRepU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZiStmtDU ZiStmt2DU HookU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require Import HookRawU ZiRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require A_closeL.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require Import ZiCopyWalkULem.   (* as ZiReset2UProof's posts *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiReset2UProof.   (* zi_hook_pre_c, the reset's PRE at a call *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZiSyncPostU () := KReplay.lz_vm "#$,lI99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec6DState6dstate00C!srV6Malloc8ProgDeps4bptrI8!tcYZlib2zt00!sg_4zobj00!v7W4!v4$P!v4%!s,%00I47Corelib4Init9Datatypes4list!vT`<!s,%Blocks5blockI45stdpp9bitvector;definitions2bv00K!t_+7Numbers7BinNums1N02!sD=8positive!sKI3!uo<6option!v9/!tX4Z00C<!wHVD17b2DU3Tr22Sp9ZiStmt2DU;zi_hook_preC46Stdlib5Lists4List2InC5!s=&6ZArith6BinInt1Z2le!wkk8blk_addr!t;<3add!wh>Z!wCI1!u#psiz!uxX3Lib5Frame5munchK!{qA2!|9=prod!zx/!sF81C!{c@;bv_unsigne!w$A3!tvB1!v&bwmonoC:!{D]5DUImg5psegs!tZ[3Mem7mem_inv!uFa3stk!x$25Logic2eq00!{O<6modulo!wP@1!s~83and00!v__=R!{J%_iface5RHEAPC!xc;3appC;!#4:`7LibRepP7lbl_relC!#<ed8d_b!}Y$!sr_5VmRep>!v'$inj_cells!zYe:PAEF_BLOCK!sse8!ss$EXT!ze[4Step8rw!uTe:!yN&Rep6RERRNOI!|I[Cells4cell00K!skf2!uN_;!uN&Tree8rauxv_ok!w5[8RunConst4ATOP!#=\e8!#=\$DU:ZI_STACK_U!#<-<pow!#8V@7Z_to_bv!xwj4RATP!vJ[2FP4frm0!~nf9d_sched32!#@W=t!t7i!#6;$n!#C$o9ZI2_TICKS!#8C+!#C#$7ListDef6Forall0!vLg5d_cfg!so_7Arm!sw$ids_ok!#8p^2Zi>ZiReset2U!sb$=!#F,,_c!}@d7ATOP_l!#?[_>!#;z/PGRHEAP!#9y$_range_proof!#H'69in_or_appK!#>f7or!#4m`!#=e0<r!tc-I!t?;0!tY<1!#75f4!skg!#E?W!#Q;%relim7zlength!v{W6Common3Dsl8DslBytes4byte!ssf!#3N$sched_ext!#Dl9x!#SC=3nat00!#C:;6!un&!sF13Nat3subK!s|@2!sEA!y5h5C!#5:93map!#:]@D!#L5,_in!{M%!sYA:bv_modulusC!w178eq_ind_r!#<#Abv_wrap!#9V;9mod_small!~d+9micromega;ZifyClasses7rew_iff!#J;<of_nat!#=|<max!sC=sub!tOB5mkrel!v'87iff_sym!t,34Znat5Nat2Z7inj_iff!#3I8eq01!tMB6mkapp!#=?+5!t0$8PeanoNa!zf+!tQ>;inj_sub_!v#6!sM-9is_nonneg!vL<8max_spec!u&69SatDivModCZ_mod!sr&!syC>pow_po!tI'!~=84True!#P,=:pow!sf+!tg4:ZM!vv,!s_$!}?$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!sR66VarMap1t03!sD@!sbA2I!sD?!v@75Tauto8GFormula08I!ugC7!sQ'0C!su;5eKind!#Zq<uni!t\?4kind!u`8!t|35!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp2!#9b<!v>%!t8J5!t8E7!t8<!#ee&2!skE3!x\<8B!v^&!sH6!{i-CZ!sT$Checker_sou!y9?bool!#a+>!sF$1!t@A=!t@0!sR6!|%&4find!#;F@@!#PG%!#a|5!#5/,3and01!#H8mA!#H8$fram!#H2%K!#>{9!#M7&!#Gsm@rclient_write_ok!#^e<fst!sC=snd!#Svi5RLIBC!#TkkCTX!srj:RSSP_GUARD!sxj8RGOT_SSP!#?O9x01!xyC!#hzaB!#^t&_transport!#6lE6!sJF!tgb=disjoint_fromC!#Ha_:!uX%size!#Wx^2Zi;ZiSyncPostU8!s0'D!vb5_n!#`<j>!#`<&!~~%!#f9eRAUXV_CELL!#8^D4!#CE;7div_mod!#H173no!#IQ>ul!sC=div!sC<=mod_pos_bound!sMAneg!sM25!uW$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#:h;:comparison!#Fq=7!sL%eK!#:o?!#Dt/3!#>^C!#Eq%4!x;>3Pol!#BHG7!#?tH!#AxE5!#J275False00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section SyncPost.
  Context {rc : runConstT}.

  (** the D-state a hookless path leaves (zliftD's counter store of the same count) *)
  Lemma sd_alloc_n_self0 : forall (d : DS), sd_alloc_n d (d_alloc_n d) = sd_alloc_n (sd_blocks d ([] ++ d_blocks d)) (d_alloc_n (sd_alloc_n d (d_alloc_n d))).
  Proof. intros []; reflexivity. Qed.
  Lemma d_alloc_n_sd : forall (d : DS) x, d_alloc_n (sd_alloc_n d x) = x.
  Proof. intros [] x; reflexivity. Qed.
  (** rw_cells_transport with the cells' size given (ZiReset2UProof's, its text) *)
  Lemma rw_cells_transport_n : forall W (m m' : mem) A cs n, Z.of_nat (cells_size cs) = n ->
    rw_cells psegs m A cs -> munch W m m' -> wmono psegs m m' -> disjoint_from W A n -> rw_cells psegs m' A cs.
  Proof. intros W m m' A cs n E H MU WM D. eapply rw_cells_transport; [exact H| exact MU| exact WM|]. rewrite E. exact D. Qed.

  (** ** the post of a path that runs no hook: the D-state and the block lists are the entry's *)
  Lemma sync_post_nohook : forall (d : DS) (st : PState) (LB LBL : list block) (m m' : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
      (lo ab pv S rcv : Z) (errv : word) (ist : inflate_state) (sb pb : block)
      (P : mem -> (N -> option block) -> list (N * (bptr * Z)) -> list N -> Prop)
      (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
    zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
    In sb LBL -> blk_addr sb <= S -> S + 7176 <= blk_addr sb + blk_size sb ->
    (forall a, S <= a < S + 7176 -> fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
    In pb LB -> blk_addr pb <= pv -> pv + 112 <= blk_addr pb + blk_size pb ->
    munch [(bv_unsigned sp + -64, bv_unsigned sp); (S, S + 7176); (pv, pv + 112)] m m' -> wmono psegs m m' ->
    mem_inv psegs m' -> stk psegs m' lo (bv_unsigned sp) ->
    -2^31 <= rcv < 2^31 ->
    P m' (bmap (d_blocks d) LBL) [] [] ->
    zi_hook_post (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m
      ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv (sd_alloc_n d (d_alloc_n d)) st P
      (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1' a2' a3' a4' a5' a6' a7'
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
          FR (ret_pc ra) fc None m' (seg_rom psegs)).
  Proof.
    intros d st LB LBL m m' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo ab pv S rcv errv ist sb pb P
      t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
      PRE SBin SB0 SB1 XS PBin PB0 PB1 MU WM MI' ST' RCR PP.
    pose proof PRE as (HP & LBR & ALLOCINJ & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM
                       & SCH & AN0 & AN1 & CFG & IDS).
    pose proof (@ATOP_lo rc) as AL. unfold ZI_STACK_U in LOSP.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ sb HP (in_or_app _ _ _ (or_intror SBin))) as (RS1 & RS2 & RS3 & RS4 & RS5).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ pb HP (in_or_app _ _ _ (or_introl PBin))) as (RP1 & RP2 & RP3 & RP4 & RP5).
    destruct ALLOCINJ as (AR & NC & EL & (rest & RL & EXT)).
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR.
    assert (XP : forall a, pv <= a < pv + 112 -> fp_strm pv a)
      by (intros a Ha; unfold fp_strm, DslZlib.SIZEOF_z_stream; cbn; lia).
    unfold zi_hook_post.
    do 18 eexists. exists (@nil (N * (bptr * Z))), (@nil block), (@nil N), LBL.
    split; [reflexivity|]. split; [exact FRM|]. split; [exact RCR|].
    split; [cbn [fold_right]; exact (sd_alloc_n_self0 d)|].
    split; [rewrite d_alloc_n_sd; unfold ZI2_TICKS; lia|].
    split; [intros b []|]. split; [constructor|]. split; [exact I|].
    split; [cbn [fold_right]; exact LBR|]. split; [reflexivity|].
    split.
    { cbn [app]. eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
      apply Forall_cons; [left; cbn [fst]; lia|].
      apply Forall_cons; [right; right; exists sb; split; [apply in_or_app; right; exact SBin| cbn [fst snd]; lia]|].
      apply Forall_cons; [right; right; exists pb; split; [apply in_or_app; left; exact PBin| cbn [fst snd]; lia]|].
      apply Forall_nil. }
    split; [reflexivity|].
    split.
    { unfold allocinj_cells, PAEF_BLOCK, PAEF_EXT. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n].
      split; [eapply rw_cells_transport; [exact AR| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add]; lia]|].
      split; [eapply rw_cells_transport; [exact NC| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add]; lia]|].
      split; [eapply rw_cells_transport; [exact EL| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add]; lia]|].
      exists rest. split; [exact RL|].
      eapply (rw_cells_transport_n _ _ _ _ _ 4096); [reflexivity| exact EXT| exact MU| exact WM| cbn [disjoint_from]; lia]. }
    split; [exact MI'|]. split; [exact ST'|].
    split; [unfold RERRNO; eapply rw_cells_transport; [exact ERR| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add]; lia]|].
    split; [eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM| unfold RAUXV_CELL;
              repeat (apply Forall_cons; [cbn [fst snd]; lia|]); apply Forall_nil]|].
    split.
    { eapply (USpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU| exact WM| | exact ATL| lia].
      apply Forall_cons; [right; cbn [fst snd]; split; lia|].
      apply Forall_cons; [left; cbn [fst snd]; intros a Ha; right; apply XS; lia|].
      apply Forall_cons; [left; cbn [fst snd]; intros a Ha; left; apply XP; lia|].
      apply Forall_nil. }
    exact PP.
  Qed.

  (** ** the hooked reset's PRE at the call (ZiReset2UProof.zi_hook_pre_c: the stack 64 lower): the walk's prefix
      moved the frame, the struct and the z_stream only *)
  Lemma sync_pre_call : forall (d : DS) (st : PState) (LB LBL : list block) (m m2 : mem) (errv ra sp tp ra' : word)
      (fc : bv 32) (lo ab pv S : Z) (sb pb : block),
    zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
    In sb LBL -> blk_addr sb <= S -> S + 7176 <= blk_addr sb + blk_size sb ->
    In pb LB -> blk_addr pb <= pv -> pv + 112 <= blk_addr pb + blk_size pb ->
    munch [(bv_unsigned sp + -64, bv_unsigned sp); (S, S + 7176); (pv, pv + 112)] m m2 -> wmono psegs m m2 ->
    mem_inv psegs m2 -> stk psegs m2 lo (bv_unsigned sp + -64) ->
    bv_unsigned ra' mod 2 = 0 ->
    ZiReset2UProof.zi_hook_pre_c d st LB LBL m2 errv ra' (Z_to_bv 64 (bv_unsigned sp + -64)) tp fc lo ab.
  Proof.
    ltac2:(KReplay.run1z (kr_t_ZiSyncPostU ()) [] "#0#~p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g001<S10g002ES11g003FS12O3g004Ig005RS13g0062S14O1Q13Q14O1g007@S15g007cS16g008AS17Q!s%1g008fS18O1O1S19O1S1:O1S1;O1S1<O1S1=O1S1>O1S1?g009KQ15Q16Q!sM%@O1S1AO1pB1000S1BQ1BQ1?!s%1!sV%<O1!td$9mS1CQ!s%,4Q14g00:KS1Dp,2rcfAf@f?f>f=f;f:f9f8f6f5f4O=g00;dS1EQ14f2f?!uz$<;S1Fg00<WS1Gf3O1f4O2Q!s9$=hS1Hf5g00>ES1I!uj/>cS1JQ!v+4Q1J!s%$!v,&KO1S1LO1!s4%M!s,%N!s6%!s3%OO2Q1HQ1Gf!w9%?HS1Pf4O1O2O2Q!tx%4fCO3Q1FQ1Gf5O1f8!tn$Q1Hf9Q1IQ1MO1S1QO2S1R!sr&6O1Q1Pf6!sm%g00@Yg00A]S1Sg00B=!vY%O2S1Tg00B]S1U!vl'Hg00C=S1VQ1>f@O2S1Wg00CgS1XQ!x9%YO2Q1WO4Q1SQ1TQ!sa'f9!t`&OO2!sC5:Q1Hf:Q!tu%ZO4g00DES1[Q1TO1S1\O3O3O3fDfC!w[$Deg00EiS1]fEfD!s9$G1S1^Q1]fE!uH$H5S1_Q1]fFf?!ul$!u#$CO2Q1YO2!t/$I7S1`Q1Cg00IQS1a!sJ&BO2Q!x;&!wm&b!sx$J1S1cO3f;Q!y^'MfLfKfJfIfGfFfEfDfBfAf@!y^$JOS1dg00JjS1e!sU&g00L:S1fQ14fLfKO3fJO4Q!sM$LWS1gg00MgS1hQ10Q11Q12fNO4S1ifKO2!sM%O3S1j!sB%Q1]g00PDS1kg00QQS1lfJfNO7!sP%R\S1mQ1]fJg00SbS1nQ!xK$U0S1og00V5S1pfHO1Q1[Q1oO1O3!tZ'W:S1q!u%%JfAO3Q1dQ!vy%J!tV$Q!vw%JfB!vP&FO2S1r!se$!|#%XKS1s!sh$O1!vn%d!zP&Bg00YQS1tO2Q1r!s@,rfA!s3'fAg00ZhS1uQ1b!wP$J!s%-!w\,vO1S1w!|7'xO2S1y!sj&`!yl$aQ1r!sf$;O1S1zO2Q1c!uD&`Q1?fEg00[ES1{Q1>g00[kO2S1|!sH,!si%!uX$GO2S1}Q1b!sk,g00]7S1~fCO1!sX$!u?%cg00^7S20!x3121!yZ$_DS22Q21Q!uS,<O1S23O2S24!~2%!sn,_`S25!sn26!sI%2!~u$26g00`mS27O2Q!vN3K!v7$28O1S29O2S2:!y\'bDS2;!~/'!t=&f0O2S2<Q22f0Q!#4z+=O1S2!s'$>!#33$i201bpB0120S2?g00beS2@!ts0!}E$cnS2AQ1iQ26O2!s$Gg00e9S2B!z7%OfN!|m$JfIfEQ!wi$!}|$}!}u%2fFfDfCfBO=f0Q!|o'OQ!|j%NfMO3fL!zO&gQ!|`/QO4S2CfN!w0&!|[,Q1kQ1lfMfQ!|Q$Q!|L%MQ!|G$Q1oQ1pfK!|=4Q!|8'MfD!|8/M!|8/MfE!y^&IO2S2D!|8'Q!|3,E!|3/EQ!|-$2D!s;+2Df!s3+fDQ!{O42DQ!{G6HQ!{5:JO2S2E!{50Q1~fF!{01Q!{'/!vV$FO2Q22Q2FQ!zk2Q!zf/!sQ$G!zf0GQ!za$!zA&Q!z<%2?Q!yP/QO4O3Q2AQ2CQ2GO!yIF!tO&!xO1RO4S2HfO!xO;NfR!xO/N!xO0L!xO=NfE!xO/N!xO/NfFQ2E!xE6F!xE/F!xE&!xZ,2E!xg,fE!xE6E!xE7I!xE;KO2S2I!xE4G!xE>!vL$J!xE&J!xE@!sQ$K!xE0K!xEFR!xE+HQ2KO!xCG!~c'SfRfQfP!~i$I!~c,2I!~c'JfHfGfF!~c%!xu1TO4fQ!xr;QfU!xr/Q!xr0O!xr=QfH!xr/Q!xr/QfI!wM&MO2S2L!x|6I!x|/I!x|&L!x|,LfH!x|+H!x|6L!x|7L!x|;NO2S2M!x|4J!x|>UO4S2N!x|&N!x|@!sQ$O!x|0O!x|FU!x|'!wr/UO4Q2OO!y1G!x=8RfV!x=/R!x=0P!x==RfI!x=/R!x=/RfJQ2M!x36J!x3/J!x3&M!x3,M!xU,fI!x36M!x37M!x3;OO2S2P!x34K!x3>VO4S2Q!x3&Q!x3@!sQ$R!x30R!x3FV!x37VO4Q2RO!x1E!~<'WfVfUfT!~B$M!~<-P!~<'N!#H,$!~<%!xc4TfX!xc/U!xc0S!xc=UfL!xc/U!xc/UfM!w>&QO2S2S!xm6M!xm/M!xm&S!xm,Sf!~/+fL!xm6S!xm7P!xm;RO2S2T!xm4N!xm>YO4S2U!xm&U!xm@!sQ$V!xm0V!xmFY!xm7YO4Q2VO!xmE!wx+V!wx0T!wx=VfM!wx/V!wx/VfNQ2T!wn6N!wn/N!wn&T!wn,T!x8,fM!wn6T!wn7Q!wn;SO2S2W!wn4O!wn>ZO4S2X!wn&X!wn@!sQ$Y!wn0Y!wnFZ!wn7ZO4Q2Y!wlD!}['[fZfYfX!}a$Q!}[-W!}['RfPfOfN!}[%!xF$X!xF0V!xF=YfP!xF/Y!xF/YfQ!vy&UO2S2Z!xP6Q!xP/Q!xP&Z!xP,ZfP!xP+P!xP6Z!xP7T!xP;VO2S2[!xP4R!xP>]O4S2\!xP&\!xP@!sQ$]!xP0]!xPF]!xP7]O4Q2]O!xPC!wO-ZfQ!wO/Z!wO/ZfRQ2[!wE6R!wE/R!wE&[!wE,[!wg,fQ!wE6[!wE7U!wE;WO2S2^!wE4S!wE>^O4S2_!wE&_!wE@!sQ$`!wE0`!wEF^!wE7^O4Q2`!wCB!|m'_f^f]f\!|s$U!|m-^!|m'VfTfSfR!|m%!wu&\fS!wu/]!wu/]fU!vP&YO2S2a!x#6U!x#/U!x#&a!x#,af!#5}'fT!x#6a!x#7X!x#;ZO2S2b!x#4V!x#>aO4S2c!x#&c!x#@!sQ$d!x#0d!x#Fa!x#7aO4Q2d!x#B!w<+^!w</^fVQ2b!w26V!w2/V!w2&b!w2,b!wT,fU!w26b!w27Y!w2;[O2S2e!w24W!w2>bO4S2f!w2&f!w2@!sQ$g!w20g!w2Fb!w27bO4Q2g!w0@!|1'cfbfaf`!|7$Y!|1-e!|1'ZfXfWfV!|1%!wb$`!wb/afY!v=&]O2S2h!wl6Y!wl/Y!wl&h!wl,hfX!wl+X!wl6h!wl7\!wl;^O2S2i!wl4Z!wl>eO4S2j!wl&j!wl@!sQ$k!wl0k!wlFe!wl7eO4Q2k!wl@!w,+bfZQ2i!v{6Z!v{/Z!v{&i!v{,i!wE,fY!v{6i!v{7]!v{;_O2S2l!v{4[!v{>fO4S2m!v{&m!v{@!sQ$n!v{0n!v{Ff!v{7fO4Q2n!vy>!{g'gfffefd!{m$]!{g-l!{g'^f\f[fZ!{g%!wS$df\!v-&`!#p{$!wZ2]!wZ/]!wZ%!sV%aO2S2o!wd,of\!wd+\!wd6o!wd7`!wd;bO2S2p!wd4^!wd>iO4S2q!wd&q!wd@!sQ$r!wd0r!wdFi!wd7iO4Q2r!wd>!vq3^!vq/^!{M&p!vg,p!w;,f]!vg6p!vg7a!vg;cO2S2s!vg4_!vg>jO4S2t!vg&t!vg@!sQ$u!vg0u!vgFj!vg7jO4Q2u!ve<!{K'kfjfifh!{Q$a!{K-s!{K'bf`f_f^!{K%!w?/`!w?/a!{2/eO2S2v!wI,v!sR,f`!wI6v!wI7d!wI;fO2S2w!wI4b!wI>mO4S2x!wI&x!wI@!sQ$y!wI0y!wIFm!wI7mO4Q2y!wI<!v[+b!zt&w!vQ,wf!#DG'fa!vQ6w!vQ7e!vQ;gO2S2z!vQ4c!vQ>nO4S2{!vQ&{!vQ@!sQ$|!vQ0|!vQFn!vQ7nO4Q2|!vO:!zr'ofnfmfl!zx$e!zr-z!zr'ffdfcfb!zr+Hfd!z^/h!uB/!s8$iO2S2}fd!w:+d!w:6}!w:7h!w:;jO2S2~!w:4f!w:>qO4S30!w:%30!w:@!sQ$1!w:/31!w:Fq!w:7qO4Q31!w::!tL%2~fe!v:+e!v:6~!v:7i!v:;kO2S32!v:4g!v:>rO4S33!v:&3!v:@!sQ$4!v:04!v:Fr!v:7rO4Q34!v88!zL'sfrfqfp!zR$i!zL,3!$-o%2fjfhfgff!zL+!uy$lO2fg!vq+h!vq5!sM%mO2!vx7l!vx;nO2S35!vx4j!vx>uO4S36!vx&6!vx@!sQ$7!vx07!vxFu!vx7uO4Q37O!z2<fi!v2535!v'7m!v';oO2S38!v'4k!v'>vO4S39!v'&9!v'@!sQ$:!v'0:!v'Fv!v'7vO4Q3:O!y{=wfvfuft!z%$m!y{-8!y{'nflfkfj!y{&fk!yg;q!yg9p!vb;rO2S3;!vb4n!vb>yO4S3<!vb&<!vb@!sQ$=!vb0=!vbFy!vb7yO4Q3=O!ye9!yX+;!ut7q!ut;sO2S3>!ut4o!ut>zO4S3?!ut&?!ut@!sQ$@!ut0@!utFz!ut7zO4Q3@O!yV;{fzfyfx!y\$q!yV->!yV'rfpfofn!yV%!u{1t!yI9t!vS;vO!#8%4r!vP>}O4S3A!vP&A!vP@!sQ$B!vP0B!vPF}!vP7}O4Q3BO!yD:?fu!uV;wO2S3C!uY4s!uY>~O4S3D!uY&D!uY@!sQ$E!uY0E!uYF~!uY7~O4Q3E!y%9p+01@f~f}f|!y2$u!y+-C!y+'vftfsfr!y++?fw!v4;z!xd6v!v1=p+01BO4S3!$4I%3!$4I?!sT+!$4L/3!$4LE!s`&!v:4!s>&Q3G!xn9!uP-{O2S3H!uS4w!uSACO4S3I!uS&I!uSC!sT$J!uS0J!uSIC!uS:CO4Q3J!xh;D!sI$!u{$p+01A!xw$y!xq-H!xq'zfxfwfv!~w7}!xa6z!v4AFO4S3K!v4&K!v4C!sT$L!v40L!v4IF!v4:FO4Q3L!x_4~f{!u-AGO4S3M!u-&M!u-C!sT$N!u-0N!u-IG!u-:GO4Q3N!x:9H!sG$!uT$p+01E!xI,f}!$B`,VQ1>p+01@O!#Ep'~f|f{fz!xJ%~f}!uzAJO4S3O!uz&O!uzC!sT$P!uz0P!uzIJ!uz:JO4Q3P!x$2!tz:KO4S3!$0Z%3Q!tzC!sT$!$0]/3R!tzIK!tz:KO4Q3R!wt7L!sE$!uF$p+01Ip!x'0B!ww6D!ww+p!xH'Ap!#7d$!x$%!uz:MO4S3S!uz&S!uzCNO4S3T!uz0T!uzIN!uz:NO4Q3T!wt0!tG7OO4S3U!tG0U!tGIO!tG:OO4Q3U!wA5P!sC$!ti$!v>$p!wP0F!wA6H!wA0!wm$!|m$!#6=$!#O8'!uJ4QO!#Q6/!sD2RO4S3V!uZIR!uZ:RO4Q3V!vy,!t78SO4S3W!t7IS!t7:SO4Q3W!vi3T!sA$!tW$!uf$p!vx0J!vi6L!vi0!w=$!{b$!#4l$!vi$!u:8UO4!u7IV!u7:VO4!sz3VO!{r+!st;W!st:W!st5W!x[$!v;-X!s<$!t7$!u8$p!vJ0N!v;6P!v;0!vg$!z\$!#33$!v;%!tw:Y!tw:Z!tw5ZO4O2g00fU!#fB%!z{$I!$ct6!s%VJ!s%:!sA>!s%$28!$df+!s$oS3X!#h|+!un$g^S3Y!wl+[!$Vs$!v7$!vg%3p!x''Lfzg00iAS3Z!sI0!sB$g00i_S3[!$fD$!wm+ZO3!s82!sx&IO3O5O7g00j9S3\!tO$Q!#3S$LO1Q!#4E$LO1!#Az$22Q1!sE'MO!#`q%!#BW+!s>'!#NP1F!s[$P!s[1F!yz$!sX,!sE,S3]!v:2kPS3^Q1FQ3]!y%?2>!v},_!s,%`!s6'aO2!ygIN!ww;b!un/O!#<'5^p+01]p+01\p+01[p!w['!w|$T!|h6V!|h0!}A2Q!#3}'!w8'O!w8:P!w8?P!w87P!w8+!sE$S3c!w8/Q!w3&cQ!vU'!us+P!us0!tY5Q!tY?Q!tY7Q!tY+!sE$S3d!tY7d!tY5Q!tY,!wL/bp+01ap+01`p+01_p!w[0X!wL6Z!wL0!wx$!#5v,!#Jz1!tI$S!u\?T!u\7T!u\+!sE$S3e!u\7e!u\5T!u\-!t72U!t77U!t7+!sE$S3f!t77f!t75U!t7'!vk/fp+01ep+01dp+01!s:$!vz,\!vk6^!vk0!w?$!{o$!#4t%!#?{+!ts%W!u:7X!u:+X!u:%g!u:7g!u:5X!u:+!sx2Y!sx+Y!sx%h!sx7h!sx5!sU$!v21jp+01ip+01hp+01gp!vA0`!v26b!v20!v^$!zU$!#37$!#rg+!tB&[!t{+[!v<%!tx4!sQ+\!sQ+\!sE%!u63\!u6&!#9Q,l!#9Q+kp+01j!#8W$!uH$!|2$LQ!#9O'!sG%!s@$g00kjS3i!#9=+!sS$k!#9O-\!sv-W!#9O$Q!#9J0!u#1!#9J3]O!#588]!}#?]!yZ7]!t7+!sE$S3j!x`7j!vP5]O!#8,9op+01np+01mp+01lp!xz0e!xf6g!xf0!|Z$!|U,b!#8,3_!us:`!us?`!us7`!us+!sE$S3k!us7k!us5`O!#8,@a!tY?a!tY7a!tY+!sE$S3l!tY7l!tY5aO!#8,623p+022p+021p+020p!w[0i!wL6k!wL0!wx$!}o,f!#8,6c!u\?d!u\7d!u\+!sE$S3m!u\7m!u\5dO!#8,;e!t77e!t7+!sE$S3n!t77n!t75eO!#8,427p+026p+025p+024!vz01m!vk6o!vk0!w?$!{o$!#3P%!#8,2g!u:7h!u:+h!u:%o!u:7o!u:5hO!#8,9i!sx+i!sx%p!sx7p!sx5!sU$!v21;p+02:p+029p+028!vA11!v2523!v2/!v^%!zU$!#37$!#8,3k!t{+k!v<%!#8,<l!sQ+l!sE%!u63l!u6&1!$^=%!u2$Q1k!$Xx$g00lD!u#$@Q1I!%$q$2O!$Y0,S3q!$=^%!sc-H!sf$IQ19O1S3rO2S3s!$Yp'!uu&!#Zk02>O4!t#%!sL25!sL9!$ZW'3!tL;zO2S3t!u<+mIS3!#lq%g00nNS3vg00oVS3wg010cS3x!#Q01!t;$!yD%!$[p/g0125S3yQ13Q1AO1S3zQ3z!#5@$g012OS3{g012nS3|Q1Af0O2S3}g013NS3~g013eS40Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%Xg014DS4!$}l$42O1S43O1S44O1S45O1S46O1S47O1S48O1S49O1S4:O1S4;O1S4<!$~_8!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$mS4=Q3|Q3wQ!%aU4?O4O1S4>O2O2O3!%b`+;Q1l!%bU&14cS4?Q4=Q1fQ1Ag015hS4@Q1CQ1A!%e,$O1S4AQ4>O4f0O3O2!%bI-O2i214restpB012!%kE5?p+02>p+02=p+02<p!%hH/5!%h957!%h9/6p!%k{&!%o|$O=p+01U!uD,<Q1kQ!%fb3=Q!%fOCA!%fOGA!%fOC=Q!%fD&Q!%f?&Q3v!wY9A!%f08Q3yQ!%e{,Q3{Q3}Q3~Q!xL>B!xL%B!xL3>!xL+Q!xG-Q!xB+4AQ4B!x:9!x20!uY/>!vlEB!vlHB!vlD>!vl<!ua&!vWdC!vW%C!vW3?!vWFC!vWC!{a/C!uh$!xe$p+02@p!{p09!{a6;!{a0!|5$8p!%tr'!%pt$!t}'@!wZED!wZHD!wZDA!{HNE!{HmF!wo%D!wo3B!woFD!woD!uW/B!z3=D!uBiG!uB%E!uB3C!uBFE!uBA!z1/G!vV$!wN$!xI$p!z@0=!z16?!z10!s9$<p!%xq'!z11D!xvNH!xvmJ!vZ%F!vZ3F!vZFF!vZB!t]VK!t]%G!t]3G!t]FG!t]?!x7/K!uo$p+02I!vl$p!xF0A!x76C!x70!xc$@p!#<o'!x7$!u]PM!u]%H!u]3I!u]FH!u]9!tL-|Q1Af!wG$!tS@N!tS%I!tS3J!tSFIO4f1!tS3!w&/O!t0$!ub$p+02Lp!w90E!w&6G!w&0!wV$!|q$!#88$!&05&!uV+3!uVDP!|4+!uS-M!uSE!sp5Q!sp$4f4!uh3g016D!u6&!'j`,c!uL,JO2S4!'t8%4Jg0177Q1!+#[%g017`S4KQ1Cg018>!v03KO2S4L!v3$S4MO2S4N!tt$`Q1Cf0!sQ0LO2S4O!sQ&PO3i221z!{`$2g018dQ4M!+&$,=O1S4QO2S4Rg019G!vw06O2S4S!vzBSO4S4TO1S4UO2S4VO2S4WO3S4X!tm%g019nS4YQ4SO1S4Zg01:NS4[Q1cg01:kS4\Q1IQ3_O1S4]Q4YQ4VO1S4^!wv%S4_g01;HQ3{!uh&3{O1Q4Y!t+%O1!t}${g01;m!&6;%4Yf1!sI$f0O1O3!sZ%f1f0O3g01<J!s1$2O3i231y!v8$3i241x!s1$4Q4SQ!tt$<mS4!sv%ZO2Q4W!tM$CQ!u0$Q4\!sl&2i251m!sa$5i261n!s1$6S4aQ4]Q4^!xJ$=G!tt%!u;'C!v6%=m!ue$!s%%ag01>MQ4=!s^$!tG%]O2S4bQ4VQ4^!s:'^O2OBO<f2O4S4cQ!v=$?4S4d!wh<TO4S4eO1S4fO2S4gO1S4h!z\&4YQ4gO1O2S4iQ!sj%1Af8O2S4jO1S4k!sN-j!sN%lg01?Y!u{%!tz$Y!tH<V!}-&!s^$mO2S4nQ3^Q!&BH'4mO2!w{'[!s7'S4oQ4m!|n%!|S$4mQ1c!sO,oQ1cO3O2O2S4p!wU+!tXBW!tX,O2S4q!wG%@;S4r!|I,PO2S4s!&2Q$4t!up'sO2!~%'!s?$u!s4'a!s`,RO2S4!'B=$O2!+Bi$!+Bo%4wg01@lS4xQ1bQ23O2S4y!&BJ&bO2S4z!sv&2!'6t%1!'[X$!sl1{!tC'!sY$|g01ATS4}g01B0S4~!t&%f1O3pB0000i272Ha!zI$7S50Q4|Q4}!t6'!t'/!sF$1Q!tl%1xO2S52Q!ta+1x!ta+1y!ta253!s|&!tL%1x!tL,!tF'4!tF0!sh0!sF$5Q4r!&94$2!&ZH&S56!sU'!s>'O2Q!w:0!s>$O!sV&!tc37Q56Q57!uG&4QO!uD-4Q!uD+4R!s_1!uA04Q!uA3!u>0!sb0!sC$!xI%9O2S58!t=,29!x>,:!tv39!t@029!v[5:!w{1:!v[3;Q!zy/\O2S5<!&y\%!sX$5<O2Q4|!zk6^O2S5=!sR$!u|3!sx-ZO2S5!'1I$S5?!s{'>!s{2!tB&!uU3@!#5='!s%'Sg01BTS5Ag01C@S5Bg01ClS5!#5a%DUS5D!~=$3O2S5EQ!s?$Q!s:&2O2S5F!s:10Q41O1O2S5G!s9'!s4$HO3S5IO3S5JO3g01E>S5K!#=B$5A!#8^$3!s0$g01EjS5L!sz$L!tU%FHS5MQ1CO1f2!s;,fS5NQ1Cf5O2S5Of5Q!sJ&O4O4f1Q!si-Q!sO%4O2S5Pf3!sO,!s[1g01GDS5Q!s7$g01GbS5Rg01HFS5S!s;'I1S5Tg01IPS5UQ5Ug01J0S5Vg01JPS5WQ!sQ&Q5TQ!sG$Q!sB$K4S5X!sB;XS5Y!uK%LCS5Z!w`$cO2S5[g01LfS5\g01MMS5]!sA$8O2S5^!t~$N0S5_O7S5`Q!t,9Q!t$$Q5^g01NPS5ag01O7!s9$!t6%!zY$>O3S5bO4Q5_O7O7g01OZS5cQ5UO1Q5R!t#9!t>@[Q5aQ!t~&vO2S5d!t+&S5eQ!t$l!+G|%2S5f!t,&!t&a!v1$3XO2S5gQ5\!t5'J!&Fi$5hO2S5i!u?+j!t;_g01P<S5k!tF$!uD+v!uD%l!wd'IQ3`O1S5mO2S5nO3S5o!tf$^!tS+p!uhai!su$l!su+q!su,W!wcY\Q!uK&^!u;'YO2S5rO3S5s!wl+!sl@s!xQ$!zN,O8!s$,g01P_!sc,VO2S5tg01QAf0f2Q4`g01R3S5ug01RSS5v!#@1$!s6$S3f0f2O2Q5vO3dg01S_!to$cf1O3O4S5wi284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1pB012;i2<4__x!#R/$<i2=4__x3!s4$=i2>4__x4!s4$>i2?4__x5!s4$?Q!#7<2dQ!+L@&4RO2!#:N&f3O2S5xQ5xQ1FQ3Xf6O2S5yQ1FQ1Hf8Q5mO2!+['%f8f9!#L\/Hf6!wN&z!su%5z!t&&!#8p-!s+>12;!s+$<!s+$=!s+$>!s+$?f0p+02Z!&Q]+!#>K%U!s0+VO1Q5=fCfefvfzp!&d=&iO;i2@7__arith!vp$@i2A7__sat18!s7$Ai2B!s7&9!s7$Bi2C!s7%20!s7$Ci2D!s7&1!s7$Di2E!s7&2!s7$Ei2F!s7&3!s7$Fi2G!s7&4!s7$Gi2H!s7&5!s7$Hi2I!s7&6!s7$Ii2J!s7&7!s7$Ji2K!s7&!tx%Ki2L!s7&!tx%Li2M!s7%3!tx%Mi2N3z1!sf%Ni2O3H!s3&Oi2P5cstr!sO%Pi2Q4cstr!s4$Qi2R3RL!sA%R!#MP$1CQ4NQ4MO3e!#>Z$!#T^%4MO2S5{O2S5|g01T>!s;'O6i2S1R!sj$S!sh&!s_/1HQ4J!y9&}!z2$5}O3Q4K!t9$M!zU&!+Qh%p+02S!&gK'2Rp+02QO3S5~!#D3$!#do$g!&}j12TO4S6!yC$!+F`:p!#W?&T!+;j,!s;$!+1S-p+02NO!+1V:!sj+G!&`%%^!sj'!tC&_!s6'p+02Hf0!'ng4!s?$!|N,H!s6$Q4\Q1tQ1IQ2=O1S61O2S62O2f0!sP'!{o%!'C&%1F!s3$!'Q?3f0!'Jl5p+02K!'E144J!'?G2p+02IO!':F>!w+%!#K{%63!'5NA!sT%!'1d/6!'-/:4e!''0$60Q6!s{$!s$G!#X1'TmS65!yW/R!yW,Qp+02PO3S66p!#^6$!t~$!yW4SO4S67!sS%2S68!sL$!yZ7N!sT%7S69!sJ$!y]'N!y]3M!y]/S6:O4S6;!sY$!yc,!ss$FO3S6<!s@$!yf'NO2S6=!s9$!yi'!sQ$GQ4MO4S6>!w;'!ym/GO2S6?!s@'!yp$GQ62O2!}q%6@!sA&4M!tD%2S6A!s9%!s6$!ye$S6BQ!y=0!+Hj,S6C!sB'!yl$J!yl$S6D!sX0!#Jm'IO!'FB,S6E!sL$!y|$H!y|A!wQ$!'L'%6!'L'&S6G!sW-5!sW5HO2S6IQ!z&,H!z&,S6JQ!z,0TO3S6K!z0$7Q!sa%LO2S6!vF$!wC$OO2S6!xy$QO2S6RO2S6SO2S6TO2S6UO2S6VO2S6WO2S6XO2S6YO2S6ZO2S6[O2S6\O2S6]O2g01UH!zX-!zF%!#dQ$!yF$!+la+Q4MQ4LO4S6^!s@2p+02D!xB&D!+mF%S6_!sL6E!sL&EQ1Q!sL%`Q1\O3S6aO3S6bO3S6!tX$!vX$!#~o$g01VeS6dQ1Tg01WF!t|$Q66O2S6eQ6^Q6bQ3i!z-0g01XaS6f!u/&6^O3S6gO2S6h!#[6%1!'5WR!'5#'!+iC$6iO1S6j!$'+A6kQ6!'fk'g01Y>S6l!tc0mQ3!zC$d!&iV%6mg01Y[S6nO!#S?$Hg01Zh!t{7JQ!+t8&!s$+2S6o!t@$!sy4\4S6p!sy'Q6p!sw$:O1S6qO2S6r!s\'!sY-]FS6s!sY,sQ!sQ%t!sQ&!s$'Q3y!+wY$!u\$EQ14f0Q5~O3S6u!w0'Gf0O1Q!wV+!yh,PQ4OO4S6v!#_E$FQ!v=,vO3!&l\$!sb$1Pf0!uW%w!#6],0!tO$4cQ4_Q4hQ4iQ4kQ4lQ4nQ4pQ4q!t2$tQ4wQ4yQ4{Q50Q51Q52Q53Q54Q55!#Z<%!s+&8Q59Q5:Q5;Q5?Q5@!#V~/!|T$x!#V~$6!#ER$cQ6x!#V~2>!#V~66z!up'!s%+SQ5AQ5BQ5JQ!#Ue8!#Tu0!#U[0Q5Of4!#To-S6{f1!#UC%3O2S6|O4Q!#T~%!#P{c6iO2S6}!#M@&6~!#Q}l!|^&2S70!t,'71!t,ag!#P5/!sra!#Q%$!#Shh^!#P~/!sr,!s[F!#Pd$fQ5rO3S72!#P+&!#P$'Q5tQ5wpB21!#H`%!#HU$:!#N[$!#NS$!#NK$!#NC$!#N;8!#Mw-2!~V'f7!#Mt/4!,$:%f5Q5z!#MYE!#MSCX!#M?%S!#MI'TO1Q5<!#7r+fcftfxp!'+J&gO:!uS$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$N!s+$O!s+$P!s+$Q!s+$RQ6heO3Q6dQ1TQ6eQ6_Q6aQ3[!#9_/!#5&+6_O3S73!#6A%dQ1FQ6kQ7!#mL+!#50+!sP$4!#8G174Q!#8B&6o!s^$!sD3!#7e%6r!sD'!sA,!#7M%6t!sA&!s$'S75!#7E/!#78C!#=:1!#=`$76!#7D376O3Q!#710S77O2S78O2Q3[Q75Q78g01^VS79Q14Q77p+02CQ65!'5&'2CQ66O!'+t'!xl$CO1!vS&!uP$!&~,&!s>$1P!s0&!uS':!'6L'!#Go%!s{%!'Hp,!#}9$QO3!s82PO3p+02@O3O5!#96}6yQ!#8I/!#82$!#802NQ1Cf!uG$;f1Q6|O4S7<!#7d`!#38'!#\v$OO2S7=O3S7>!#]=/70O3S7?!#6y'@!#59f!#6,&S7A!#_9B7AQ7@!#4x$!#4rL!vn-FQ1Hf1Q!,63%!#]y$S7B!#4Q$1!s4%!,%h%f2f3O2S7D!s\&3!s\+2f4O2S7EO!#[Z4!#4m1f0!zB&T!#LA$U!#4a+p!#G\&PO!#Y>$!#4N~!#4N$7:eO4O4O3!#4T/`Q1\!#4T=`O3S7F!#4T2F!#4T5!sP$G!#4T2G!#4T/F!#4T1G!#4T/F!#4T-G!#4T/F!#4T0H!#4TT!#PR&F!#Jh&7I!#4T4I!#4T5JO2S7K!#4T%HQ7KQ!#4O%Jp+02B!#4O/B!#4O4BO1!vN&!uK$!#4O'B!#4O'B!#4O+L!#4O6BQ!'Cp,!$6p$!#4O/!s8$!#4O%=!#4O~!#4OD!#45qQO2S7MO3Q5\Q!#3|,N!#3|B!#3OHN!#3OeQO2Q7BO2Q!#3=$!#34-!sA$!#3'NS!~t%V!#@p+p!$8}&M!#3'~!#3'0L!#3''g01_0S7O!#30$O2O6!s$$:Q65Q68Q6]p+01n!s4$9Q6\!{o$!#\,,I!#S$E!'a+,5hO1S7P!#Ro17Q!#Qh11S7R!$T54NQ1HQ7RQ3rO2S7SQ!$KP16F!$Kf66H!$KV2S7TO4S7U!t&81zO2S7V!$I69!'m\$!#^a-7WO4S7X!$D%>4g!$=$0O!vTL!vW$!vL3!vI5Y!$@KBf!$DW>S7ZO2S7[O2S7\O2g01_QS7]Q1]Q6!$@h,!w?$qfBp!#Yx'!#4/~!#4/1!s%5!#S/'!s5$!$&8%8O2S7^!s:17O2!s716O2S7_Q5G!,Jj$Q5KO2S7`!sy::O2S7a!s:'EQ5H!s[-b!s[:<O2S7c!s:14O2S7d!tE&!sf&e!sf&!s/+!so+!tA,F!sY$S7f!s\+g!s\'`!s/4g!sn4!tT25O2S7h!u<1i!sd'!s/+b!t#-!#W#&!s$9S7j!#W@8P!#W;+NQ1Cf9O2f6!$,hC!x/$k!$,\-S7lf3!sD&7O2S7mO4O4S7n!#9yAg01`bS7o!#:=Z6}!#W3&KO2O3S7pQ5\!$%G&aO2S7q!#}RH!sX%bO2S7rQ5\Q!#Y$'O7S7s!#;&B!#YLD!uY]!uV&9O2S7tQ5dO3S7uQ5\Q!uQJ!uF%7t!uF-v!#[Je!sw+S7w!suD!$,ID!$+>Dq!u'a!vj$70Q7MO3S7x!v2$p!u9+y!t'`6}!su$!#^D+z!su`!#ON$7u!su+{!suat!#O@1|!#BoC!zk]!|V$7RO2S7}!$2++!'Sh%3S7~!tZ$!$/wI^!u~$!}@,!t~o!tX&f!|RI>!tX~!tX%!yT+!sSBx!tX2g01aF!sW7O5S80O7!$3O2!#bWbi2T4__x6!s4$Ti2U4__x7!s4$Ui2V4__x8!s4$Vi2W4__x9!s4$!$Qg&!s%8!'Z|&f5f6!'Zl/f5O2O2S81!$2i%6O2S82Q81Q8!sH%Xf;O2S8!,d~$Hf=!#cv$5O2S84Q1Ff=f>O2S85!sF$RQ1Hf<f=O2S8!sp$7!sI%:O2S88!si&:!#Yg$89Q!sJ%:!sJ%!t5$;!#S4+!#E]%!{A'S8<Q1Hf;!$,a$8=!#Wk$;!{p$!#Sk-8<f<!uS%1Hf<!t9&>!sM7=!sM+=!#N:$8?!sM'4}!#Rs&1!$4rF!#fc[!s+$T!s+$U!s+$V!s+$W!#f{'!$5P+!#MJ&!#g7-!#Yc&!#Y^0Vp+02UQ5<fVfcfg!#gE0p!#Mz'!#FP'PODS8!#N%$!#N/~B212Rg01ajS8AQ6cQ7RQ4Yg01c6S8BQ3qO1O1O3e!#N0$7UQ7\Q!#HL6SQ7Tf>!#HL~!#HLL!#C{,!#BgCQ!#@sg!#??C!#>j~!#>jN!#>/D!#=ZD!#=,D!#<X~!#@_%!#<S&3rO2S8CO3S8D!s9&6qO2S8EO3S8F!#<dS8D!#;2w!tX&!#<dN!tX~!#<dQ!tX/!#<Iv!#<A$!#<9$!#<1$!#<%D!#;Q$!s+&3Q84Q85Q87Q88Q8:Q!#:P2S!y'&GQ!#:A,S!#9r1G!#:A&8>!sC7!#:7%8?!sC'!#:,~!#:,FQ!#8m~!#8m-Q!#8h%SQ4YQ8BQ7T!#8c0XQ7[!#8c7VQ7Wf:!#8c~!#8c~!#8c~!#8c~!#8c~!#8c~!#8cl1zO2S8HO3S8IQ!#8X$J!#8XTI!#6~xJ!#8XT!tX~!#8XQI!#8X~!#8X~!#8X&V!#8X%K!#8X-V!#8;1K!#8X-!sC5!#8X,V!#8X~!#8X~!#8X`V!#8X&W!#8X+79Q3zQ7Zf6Q65Q4X!#n{-!#lrDUO4f6!#lr0S8LO4f2g01d?!#9O1YQ8LQ4]Q4bf1!#9U~!#9U~!#9U~!#9U~!#9U~!#9U~!#9U^!#`l$YO2S8M!s4&4]O2O3S8N!#9OTM!#7uxN!#9OT!tX~!#9OQM!#9O~!#9O~!#9O&Y!%2G$8O!#9O-Y!#921O!#9O-!sC5!#9O,Y!#9O~!#9O~!#9O`!vd$3eO;O4!s$'Q69eQ65Q6;Q6!#K,7!$$=+!-KQ-JQ!$'=58PQ6:p!+MR%!#9+~!#9+~!#9+~!#9+~!#9+~!#9+~!#9+`8PO2S8QQ!#]:$R!#8|TQ!#7JxR!#8|T!tX~!#8|QQ!#8|~!#8|~!#8|%8P!#c?%S!#8|,8P!#8_1S!#8|,!sC6!#8|+!sC&!#8|~!#8|~!#8|Z8P!#KM%6:!#]#,;!#8|$<Q6Zg01eh!%Qy5F!#97$1b!#8T,!$Jk$1TQ!$J10f0O3S8Tp!$r&%8U!wF'T!$;,0!$>F-!s+/!s/-!$jWBO1S8V!xB%1HQ8!#Q`&W!$J%'!tZ%X!xS%i2X2iv!zV$XS8Y!$m%%!#:j~!#:j9!$781h!$9C,!s/%FQ5HO3S8ZO3S8[!$7>%!$fy;!$fR$!$f~/3!$6C/6O2S8\!$6l0O!$fvC!#;aE!$eYg!$cq4!t<:A!t<a!$59-wO2S8]Q5n!$K'$!$g,ilQ5\Q8]!sr4!$KR<!#;pV!$Y4$!#;p$VO2S8^!#;bH!uv$8^!#`l%_!#<E/!#8]2!#8S^Q!{X5!$gY$5yQ1Ff3!$gJ%Q1Hf9!$g[/9f!%&/%1Ff6f7!$Uj&f6Q!~C'8WQ5z!#7XO!#7:C!$$05!$h74p+02WQ5<!$h2+_!$h7,<!v:$!#7i~!#7i$!#6e%mp!%%-$!#6U%6m!v=/!$vr&e!#7D%8Y!$h_%!#I%~!#I%?!#5C1^!#5L27dQ8[O3O3S8`!$EX&8a!$F}<E!$F}$8b!#5m'!sP48Z!sB18a!$F42!$EyB7mf8!$Er=8\!$Eh-!#6l'7k!s\1!#6bD!%HyD!#Gs\70Q7tO3S8cQ!$CIS0!#F6,!#5h]!tI%!%IG'!#9Fe!%J0_Q8]!#I9/S8d!#8?`o!#8?/S8!%N7D!$E1f5^Q7=O3S8f!tM$c!#:Zf70!#;N9W!w+Vf!#M?0!#LQW!uR%!#:yH!#:k%!%Nq'8g!#LM:!#LKjQ!#5E:!$>{$4!+sN,!#;7%!$?P,!%fB$8!%hY$Hf4!$?'$if7!%KN'!s7$j!sU$Xf9O2S8kQ1Ff<!#CP$l!s_&<!#<+$=O2S8m!sF%!s2$n!sF&8!$ny':f;!#Lz$Ff;!%K~,89f;!tx+89!#9>,!$@7$o!#M1e!#M'Of0Q5<!#<~=!$=~8Wp+02Ufcfgfh!#=65p!$=v+!#=-$!#=@~!#=@-74!#=@074!#=@-!$|p&!#=@-`Q1\!#=@~!#=@N!$[f%;O2S8p!#<A3!sM39O2Q!#=V,q!#<h&q!sV38pQ!#=Q,!#=+F!%4A17m!%4A0!#=148!#=1/7l!#<wF!#a`D!#6=@p!#;/O!#Mqg!#;QC!#:|D!#:O~!#:O1MO3S8!#?C$p!#:Of!$XW$!#:Oir!#:Oer!#:O0!#9z~!#9zA!#9P$8if6O2Q8j!s%$kQ8lQ8mQ!#8k-Q!#8k$;f<!#8k&<!%]k-Z!#8k,1Z!#4i$!#8a~!#8aN!$Ok6!#8a3VfVfW!#Nq7p!$v_+!#8a~!#8a5G!#8a1G!#8a/!%$}%eQ!$v|$8Y!$v|&Q2;!#_R+!#_8,g01g?S8!%Ge+8!%Ge$Q!#^2&!yA$XQ6cO3eO9Q65Q6=Q6Yp+028!s4$>Q6Xp+027!s4$?Q6!,MN$!s4$@Q6V!#:,~!#:,-!%4a77;f1!$lh,8t!%#Mf^!#[=+!%BP4!sfGg01h!#9h$n!$Ln&1O2O3!%$?%!%An+!~HG!uv'!}K$0!#CX$1!x='f1Q4\Q5m!t/%!%3L$!&80&!|\4!|8,!{O$O!%e`$!%@N~!%@N%@!#ge$AQ6U!yD~!yD?!y/E!#as-!xR@s!y/0!x2Rf0!x&01YO2f!wr:p!#\A%p+01_!wr~!wr25Q6BQ6Tp+01J!s4$CQ6Sg01hoS8u!%]~&g01iP!%]b&z!%]P$8vO1S8w!%j9&P!%V0$iiS8xQ1zg01jFS8y!s?$z!zj%a!s3,O3!uy%g01jcS8z!s@'!&02&zO2S8{!#9o&!&'<$!&=1,MO!{\%S8|!sR&}!sb%8}!&/3/g01kJS8~Q!sN&!t,$!u6$2S90Q!%^S%z!t,3N!t,'9!&0Z%9!#;U$Q92!sb$!t,-l1S93Q!sN&Q8v!v,&8y!sw0O!sw+4!%an+!sj,WS95Q!sA'!sj+!tc%4!-R6$S96!sE%96!s`'Q8yQ!s<'!sU+!tA+Q!tA&!sF+8uQ!&6W%Q!w|+!sT+SO2S97Q1HQ!x+$!t%$7!x#-!s3+!tK,z!s;'Q!wo3!s{'TO2S98!v`&!&1z%99!wg0Q8~Q!sI&Q!wW3!sm'UO2S9:!sm&;!wO&;!wO0Q93Q!sI&!wJ1!sj'VO2S9<!wB3Q95Q!s<'!w=0!s]'WO2S9=!tm&=!w?0=!w?/6x!s4'f5!%{V$m=g01mc!{3'!vD$eS9>O1Q!%yb,!sA%f=Q!s?'!vc$f8!vJ$f8!wG+!#CX1SQ5Ag01nDS9?!#M\$g01o0S9@!s1&Y!sM$X!$m7&9AQ7hO3!#s\5!sX$Q9A!%-j'O3Q!sz'Q7_!s/&!sL,EO3Q7f!#:x$BQ5IQ5!/<V%!%\5BPf2!#NC,!sC+O!&29-!#NSD!s=9g020:!#HoUHg020^S9BQ5[!#8,&6S9C!#8gH70Q9B!#>A$g021ES9D!s|%Q5dO3Q5fO3!#9&,!#LGA!#Kj9!&3%CQ5aQ8H!t6'!#MWD!s=9!uiK!#gm'5rO3!ut+Q!uo+7tO3Q5^!uoO!t=@fQ!wb/!trJ^!s[0!#Mz`Q!}028vg021h!~e%S9E!#39$f3!#67'f5!#=w$!#31'!~2+1!~2%!&BK&Q!sc'Q1Hf5!#7P%!sk'6O2f3!sk/!t4$4!#<f$9FQ9F!#?#'!#McOf0f4f;Q5<f3f:f9f1f@p+01WO!v'%@i2Y2H!&%'$Yi2Z2H!%D[$Zi2[2!&%^%[i2\2q!s2%\i2]2H!vm%]i2^2H!&&9$^i2_2H!&'K$_!sh'`2H!&+#$`i2a1!&&E$ai2b1q!s1$bi2c2H!#A+$ci2d2H!&+w$di2e2H!&,<$e!th'f1!#@w$fQ65Q6DQ6Rp+01B!s4$EQ6Qp+026Q65!%vV,6Pfy!sF$GQ6Ofu!s1$IQ6Nfq!s1$JQ6Mfm!s1$KQ6Lfifh!$A4+!s$?Q5|f0O6!&ZE-Sp!&'#'p!%N9&!&ZT+IQ5{p!&ZW&!%z'$p+02FO=ei2g3US!#B~$gi2h3EX!#U6$hi2i2RL!s2$i!&S5$n211100001012!s/$0!&Fo$f!s+$1!sL'0!sL-124!sL+i2j2E!sx%j!sR7!sx/i2k2NC!s2$k!tLCi2l2AR!s2$l!s~=i2m3RP!&6J$mi2n3RP!&6e$n!tZEo3RP!&7H$o!sSEp3RP!#RQ$p!sSEq3RP!&8f$q!sS?2!sS$r3RS!u7%ri2s3RS!u7%s!t5Et3RS!u7%t!sSEu3RS!u7%u!sSEv3RS!u7%v!u7Ew2AL!s2$wi2x3IDS!s_$xi2y3CFG!s3$y!sl+0!tA;z3AN!tA%z!sSE{3AN!s3%{!uCE|3SCH!s3$|!sSE}3FRM!s3$}!sSE~3RAE!s3$~!sSD302TPpB0130!sRE14SP16!sT$1!sTE22AB!sR$2!sRE34SP!sT&3!sTE44LOS!u+%4!sTE53AT!~h$35!sSE62ST!sR$6!sRE72MI!sR$7!sRE83AUX!sS$8!sSE93ERR!sS$9!sSE:8ALLOCINJ!sX$:!sXE;3LB!t,%;!sSE<2H!w0%<!sR?!}%$3=3RA'!sS$=i3>3ST!~8$3>i3?3MI!s3%?i3@2W!{2$3@i3A2MU!s2$Ai3B3PB!|z$3Bi3C3PB!tS$3Ci3D4PBin!s4$Di3E3S!sN&Ei3F3S!sN&Fi3G4S!sN'Gi3H3PR!{n$3Hi3I2pb!s2$Ii3J2s!s2%Ji3K1!~w$3Ki3L2pv!s2$Li3M2a!sI%Mi3N2lo!s2$Ni3O2fc!s2$Oi3P3ra!ue%Pi3Q2tp!s2$Qi3R2s!s2%Ri3S2ra!s2$Si3T4err!t1%Ti3U2m!v1%!#iU$5i3V3LB!zh%Vi3W2L!{w%Wi3X2!'1G$3Xi3Y1d!s1$Yo").
Qed.

  (** ** the post of the found path. [m2]: after the walk's prefix; [m3]: after the hooked reset (its post's conjuncts
      are the premises from [frm0 fc'] to [rpres .. m2 m3], with the stack pointer [SPc] the call ran at); [mF]: after
      the tail's stores. [PF] is the call's own part at mF, built by the walk *)
  Lemma sync_post_hit : forall (d d1 : DS) (st st1 : PState) (LB LBL LBL' NL : list block) (m m2 m3 mF : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR' : bvmap 5 word) (fc fc' : bv 32)
      (lo ab pv S SPc : Z) (errv errv' : word) (ist ist2 : inflate_state)
      (nb : list (N * (bptr * Z))) (fr : list N) (sb pb : block)
      (P : mem -> (N -> option block) -> list (N * (bptr * Z)) -> list N -> Prop)
      (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
    zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
    In pb LB -> blk_addr pb <= pv -> pv + 112 <= blk_addr pb + blk_size pb ->
    (forall a, S <= a < S + 7176 -> fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
    munch [(bv_unsigned sp + -64, bv_unsigned sp); (S, S + 7176); (pv, pv + 112)] m m2 -> wmono psegs m m2 ->
    inf_blks ist2 = inf_blks ist ->
    SPc <= bv_unsigned sp ->
    frm0 fc' ->
    d1 = sd_alloc_n (sd_blocks d (nb ++ fold_right blk_remove (d_blocks d) fr)) (d_alloc_n d1) ->
    d_alloc_n d <= d_alloc_n d1 <= d_alloc_n d + ZI2_TICKS ->
    (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d1) -> List.NoDup (map fst nb) ->
    lbl_rel nb NL -> lbl_rel (fold_right blk_remove (d_blocks d) fr) LBL' ->
    match fr with
    | [] => LBL' = LBL
    | [b] => exists blk, bmap (d_blocks d) LBL b = Some blk /\ LBL' = lb_remove (blk_id blk) LBL
    | _ => False
    end ->
    RHEAP st1 (LB ++ NL ++ LBL') m3 -> ps_so st1 = ps_so st ->
    allocinj_cells psegs PAEF_BLOCK PAEF_EXT m3 d1 ->
    rw_cells psegs m3 RERRNO [C4 errv'] -> rauxv_ok m3 ab ->
    rpres (LB ++ LBL') SPc (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist2) a) m2 m3 ->
    In sb (NL ++ LBL') -> blk_addr sb <= S -> S + 7176 <= blk_addr sb + blk_size sb ->
    munch [(S + 8, S + 12); (S + 16, S + 20); (S + 28, S + 32); (S + 68, S + 72); (pv + 16, pv + 24); (pv + 40, pv + 48)] m3 mF ->
    wmono psegs m3 mF -> mem_inv psegs mF -> stk psegs mF lo (bv_unsigned sp) ->
    P mF (bmap (d_blocks d1) (NL ++ LBL')) nb fr ->
    zi_hook_post (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m
      ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab Z_OK d1 st1 P
      (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 Z_OK) a1' a2' a3' a4' a5' a6' a7'
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
          FR' (ret_pc ra) fc' None mF (seg_rom psegs)).
  Proof.
    intros d d1 st st1 LB LBL LBL' NL m m2 m3 mF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR' fc fc'
      lo ab pv S SPc errv errv' ist ist2 nb fr sb pb P t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
      PRE PBin PB0 PB1 XS MU2 WM2 EIB SPC FRM' ED1 TK1 NBR ND1 LBRn LBR' FRL HP3 SO3 AEF3 ERR3 AUX3 PR3
      SBin SB0 SB1 MU3 WM3 MIF STF PP.
    pose proof PRE as (HP & LBR & ALLOCINJ & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM
                       & SCH & AN0 & AN1 & CFG & IDS).
    pose proof (@ATOP_lo rc) as AL. unfold ZI_STACK_U in LOSP.
    assert (SBin3 : In sb (LB ++ NL ++ LBL')) by (apply in_or_app; right; exact SBin).
    assert (PBin3 : In pb (LB ++ NL ++ LBL')) by (apply in_or_app; left; exact PBin).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ sb HP3 SBin3) as (RS1 & RS2 & RS3 & RS4 & RS5).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ pb HP3 PBin3) as (RP1 & RP2 & RP3 & RP4 & RP5).
    destruct AEF3 as (AR & NC & EL & (rest & RL & EXT)).
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR3.
    assert (XP : forall a, pv <= a < pv + 112 -> fp_strm pv a)
      by (intros a Ha; unfold fp_strm, DslZlib.SIZEOF_z_stream; cbn; lia).
    (* the library's list only shrinks *)
    assert (SUBL : forall b, In b (LB ++ LBL') -> In b (LB ++ LBL)).
    { intros b Hb. apply in_app_or in Hb. apply in_or_app. destruct Hb as [Hb|Hb]; [left; exact Hb| right].
      destruct fr as [|f0 [|f1 fr']]; [rewrite FRL in Hb; exact Hb| | destruct FRL].
      destruct FRL as (blk & _ & ELB). rewrite ELB in Hb. exact (A_closeL.lb_remove_subC _ _ _ Hb). }
    assert (SUB3 : forall b, In b (LB ++ LBL') -> In b (LB ++ NL ++ LBL')).
    { intros b Hb. apply in_app_or in Hb. apply in_or_app. destruct Hb as [Hb|Hb]; [left; exact Hb| right].
      apply in_or_app. right. exact Hb. }
    unfold zi_hook_post.
    do 18 eexists. exists nb, NL, fr, LBL'.
    split; [reflexivity|]. split; [exact FRM'|]. split; [unfold Z_OK; lia|].
    split; [exact ED1|]. split; [exact TK1|]. split; [exact NBR|]. split; [exact ND1|].
    split; [exact LBRn|]. split; [exact LBR'|]. split; [exact FRL|].
    split.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP3| exact MU3| exact WM3|].
      repeat (apply Forall_cons;
                [first [right; right; exists sb; split; [exact SBin3| cbn [fst snd]; lia]
                       | right; right; exists pb; split; [exact PBin3| cbn [fst snd]; lia]]|]).
      apply Forall_nil. }
    split; [exact SO3|].
    split.
    { unfold allocinj_cells, PAEF_BLOCK, PAEF_EXT.
      split; [eapply rw_cells_transport; [exact AR| exact MU3| exact WM3| cbn [disjoint_from cells_size csize Nat.add]; lia]|].
      split; [eapply rw_cells_transport; [exact NC| exact MU3| exact WM3| cbn [disjoint_from cells_size csize Nat.add]; lia]|].
      split; [eapply rw_cells_transport; [exact EL| exact MU3| exact WM3| cbn [disjoint_from cells_size csize Nat.add]; lia]|].
      exists rest. split; [exact RL|].
      eapply (rw_cells_transport_n _ _ _ _ _ 4096); [reflexivity| exact EXT| exact MU3| exact WM3| cbn [disjoint_from]; lia]. }
    split; [exact MIF|]. split; [exact STF|].
    split; [unfold RERRNO; eapply rw_cells_transport; [exact ERR3| exact MU3| exact WM3| cbn [disjoint_from cells_size csize Nat.add]; lia]|].
    split; [eapply rauxv_ok_frame; [exact AUX3| exact MU3| exact WM3| unfold RAUXV_CELL;
              repeat (apply Forall_cons; [cbn [fst snd]; lia|]); apply Forall_nil]|].
    split.
    { (* the client's bytes outside the footprint: the prefix, the reset, the tail *)
      assert (R1 : rpres (LB ++ LBL') (bv_unsigned sp)
                     (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) m m2).
      { eapply (rpres_weaken (LB ++ LBL) (LB ++ LBL') (bv_unsigned sp) (bv_unsigned sp)); [| apply Z.le_refl| exact SUBL| intros a Xa; exact Xa].
        eapply (USpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU2| exact WM2| | exact ATL| lia].
        apply Forall_cons; [right; cbn [fst snd]; split; lia|].
        apply Forall_cons; [left; cbn [fst snd]; intros a Ha; right; apply XS; lia|].
        apply Forall_cons; [left; cbn [fst snd]; intros a Ha; left; apply XP; lia|].
        apply Forall_nil. }
      assert (R2 : rpres (LB ++ LBL') (bv_unsigned sp)
                     (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) m2 m3).
      { eapply (rpres_weaken (LB ++ LBL') (LB ++ LBL') SPc (bv_unsigned sp)); [exact PR3| exact SPC| intros b Hb; exact Hb|].
        intros a Xa. rewrite EIB in Xa. exact Xa. }
      assert (R3 : rpres (LB ++ LBL') (bv_unsigned sp)
                     (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) m3 mF).
      { eapply (rpres_weaken (LB ++ NL ++ LBL') (LB ++ LBL') (bv_unsigned sp) (bv_unsigned sp)); [| apply Z.le_refl| exact SUB3| intros a Xa; exact Xa].
        eapply (USpPres.rpres_of_munch st1 (LB ++ NL ++ LBL') (bv_unsigned sp) lo); [exact HP3| exact MU3| exact WM3| | exact ATL| lia].
        repeat (apply Forall_cons; [left; cbn [fst snd]; intros a Ha; first [right; apply XS; lia| left; apply XP; lia]|]).
        apply Forall_nil. }
      exact (rpres_trans _ _ _ _ _ _ R1 (rpres_trans _ _ _ _ _ _ R2 R3)). }
    exact PP.
  Qed.
End SyncPost.
