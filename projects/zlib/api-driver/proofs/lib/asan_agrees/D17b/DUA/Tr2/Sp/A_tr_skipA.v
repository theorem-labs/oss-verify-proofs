(*                      (claim                 ;           's YES       , kit-statement review:                     ):
                               , THE CLOSE OF THE r2 SKIP TAIL, the r2 twin of the 11-15 A_tr_closeA rc-2 family
   (arm_rc2QA / arm_rc2Q_introA / arm_rc2Q_closeA, dropped from the r2 A_tr_closeA as "no r2 code"): on the r2 ASan pin
   the want_inf arms' NULL-stream path (about 10 arms;        l.444) jumps to target_run+0x2ba0, which runs the digest
   step with rc = 2, sets last_rc = 2, reloads s6 from 456(s1), and joins the accounting tail at +0x56a0 (n_skip += 1,
   s8 := 520(s1)) to the join +0x56cc.
   THE WALK is the ONE placed copy                        (         ; A_A21_walk cites it too): imported, not moved or
   re-walked (   ;                    a placed Pf file is a stable import, moving it would rebuild A_A16_walk / A_A21_walk
   for nothing).
   THIS TEXT, in A_tr_closeA's style and Section form (the kit's own laws one by one, as TailClose: RA-2 binds tops only):
   - aframe_skip_slotA: the frame word 456 (ArmStmtA.aflo_cells word 57) = SHB, as aframe_tail_slotsA reads 384 / 416 /
     520 / 528;
   - arm_skipQA: arm_tailQA's shape at the SKIP entry A_A16_walk.A16_SKIP: s4 = the op, s8 FREE (the code sets it from the
     slot 520), the rc FIXED at 2 (the code writes 2), plus A_tr_closeA.arm_endRA;
   - arm_skipQ_introA: arm_skipQA from arm_endRA at (2, d4);
   - arm_skip_evtA: arm_tail_evtA's walk-and-post with sdA_skip in place of A_tr_tail (sdA_skip's post is acct_closeA's
     premise at rc 2: VAT .. (acct_vmcA c op 2), the same munch windows; s6 comes back as the slot 456's SHB, s8 as the
     slot 520's FB + 160: arm_regsA);
   - arm_skipQ_closeA: arm_tailQ_closeA word for word, with arm_skipQA (the op bound (k < 28)%N, as the tail's; it gives
     sdA_skip's 0 <= op < 256).
   Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ASpPres A_minvA ASpKit A_tr_tailA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DriverD DslMonad DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_tr_closeA.     (* the tail closes: arm_regs8A, arm_endRA, acct_closeA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_A16_walk.      (* sdA_skip, A16_SKIP: the ONE walk copy *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_A_tr_skipA () := KReplay.lz_vm "##[OI;9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr28ArmStmtA5actxA00!swntrs!swqscrA00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes4list00I9!urT3Lib5Cells4cell00!t2<6option00C!w$k7aframeAI4ELinuxProcessSemantics?!s<2<MemImageType7Segment!u$/!wD4Z!uF45Logic3and00C!vMY4Step8rw_cellsC!vN;3appC56Stdlib6ZArith6BinInt1Z3add!sC<6of_natC!x<_:!tk$_size!snV6Common;Startup_kit<!ug'_appC:!xq]5DAImg5psegsC!#3Um_s1!sul:aflo!xN&!tqofrK!}yA2K!}ye!u}phi!u}%!#59=Z!#4lH1C!#6G?7Z_to_bv!u3c7ShadowA3SHB!w3B1C<!t:a2Sp;A_tr_closeA>!|1+takeA!~x,5Lists7ListDef6firstn!tk<3nat!vq/!sE71!t';3map!zqnt_j0!suq8!sul6at_j16!yGk9s!s-$_of!tpnx_112!svq20!svr8!svq36!svq44!svq5!wVr6!wVr6!wVr7!wVm7A_V_OFF!top24!ugm7at_f256!#BV<sub!t<l:at_repeat!#>dl;at_step_max!s{l8at_terse!x#nt_cfg!vipcfg_len!trppay!trppay!trp7at_seed!w_q03!}Xp42!#7%n!|B$!#J_U!#KZ%3Dsl8DslBytes9fnv_prime!swobasis!xQpj5!#:dm!sw%52!#D1:5skipn!#FZ{skipA".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation fpk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.

Section SkipSlot.
  Context {rc : runConstT}.
  (** the frame word 456 = SHB (ArmStmtA.aflo_cells word 57: the shadow base the SKIP code reloads into s6) *)
  Lemma aframe_skip_slotA : forall F T X hv sn st h2 fsv m, aframeA F T X hv sn st h2 fsv m ->
    rw_cells psegs m (ac_s1 F + 456) [C8 (Z_to_bv 64 SHB)].
  Proof.
    ltac2:(KReplay.run1z (kr_t_A_tr_skipA ()) [] "##\lp%1p'2g0000g001Ag002Rg003cS10g004FS11g004dS12Q!s%1g005IS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%'g005nS1;g006NS1<O1!s;%7RQ10Q11Q15O1O1O1pB1000S1=g0084f8f7f6f5f4f3f2f1f0O9Q!sl$9ES1>O1Q!sO$:DS1?Q1;Q!t#%!s-%g00:bS1@g00;=S1A!sj%g00<BS1BQ1<!su$3O4Q1@Q1A!t3'O4!s3&g00<_S1Cf3g00=<S1Dg00=\S1Ef2!tz$2f1O4O2!u$'F!sn&!ty&!sn%4f3Q1Cf2Q1DQ1Ef1!s_&0O4O2!tC+Q!t]%2f1O3O4S1G!sy%Q1G!sy&!ux&!sy%6f5Q1Cf4!sy&3!sy&2!tZ,g00>d!vQ-5f1n20010!s#$12!s-%0i203cs2pB0120i213cs1!s3$1i221A!s1$2i231m!s1$3i244segs!s4$4!w,$!wH%Q!wC5Q1FpB1120!s+$1!s+$2!s+$3!s+$4f0g00@7S1H!wZ$A?S1If:!w|$BNS1Jg00CbS1Kf:O1f9f8O3S1Lg00E1S1MQ1<g00EQS1Nf7!sZ$FUS1O!vF,O3S1Pf1O6!v_%Q1Hf2Q!t/%Q1L!vf$!s:&C!s=+DQ1EQ1L!vm%Q1P!wi%!se'3Q1If;O1Q1JQ1Kf;O1f:f9O3S1Q!su+3!su&;!su,Q!su'MQ1<Q1Nf8O1Q1O!{<'O4!z?%!se$4!se&!zz%GiS1R!}+/HGS1S!s7'S!s%$!};&T!s,%U!|P%!t@2g00HlS1VQ19g00IRS1WO2!t0$J^S1X!wt$O3O4f0!tU&5Q1If=!u`+=O1f<f;!tv-6!tv&>!u],!sP$>O1f=f<O3!uj3!v-$Of:f9f8f7!uj%g00K>f7!sq&?!sq'g00L\S1Y!xP%M;S1ZQ!s%~!s%og00MZS1[!wL-!s$~!s$/S1\g00N9!}>$<!s+$NQ!x`$f0O2O1i251z!}l$5!w[$?g00NU!x-%!s5&Od!s50Q3!s5,!wi$K!wi%RQ!#8^3!zG$4O1S1]!tZ%^!s,%_!tl&2!slA!{/%!s2+!{8&`O1S1aO1S1b!u_-!sq,g00R!sv'!sx0SQ1TO1S1c!sn%d!s\/!tL&!s36!uW<!tL9!sT8a!t@%eO1S1f!sUB8O1S1gO1S1h!t#EU!tPK!uu%`!u%-1S1i!s\:8!sv,g00SU!~P%!s5&Te!s50V5!s50WE!s50X!sb1Y!sb1[!sb1\!sb1]!sb-!x41!y-/2!y:1!yL/SQ1e!ug/O1S1j!s71!s$'!u}-!v$'g00^eO2S1kQ!vG<2Q!x=$!wD;7!w^Bd!tM&!sJ9_!s@<g!x^K!u~%!|F&l!ug/S1m!xQ-`6!w@0aF!~O0bWS1n!~>:!s%~!s%^hO1S1oO1S1pO!x^8S1q!s?9!s$eS1r!vJ$S!tg7S!s%C!#4J%sO1S1tO1S1u!t>B!xv/k!tG$6!}t0c4!#7T-nQ!tl6!t`A2Q1t!tRB!tT-!t/S2Q!uXM!{F5o!sO/!ui+dH!z}0e]!s50fo!s50h?!s50iS!s50jc!s50l7!s50m!t7-!|-:!#4J-jO!xJ$v!uZ5!x2-!~&6!vK+5!sg%wO!v;Hh!t0M!t3/]O!tm3!t2>p!t2MSQ!#><$!s{1g00nX!#867!s_/!vg2!s+%6!tw4!tZ6!{WV!sP%s!t+?!s$&!v75!#9x4!x\$S1xO1S1y!sd/!sb'W!sk7!se%yO1S1z!sY5!t=2!sH4g00oh!zY8!uX/x!t\/!x+0kQ!#8l+!yI>!zF8!w7/q!sA1!so<2Q!#:;0!y3,118!s1+2I!s1+3Z!}>/14k!uc/!t2&XQ1?O1O3!s$~!s$U4S1{!#Lr&S1|g016<Q1<Q1\Q1{O3S1}Q1ZQ1[O1g016Zf7!#Lo'{Q1\f1O5O5!#N$%7Q1|Q1Y!sd$!sY%Q1}!#Nk$i262H1pB2126i272_HpB0127i281!s1%8f1f0O2!#UP/!s/&!s]$8i292H!s2%9!sX%!#U>&:3fsv!s3$:i2;2h!#Uz$;i2<2st!s2$<i2=2sn!s2$=i2>2h!sV%>i2?1X!s1$?i2@1T!s1$@i2A1F!s1$Ao").
Qed.
End SkipSlot.

Section TailSkip.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  (** A_tr_closeA.TailClose's laws, one by one (a KIT keeps them; RA-2 binds tops only) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  (** THE SKIP ENTRY target_run+0x2ba0 (A_A16_walk.A16_SKIP): s4 = the op index, s8 free, the rc [fst p] = 2 *)
  Definition arm_skipQA (F : actxA) (RNG0 : footprint) (k : N) (d0 : DS) (m0 : mem) (T : atrsA) (sn st : word)
      (fsv : list cell) (gp tp s0 : word) : Z * DS -> PStateA -> footprint -> machine_state -> Prop :=
    fun p s' RNG' ms' =>
      exists (X : ascrA) (hv h2 : word) (m : mem)
             (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
        ms' = MS (A_tr_closeA.arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
                                         (Z_to_bv 64 (Z.of_N k)) s5 s8 t3 t4 t5 t6)
                 FR (Z_to_bv 64 A_A16_walk.A16_SKIP) fc None m (seg_rom psegs)
        /\ fst p = 2
        /\ A_tr_closeA.arm_endRA librep hp AI glob_shzA F RNG0 d0 m0 T X hv sn st h2 fsv (snd p) s' RNG' m fc.

  Lemma arm_skipQ_introA : forall (F : actxA) (RNG0 RNG : footprint) (k : N) (d0 d4 : DS) (s : PStateA)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (m0 m : mem)
      (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    A_tr_closeA.arm_endRA librep hp AI glob_shzA F RNG0 d0 m0 T X hv sn st h2 fsv d4 s RNG m fc ->
    arm_skipQA F RNG0 k d0 m0 T sn st fsv gp tp s0 (2, d4) s RNG
      (MS (A_tr_closeA.arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (Z.of_N k)) s5 s8
                                  t3 t4 t5 t6)
          FR (Z_to_bv 64 A_A16_walk.A16_SKIP) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros E. unfold arm_skipQA. cbn [fst snd].
    exists X, hv, h2, m, ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s5, s8, t3, t4, t5, t6, FR, fc.
    split; [reflexivity|]. split; [reflexivity| exact E].
  Qed.

  (** THE SKIP's CLOSE, machine and memory: from the SKIP entry with the arm's own state to the contract's post at the
      join, at the accounted state for rc = 2 (arm_tail_evtA with sdA_skip in place of A_tr_tail) *)
  Lemma arm_skip_evtA : forall (F : actxA) (RNG0 RNG : footprint) (k : N) (d d4 : DS) (s : PStateA)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (m0 m : mem)
      (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    fpk (ac_L F) RNG0 RNG -> ExecF.rng RNG (V_A F) A_V_SIZE -> ExecF.rng RNG (ac_s1 F) (A_TRF_SIZE - 32) ->
    MemInvA librep hp AI glob_shzA F RNG d4 s m -> aframeA F T X hv sn st h2 fsv m -> afkA F m ->
    presFA AI F (winArmA F) m0 m ->
    dinv d4 -> arm_frame d d4 -> (k < 28)%N ->
    d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    frm0 fc ->
    ExecF.evtF psegs RNG
      (fun ms' => fpk (ac_L F) RNG0 RNG
                  /\ arm_postA librep hp AI glob_shzA F k T sn st fsv d m0 gp tp s0
                       (tt, account_funA (Z.of_N k) 2 d4) s RNG ms')
      (MS (A_tr_closeA.arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (Z.of_N k)) s5 s8
                                  t3 t4 t5 t6)
          FR (Z_to_bv 64 A_A16_walk.A16_SKIP) fc None m (seg_rom psegs)).
  Proof.
    intros until fc. intros AOK ESP FPK RV6 RS1 MI AF AK PR DI AFR HK BOK BLE BSK FC.
    destruct MI as (c & MC). apply (MemInvAc_iff librep hp AI glob_shzA) in MC. destruct MC as (LA & LBL & errv & MO).
    pose proof (minv_wfcA librep hp AI glob_shzA _ _ _ _ _ c LA LBL errv AOK MO) as WFC.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF3 & UZ2 & UZ1 & RVV & VIM
                       & VAB & _).
    pose proof MO as (V & REL & WF & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & STK & _).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G13 & G14 & G15 & _).
    pose proof (vw_budget _ WF) as WB. pose proof (vw_step_max _ WF) as WSM.
    pose proof (af_n_ok _ _ AFR) as AOKn. pose proof (af_n_liberr _ _ AFR) as ALEn. pose proof (af_n_skip _ _ AFR) as ASKn.
    pose proof (af_budget _ _ AFR) as ABu.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    assert (VF : 0 <= ac_fr F /\ V_A F + 648 <= ac_lo F) by (unfold V_A, A_V_OFF, A_V_SIZE in *; lia).
    destruct (A_tr_closeA.aframe_tail_slotsA _ _ _ _ _ _ _ _ _ AF) as (SL384 & SL416 & SL520 & SL528).
    pose proof (aframe_skip_slotA _ _ _ _ _ _ _ _ _ AF) as SL456.
    change (A_tr_closeA.arm_regs8A F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (Z.of_N k)) s5 s8
              t3 t4 t5 t6)
      with (tregs (ac_s1 F) (V_A F) ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 (Z.of_N k)) s5
              (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (ac_fr F))) s8 (Z_to_bv 64 (V_A F + 576))
              (Z_to_bv 64 (V_A F + 192)) t3 t4 t5 t6).
    apply (A_A16_walk.sdA_skip FR fc (ac_s1 F) (V_A F) RNG _ (Z.of_N k) (ac_fr F + 160) (Z_to_bv 64 SHB) c m
             ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5
             (Z_to_bv 64 SHB) (Z_to_bv 64 (shadow_of (ac_fr F))) s8 (Z_to_bv 64 (V_A F + 576)) (Z_to_bv 64 (V_A F + 192))
             t3 t4 t5 t6).
    - exact VIM.
    - unfold VSIZE, A_V_SIZE, ARM_STACK_A in *. lia.
    - exact V.
    - exact WFC.
    - exact RV6.
    - exact MEMI.
    - unfold ARM_STACK_A, A_TRF_SIZE in *. lia.
    - unfold VSIZE, A_V_SIZE, ARM_STACK_A, A_TRF_SIZE in *. lia.
    - unfold ARM_STACK_A, A_TRF_SIZE in *. lia.
    - exact RS1.
    - exact SL416.
    - exact SL456.
    - exact SL520.
    - exact SL528.
    - lia.
    - rewrite G15, ASKn. lia.
    - intros m' y10 y11 y12 V' MU' WM' MI'. apply ExecF.evtF_done.
      assert (B4 : d_n_ok d4 < d_budget d4 /\ d_n_liberr d4 < d_budget d4 /\ d_n_skip d4 < d_budget d4) by lia.
      destruct B4 as (B4a & B4b & B4c).
      (* acct_closeA takes the TailClose laws it uses, in TailClose's order: apply each one that it takes *)
      pose proof (A_tr_closeA.acct_closeA librep hp AI glob_shzA) as AC.
      first [specialize (AC LR_FRAME) | idtac]. first [specialize (AC LR_VM) | idtac].
      first [specialize (AC GS_FRAME) | idtac]. first [specialize (AC ACI_FILE) | idtac].
      first [specialize (AC ACI_BUF) | idtac].
      destruct (AC F RNG d4 s m m' c LA LBL errv (Z.of_N k) 2 T X hv sn st h2 fsv AOK ESP MO AF AK ltac:(lia) B4a B4b B4c
                  V' MU' WM' MI') as (MI2 & AF2 & AK2 & PR2).
      split; [exact FPK|].
      unfold arm_postA.
      exists ra, t0, t1, t2, y10, y11, y12, a3, a4, a5, a6, a7, s2, s3, (Z_to_bv 64 (Z.of_N k)), s5, t3, t4, t5, t6, X, hv, h2,
             FR, fc, m'.
      split; [reflexivity|]. split; [exact FC|]. split; [exact MI2|]. split; [exact AF2|]. split; [exact AK2|].
      split; [eapply presFA_trans; [exact PR| exact PR2]|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp.ASpPure.fl_relA.
      exists 2, d4. split; [lia|]. split; [exact DI|]. split; [exact AFR| reflexivity].
  Qed.

  (** THE SKIP's CLOSE, as the action (arm_tailQ_closeA word for word, with arm_skipQA) *)
  Lemma arm_skipQ_closeA : forall (F : actxA) (RNG0 : footprint) (k : N) (d : DS) (m0 : mem) (T : atrsA) (sn st : word)
      (fsv : list cell) (gp tp s0 : word),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> (k < 28)%N ->
    d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    forall (rcv : Z) (d4 : DS) (s : PStateA) (RNG : footprint) (ms : machine_state),
      arm_skipQA F RNG0 k d m0 T sn st fsv gp tp s0 (rcv, d4) s RNG ms ->
      ImplA.implMDA RNG (accountD (Z.of_N k) rcv d4) s
        (fun r' s' RNG' ms' => fpk (ac_L F) RNG0 RNG'
                               /\ arm_postA librep hp AI glob_shzA F k T sn st fsv d m0 gp tp s0 r' s' RNG' ms')
        ms.
  Proof.
    intros F RNG0 k d m0 T sn st fsv gp tp s0 AOK ESP HK BOK BLE BSK rcv d4 s RNG ms HQ.
    unfold arm_skipQA in HQ. cbn [fst snd] in HQ.
    destruct HQ as (X & hv & h2 & m & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3 & s5 & s8
                    & t3 & t4 & t5 & t6 & FR & fc & EMS & RC2 & E).
    subst rcv.
    destruct E as (FPK & RV6 & RS1 & MI & AF & AK & PR & DI & AFR & FC). subst ms.
    unfold accountD. apply A_tr_closeA.implMDA_modifyA.
    exact (arm_skip_evtA F RNG0 RNG k d d4 s T X hv sn st h2 fsv m0 m
             ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 t3 t4 t5 t6 FR fc
             AOK ESP FPK RV6 RS1 MI AF AK PR DI AFR HK BOK BLE BSK FC).
  Qed.
End TailSkip.
