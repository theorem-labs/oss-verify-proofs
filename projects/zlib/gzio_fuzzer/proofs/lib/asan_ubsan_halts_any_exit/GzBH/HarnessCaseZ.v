(* SPDX-License-Identifier: MIT *)
(** * GzBH.HarnessCaseZ — the switch's cases 22-25 on gzio_fuzzer's PATCHED ASan+UBSan harness (the both image): zlibVersion, zlibCompileFlags, get_crc_table, zError

    [HarnessDefsP.case_stmtA] for the four cases that call none of the gz layer ([calls_of] is []): the model's
    operation is [ret (file, false)], and the machine runs one leaf call and jumps to the join.
    - [hw_skipA]: the world at the join, from the world at the case, with the operation's bytes consumed and one
      more operation done.  On the both image hcellsP's [live8] flag depends on the input left and the operations
      done, so the lemma asks for a non-empty input before the operation ([0 < zlen (pre ++ rest)]: the cell at
      sp1 + 8 is then already known); the cases give it from their operation byte.
    - Cases 22 zlibVersion (0x95860), 23 zlibCompileFlags (0x9586c) and 24 get_crc_table (0x89574): leaf functions
      without a frame, so the memory and the runtime state do not change ([leaf_joinA]).
    - Case 25 (zError, whose frame write needs the env laws) is GzBH/HarnessCaseZE.
    - One section hypothesis beside the instance's: [L_csub] (the plain harness's law). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit R_cache_defs R_isPoisoned.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB WalkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessB HarnessProP HarnessDefsP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_HarnessCaseZ () := KReplay.lz_vm "#$-YI47Corelib4Init9Datatypes3nat00!sE<4list00I99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit2Gz;GzContracts5gz_fn00I45stdpp9bitvector;definitions2bv00K!tj+7Numbers7BinNums1N02!sD=8positive!sKI3!uz<6option00C!u|d1B8RT_iface3rtsI!uQ=Z!w;j6GzDefs4gzst00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!vSG1I!sw:?!s<25State5Model00!s\K3Run6config!zb45Peano2le!y8/!{C72!sEA1!s~3Logic2eq00C56Stdlib6ZArith6BinInt1Z6modulo!zX>Z02!yDe4GzBH<HarnessDefsP7hworldAC!u&13Nat3subK!}}A!taf3Lib2FP4frm0!uWw6croomP!|xp9fdfs_only!uvi5RzCPS:mat_stable!t|p4ASTA!|/K>!}n$!sE+=machine_state!#4_f3Lib6M!}s$2MS!v^jFrame3mkRC!#8L?7Z_to_bv!}=<3subC!#5{nzlen!t<=add!~p=shiftr!sF=of_nat!|Aw4JT_P!t#w3jtPK!#;[B!#3Ze6Common8PropExec7seg_rom!z|jImageA5bsegsC!#8:68eq_ind_r!t?fGzA6ImplMA6i!s,$I!|AiNodes4nod!~4iGzB<!#Bl,B4obsF!#D3<prod!#DS>bool!tfg2Gz5GzOps4gre!|;gSpec5Monad1MK!uUA1K!uUA!#=fw8at_joinA!ubp4mretC4!#49%9micromega;ZifyClasses;rew_iff_re!#6_<2lt!#@r?1C!~}<length!tSB5mkrel!}K9!tj%flK!#B}:1!t'Eapp!uR34Znat5Nat2Z8inj_succ!soB7!vI&!vE>e!t5>6inj_!sH@9is_nonneg!tX69SatDivModCZ_mod!sP&!s,&!#CxA1I!sw5:ZM!u\,!tY$!z-$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#48<uni!t\?4kin!~I$!t|D4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE!#L<<!ur%!t8J5!t8E3!wK<8B!uq&C!yt@CZ!sT$Checker_sound!#6cA1!sxA=!sx0C!zP<4find!#4J;3app!#MW6add!~hB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!~p+5!}<$8PeanoNa!t[,!#38<7inj_add!}i@3!xyI!z}F4!uE+5Lists4List:!#81$_!vl5!#7J$6!#B5$!#@<h5WalkB>!#B2$_ret_evtC!#VEM9cfg_model!#UF9x0!#R/w:loopP_join!v$o8asta_p!s{hLib4Exec3!vq$!#NP>6bv_add!tBi8StepFast;sf_evt_stepK!#aFC1!tqAD!#PC%_obligation_1K!#^5?5Instr5instr03K!#^aG4tree02!sSO1!#MbC1C!#UMX:fetch_word!shZ8is_ecallI!vHM!#b'BDecodeC:d!s-$_any!yNr:sf_transMRK!umY>!#X~&result!wG=!x>2sext!uCr8sf_congT!s~z1!s~r7sf_btg!u}f!#UU26v_addi!wQA3Sem2w0!~jA9bv_signed!sNA;bv_un!sP&!#6NhStepD!sz'_!#4B&add!uME5alu64!#4aGaluop01!wJu8alu!wL$!#68M8!#92End!sKEnot!xjG1!#pK=N!#mD4Logic3and0!yKB5bv_eq!xui!#dh%6ret_pc!wmu9b_addsext!wnN4!#>qm8evt_done!#TT9x!z[g!#A++3pinC:!#C'oCaseZ5!s+$:leaf!#Z,%!#Fn59app_nil!#a^iM9M!tQ&P8run_op_p!#Ky<fst!#b$eGzH:Gzio!#=1$3gop!#b+i!s}/;dec_op_bod!#>0e!#^r5calls_of!vL=s!#K=f!#IB5case_stmtA!~&u7v_auipc!#myAl!#:?mF!#:?6_r!#<CDconca!#>9u7b!uz%!#4|M2".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

Section CaseZ.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable hops : h_ops (@M St).
Variable gfuel : nat.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable cl_push : Cl -> Z * nat -> Cl.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variable cr_of : gz_fn -> Z.
Variable hpot : option G -> Z.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
(** The client's own memory, any part of it (plain [L_csub] of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzH/HarnessPro.v). *)
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.

Local Notation hworldA :=
  (hworldA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation at_joinA :=
  (at_joinA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation case_stmtA :=
  (case_stmtA gops hops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
     cl_push RT nstep cr_of hpot).

(** The world with the operation's bytes [pre] consumed, at any later count of operations done. *)
Lemma hw_skipA : forall (i j : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G)
    (file dp : Z) (pre rest : list Z),
  (i <= j)%nat -> 0 < zlen (pre ++ rest) ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pre ++ rest) ->
  hworldA j fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file (dp + zlen pre) rest.
Proof.
  intros until rest. intros Hij ZPOS HW.
  destruct HW as (E0 & A0 & FR & EN & GZF & MOK & API & HC & DATA & DRNG & ACC & CL & DPOS & DLO & DLEN & HW16).
  destruct HW16 as (S1 & S2 & S3 & S4 & S5 & F1 & F2 & F3 & F4 & AR & MI & STK & FRS & SP0 & LEN & CR & LV
                    & B1 & B2 & B3 & B4 & INC & NFA).
  (* the frame's cells with the later [live8] flag: the flag was already true (the input was not empty) *)
  assert (HC' : hcellsP m usp sp1 f file ((0 <? zlen rest) || (0 <? Z.of_nat j)) rsav).
  { unfold hcellsP in HC |- *. destruct HC as ((j0 & j16 & j1 & w8 & HFc & HL) & HCr).
    split; [| exact HCr].
    exists j0, j16, j1, w8. split; [exact HFc|]. intros _. apply HL.
    rewrite (proj2 (Z.ltb_lt 0 (zlen (pre ++ rest))) ZPOS). reflexivity. }
  assert (ZA : zlen (pre ++ rest) = zlen pre + zlen rest) by (unfold zlen; rewrite length_app; lia).
  assert (ZP : 0 <= zlen pre) by (unfold zlen; lia).
  assert (ZR : 0 <= zlen rest) by (unfold zlen; lia).
  unfold gz_bytes in DATA. rewrite map_app in DATA. apply bytes_at_app in DATA. destruct DATA as [_ DATA].
  rewrite length_map in DATA.
  apply Forall_app in DRNG. destruct DRNG as [_ DRNG].
  rewrite ZA in ACC, CL, DLO, DLEN, INC.
  refine (conj E0 (conj A0 (conj FR (conj EN (conj GZF (conj MOK (conj API (conj HC' (conj _ (conj DRNG
    (conj _ (conj _ (conj _ (conj _ (conj _ (conj S1 (conj S2 (conj S3 (conj S4 (conj S5 (conj F1 (conj F2 (conj F3
    (conj F4 (conj AR (conj MI (conj STK (conj FRS (conj SP0 (conj _ (conj CR (conj _
    (conj B1 (conj B2 (conj B3 (conj B4 (conj _ NFA))))))))))))))))))))))))))))))))))))).
  - unfold gz_bytes, zlen. exact DATA.
  - intros Z1. apply (acc_sub bsegs m dp (zlen pre + zlen rest)); [apply ACC; lia | lia | lia].
  - apply (L_csub _ s (wz (sp1 - 96)) dp (zlen pre + zlen rest)); [exact CL | lia | lia | lia].
  - lia.
  - lia.
  - lia.
  - lia.
  - unfold live_used in *. lia.
  - intros Z1. destruct (INC ltac:(lia)) as (p & n & IN & P1 & P2). exists p, n. split; [exact IN | lia].
Qed.

(** The room at the join, from the room at the case: an operation that calls no gz function moves no handle. *)
Lemma hroom_of_croomA : forall (k : nat) (r : option G), croomP k r -> hroomP k r.
Proof.
  intros k r (U & L & _). split.
  - intros g Hg. specialize (U g Hg). assert (0 <= 2 ^ 32) by lia. lia.
  - intros g Hg. specialize (L g Hg). lia.
Qed.

(** A case that calls no gz function: the machine from the case's target reaches the join with the input at
    [dp + zlen pre], the memory, the runtime state and the fp control unchanged, and only [ra] and [a0] new. *)
Lemma leaf_joinA : forall (k : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (gp tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G)
    (file dp : Z) (pre rest : list Z)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5v s6v s9v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (mo0 : Model) (c' : config),
  (k <= 1)%nat -> 0 < zlen (pre ++ rest) ->
  hworldA (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pre ++ rest) -> frm0 fc ->
  croomP k r ->
  ASTA RT Σ (pin PMc mo0)
    (fun ms => exists ra' a0' : word,
       ms = MS (mkR ra' (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0' a1 a2 a3 a4 a5 a6 a7
                    (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) s5v s6v (wz JT_P)
                    (wz (dp + zlen pre)) s9v s10v s11v t3 t4 t5 t6)
               F (wz loopP_join) fc None m (seg_rom bsegs)) c' ->
  at_joinA k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh (dp + zlen pre) rest (r, false) s c'.
Proof.
  intros until c'. intros HK ZPOS HW FRM ROOM HA.
  destruct (ASTA_unpack RT Σ _ _ c' HA) as (ms' & (ra' & a0' & ->) & HA').
  unfold HarnessDefsP.at_joinA.
  exists file, Σ, ra', t0, t1, t2, a0', a1, a2, a3, a4, a5, a6, a7, (wz (zlen rest)), (wz (Z.of_nat k)),
    s5v, s6v, (wz JT_P), (wz (dp + zlen pre)), s9v, s10v, s11v, t3, t4, t5, t6, F, fc, m.
  cbn [fst snd].
  split; [exact (hw_skipA (1 - k) (2 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp pre rest
                   ltac:(lia) ZPOS HW)|].
  split; [exact FRM|]. split; [exact (hroom_of_croomA k r ROOM)|].
  exact (asta_true RT Σ _ _ c' HA').
Qed.

(** Case 22, zlibVersion(): jal 0x95860 (auipc, addi, ret), then the join. *)
Lemma case22A : case_stmtA 22.
Proof.
  intros k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp b d' ra t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v
    t3 t4 t5 t6 F fc PMc cf HK HB HW FRM ROOM FDO MST HA.
  cbn [dec_op_body fst snd run_op_p run_op calls_of]. rewrite app_nil_r. rewrite GRET.
  change (wz (jtP 22)) with (wz 0x86cf8) in HA. assert (ZPOS : 0 < zlen ([b] ++ d')) by (unfold zlen; cbn [app length]; lia).
  replace (dp + zlen (b :: d') - zlen d') with (dp + zlen [b])
    by (change (b :: d') with ([b] ++ d'); unfold zlen; rewrite length_app; lia).
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc (cfg_model cf)); [exact MST| exact (asta_pin RT Σ PMc _ cf HA)| |].
  2: { intros c' Hc'. apply (leaf_joinA k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp [b] d'
                              t0 t1 t2 a1 a2 (wz 2147450880) a4 a5 a6 a7 (wz (zlen (b :: d'))) s6v (wz dp) s10v s11v t3 t4 t5 t6 F fc PMc
                              (cfg_model cf) c' HK ZPOS HW FRM ROOM Hc'). }
  intros ms <-. unfold loopP_join.
  do 5 zstep. apply evt_done. cbv beta. do 2 eexists. change (zlen [b]) with 1. reflexivity.
Qed.

(** Case 23, zlibCompileFlags(): jal 0x9586c (li, ret), then the join. *)
Lemma case23A : case_stmtA 23.
Proof.
  ltac2:(KReplay.run1z (kr_t_HarnessCaseZ ()) [] "#%8hp%1p%2p%3p%4p%5p'2p'3g0000S10g000OS11g000oS12O1p,2Clp,2Stg002HS13g002kS14g003IS15Q!s%1g003nS16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=g004SS1>Q13Q14Q18!s\%?O1pB1!ta$@g0055S1Ap,2RTO1g006FS1BQ1BQ1=!s%$1Q1=O1Q!s:&1Q!se$,2StQ1@Q!s_+Q1>g006dp,3ptrp,2DSp,2ISO3O1S1C!se'!sh%BO1!t+'!s%Qg0087Q!v;$8cS1D!v2$!v&&EO1S1FQ1=O2!uf'!v-$GO1S1Hg009Hp-0!uo%g00:>S1Ig00;3S1Jf[g00;MS1Kg00;lS1LO1O2g00<KS1MQ1Bg00<eS1NfHg00=ES1O!tI$D!s+'!tR&PO1!s/%QO2Q1O!sA$DQ1E!s;%RO1S1SO3g00=c!va$!vL3!x}&4addrp,3zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&7dblocksp,7i!s0'3envp,5framep,6clientp,7cl_livep,9cl_!sD$s!s<%push!x@$p,5cr_ofp,4hpotg00??Q1KQ1LO1f]O2f\f[fZfYfXfWfVfTfSfRfQfPfOfNfMfLfKfJg00?VS1TQ1BfIfHO3O[g00@6f5!z#$AD!uu3f_fNO5g00B_f6!sJ$D6f7!s/$EMS1U!th$fRf8Q1Mg00F_S1Vg00GfS1Wg00I6S1XfLg00JFS1YQ1<g00JlS1ZfWQ!wx&!s%+PO1S1[!wv%O1S1\O2O2!uH$KfJfIQ!sf$f[O2S1]!s3&WO2S1^fHfGfF!s9%!s|4!s%DD!s%O!yl&_!tt'!s$US1`O2S1afEfDfCfBQ!v5'KIS1bQ1BfMO2O2!s=+LZS1cg00M7S1dfV!{&'!tW&eO2Q1`!sW0MWS1ffbO1!s:'Q!s}$Q!xd%NfMO3!vw$A!sX+N7O2S1g!sT'cfO!t4$6O1!t#,fOO2f@f?f>f=f<f;OOf:!sg+OPQ1SO1O2f9g00PhS1hQ1=O1S1ifSg00QJS1jg00RdS1kO1O7O2f7!ym$T7S1lQ11Q12O1fb!s0'g00TUS1mQ1kg00UiS1np,5nstepg00W<S1o!#7I&XTS1pQ1Cg00Y4S1qO2S1rg00YTS1sg00ZdS1t!sS$O1!~;54gopsQ!sW$\3S1uQ1CQ1q!u'$\SS1vO4O7fVg00]3S1w!#3$~!#3$tfdf0fbfaf`f_f^f]!#3#-Q1ZQ1cfQ!y20PfO!y2%!s<%fOO2S1xO2S1yfOOWf9O:i201lpB0120Q1lQ!vx&Q1rO2S1zg00^PS1{!s;'Q!vo+RQ1vO4S1|O3Q1zQ!xH$Q!xC,Q!x>&Q1rf0fVQ!w1~!w1{c!w1=!v\-11m!v\$1g00_bS1}g00`MS1~g00`iS20Q1fQ1Kg00aGS21!}h$O2S22O1S23O1S24O2Q1~Q20Q1cQ1fQ!sA%5!}h,S26O2g00agS27!#=y&~Q1Bf0i221x!tN$!sj$!sB$g00bLS28Q1~f1f0O2O1i231y!sM$3!sS&20Q20g00bjS29Q1BQ20O2Q24Q26g00cDS2:Q10!#?9,f!s%$Bf0!t<'!s1-0Q!sj%1ff0O1O2!s>%S2;Q23Q26Q!sr&!su+K!su+Q1cf0!u`,!s_%g00ciQ22Q25!t#&25O2O<O<O<g00dMS2<Q1Jfc!#;s&!v<$e4S2=Q1ffcO1!vZ/>Q27!tJ'J!v~$=g00ePS2?fc!sV'!u6+c!#6d$!s~%!sm'!sE'!s{,@O<f7O4Q2>g00f2S2AfdO1Q2=!x5$ffd!sm$2AQ!x`%PO2S2B!sG-Q2BO1S2C!u0$fWS2DfRQ1QO2!sH%fR!s0'!s;$S2E!s4'NfT!s9$O2!#BD$!s+%!xd%gHS2Fg00ghS2GO1Q11Q2GO1g00hTS2HQ1Bf!vI%i2S2IQ1B!sB$iPg00j4S2J!s8'j_S2Kg00k>S2LQ2Lg00k^S2Mg00l>S2NQ!sQ&Q2KQ!sG$Q!sB%bS2O!tX%mMS2P!yl'S2Qg00n0g00nWS2R!vi$6O2S2SO4g00o:S2TO7Q1hQ2LO1Q!t/9Q!t&$Q!sr$oZg010AS2U!s9$SQ!t;%!#;%+3O4Q2TO7O8g010d!sv,MO2S2Vg011Ff0f2!xG$qg0128S2WO2Q1M!s6&Xf0f2O2Q2WO3dg013D!uE%f1O3O4S2Xi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!{H$!}{$!xW%0!~[-f!zv-!xN-127f!yJ%!yb$SO2O1f2O2i287__arith!t2$8i296__sat8!s6$9i2:5cstr0!s5$:i2;4cstr!s4$;i2<3HK!sA%<O4!tS'!t4&g013cS2YQ!#9A'OQ2F!vc$O3fNO3S2ZO2O1O2e!s`'b!uK$ZO2O2S2[eQ2[Q1lQ10g014@!s|%!#:4&!sq,S2\O2S2]!uR&OO2S2^O2S2_!}i$M!#3%%R!tg+!si&Q!si/`!tX%!#;H%R!#45'Q2CO2O3i2=1n!w>$=Q1}!s{,Q!s{$]O1S2aO2S2b!#<1+fQ2_O1S2cO2S2d!s6$^O1S2eO2S2fO3!sk&!sY/cQ2aQ!sG%gO2S2h!s3&iO3Q!#7\+M!#NW%!#6;,!s9+!sx$8!s7%f1f0O3O1!#7Z0b!s%$!#5h$bO2Q2fQ2ig014WS2j!t1'!s%/Z!#7X:!s1-Z!tI'9!xf%5=S2k!s:%g015`S2lQ1Z!#9@%4!#7J%!tg%=Q2dQ2hQ!tK9c!tKFc!tK/Q!tF'Q2l!{u$!tA7fQfQ!sU%fQO2Q2cQ2gQ!#:KM2;Q2_!sZ$j!#:3&!s`,g016D!se'fQ1cg016dQ2]!xK$!tr%aO2Q2^Q2e!s7'!xU$mOBO<OB!s=$eQ!s5%Q!#:E$d!#:E+Q!#:@$d!#:@0n!#:@4Q2?fd!sQ'!#:;'d!#:;8@O<f8O4Q2nQ2Afe!#9~-e!#9~0QO2S2o!#9~/o!sH0!|m&S!|m/pO2S2q!s[0q!s[%D!#:'%!#4z%TO2Q!#:H-V!#:H8!xR'FQ!#:D017G!s>$HQ1Bf2O2f1!s2&3O2O4Q!#:P%!#8mA!#8`'!#9]$5!w'+rO3g017eg018L!sQ1!s/%r!sZ'D!sZ+sO3O3Q!s,$!#9F$Q2VQ2X!#8A$!#85$!#8+$!yr$7i2>4__x!zm%>i2?4__x!}s%?!un,!#4-'0f!#4c+!#8M$f2O2O2!s+$3!#8G$!s+$>!s+$?!#8S-UO2O1!#5k2V!w|/tO2O1fWO3!#8j$!#8`&@5cstr1!s5$@!#8f$!#8^$!#8W'!sx%!#8I$2\fOO3S2uO2g018o!s:,O6!#6G/!#8K$\!#8K$v!#KR12u!#KI$xO2O3e!#6:&vQ1y!wZ$9NS2w!sq&R!sY'`!sq%x!s>$!#Jz<Q!#Ka6UQ1vO4O3fX!#K=~!#K=xffe!#KA;0fQOWf;O:i2A1z!yn$Ag019j!sp&2AF!vA'!v35T!v3$fW!v1~!v1z!v/=XQ2xfPOWfUf;g01;ES2yf:O1!yy$VQ1WQ1XfO!#XT&ZfZQ!#\q%]f\!#_%$!#XY%^O2S2z!s3&ZO2S2{!#]9&a!#\z$fE!#Yq-!#IG$|!#Z-+cQ1dfYQ!#Z\3!#7&+!#ZW4QfPO3O2S2}O2fDQ!#ZM-R!#ZM5RO2fCfBfA!#ZS$OOf=!sW'O!#^;6!s5+5!s8-!s/%9O1O1S2~!#]d730!s1,1O2S32f<Q1ifVQ1jQ!#[3&S33Q1Vg01<;S34!#gb%!s/+!wE$f2!wG&1!wG,]!wG&S35!x;$QfP!wf'faO2S36!s3&]O2S37f0!wj%a!wS%fH!wJ0S!sp%8!wJ0\!wJ/S39!wM,hO!uD$:!wP6TfS!#Xu$S3;fG!wP0U!sO1!#6`+O2!wb-UO2S3<fF!#a9&fAOOf@!sC%g01<!sF$=f?Q1ifY!vf-3i2B3a0'!~&$BO2i2C3ra!s5%CO2i2D2ms!s4$Df:f3g01>4!#ew$Uf;Q33f:f2O6!{R$!{X-P!w7,[!{X'^f]!#g]$!u$&_O2S3>Q1]!#gm$Q1afI!#eL0b!#>o%!{K2Z!{K9f!{K:RfQ!#b|%E!vv0S!{H6SO2!v]'f@f?OOf>Q32f=Q1ifW!vT,f0O3Q2w!uf,Q!uf,\!uf'_f^!#jG$!t&&`O2S3?!s3&\O2!#j^$Q1a!yo%fG!um0R!um4[!um9g!um:SfR!yh'@fF!up0T!up6TO2S3A!yT,f@OOf?Q32f>Q1ifX!us,S3B!}/%?IS3CQ1kQ1VQ!}8N`!}8+Dfcfb!#mk$!tT&dO2S3EQ3?f0!}N%a!#m~&!v;0V!sf%F!v>0_!}-1!vm+ffk!}-%H!vD6WfV!vD'IfJ!vD0X!sO1!}-3S3J!u'&XO2S3K!z{'fEfDOOS3LfCQ3=fBQ1if\!}#/!|x'!|q'!|k&0!s@&DQ29!v^$!tV%!#6W'DQ!#5m-MO2S3NO!#N{$=Q3NQ3NO3eS3O!s8%g01@XS3PQ1<Q32!ss-7O1S3QO2O3S3RQ3NQ1=eS3SO3g01A=S3T!x?G!uS$!to3!#89-5!#8N5!#8;8!uI,UO2S3V!vOLQ1XfRQ!#7l/36Q37!#<D&!#7X+38Q39Q3:Q!#6Y6!{o,S3WQ!#6@532!#631g01BXS3XQ1G!se$D!#;80!#;D1!#;\:!vO8R!v@?!s$'S3Y!s95Zg01C;S3[Q1GQ3Z!xN%\g01CnS3]Q3XQ1F!#Nm'3[!s4&!sp$2O3!sF$4!tW'EO1S3^O1S3_O1S3`!zC0!uA0!x^5_!t]%aO!u3<bQ3[Q3`Q3b!ts%cO2S3dQ3QQ1Wg01DZS3e!z6$!s+?g01EG!#rm$3fg01F4S3gQ1=fAO2Q3fO4Q!s5%JO2S3h!s8/OO2S3i!sr'f!s<%Q1g!s^&S3j!sQ+`O2S3k!tK1!sW'39!t71!}F$l!sL2fE!s|+mO4O4S3n!se'NO2S3o!uU7!sb'H!sb+p!s['7O2!tV4<!sM&!tX+QO2S3q!u+:;!u+0Q1aO2S3r!tI3C!tI+s!u,%tO4Q1i!wY=!s_'I!s_+u!t@'6O2S3v!tW4W!u,3_!uR,!sQ2:!w01LO2S3w!tH3D!tH+x!s{,Q35!s|3!t&28!t&1!w\$y!t&3F!t&+z!sP+PO2S3{!u|9G!sV+|!s8&KO2S3}!sN3B!sN+~O4!w/$40O4S41!#C>&!}/1!#6U15!sA:DQ17!}4<42!s513O2S44!#DD3S4!#o]$>Q1HO1S46!u$$HQ3\O2S47!#9m$46g01FVS48Q1kQ32O2Q47O3d!#iH$Q1vO2S49Q1!#iF%GXS4:Q3\O1Q1v!sM'>Q1pg01HXS4;Q1BO2S4<O1S4=Q3gQ4<Q1uQ!s?$Q3dQ3QO4O2S4>!tM&=g01IDS4?!s{%4>!#jE$J5g01KOS4@!#B}%!wj0!}7+RO2Q!{>'40O4f@Q!#;t&g01LWS4AQ3`!s7$cO3O3S4B!#Gc42Q!t4+!w|$!sJ?45O2g01MBS4CQ!#<@$!tq9!s+5~Q3}!ze&{Q!#4O,aO2S4D!{A9!#AP-]!#AP/4!#4D&Q3yQ3z!z7%F!sy&0O2S4G!sy1!~&'2z!#4-4!#A8$VO2S4H!~13RO2S4I!tm@!#B?,UfT!#Bh%4J!to+rQ!~-%S4K!#41D!#86$S4L!tj0bO2S4M!u0:Q1c!$-}%!#>C%!u:-k!u0@ffiO1O2S4N!t{+lQ!#85%4O!sR1Zf^!#Fr&4PO2S4Q!u8:!v93fT!s[%R!#30&4SQ3iQ3|O4Q!#82+pQ3wQ3sO4S4T!tN%UO4fAQ4Bf@Q1ifZ!zL/i2E1tpB012EQ3RQ3Nf0O5g01NZS4VQ!zS;4FQ3oQ4KO4S4W!|A$UO4S4XfAf0!t36!t-$3Q4BQ44g01P2S4YQ31Q43Q3`Q3c!#gv%43O2O5O4O5Q1l!#=l$QIS4Zg01RbS4[g01SGS4\Q14Q1[O1S4]Q3XQ4]!#BV&5Q15Q3!$5O%S4^O1S4_Q3[Q4]Q4_O2O3S4`O2S4aO2Q!#FA%=f0!w%&4_O2S4bO3i2F1b!u&$FS4c!tZ%!|O,20Q4a!y0$4!u/%=Q4b!#HH'4bQ4bO3e!sV+g01SoS4d!s4$!s:$20!sd%!sk$g01TYS4e!s}+6g01V9g01VaS4fQ4[Q4A!uY$<Q4`!#4$$gg01WM!sA$]!s;%6!tL'gQ4bQ1=eO3Q!#I1H!#NJ0a!zV+hfdfcfUfTfS!|G&eO2S4iQ36f0fQfPQ1a!$=L&!za0W!sf%j!#3x/`!#3x0k!|D,l!|D%l!~`6XfW!~`'mfK!#Hw/Y!sO1!#XR9YO2S4n!#SU&fFfEOOfDQ3VfCQ1if]!#;#-o!#Jv;4XfAQ44!{=2Q!#Ig25!#<}3!#=7:!s%-4^!#<l-pO!#=63q!s95rQ!#IL$4r!{7%sg01XhQ4f!#IL+3^!#IL-!sk$!#IL&FQ20!sA-p!sA&4`O4S4t!#HE$!~C'W!#6`+4OQ!#4T14S!#4N%4bO2S4u!#44'!#3{$O4!$=S&!#Oy0!v0$!#?]0O2S4v!#3<3Q29Q!#?O'4sO2S4w!#?O&Q!#?J$44O2Q4wO3dQ!#??&Q4:Q4s!#?:-!#>z4!u]$!#>z$x!#>z&Q4?!s^%4x!su$!#=%RsQ3w!#8E%q!#=%-!v:$y!#8#?!|/$^!|/1z!#9;'!#8+$O4Q!#J<1!#:t'3>!#:j5^!#<j2SO2S4{!tV@!|_-VfU!}0'|!#<j-m!#En&}!#<jB!#@-$S4~!#<j/cO2S50!#<j=W!#T//51!u=,!#@fAffj!y_$52!#@[453!#<m2_!#5=&54O2S55!u;:!#<m3U!s[%6!#<m&57Q4GQ3pO4Q!#@g+uQ3lQ3xO4S58!{p&BQ4vfAQ1if[!#;]3E!#7[$f0!#;<&Q4ZQ3NQ4\Q!#:}'!}i%!s/$!~R$59O2S5:!#:c,g01YTS5;Q1<f0g01Z9S5<!#fi$Z^O2S5=O3Q3N!#5;%F!#:r23MQ5:!#68$!sw&Q!sr&Q!sm$!~$-!#AO&!su/g01[CS5>Q13f0O1Q13f1O1g01[a!st$3f2O1!$+o$!s6$BQ4df3f2O2!s/%1!uL%?!#}#&!sI'2f1!sI%2f!uo$!ss&3O1!sA$3!$W6%5@Q5?!sB&4O1!t$$!sB&g01\<f2!tJ%f0n20010!s#$12!s-%0i2G2b!wR%Gi2H2b!$']$H!s+$=Q!uL3Q5@pB112G!s+$H!s+$=f0Q1<Q3Ng01\`Q3NO1S5A!#@d%3M!#>[%BQ!#>D$3NO2S5!s4'5AO2O3dO4i2I1HpB212I!wI&3NQ5A!#h$%!s4$1!#@A+!x:-3OQ5Af0O6!sc'!xD'5B!xD'4e!xQ+6!#LF&N!#??+59O3O3S5Cg01^4!sA$]!s;%6!x|/Q5CQ5=O3S5DQ3S!#?IYb!#j-&efdfVfUfT!~{&fO2Q4Mf0fRfQQ1a!$Uk&!}70XO!#i|2a!#i|8m!#i|9YfX!#lk%L!#?7/Z!sL1!#?73!#v|&!#?/$OOfEQ3VfDQ1if^!#bzDS5E!#7]&!#68,53Q!#4%157Q4u!#3V'!#3E&S5F!#3H6Q!#bQ5!#UX15Q1;O1O1S5G!#?-35H!#?-%5H!}4%Ig01_P!#>c5!sc$!#>~+!#al3!$@0&!yH$S5J!#?'%!u+$3N!#5N3!#=o/5IO2S5K!#=o2vO2Q5K!#=o25I!#=o@!tI$O4O2S5L!#=o-!s^$5L!#=oWxQ3l!#9G$4I!#=o-cO2S5M!#9%83!#[8&Q3{!x<$!#=U5!#;_&3?!#;U43K!#=U2TO2S5N!t<:I!#=9-z!yJ%!#=6B!#@;$S5!#QP&3E!#=+=X!#Rp8!#@f:3H!#@L5!s@%DO!#_f@!#_A&!{m$uO4Q!#@B'4LQ3y!#?h'O4S5PfCf0!#m542S5Q!#<G%5D!#R-%!#4W%5E!zS:Q!#l+A5!s%O!sb-!#in0S5!#l>=S5S!s95T!}Y'T!}Y%UQ!#l&'!}W0S!}W,!#ke$5RO1S5V!#jy%5V!se%WO2S5X!}U0V!}U4S5Y!}X1UO2S5Z!}X23NO2Q5Z!}X4U!}XBX!}X+[!}X0UO1Q5[!su$VQ1=Q!x2&3!#:K/!#_f$5WO3O3Q3VQ4YQ3MQ3U!uZ$W!#<]&U!#VC$g01`<!xd'Yg01aPS5\Q!#:E6!~eFm!z<$f!zP&!~e,dO!#hu94k!{k+q!{1$!~b55OQ!#j$44n!~Z3U!t1<m!~W/|!~WI!#4{%!sh&i!~T>Y!~T9!#5K:4l!#5K5!s@%h!~TA4j!~T-4LO4Q!#5A'4~Q3i!#5''O4!#Tl8Q!#Tl4S5]Q3NQ!x_+!xV+5PfCQ!#yM5!#@7$Q3NQ!$#m/!$#c93FQ3GQ3HQ!#~d&3JQ!#~12!t69!tw'Q4!$Lf$V!tG,54fbfa!$oy$Q50Q3>Q4b!$+_$a!$p'&Q56Q4zQ52Q4|fIQ1gQ51Q!$mt&!#zH$OO!~79O2!wZ%!{a$5]O2eO4OBOBi2J3sfEpB212JOB!s-1Q!$'XM!u65f0!u5D!#Oa-bQ1BQ2t!z-&!uL7=!uL5!#ZU:3BO3ef1!#G>$012I!s>&1IQ!$rq&Vg01ajf<Q2yf;!#D_$!u^G4Pfaf`!$tg$Q4MQ2zf0!#F$$a!u\%fIQ4RQ4EQ4NQ4JfH!u^0V!#i\0!#E@34!uk-fBOOfAQ3=!#e&4!$+e<5g01c:fg!$BW?!$v~$UfTQ2pfR!#H:%!$3E13@fFQ!$1z0!$pj$Q2yf<O1f1f;f3f9f8f7f0Odi2K3Hc!$89$Ki2L2!s2&LOB!$Wo'2}O2Q2|O2!#Kv+i2M4ZPOS!s4$MQ1sQ!$orEQ1|O7p,4GRET!s5&2O6Q2YQ12fb!vs$2O1O3g01d_!s:$!sF$!$HF=g01e=!tIDp,4h!s,$5gfuelfRg01!y^$g3S5^!%$5&g01hJQ1SfNO2S5_O3O9fU!$E}~!$E}xc!vn'g01ig!$v=$3!yc;!xQ&P!{E0OfN!$qd-g01kDQ!vF,Q5_O3S5!#Nz$5`OWf8O:ei2N2HA!yQ$Ni2O3MST!s3$Oi2P3FDO!s3$Pi2Q4ROOM!s4$Qi2R3FR!s3%Ri2S2HW!s2$Si2T2HB!s2$Ti2U2HK!s2$Ui2V2cf!s2$Vi2W3PMc!s3$Wi2X2f!s2%Xi2Y1F!s1$Yi2Z2t!#3P$Zi2[2t5!s2$[i2\2t4!s2$\i2]2t!}O%]i2^4s11v!s4$^i2_4s10!s4%_i2`3s6!s3%`i2a2a7!s2$ai2b2a!t3%bi2c2a!t3%ci2d2a!t3%di2e2a!~L%ei2f2a!#WU$fi2g2a!$[Y$gi2h2t!sJ%hi2i2t!sJ%ii2j2t!sJ%ji2k2ra!s2$ki2l2d!}c%!$v7$Fi2m2dp!s2$mi2n4file!s4$ni2o1r!s1$oi2p2Σ!s2$!sQ%1i2q1!$Cd$qi2r3vsh!s3$ri2s1!w3%si2t3sp!t_%ti2u4rsa!v%%ui2v2t!sp%vi2w2g!s2%wi2x3us!s3%xi2y2lo!s2$yi2z3Σ!uG%zi2{3m0!s3%{i2|4s0s!#u0$|i2}1!xA%}i2~2f!tq%~i301kpB0130g01ka!}U@!~\6!}k~!}kP!$R~%!}s0Q1SOLeo").
Qed.

(** Case 24, get_crc_table(): jal 0x89574 (auipc, addi, ret), then the join. *)
Lemma case24A : case_stmtA 24.
Proof.
  ltac2:(KReplay.run1z (kr_t_HarnessCaseZ ()) [] "#%M;p%1p%2p%3p%4p%5p%6p'2p'3g0000S10g000OS11g000oS12O1p,2Clp,2Stg002HS13g002kS14g003IS15Q!s%1g003nS16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=g004SS1>Q13Q14Q18!s\%?O1pB1!ta$@g0055S1Ap,2RTO1g006FS1BQ1BQ1=!s%$1Q1=O1Q!s:&1Q!se$,2StQ1@Q!s_+Q1>g006dp,3ptrp,2DSp,2ISO3O1S1C!se'!sh%BO1!t+'!s%Qg0087Q!v;$8cS1D!v2$!v&&EO1S1FQ1=O2!uf'!v-$GO1S1Hg009Hp-0!uo%g00:>S1Ig00;3S1Jf[g00;MS1Kg00;lS1LO1O2g00<KS1MQ1Bg00<eS1NfHg00=ES1O!tI$D!s+'!tR&PO1S1Q!s2%RO2Q!sM&5Q!s@%SO1S1TO1S1UO3g00=c!vg$!vR3!y'&4addrp,3zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&7dblocksp,7i!s0'3envp,5framep,6clientp,7cl_livep,9cl_!sD$s!s<%push!xF$p,5cr_ofp,4hpotg00??Q1KQ1LO1f]O2f\f[fZfYfXfWfVfTfSfRfQfPfOfNfMfLfKfJg00?VS1VQ1BfIfHO3O[g00@6f5!z,$AD!uu3f_fNO5g00B_f6!sJ$D6f7!s/$EMS1W!th$fRf8Q1Mg00F_S1Xg00GfS1Yg00I6S1ZfLg00JFS1[Q1<g00JlS1\fW!wW-TO1!wn%]O2O2!u;$KfJfIQ!sY$f[O2S1^!s3&WO2S1_fHfGfF!s9%!so-!s%JD!s%O6!tk'`!s/%!s$/S1a!s;5!s$7S1bO2S1cfEfDfCfBQ!v''KIS1dQ1BfMO2O2!s=+LZS1eg00M7S1ffV!uY$!{A,gO2Q1b!sW0MWS1hfbO1!s:'Q!s}$Q!xZ%NfMO3!vz$A!sX+N7O2S1i!sT'efO!t4$6O1!t#,fOO2f@f?f>f=f<f;OOf:!sg+OPQ1UO1O2f9g00PhS1jQ1=O1S1kfSg00QJS1lg00RdS1mO1O7O2f7!yc$T7S1nQ11Q12O1fb!s0'g00TUS1oQ1mg00UiS1pp,5nstepg00W<S1q!#7E&XTS1rQ1Cg00Y4S1sO2S1tg00YTS1ug00ZdS1v!sS$O1!~154gopsQ!sW$\3S1wQ1CQ1s!u'$\SS1xO4O7fVg00]3S1y!~v~!~vvfdf0fbfaf`f_f^f]!~u/Q1\Q1efQ!y20PfO!y2%!s<%fOO2S1zO2S1{fOOWf9O:i201lpB0120Q1nQ!vx&Q1tO2S1|g00^PS1}!s;'Q!vo+RQ1xO4S1~O3Q1|Q!xH$Q!xC,Q!x>&Q1tf0fVQ!w1~!w1{c!w1=!v\-11m!v\$1g00_bS20g00`MS!s6$`iS22Q1hQ1Kg00aGS23!}h$O2S24O1S25O1S26O2Q21Q22Q1eQ1hQ!sA%7!}h,S28O2g00agS29!#=u%21Q1Bf0i221x!tN$!sj$!sB$g00bLS2:Q21f1f0O2O1i231y!sM$3!sS'2Q22g00bjS2;!sw$2O2Q26Q28g00cDS2<Q10!#?5,h!s%$Bf0!sg&!s1/0Q!sj%1hf0O1O2!s>%S2=Q25Q28Q!sr&!su+K!su+Q1ef0!u`,!s_%g00ciQ24Q27!t#&27O2O<O<O<g00dMS2>Q1Jfc!#;i&!v<$e4S2?Q1hfcO1!vZ/@Q29!tJ'J!v~$?g00ePS2Afc!sV'!u6+c!#6d$!s~%!sm'!sE'!s{,BO<f7O4Q2@g00f2S2CfdO1Q2?!x5$hfd!sm$2CQ!x`%PO2S2D!sG-Q2DO1S2E!u0$fWS2FfRQ1RO2!sH%f!s0+!s;$S2G!s4'NfT!s9$O2!#B@$!s+%!xd%gHS2Hg00ghS2IO1Q11Q2IO1g00hTS2JQ1Bf!vI%i2S2KQ1B!sB$iPg00j4S2L!s8'j_S2Mg00k>S2NQ2Ng00k^S2Og00l>S2PQ!sQ&Q2MQ!sG$Q!sB%bS2Q!tX%mMS2R!yl'S2Sg00n0g00nWS2T!vi$6O2S2UO4g00o:S2VO7Q1jQ2NO1Q!t/9Q!t&$Q!sr$oZg010AS2W!s9$UQ!t;%!#;%+3O4Q2VO7O8g010d!sv,OO2S2Xg011Ff0f2!xG$sg0128S2YO2Q1M!s6&Xf0f!{x$YO3dg013D!uE%f1O3O4S2Zi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!{H$7!sr$!xW$0!~[-f!zv-!xN-127f0!yJ$!yb$SO2O1f2O2i287__arith!t2$8i296__sat8!s6$9i2:5cstr0!s5$:i2;4cstr!s4$;i2<3HK!sA%<O4!tS'!t4&g013cS2[Q!#9A'OQ2H!vc$O3fNO3S2\O2O1O2e!s`'d!uK$\O!x`$]eQ2]Q1nQ10g014@!s|%!#:4&!sq,S2^O2S2_!uR&!we$`O2S2a!}i$M!#3%%R!tg+!si&Q!si/b!tX%!#;H%R!#45'Q2EO2O3i2=1n!w>$=Q2!s{-Q!s{$_O1S2cO2S2d!#<1+hQ2aO1S2eO2S2f!s6$`O1S2gO2S2hO3!sk&!sY/eQ2cQ!sG%iO2S2j!s3&kO3Q!#7\'!s]$O1!#6;/!s9+!sx$:!s7%f1f0O3O1!#7Z0d!s%$!#5h$dO2Q2hQ2kg014WS2l!t1'!s%/\!#7X:!s1-\!tI';!xf%5=S2m!s:%g015`S2nQ1\!#9@%4!#7J%1!vn'fQ2jQ!tK9e!tKFe!tK/Q!tF'Q2n!{u$!tA7fQfQ!sU%fQO2Q2eQ2iQ!#:KM2=Q2a!sZ$l!#:3&!s`,g016D!se'hQ1eg016dQ2_!xK$!tr%cO2Q2`Q2g!s7'!xU$oOBO<OB!s=$gQ!s5%Q!#:E$d!#:E+Q!#:@$d!#:@0p!#:@4Q2Afd!sQ'!#:;'d!#:;8BO<f8O4Q2pQ2Cfe!#9~-e!#9~0QO2S2q!#9~/q!sH0!|m&S!|m/rO2S2s!s[0s!s[%F!#:'%!#4z%TO2Q!#:H-V!#:H8!xR'HQ!#:D017G!s>$JQ1Bf2O2f1!s2&3O2O4Q!#:P%!#8mA!#8`'!#9]$5!w'+tO3g017eg018L!sQ1!s/%t!sZ'D!sZ+uO3O3Q!s,$!#9F$Q2XQ2Z!#8A$!#85$!#8+$!yr$7i2>4__x!zm%>i2?4__x!}s%?!un,!#4-'0f!#4c+0!{V%2O2O2!s+$3!#8G$!s+$>!s+$?!#8S-UO2O1!#5k2V!w|/vO2O1fWO3!#8j$!#8`&@5cstr1!s5$@!#8f$!#8^$!#8W+!sx$!#8I$2^fOO3S2wO2g018o!s:,O6!#6G/!#8K$^!#8K$x!#KR12w!#KI$zO2O3e!#6:&xQ1{!wZ$9NS2y!sq&R!sY'b!sq%z!s>$!#Jz<Q!#Ka6UQ1xO4O3fX!#K=~!#K=xffe!#KA;0fQOWf;O:i2A1z!yn$Ag019j!sp&2AF!vA'!v35T!v3$fW!v1~!v1z!v/=XQ2zfPOWfUf;g01;ES2{f:O1!yy$XQ1YQ1ZfO!#XT&\fZQ!#\t%]f\!#^w$!#XY%^O2S2|!s3&ZO2S2}!#]<&c!#\}$fE!#Yq-!#IG$~!#Z-+eQ1ffYQ!#Z\3!#7&+!#ZW4QfPO3O2S30O2fDQ!#ZM-R!#ZM5RO2fCfBfA!#ZS$OOf=!sW'O!#^;,!s+5!s559O1S31O1S32!#]e533!s3/4O2S35f<Q1kfVQ1lQ!#[6&S36Q1Xg01<;S37!#ga%!s/+!wH$f2!wJ&1!wJ,]!wJ&S38!x>$QfP!wi'faO2S39!s3&]O2S3:f0!wm%c!wV%fH!wM0S!sp%;!wM0\!wM/S3<!wP,hO1O2S3=!wS6TfS!#Xx$S3>fG!wS0U!sO1!#6c+O2!we-UO2S3?fF!#a<&fAOOf@!sC%g01<!sF$@f?Q1kfY!vf-3i2B3a0'!~,$BO2i2C3ra!s5%CO2i2D2ms!s4$Df:f3g01>4!#ep$Uf;Q36f:f2O6!{U$!{[-P!w7,[!{['^f]!#gV$!u$&_O2S3AQ1^!#gf$Q1cfI!#eR0d!#>r%!{N2Z!{N9f!{N:RfQ!#c#%E!vv0S!{K6SO2!v]'f@f?OOf>Q35f=Q1kfW!vT,f0O3Q2y!uf,Q!uf,\!uf'_f^!#j@$!t&&`O2S3!#et%f\O2!#jW$Q1c!yo%fG!um0R!um4[!um9g!um:SfR!yh'CfF!up0T!up6TO2S3D!yT,f@OOf?Q35f>Q1kfX!us,S3E!}/%?IS3FQ1mQ1XQ!}8N`!}8+Gfcfb!#md$!tT&dO2S3HQ3Bf0!}N%c!#mw&!v;0V!sf%I!v>0_!}-1J!vA,k!}-%K!vD6WfV!vD'LfJ!vD0X!sO1!}-:XO2S3M!zx'fEfDOOS3NfCQ3@fBQ1kf\!||/!|u'!|n'!|h&0!s@&DQ2;!v[$!tS%!#n;-DQ!#5o0OO2S3PO!#O$$=Q3PQ3PO3eS3Q!s8%g01@XS3RQ1<Q35!sx-7O1S3SO2O3S3TQ3PQ1=eS3UO3g01A=S3V!xAG!uX$!tt8!s+3!s5-!#8=6!uI/WO2S3X!vTLQ1ZfRQ!#7n/39Q3:!#<I&!#7Z+3;Q3<Q3=Q!#6[6!{q,S3YQ!#6B535!#651g01BXS3ZQ1G!se$!#r1-5!s215!v:4!s;A`!v@?!s$'S3[!s95\g01C;S3]Q1GQ3\!xN%^g01CnS3_Q3ZQ1F!#Nr'3]!s4&!sp$2O3!sF$4!t]'EO1S3`O1S3aO1S3b!xR1!u/+!u_-!sT%c!t|9dQ3]Q3bQ3d!td%eO2S3fQ3SQ1Yg01DZS3g!z#$!s+?g01EG!#rc$3hg01F4S3iQ1=fAO2Q3hO4Q!s5%JO2S3j!s8/!|8$k!sr'h!s<%Q1i!s^&S3l!sQ+`O2S3m!tK1!sW'3<!t71MO2S3n!sL2fE!s|+oO4O4S3p!se'PO2S3q!uU7!sb'H!sb+r!s[':O2!tV4?!sM&!tX+QO2S3s!u+:>!u+0Q1cO2S3t!tI3C!tI+u!u,%vO4Q1k!wY=!s_'I!s_+w!t@'9O2S3x!tW4Y!u,3_!uR,!sQ2=!w01LO2S3y!tH3D!tH+z!s{,Q38!s|3!t&2;!t&1NO2S3{!t&3F!t&+|!sP+!x-$}!u|9G!sV+~!s8&KO2S40!sN3B!sN'41O4!w/$42O4S43!#C1&!#Gs6!#6F31!#6[18!},7!}1$44!s3/5O2S46!#D23S4!#oN$>Q1HO1S48!t{$HQ3^O2S49!#9Y$48g01FVS4:Q1mQ35O2Q49O3!#aF$sQ1xO2S4;Q1!#i7%GXS4<Q3^O1Q1x!sM'>Q1rg01HXS4=Q1BO2S4>O1S4?Q3iQ4>Q1wQ!s?$Q!~{$O4O2S4@!tM&?g01IDS4A!s{%4@!#j6$J5g01KOS4B!#Bk%!we0!}2+TO2Q!{9'42O4f@Q!#;`&g01LWS4CQ3b!s7$eO3O3S4D!#GQ42Q!t4+!ww$!sJ?47O2g01MBS4EQ!#<+$!tq9!s+441Q40!z`&}Q!#4J,aO2S4F!{<9!#A>-]!#A>/4!zY'Q3{Q3|!z2%H!sy&0O2S4I!sy1!}}'2|!#4%4!#A%$VO2S4J!~+3RO2S4K!tm@!#B,,UfT!#BV%4L!to+tQ!~%%S4M!#4+D!#81$S4N!tj0bO2S4OO2S4P!vB;!$-q%!#>2%!u=-m!u3@hfiO1O2S4Q!t~+nQ!#83%4R!sR1\f^!#Fc&4SO2S4T!u;:!v<3fT!s[%U!#3-'VQ3kQ3~O4Q!#80+rQ3yQ3uO4S4W!tN%XO4fAQ4Df@Q1kfZ!zO/i2E1tpB012EQ3TQ3Pf0O5g01NZS4YQ!zV;4HQ3qQ4MO4S4Z!|D$XO4S4[fAf0!t36!t-$3Q4DQ46g01P2S4\Q34Q45Q3bQ3e!#gj%45O2O5O4O5Q1n!#=j$m@!sY%nZg01SGS4]Q14Q3cO1S4^Q3ZQ4^!#E83!#5R'!$581S4_O1S4`Q3]Q4^Q4`O2O3S4aO!$<P$S!x-%bO2Q!#FK%=f0!#6uP3!t4$!#@u7!tO%dO2S4eO3i2F1b!v4$FS4f!ud%!}\,4b!v%%2Q4f!#Ih%4e!#IA'4eQ4eO3e!sV/g01SoS4gQ1<Q46!zw%g01o:Q45Q4bO2O6!#5$%46Q4CQ1GQ1<g020\Q1G!vb$4!uw$S4hQ4aQ1[Q4hQ22!wU$3O3S4ig021D!sd$a!st$!tZ&iQ4eQ1=eO3Q!#J8H!#OS0a!{n+jfdfcfUfTfS!}b&eO2S4kQ39f0fQfPQ1c!$>N&!{y0W!sf%l!#5;/`!#5;0m!}\,l!xT%n!#3{5XfW!#3{&ofK!#I~/Y!sO1!#OS2S4p!u'&YO2S4q!#Ta&fFfEOOfDQ3XfCQ1kf]!#K}E4[fAQ46!|U2Q!#Jn5!#J>1!s8-4_!z4/r!zG5sQ!#J$$4s!{k%tg022^!#I}+3`O1S4u!#J$+!sk$2O3!xn$S4v!#Hm$!~m'Z!#75+4RQ!#4~14V!#4x%4!xA$w!#4^'!#4M$O4!$=q&!~$344O1S4x!u-+2S4y!#3d3Q2;Q!#?z'4tO2S4z!#?z&Q!#?u$46O2Q4zO3dQ!#?j&Q4<Q4t!#?e-!#?M4!u[$!#?M${!#?M&Q4A!s^%4{!su$!#=TQ3uQ3y!#8m%s!#=T-bO2S4|!#8O?!{?$^!{?1}!#9c'!#8T$O4Q!#Jb1!#;G'3A!#=G5_!#==2SO2S4~!tV@!{o-VfU!|@&50!#==-o!#F<%51!#==A!#@Y%S52!#==/cO2S53!#?G9Q1e!$HQ%!#=:3!#A6Ahfj!y\$54!#A'455!#=:2_!#4J&56O2S57!u89!#=:4U!s[%8!#=:&59Q4IQ3rO4Q!#A7+wQ3nQ3zO4S5:!{k&BQ4yfAQ1kf[!#<&3E!#6h$f0!#;a,QIS5;Q4eQ4]Q4hQ3ZQ4h!#:G0!#J/1Q!~e45<O1S5=Q3!sh$5=!~j$5>O2S5?!#;M@!#<^1!#4%-!#;E;O2S5@!#5M%FS5A!#;=3dQ5?!x=$5A!#;=%5@!#;='5@Q5@!#;=0!#;5$eO2!s^&g01TYS5B!sp+6g01V9g01VaS5C!vJ$C!vD$<Q5>O3O3S5Dg01WM!sA$h!s;%!#:z&5DQ5@!#:z]b!yV+EfefdfVfUfT!{G&fO2S5FQ4Of0fRfQQ1c!$RL&!ya0X!sf%G!~a0a!~a05!#n1'hfm!w&%I!}`6YfX!}`'JfL!#:z/Z!sO1!#cO3!#ss&!#:o$OOfEQ3XfDQ1kf^!#P4,5K!#:p;!{Z%!~k/55Q!|_259Q4w!|4+!{{?!#;P3!#;D-!#;P3!zk3!s+'5<!{n/L!zj3S5M!s95N!#;{%5N!|7%Og01XhQ5C!#;~%!#;v-!sf$!#^x&!sA2L!sA&5>O4S5P!#<9/!vDD!#3w$5@O2S5Q!vO7!}a3DQ!#<1/5R!#3k3!#<1/5OO2S5S!#<12yO2Q5S!#<125O!#<1@!uS$O4O2S5T!#<1-!s^$5T!#<1WzQ3n!#7d$4K!#<1-cO2S5U!#7F83!#QF&Q3}!vR$!#;o4!#9y'3B!#9o43M!#;o2TO2S5V!t<:!#Qj/|!#;S&W!#QjB!#>X$S5X!sn'H!#;I=X!#;I-S5!#^},!#?-:3K!#>l3S5Z!sC'GO2S5[!th:!sI%!#`['5\Q4IQ3wO4Q!#>k'4NQ3{Q3oO4S5]!zK&CQ5R!#kv4!#:q&5DQ5@!#:q+Q5;Q3P!#:l/22!#:9%22!}$%^O2S5_!#:9,g01YTS5`Q1<f0g01Z9S5a!#zr$Z!sS$bO3Q3P!#9l&!#9i23OQ5_O2!sw-Q!sr&Q!sm$!|[-!#?S&!su/g01[CS5cQ13f0O1Q13f1O1g01[a!st$3f2O!$Q\$!$B2&4gf3f2O2!s/%!~e$S5d!$93&!sI'2f1!sI%2f0!tA$!ss%3O1!sA$3!$k>%5eQ5d!sB&4O1!t$$!sB&g01\<f2!tJ%f0n20010!s#$12!s-%0i2G2b!wR%Gi2H2b!$?i$H!s+$=Q!uL3Q5epB112G!s+$H!s+$=f0Q1<Q3Pg01\`Q3PO1S5!#Qi$BQ3O!#=R%B!#=@%3PO2S5g!s4&5fO2O3dO4i2I1HpB212I!wI&3PQ5f!#|1%!s4$!#?o,!x:-3QQ5ff0O6!sc'!xD'5g!xD'5B!xQ+!#R_&3P!#>C,^!#>C$hg01^4!sA$h!s;%6!x|/Q5hQ5bO3S5iQ3U!#>MYc!#~7&ffefWfVfU!#>J%gO2Q53f0!#{-$c!$io&!#>G/YO!#~,2b!#~,8nO!#~,8ZfY!$$t%M!#>;/[!sL1!#zd4!$&]%!#>=$OOfFQ3XfEQ1kf_!#R&DS5j!#6\&!#5S,5ZQ!#3o15\Q5Q!#3V'!#3E&S5k!#3H6!#Rh95!s21;!#=I$l!#=\4m!#=\&m!}4%ng01_P!#=>%!#3x$!#=>%l!#=Y/1!#us2!$T<&!yH$S5o!#=^%!u+$3P!#5N3!#<T0nO2S5p!#<T15RO2Q5p!#<T3n!#<TAo!#<T'q!#<T/nO1Q5q!#<TWoQ3{!#<T%~!#<T-dO2S5r!#8o84m!#9W's!x<$!#<T5XQ!#rZ44q!#<L2UO2S5!#ta94o!#<L-~!yB%!#<IB!#>p$S5t!sk'k!#<I=Y!#Pl8!#?C:4n!#?C5!s@%jO!#st?4l!s`'5QQ4NO4Q!#?9'52Q3k!#>{'O4S5ufDf0!#\542S5v!#<?&i!#f>%!#4O%5j!zK:Q!$$'A5!s%I!sP-3!$sTES5w!s95x!}D'x!}D%yQ!$#t'!}B0w!}B,!$#W5!#RH17!tM9z!$#O%5z!t:%{O2S5|!}m0!$,54S5}!}p1yO2S5~!}p23PO2Q5~!}p4y!}pB|!}p'60!}p0yO1Q60!su$Y!x}$!xR%3!#:c/!#tA$5{O3O3Q3XQ4\Q3OQ3W!uZ${!#<u&W!#js$g01`<!y+'}g01aPS6!%%w&!#:]0!~}F|!z\$h!zp&!~},eO!#}K95!$$L&Q4K!{Q$!~z6tQ!#qM42}!~z3V!t1<J!~w/r!~wI!#5;%!sh&F!~t>Z!~t:!#5c95I!#5c5!s@%E!~tA5G!~t-52O4Q!#5a'5XQ3}!#5K'O4!#T:8Q!#T:4S62Q3PQ!x_+!xV+5u!#hm8!#@O$!z#$!#ka-!#kW94lQ4mQ4nQ!#jX&4pQ!#i}PQ5@!zo$X!tG,!$=W/3HQ3BQ5@!$=N23IQ3JQ3KQ!$<O&5YQ!$;w2!~79O2!wZ%!{a$62O2eO4OBOBi2J3sfEpB212JOB!s-9Q!$@%M56fbfa!%-S$Q53Q3Af0!#Ch$c!%-\&Q58Q4}Q54Q50fI!#C$/W!#C$%2v!#Bq&_!uR,fCOOfBQ3@!#ao4!#Z';EO3!$b[$!$Zv$I!s>&1IQ!%/;&Vg01ajf<Q2{f;!#E#$!u^G4Sfaf`!%11$Q4OQ2|f0!#]i$c!#Ds&Q4UQ4GQ4QQ4LfH!u^0V!#~?0!#E`34J!uk,fBOOfAQ3@!#yb4!$A9<5g01c:fg!$W'?!%3H$UfTQ2rfR!#_{%!$Gn13CfFQ!$FK0!%,>$Q2{f<O1f1f;f3f9f8f7f0Odi2K3Hc!$Lb$Ki2L2!s2&LOB!$lC'30O2Q2~O2!#L>+i2M4ZPOS!s4$MQ1uQ!%+FEQ1~O7p,4GRET!s5&2O6Q2[Q12fb!vs$2O1O3g01d_!s:$!#wt$!$\r<g01e=!tIDp,4h!s,$5gfuelfRg01!y^$g3S63!%<]&g01hJQ1UfNO2S64O3O9fU!$ZQ~!$ZQxc!vn'g01ig!%2i$3!yc;!xQ&P!{E0OfN!{?%!s<%g01kDQ!vF,Q64O3S6!#~B$65OWf8O:ei2N2HA!yQ$Ni2O3MST!s3$Oi2P3FDO!s3$Pi2Q4ROOM!s4$Qi2R3FR!s3%Ri2S2HW!s2$Si2T2HB!s2$Ti2U2HK!s2$Ui2V2cf!s2$Vi2W3PMc!s3$Wi2X2f!s2%Xi2Y1F!s1$Yi2Z2t!#3P$Zi2[2t5!s2$[i2\2t4!s2$\i2]2t!}O%]i2^4s11!#@]$^i2_4s10!s4%_i2`3s6!s3%`i2a2a7!s2$ai2b2a!t3%bi2c2a!t3%ci2d2a!t3%di2e2a!~L%ei2f2a!#Wu$fi2g2a!$p,$gi2h2t!sJ%hi2i2t!sJ%ii2j2t!sJ%ji2k2ra!s2$ki2l2d!}c%!%2c$Fi2m2dp!s2$mi2n4file!s4$ni2o1r!s1$oi2p2Σ!s2$!sQ%1i2q1!$X5$qi2r3vsh!s3$ri2s1!w3%si2t3sp!t_%ti2u4rsa!v%%ui2v2t!sp%vi2w2g!s2%wi2x3us!s3%xi2y2lo!s2$yi2z3Σ!uG%zi2{3m0!s3%{i2|4s0s!$1h$|i2}1!xA%}i2~2f!tq%~i301kpB0130g01ka!}U@!~\6!}k~!}kP!$gR%!}s0Q1UOLeo").
Qed.

End CaseZ.
