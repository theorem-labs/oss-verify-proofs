(* SPDX-License-Identifier: MIT *)
(** * GzAH.HarnessCaseZ — the switch's cases 22-25 on gzio_fuzzer's PATCHED ASan harness: zlibVersion, zlibCompileFlags, get_crc_table, zError

    [HarnessDefsP.case_stmtA] for the four cases that call none of the gz layer ([calls_of] is []): the model's
    operation is [ret (file, false)], and the machine runs one leaf call and jumps to the join.
    - [hw_skipA]: the world at the join, from the world at the case, with the operation's bytes consumed and one
      more operation done.
    - Cases 22 zlibVersion (0x98b24), 23 zlibCompileFlags (0x98b30) and 24 get_crc_table (0x9958c): leaf functions
      without a frame, so the memory and the runtime state do not change ([leaf_joinA]).
    - Case 25 (zError, whose frame write needs the env laws) is GzAH/HarnessCaseZE.
    - One section hypothesis beside the instance's: [L_csub] (plain projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzH/HarnessPro's law). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit
  R_cache_defs R_isPoisoned.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require Import KitA ImplMA GzContractsA WalkA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAH Require Import HarnessA HarnessProP HarnessDefsP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_HarnessCaseZ () := KReplay.lz_vm "#$$tI47Corelib4Init9Datatypes3nat00!sE<4list00I99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit2Gz;GzContracts5gz_fn00I45stdpp9bitvector;definitions2bv00K!td+7Numbers7BinNums1N02!sD=8positive!sKI3!ut<6option00C!uv^1A8RT_iface3rtsI!uK=Z!w/d6GzDefs4gzst00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!vGG1I!sw:?!s<25State5Model00!s\K3Run6config!zP45Peano2le!y+/!{172!sEA1!s~3Logic2eq00C56Stdlib6ZArith6BinInt1Z6modulo!zL>Z02!y8_4GzAH<HarnessDefsP7hworldAC!t|13Nat3subK!}eA!t[`3Lib2FP4frm0!uKq6croomP!|Zj9fdfs_only!udc5RzCPS:mat_stable!tpj4ASTA!{cK>!}J$!sE+=machine_state!#4/`3Lib6M!}I$2MS!vLdFrame3mkRC!#7h?7Z_to_bv!|e<3subC!#5Ehzlen!t6=add!~:=shiftr!sF=of_nat!{oq4JT_P!syq3jtPK!#:eB!~v`6Common8PropExec7seg_rom!zXdImageA5asegsC!#7D68eq_ind_r!t9`GzA6ImplMA6i!s,$I!{ocNodes4nod!}VcGzA<!#AX,A4obsF!#Bq<prod!#C9>bool!t`a2Gz5GzOps4gre!{caSpec5Monad1MK!uIA1K!uIA!#<Rq8at_joinA!uVj4mret!#=G6addC!}Q<length!#=gA1C4!#4N%9micromega;ZifyClasses;rew_iff_rev!sQB5mkrel!|v9!sh%flK!#AZ:!tVC6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!u@Eapp!#7`'5Arith8PeanoNa!w@,!#8$14Znat5Nat2Z7inj_!wc$!t6@7!v{&!#8r;2le!t4>6inj_!sH@9is_nonneg!#E9?!wC79SatDivModCZ_mod!sn&!s,&I!sW5:ZM!uZ,!tW$!{W$00K!sR56VarMap1t03!sD@2I!sD?!t$75Tauto8GFormula04!sh6=Ring!t{+7!sQ'0C!su;5eKind!#5m<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!vV8!sI22!t?D3Op2!t;G4K!uqA1!vX<8B!uJ&C!yG@CZ!sT$Checker_sound!#7YA1!sxA=!sx0C!y]<4fin!#6B<3app!sb+5Lists4List:!#6Z$_!sE$!#5$56!#?>$!#=Qb5WalkA>!#?;$_ret_evtC!#RRM9cfg_model!#QS9x0!#NHq:loopP_join!uti8asta_p!subLib4Exec3!v_$!#J{>6bv_add!t<c8StepFast;sf_evt_stepK!#]/C1!tkAD!#Lh%_obligation_1K!#Z&?5Instr5instr03K!#ZVG4tree02!sSO1!#JAC1C!#QfX:fetch_word!shZ8is_ecallI!vHM!#]xBDecodeC:d!s-$_any!yHl:sf_transMRK!ugY>!#U9&result!wA=!x82sext!u=l8sf_congT!sxt1!sxl7sf_btg!uk`!#Qt26v_addi!w9A3Sem2w0!~LA9bv_signed!sNA;bv_un!sP&!#5|bStepD!st'_!#3v&add!uGE5alu64!#4=Galuop01!w>o8alu!w@$!#5fM8!#8ZEnd!sKEnot!x^G1!#kh=N!#hg4Logic3and0!y?B5bv_eq!xic!#`W%6ret_pc!wao9b_addsext!wbN4!#>/g8evt_done!#Q09x!zCa!#@6+3pinC:!#B%iCaseZ5!s+$:leaf!#VL%!#E`59app_nil!#]YcM9M!tK&P8run_op_p!#G><fst!#]{_GzH:Gzio!#<5$3gop!#^#c!sw/;dec_op_bod!#=-_!#Zy5calls_of!v:=s!#Io`!#Gz5case_stmtA!}Lo7v_auipc!#i8Al!#9IgF!#9I6_r!#;GDconca!#=7o7b!un%!#4:M2".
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
(** The client's own memory, any part of it (plain [L_csub] of projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzH/HarnessPro.v). *)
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
  (i <= j)%nat ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pre ++ rest) ->
  hworldA j fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file (dp + zlen pre) rest.
Proof.
  intros until rest. intros Hij HW.
  destruct HW as (E0 & A0 & FR & EN & GZF & MOK & API & HC & DATA & DRNG & ACC & CL & DPOS & DLO & DLEN & HW16).
  destruct HW16 as (S1 & S2 & S3 & S4 & S5 & F1 & F2 & F3 & F4 & AR & MI & STK & FRS & SP0 & LEN & CR & LV
                    & B1 & B2 & B3 & B4 & INC & NFA).
  assert (ZA : zlen (pre ++ rest) = zlen pre + zlen rest) by (unfold zlen; rewrite length_app; lia).
  assert (ZP : 0 <= zlen pre) by (unfold zlen; lia).
  assert (ZR : 0 <= zlen rest) by (unfold zlen; lia).
  unfold gz_bytes in DATA. rewrite map_app in DATA. apply bytes_at_app in DATA. destruct DATA as [_ DATA].
  rewrite length_map in DATA.
  apply Forall_app in DRNG. destruct DRNG as [_ DRNG].
  rewrite ZA in ACC, CL, DLO, DLEN, INC.
  refine (conj E0 (conj A0 (conj FR (conj EN (conj GZF (conj MOK (conj API (conj HC (conj _ (conj DRNG
    (conj _ (conj _ (conj _ (conj _ (conj _ (conj S1 (conj S2 (conj S3 (conj S4 (conj S5 (conj F1 (conj F2 (conj F3
    (conj F4 (conj AR (conj MI (conj STK (conj FRS (conj SP0 (conj _ (conj CR (conj _
    (conj B1 (conj B2 (conj B3 (conj B4 (conj _ NFA))))))))))))))))))))))))))))))))))))).
  - unfold gz_bytes, zlen. exact DATA.
  - intros Z1. apply (acc_sub asegs m dp (zlen pre + zlen rest)); [apply ACC; lia | lia | lia].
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
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5v s8v s9v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (mo0 : Model) (c' : config),
  (k <= 1)%nat ->
  hworldA (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pre ++ rest) -> frm0 fc ->
  croomP k r ->
  ASTA RT Σ (pin PMc mo0)
    (fun ms => exists ra' a0' : word,
       ms = MS (mkR ra' (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0' a1 a2 a3 a4 a5 a6 a7
                    (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) s5v (wz JT_P) (wz (dp + zlen pre))
                    s8v s9v (wz file) (wz 2147450880) t3 t4 t5 t6)
               F (wz loopP_join) fc None m (seg_rom asegs)) c' ->
  at_joinA k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh (dp + zlen pre) rest (r, false) s c'.
Proof.
  intros until c'. intros HK HW FRM ROOM HA.
  destruct (ASTA_unpack RT Σ _ _ c' HA) as (ms' & (ra' & a0' & ->) & HA').
  unfold HarnessDefsP.at_joinA.
  exists file, Σ, ra', t0, t1, t2, a0', a1, a2, a3, a4, a5, a6, a7, (wz (zlen rest)), (wz (f ≫ 3 + 2147450880)), (wz (Z.of_nat k)),
    s5v, (wz JT_P), (wz (dp + zlen pre)), s8v, s9v, t3, t4, t5, t6, F, fc, m.
  cbn [fst snd].
  split; [exact (hw_skipA (1 - k) (2 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp pre rest
                   ltac:(lia) HW)|].
  split; [exact FRM|]. split; [exact (hroom_of_croomA k r ROOM)|].
  exact (asta_true RT Σ _ _ c' HA').
Qed.

(** Case 22, zlibVersion(): jal 0x98b24 (auipc, addi, ret), then the join. *)
Lemma case22A : case_stmtA 22.
Proof.
  intros k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v
    t3 t4 t5 t6 F fc PMc cf HK HB HW FRM ROOM FDO MST HA.
  cbn [dec_op_body fst snd run_op_p run_op calls_of]. rewrite app_nil_r. rewrite GRET.
  change (wz (jtP 22)) with (wz 0x86a10) in HA.
  replace (dp + zlen (b :: d') - zlen d') with (dp + zlen [b])
    by (change (b :: d') with ([b] ++ d'); unfold zlen; rewrite length_app; lia).
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc (cfg_model cf)); [exact MST| exact (asta_pin RT Σ PMc _ cf HA)| |].
  2: { intros c' Hc'. apply (leaf_joinA k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp [b] d'
                              t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 (wz (zlen (b :: d'))) (wz dp) s9v t3 t4 t5 t6 F fc PMc
                              (cfg_model cf) c' HK HW FRM ROOM Hc'). }
  intros ms <-. unfold loopP_join.
  do 5 zstep. apply evt_done. cbv beta. do 2 eexists. change (zlen [b]) with 1. reflexivity.
Qed.

(** Case 23, zlibCompileFlags(): jal 0x98b30 (li, ret), then the join. *)
Lemma case23A : case_stmtA 23.
Proof.
  ltac2:(KReplay.run1z (kr_t_HarnessCaseZ ()) [] "#%,6p%1p%2p%3p%4p%5p'2g0000S10g000OS11g000oS12O1p,2Clp,2Stg002BS13g002eS14g003CS15Q!s%1g003hS16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=g004MS1>Q13Q14Q18!s\%?O1pB1!ta$@g004oS1Ap,2RTO1g006:S1BQ1BQ1=!s%$1Q1=O1Q!s:&1Q!se$,2StQ1@Q!s_+Q1>g006Xp,3ptrp,2DSp,2ISO3O1S1C!se'!sh%BO1!t+'!s%Ng007eQ!v8$8QS1D!v/$!v#&EO1S1FQ1=O2!uc'!v'$GO1S1Hg0096p-0!ul%g009lS1Ig00:aS1JfZg00;;S1Kg00;ZS1LO1O2g00<9S1MQ1Bg00<SS1NfGg00=3S1O!tI$D!s+'!tR&P!s,%QO1S1RO2Q1O!sD$DQ1EO1!sB%SO3g00=Q!v^$!vI3!xz&4addrp,3zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&7dblocksp,7i!s0'3envp,5framep,6clientp,7cl_livep,9cl_!sD$s!s<%push!x=$p,5cr_ofp,4hpotg00>gQ1KQ1LO1f\O2f[fZfYfXfWfVfUfSfRfQfPfOfNfMfLfKfJfIg00?>S1TQ1BfHfGO3O[g00?^f5!y|$@f!uu3f^fMO5g00B;f6!sJ$CLf7!s/$D]S1U!th$fQf8Q1Mg00EiS1Vg00G0S1Wg00H:S1XfKg00IDS1YQ1<g00IjS1ZfVQ!wx&!s%+PO1S1[!w\%O1S1\O2O2!uH$JfIfHQ!sf$fZO2S1]!s3&VO2S1^fGfFfEfDfCfBfAf@Q!t8'JGS1_Q1BfLO2O2!s=+KRS1`g00KoS1afU!y&'!yH&b!y<&5!s%OD!s%O6!uZ'!s$YS1c!uE0LOS1dfaO1!s:'Q!uk$Q!xU%MfLO3!sV1oO2S1e!sR'`fN!uf$6O1!sM,fNO2f?!s2&O!t#,cO2S1ff>f=f<f;OOf:!s}+NBQ1SO1O2f9g00OTQ1=O1S1gfRg00P6S1hg00QJS1iO1O7O2f7!yo$RWS1jQ11Q12O1fa!s0'g00S5S1kQ1ig00TCS1lp,5nstepg00UPS1m!#7H&VbS1nQ1Cg00WBS1!uT$pg00WbS1qg00XlS1r!sS$O1!~=54gopsQ!sW$Z5S1sQ1CQ1o!u'$ZUS1tO4S1uO7fUg00[5S1v!#3,~!#3,tfcf0faf`f_f^f]f\!#3+-Q1ZQ1`fP!yF0OfNO3O2S1wO2!s?%fNO2S1xO2S1yfNOWf9O:i201lpB0120Q1jQ!v~&Q1pO2S1zg00\LS1{!s;'Q!vu+QQ!vp%|O3Q1zQ!xN$Q!xI,Q!xD&Q1pf0fUQ!w4~!w4{b!w4=!v\-11m!v\$1!v\$0g00]Xg00]oS1}!wR,Ng00^OS1~Q1BO1O3S20O2S21Q!sK$fMO2S22O2S23Q10Q1M!s`$!x?$dQ!sn/OQ!si-4O2!#31$!xk'df0!s7%!s[&fN!sH%O3i221n!tv$2g00^o!t1,OQ1dQ21O1S25O2S26!su&!s>%3O1S27O2S28!s6$2O1S29O2S2:O3!sk&!sY/`Q25Q!sG%;O2S2<!s3&=O3g00_ZS2>!#@7&M!#@7%Bf0i231x!tl$3!s>-!#>Y$`?!s9%f1f0O3O1i241y!sR$4!sX&26Q26g00`]S2?!t_%O2Q2:Q2=g00a7S2@!#AV,!s%+Z!tI$!tD'!s19Z!sS&!s~$g00a]S2A!ti+b@S2BQ1Z!ti$2O4O2!xx%!w-%Q28Q2<Q!tK9`!tKF`!tK/Q!tF'Q2!w}$!tA8fOfO!sU%fOO2Q27Q2;g00bd!yk$!tK+d!s%$!tC90!t=&!yb'!w&'3Q2;!uB$0!s%'!su&g00cI!sz'dQ1`g00ciQ21!xx$!u1%5O2Q22Q29!s7'!y&$COBO<OB!s=$9Q!s5%g00dLQ1Jfb!#AG&O2g00e3S2DQ1dfbO1!#;%+S2EQ2>!t['J!z_$Dg00eOfb!sS'!uD+b!|$%!s{%!sj'!sE'!#;{'<f7O4Q2Eg00f1S2FfcO1!s{%fVS2GQ1dfc!so$2F!|q&OO2S2H!sL$Q!sG$Q2H!sH0!}p&Q!}p/IO2S2J!s[0J!ua&g4fRQ1RO2!sB%f!s0+!s;-Q1NfT!s6$O2!#HC$!s+%!xR-~g00geS2KO1Q11Q2KO1g00hQ!wx%hoS2LQ1Bf2O2f1Q!s2%3O2O4g00i!}8%g00ikg00jOS2!s8+k:g00kYS2NQ2Ng00l9S2Og00lY!t#%mDS2P!s1&gS2Q!tZ$6O2S2RQ!s4&5!x++!#H}$nJg00o!~O$!sa$Q2R!s/'S!sZ'D!sZ+TO3O3Q!s,$4g00oTO7g0104Q!tr&Q2OO2g010Vf0f2!xN$og011HS2UO2Q1M!s6&hf0f2O2Q2UO3dg012T!t@$Gf1O3O4i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x!}<%8i294__x!|I%9i2:4__x3!s4$:!wh-!#7#&0f!#7j+0!~9%2O2O2!s+$3pB1128!s+$9!s+$:f0!#8-+SO2O1!#8r2T!z$/VO2O1fUO3i2;7__arith!u'$;i2<6__sat8!s6$<i2=5cstr1!s5$=i2>!s5$0!s5$>i2?4cstr!s4$?i2@3HK!sA%@O4!tM%g0133S2W!vg$0fMO3S2X!wS$3P!s:,O6!#9r/_!s@%O2O2S2Y!#9?+!s>%X!#FF$_Q!#;j&ZO2O3e!#9o&!sV3!#<Z%!t5$!sw$[Q!sX%g013oS2\!tF&!#A^&24!sM%]!s>$!#@P<Q!#A76SQ1tO4O3fV!#@k~!#@kxd!#@m=0fOOWf:O:i2A1z!zu$Ag014K!sp&2AF!vA'!v3,u!#Ci~!#Ci~!#Ci:2]fNOWfSf:g015`S2^f9O1!z7$VQ1WQ1XfM!#Ma&ZfXQ!#RB%[fZ!#TP$!#N/%\O2S2_!s3&XO2S2`fIfH!#RF-!sl'x!#NZ+`Q1afWQ!#Qw$!#P1,!#9u+!s5&wO2Q!#Of-P!#Of5PO2fA!s2&QO2S2aQ1ff@f?f>f=OOf<!se'O!#Ra0!s2+!s//D!sG-9!#Q}'2b!#R4/2c!s51dO2S2ef;Q1gfTQ1hQ!#PG&S2fQ1Vg016VS2g!#\x%!s/+!w2$f2!w4&1!w4,[!w4&S2h!x$$OfN!wS'f_O2S2i!s3&[O2S2jf0!#Y%$!w='!so'_Q1BfQ!so%k!wA0Z!wA/S2l!wD,f!#9|$m!sj/!#3}%RfQ!#3}&n!w[0S!sM1!#7D+O2!wm-SO2S2ofD!s5&TO2S2pQ1f!#XY&OO!#Tt&g0170O2S2qf>Q1gfW!vq-3i2B3a0'!}m$BO2i2C3ra!s5%CO2i2D2ms!s4$Df9f2g018I!#[@$Sf:Q2ff9f1O6!{J$!{P-N!wB,Y!{P'\f[!#\|$!u#&]O2S2r!s3&YO2S2s!w;/fDfC!w?0O!{=/!w<$X!{W9dO!#X]8PfO!#X]&!w3-Q!{h02a!|n'fRO2S2tQ1ffA!{c%OOf=Q2ef<Q1gfU!vb,f0O3Q2\!ut,O!ut,Z!ut']f\!#_t$!t+&^O2S2uQ1]!z%1!x='!uj&P!uj4Y!uj9e!uj:QfP!yz'v!um0R!um1tfCQ2oQ1f!yR%f?OOf>Q2ef=Q1gfV!uc,S2w!}8%9XS2xQ1iQ1VQ!}AN^!}A+yfaf`!#c0$!v2&bO2S2zQ2uf0!#c@-!#a6&!v2&T!se%{!v50]!}71|!v8,i!}7%}!v;6UfT!v;'~!v;0V!sM1!}73S30Q1^fG!u,&WO2S31Q1f!zu'OOS32fBQ2qfAQ1gfZ!|~/!|w'!|p'!|j&0!s@&DQ2?!v_$!tZ%!#bk1DQ!#6%133O2S34O!#F#$=Q34Q34O3eS35!s8%g01:aS36Q1<Q2e!s}-7O1S37O2O3S38Q34Q1=eS39O3g01;FS3:!xJG!u]$!ty3D!#dE3!s5'!#8E0!u?1;O2S3<!vOLQ1XfPQ!#7v/2iQ2j!yK,!#7b%2kQ2lQ2mQ!#6c4!{g,S3=Q2ofDQ!#6@42e!#631g01<[S3>Q1G!#mi,D!un4!#gM4!s/25!sY7Q!v@;!s$1S3?!s95@g01=>S3AQ1GQ3@!xJ%Bg01>1S3CQ3>Q1F!#R#'3A!s4&!sp$2O3!sF$4!tV'EO1S3DO1S3!s0$F!#>+3D!u:=D!yt&G!te%HO!u;<IQ3AQ3FQ3I!t{%JO2S3KQ37Q1Wg01>]S3L!{=$!s+?g01?J!#hA$3Mg01@7S3NQ1=f@O2Q3MO4Q!s5%GO2S3O!s8/MO2S3P!sr'M!s<%Q3=!s^&!sN+^O2S3Q!tH1!sT'2l!t41KO2S3R!sL31f!sL&S3SO4O4S3T!t<'4O2S3U!uS7!sc&fE!sb+V!tC'jO2!sL3D!sL+W!t[+OO2S3X!u/:n!u/1IO2S3Y!s|3B!s|+Z!u-%[O4Q1g!wX=!s_'F!s_+\!t?'iO2S3]!tV4o!w53]!uS,!sQ2m!u%1!yE$^!tH3C!tH+_!s{,Q2h!s|3!t&2k!t&1LO2S3`!sL4p!t'+a!sQ+NO2S3b!s}91e!sW+c!sU&HO2S3d!u+3A!sN+eO4!w1%fO4S3g!#CL&!#8[0!#3s:!}P1!}9%!}4;h!s1,!wa$j!#DM3S3kQ2?Q1>Q1HO1S3l!t{$HQ3BO2S3m!#9m$3lg01@YS3nQ1iQ2!ug$mO3d!#YB$Q1tO2S3o!#Y@'A[S3pQ3BO1Q1t!sM'>Q1ng01B[S3qQ1!t+$rO1S3sQ3NQ3rQ1sQ!s?$Q!~|$O!|B$t!tM&sg01CGS3u!s{%3t!#Z?$D8g01ELS3v!#Bx%!wf0!}5+8O2Q!{;+fO4f?Q!#;t&g01FTS3wQ3FQ1<Q3JO3O3S3x!#Gl42Q!t4,gf?Q!sJ?3kO2g01G?S3y!y8$=Q!tq9!s+5eQ3d!zb&b!z#4!#:w&T!#:w-!|i3_O2S3z!zi:!#B-,[!#B-/3{!|&+`Q!#4o&|!sy&0O2S3}!sy1!~Q+_O2Q3V!tM+PO2S3~!tM@!#BW,SfR!#B~%40!tO+^Q!~5%S41!#48D!#8<$S42!t2/f`O2S43O2Q!}z%Q!t^@dfgO1O2S44!tQ+RQ3W!tQ%5!sR1Zf\!#F]&46O2S47!tf:!ug3fR!s[%8!~c'49Q!#:74!u4%UO2S4:!sO+;O4Q!#81+cQ3YQ3ZO4S4<!tq%=O4f@Q3xf?Q1gfX!zO/i2E1tpB012EQ38Q34f0O5g01HQS4>!su$!zV8|Q3UQ41O4S4?Q1gQ4=O4S4@f@f0!t36!t-$4Q3xQ3jg01IcS4AQ2dQ3iQ3FQ3J!#jp%3iO2O5O4O5Q1j!#=k$K4S4Bg01LGS4Cg01LlS4DQ14Q1[O1S4EQ3>Q4E!#Bb&5Q15Q3!$1P&4FO1S4GQ3AQ4EQ4GO2O3S4HO2S4IO2Q!#FD%=f0!wL&4GO2S4JO3i2F1b!u&$FS4K!tZ%!|$,2GQ4I!|d$4K!#Hw%4J!#HK'4JQ4JO3!#E;+g01MTS4L!s4$!s:$2G!sd%!sk$g01N>S4M!s}+6g01OXg01P@S4NQ4CQ3w!uY$<Q4HO3O3S4Og01PlQ4C!uN$H!#dM'=Q4OQ4JQ1=eO3Q!#I4H!#NX0_!zy+Pfbfa!$2d$!z2&cO2S4QQ2if0!$2t0!{'0U!se%R!#3P/^!#3P/4S!|f,j!|f%T!~X6VfU!~X'U!#I+/W!sM1!#Xi331fHQ2`Q1f!#SV&OOfCQ3<fBQ1gf[!#:y,4V!#Jz;4@f@Q3j!{42Q!#Ij2!#IF=5!s%<4F!#<q,4W!#=+34X!s95YQ!#IJ$4Y!{-%Zg01RAQ4N!#IJ+3D!#IJ-!sk$!#IJ&FQ2G!sA-W!sA&4HO4S4[!#H;$!~:&!~/%!s2&5Q!#4n149!#47%4JO2S4\Q!#4'&!#3r$O4!$6>&!#JK/!#?M+O2S4]!#3%3Q2?Q!#??'4ZO2S4^!#??&Q!#?:$3jO2Q4^O3dQ!#?/&Q3pQ4Z!#?&-!#>j4!uS$O4O2S4_!#>j&Q3u!s^%4_!su$!#<qRZQ3Y!#8U%X!#7w9`!$8f%!#Pj&4`!#<t2`O2S4a!#8d?!|J$\!|J1b!#9x'P!#<t%Q!#JW1!#;/'2rO2Q3\!t@+QO2S4c!t@@!|f-TfS!}5'd!#;<3O4S4e!#<gB!#@5$S4f!#:Y/aO2S4gO2!yO&!#?n@dfh!yI%h!#?c-V!tO%i!#<g2]!#4l'jO2S4k!tf:!#<g3S!s[%!#O'&S4mQ!#@[+!sW+^!sE+nO4Q!#@P+c!#?v&S4o!{i&AQ4]f@Q1gfY!#;M3E!#7K$f0!#;+&Q4BQ34Q4DQ!#:m'2!#:S&2!#:S%pO2S4q!#:S,g01RmS4rQ1<f0g01SRS4s!#fe$T7O2S4tO3Q34!#54%F!#:b233Q4qO2!sw-Q!sr&Q!sm$!}y-!#Ds&!su/g01T\S4uQ13f0O1Q13f1O1g01U:!st$3f2O1!$0J$!s6$BQ4Lf3f2O2!s/%1!uL%v!$#g&!sI'2f1!sI%2f0!tA$!ss%3O1!sA$3!$LP%4wQ4v!sB&4O1!t$$!sB&g01UUf2!tJ%f0n20010!s#$12!s-%0i2G2b!wR%Gi2H2b!#|p$H!s+$2Q!uL3Q4wpB112G!s+$H!s+$2f0Q1<Q34g01V9Q34O1S4x!#@T&3!#>K%BQ!#>4$34O2S4y!s4&4xO2O3dO4i2I1HpB212I!wI&34Q4x!#gn%!s4$1!#@1+!x:-35Q4xf0O6!sc'!xD'4y!xD'4M!xQ+6!#L9%34!#?/,p!#?/$zg01WG!tF$E!s;%6!x|/Q4zQ4tO3S4{Q39!#?9Y`!#it&cfbfTfSf!#>Y%fdO2Q43f0!$K'0!}O0VO!#iq2_!#iq8k!#iq9WfV!#l]5X!sJ1!#?#32`fIQ2sQ1f!#ax&OOfDQ3<fCQ1gf\!#bxDS4|!#74&!#5},4iQ!#4C14mQ4\Q!#3W&!#3F&S4}!#3I6Q!#bN5!#UG4;!#>m$~!#?$350!#?$%5!|j$S51g01X]!#>]6~!#>x/!#ad3!~r&3!yI$S52!#>}%!u+$34!#5O3!#=s/51O2S53!#=s14]O2Q53!#=s251!#=s@!tI$O4O2S54!#=s-!s^$54!#=sW_Q3^!#9a%~!#9'9`!$Q4%!#Sf9aO2S55!#9m82|!#:g'b!#=V:!#;v&2uO2Q42!s~+RO2S56!s~:~!#;g3!#RxD!#@S$S57!sk'zO2!zK%!#@#:2}!#?e-\!uk,Q2yO!#_A@!#V='4\!sB331!#<I&58O4Q!#@2+c!#?X-O4S59fBf0!#m642S5:!#<K&{!#Qz%!#4[%4|!zV:Q!#l+A5!s%O!#Q2'!#i^,S5;!}:3!sC/<!s95=!}W'=!}W%>Q!#kx'!}U/!sa$!}U&!#k[$5;O1S5?!#jg%5?!se%@O2S5A!}S0<!}S4S5B!}V1>O2S5C!#HK24O2Q5C!}V4>!}VBA!}V+D!}V0>O1Q5DO3dQ!#Vc$!x,&4!#:J/!#_X$5@O3O3Q3<Q4AQ33Q3;!uZ$@!#<\&;!#V2$g01YI!x_&5Bg01ZWS5EQ!#:D6!~cFW!z7$M!zK0!~c4W!~c?bO!#i694S!|Q+X!~`:57Q3]Q4f!ss+S!ss<U!}F4!~UE!#55&!sh%QO2Q!},$!#4a:4T!#4a,42!~R-4P!~RA4R!~R=2!#M#,!#5'+c!#4m-O4!#Td8Q!#Td4S5FQ34Q!x_+!xV+59fBQ!#yI5!#@6$Q34Q!$#j/!$#`82{Q2|Q2}Q!#~a$!#~8&!#~-1!t79!tx'Q4!#]|$V!tH,4jf`f_!$e<$Q4gQ2rQ4J!tG/fGQ4lQ4bQ4hQ4dQ1eQ4`Q4:fFQ1^Q1f!$7r&OO!~99O!wr%!{c%5FO2eO4OBOBi2J3sfEpB212JOB!s-1Q!$'WM!u75f0!u6A!|J+U!#Ba%2V!|K&!uM:2q!uM5!#ZP:2wO3ef1!#G@$012I!s>&1IQ!$h8&Tg01[1f;Q2^f:!#Db$!u_H6f_f^!#F#$Q43Q2_f0!$#K0Q48Q3{Q44Q40!u_0T!#iD0!#EB4pfEQ4:Q1f!$hO&OOf@Q2q!#du4!$+e<5g01\;fe!$BA?VfU!#HN%2IfP!{I&!$3=02vQ2t!$%0&!$=B$f<Q2^f;O1f1f:f8f7f6f0Oai2K3Hc!$81$Ki2L2!s2&LOBQ1y!#Kc-qQ!$dlEQ1|O7p,4GRET!s5&2O6Q2WQ12fa!vS$2O1O3g01]Z!s:$!sF$!$Gd=g01^8!tIDp,4h!s,$5gfuelfQg01_Kg01_hS5G!$u-&g01a9Q1SfMO2S5HO3O9fT!$EP~!$EPxb!vn'g01bP!$k4$3!yA;Q1ZQ2[!z{%g01cgQ!v-,Q5HO3S5!#i{$5IOWf8O:ei2M2HA!xt$Mi2N3MST!s3$Ni2O3FDO!s3$Oi2P4ROOM!s4$Pi2Q3FR!s3%Qi2R2HW!s2$Ri2S2HB!s2$Si2T2HK!s2$Ti2U2cf!s2$Ui2V3PMc!s3$Vi2W2f!s2%Wi2X1F!s1$Xi2Y2t!~m%Yi2Z2t5!s2$Zi2[2t!$`Z$[i2\2t!|k%\i2]3s9v!s3$]i2^2a7!s2$^i2_2a!so%_i2`2a!so%`i2a2a!so%ai2b2a!so%bi2c2a!}X%ci2d2a!#Vd$di2e2a!$^7$ei2f2t!sJ%fi2g2t!sJ%gi2h2t!sJ%hi2i2ra!s2$ii2j2d!|v%j!s+$Fi2k2dp!s2$ki2l4file!s4$li2m1r!s1$mi2n2Σ!s2$!$ed$1i2o1!$Bo$oi2p3vsh!s3$pi2q1!v{%qi2r3sp!t_%ri2s4rsa!v5%si2t2t!tC%ti2u2g!s2%ui2v3us!s3%vi2w2lo!s2$wi2x3Σ!uG%xi2y3m0!s3%yi2z4s0s!#t/$zi2{1!x1%{i2|2f!tq%|i2}1k!s1$}g01dD!},@!~46!}C~!}CP!$Qt%!}K0Q1SOLeo").
Qed.

(** Case 24, get_crc_table(): jal 0x9958c (auipc, addi, ret), then the join. *)
Lemma case24A : case_stmtA 24.
Proof.
  ltac2:(KReplay.run1z (kr_t_HarnessCaseZ ()) [] "#%ADp%1p%2p%3p%4p%5p'2g0000S10g000OS11g000oS12O1p,2Clp,2Stg002BS13g002eS14g003CS15Q!s%1g003hS16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=g004MS1>Q13Q14Q18!s\%?O1pB1!ta$@g004oS1Ap,2RTO1g006:S1BQ1BQ1=!s%$1Q1=O1Q!s:&1Q!se$,2StQ1@Q!s_+Q1>g006Xp,3ptrp,2DSp,2ISO3O1S1C!se'!sh%BO1!t+'!s%Ng007eQ!v8$8QS1D!v/$!v#&EO1S1FQ1=O2!uc'!v'$GO1S1Hg0096p-0!ul%g009lS1Ig00:aS1JfZg00;;S1Kg00;ZS1LO1O2g00<9S1MQ1Bg00<SS1NfGg00=3S1O!tI$D!s+'!tR&P!s,%QO1S1RO2Q!sM&5Q1PO1S1SO1S1TO1S1UO3g00=Q!vd$!vO3!y$&4addrp,3zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&7dblocksp,7i!s0'3envp,5framep,6clientp,7cl_livep,9cl_!sD$s!s<%push!xC$p,5cr_ofp,4hpotg00>gQ1KQ1LO1f\O2f[fZfYfXfWfVfUfSfRfQfPfOfNfMfLfKfJfIg00?>S1VQ1BfHfGO3O[g00?^f5!z&$@f!uu3f^fMO5g00B;f6!sJ$CLf7!s/$D]S1W!th$fQf8Q1Mg00EiS1Xg00G0S1Yg00H:S1ZfKg00IDS1[Q1<g00IjS1\fV!wW-TO1!ws%]O2O2!u;$JfIfHQ!sY$fZO2S1^!s3&VO2S1_fGfFfEfDfCfBfAf@Q!t''JGS1`Q1BfLO2O2!s=+KRS1ag00KoS1bfU!tJ$!yA,c!y50!s%JD!s%O!t7$!s$7S1d!sA;!s$1S1e!uH0LOS1ffaO1!s:'Q!un$Q!xK%MfLO3!sV1oO2S1g!sR'afN!ui$6O1!sM,fNO2f?!s2&O!t#,eO2S1hf>f=f<f;OOf:!s}+NBQ1UO1O2f9g00OTQ1=O1S1ifRg00P6S1jg00QJS1kO1O7O2f7!ye$RWS1lQ11Q12O1fa!s0'g00S5S1mQ1kg00TCS1np,5nstepg00UPS1o!#7D&VbS1pQ1Cg00WBS1qO2S1rg00WbS1sg00XlS1t!sS$O1!~354gopsQ!sW$Z5S1uQ1CQ1q!u'$ZUS1vO4S1wO7fUg00[5S1x!~{~!~{vfcf0faf`f_f^f]f\!~z/Q1\Q1afP!yF0OfNO3O2S1yO2!s?%fNO2S1zO2S1{fNOWf9O:i201lpB0120Q1lQ!v~&Q1rO2S1|g00\LS1}!s;'Q!vu+QQ!vp%~O3Q1|Q!xN$Q!xI,Q!xD&Q1rf0fUQ!w4~!w4{b!w4=!v\-11m!v\$1!v\$0g00]Xg00]oS20!wR,Ng00^OS2!#=0$O3S22O2S23Q!sK$fMO2S24O2S25Q10Q1M!s`$!x?$fQ!sn/OQ!si-6O2!#31$!xk'ff0!s7%!s[&fN!sH%O3i221n!tv$2g00^o!t1,O!sT$3O1S27O2S28!su&!s>%5O1S29O2S2:!s6$4O1S2;O2S2<O3!sk&!sY/aQ27Q!sG%=O2S2>!s3&?O3g00_ZS2@!#@3&M!#@3%Bf0i231x!tl$3!s>-!#>U$`?!s9%f1f0O3O1i241y!sR$4!sX&28Q28g00`]S2A!t_%O2Q2<Q2?g00a7S2B!#AR,!s%+\!tI$!tD'!s19\!sS&!s~$g00a]S2C!ti+b@S2DQ1\!ti$2O4O2!xx%!w-%Q2:Q2>Q!tK9a!tKFa!tK/Q!tF'Q2DQ1a!tA9fOfO!sU%fOO2Q29Q2=g00bd!yk$!tK+f!s%$!tC90!t=&!yb'!w&'5Q2=!uB$0!s%'!su&g00cI!sz'fQ1ag00ciQ23!xx$!u1%7O2Q24Q2;!s7'!y&$EOBO<OB!s=$;Q!s5%g00dLQ1Jfb!#A=&O2g00e3S2FQ1ffbO1!#;%+S2GQ2@!t['J!z_$Fg00eOfb!sS'!uD+b!|$%!s{%!sj'!sE'!#;{'<f7O4Q2Gg00f1S2HfcO1!s{%fVS2IQ1ffc!so$2H!|q&OO2S2J!sL$Q!sG$Q2J!sH0!}p&Q!}p/KO2S2L!s[0!ua'g4fRQ1RO2!sB%f!s0+!s;-Q1NfT!s6$O2!#H?$!s+%!xR,21g00geS2MO1Q11Q2MO1g00hQ!wx%hoS2NQ1Bf2O2f1Q!s2%3O2O4g00i!}8%g00ikg00jOS2O!s8'k:g00kYS2PQ2Pg00l9S2Qg00lY!t#%mDS2R!s1&gS2S!t]$6O2S2TQ!s4&5!x++!#Hs$nJg00o!~O$!sa$Q2T!s/'U!sZ'D!sZ+VO3O3Q!s,$4g00oTO7g0104Q!tr&Q2QO2g010Vf0f2!xN$qg011HS2WO2Q1M!s6&hf0f2O2Q2WO3dg012T!t@$If1O3O4i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x!}<%8i294__x!|I%9i2:4__x3!s4$:!wh,!#7#'0f!#7j+0!~9%2O2O2!s+$3pB1128!s+$9!s+$:f0!#8-+SO2O1!#8r2T!z$/XO2O1fUO3i2;7__arith!u'$;i2<6__sat8!s6$<i2=5cstr1!s5$=i2>!s5$0!s5$>i2?4cstr!s4$?i2@3HK!sA%@O4!tM%g0133S2Y!vg$2fMO3S2Z!wS$3P!s:,O6!#9r/`!s@%O2O2S2[!#9?+!s>%Z!#FF$`Q!#;j&\O2O3e!#9o&!sV3!#<Z%!t5$!sw$]Q!sX%g013oS2^!tF&!#A^&26!sM%_!s>$!#@P<Q!#A76SQ1vO4O3fV!#@k~!#@kxd!#@m=0fOOWf:O:i2A1z!zu$Ag014K!sp&2AF!vA'!v3,w!#Ci~!#Ci~!#Ci:2_fNOWfSf:g015`S2`f9O1!z7$XQ1YQ1ZfM!#Ma&\fXQ!#RE%[fZ!#TF$!#N/%\O2S2a!s3&XO2S2bfIfH!#RI-!sl'z!#NZ+aQ1bfWQ!#Qz$!#P1,!#9u+!s5&yO2Q!#Of-P!#Of5PO2fA!s2&QO2S2cQ1hf@f?f>f=OOf<!se'O!#Rj3!s/2!#Z/-DQ19O1S2!#RH%S2e!#R;32f!s1,gO2S2hf;Q1ifTQ1jQ!#PJ&S2iQ1Xg016VS2j!#\w%!s/+!w5$f2!w7&1!w7,[!w7&S2k!x'$OfN!wV'f_O2S2l!s3&[O2S2mf0!#Xz$!w@'!so'`Q1BfQ!so%n!wD0Z!wD/S2o!wG,f!#:#$p!sj/!#4$%RfQ!#4$&q!w^0S!sM1!#7G+O2!wp-SO2S2rfD!s5&TO2S2sQ1h!#X_&OO!#Tw&g0170O2S2tf>Q1ifW!vq-3i2B3a0'!}p$BO2i2C3ra!s5%CO2i2D2ms!s4$Df9f2g018I!#[9$Sf:Q2if9f1O6!{M$!{S-N!wB,Y!{S'\f[!#\u$!u#&]O2S2u!s3&YO2S2v!w;/fDfC!w?0O!{@/!w<$X!{Z9dO!#X`8PfO!#X`&!w3-Q!{k02c!|q'fRO2S2wQ1hfA!{f%OOf=Q2hf<Q1ifU!vb,f0O3Q2^!ut,O!ut,Z!ut']f\!#_m$!t+&^O2S2xQ1^!z%1!x='!uj&P!uj4Y!uj9e!uj:QfP!yz'y!um0R!um1wfCQ2rQ1h!yR%f?OOf>Q2hf=Q1ifV!uc,S2z!}8%9XS2{Q1kQ1XQ!}AN^!}A+|faf`!#c%$!v2&bO2S2}Q2xf0!#c9-!#a<&!v2&T!se%~!v50]!}7030!v8,i!}7$31!v;6UfT!v;&3!y&1V!sM1!}75_fG!u&&WO2S33Q1h!zr'OOS34fBQ2tfAQ1ifZ!|{/!|t'!|m'!|g&0!s@&DQ2A!v\$!tW%!#6a'DQ!#5t,35O2S36O!#Eu$=Q36Q36O3eS37!s8%g01:aS38Q1<Q2h!ss-7O1S39O2O3S3:Q36Q1=eS3;O3g01;FS3<!x=G!uS$!to5!#d>2!s5'!#884!u?,=O2S3>!vELQ1ZfPQ!#7i/2lQ2m!y>,!#7U%2nQ2oQ2pQ!#6V4!{Z,S3?Q2rfDQ!#6342h!#5~1g01<[S3@Q1G!#g^&!u_4!#;?/5!s81!#;Z7!sJ/EO1S3AO1S3B!vM;!s$/S3C!s95Dg01=>S3EQ1GQ3D!xU%Fg01>1S3GQ3@Q1F!#R$'3E!s4&!sp$2O3!sF$4Q3BO1S3H!xI:!u58D!yo$O1S3IO!t~:O1S3JQ3EQ3HQ3J!th%KO2S3LQ39Q1Yg01>]S3!{5%!s+?g01?J!#h/$3Ng01@7S3OQ1=f@O2Q3NO4Q!s5%GO2S3P!s8/MO2S3Q!sr'N!s<%Q3?!s^&!sN+^O2S3R!tH1!sT'2o!t41!u9$S!sL31h!sL&S3TO4O4S3U!t<'6O2S3V!uS7!sc&fE!sb+W!tC'mO2!sL3D!sL+X!t[+OO2S3Y!u/:q!u/1IO2S3Z!s|3B!s|+[!u-%\O4Q1i!wX=!s_'F!s_+]!t?'lO2S3^!tV4r!w53]!uS,!sQ2p!u%1JO2S3_!tH3C!tH+`!s{,Q2k!s|3!t&2n!t&1LO2S3a!sL4s!t'+b!sQ+NO2S3c!s}91g!sW+d!sU&HO2S3e!u+3A!sN+fO4!w1%gO4S3h!#C7&!}54!}A8!s;-!}1;S3i!s3/jO2S3k!#D33S3lQ2AQ1>Q1HO1S3m!tv$HQ3FO2S3n!#9`$3mg01@YS3oQ1kQ2!{K$nO3d!#Y'$Q1vO2S3p!#Y%'A[S3qQ3FO1Q1v!sM'>Q1pg01B[S3rQ1BO2S3sO1S3tQ3OQ3sQ1uQ!s?$Q!~w$O4O2S3u!tM&tg01CGS3v!s{%3u!#Z$$D8g01ELS3w!#B^%!wa0!}0+:O2Q!{6+gO4f?Q!#;g&g01FTS3xQ3HQ1<Q3KO3O3S3y!#GR42Q!t4,hf?Q!sJ?3lO2g01G?S3z!y3$=Q!tq9!s+5fQ3e!z]&c!yz4!#:j&T!#:j-!|d3_O2S3{!zd:!#Al,[!#Al0|!{}+aQ!#4j&}!sy&0O2S3~!sy1!~L+aO2Q3W!tM+PO2S40!tM@!#B=,SfR!#Bd%41!tO+_Q!~0%S42!#43D!#87$S43!t2/f`O2S44O2S45Q!}x%R!ta@ffgO1O2S46!tT+SQ3X!tT%7!sR1\f\!#FF&48O2S49!ti:!uj3fR!s[%:!~a'4;Q!#:54!u7%UO2S4<!sO+=O4Q!#8/+dQ3ZQ3[O4S4>!tq%?O4f@Q3yf?Q1ifX!zR/i2E1tpB012EQ3:Q36f0O5g01HQS4@!su$!zY8}Q3VQ42O4S4AQ1iQ4?O4S4Bf@f0!t36!t-$4Q3yQ3kg01IcS4CQ2gQ3jQ3HQ3K!#j\%3jO2O5O4O5Q1l!#=i$e]!sY%g1g01LlS4DQ14Q15Q3AO1O1S4EQ3@Q4E!#BZ0!#BK-!$%x1S4FO1S4GQ3EQ4EQ4GO2O3S4HO!$'k$S!xV%IO2Q!#FZ%=f0!#6xP2dO1S4JO1!s$9S4KO2S4LO3i2F1b!v9$FS4M!ui%!}:,4I!v-%2Q4M!#Ir%4L!#IP'4LQ4LO3e!sV/g01MTS4NQ1<Q3k!~[%g01gQQ3jQ4IO2O6!#50%3kQ3xQ1G!#UW$hmQ1G!vb$4!uw$S4OQ4HQ1[Q4OQ2I!wZ$3O3S4Pg01iUQ3kQ4H!st$!tZ&PQ4LQ1=eO3Q!#JGH!#O^0_!|>+Qfbfa!$3c$!{O&cO2S4RQ2lf0!$3s0!|H0U!se%S!#4p/^!#4p/4T!~',j!xS%U!#3x5VfU!#3x&V!#J?/W!sM1!#O^2S4WQ33fHQ2bQ1h!#T_&OOfCQ3>fBQ1if[!#L5E4Bf@Q3k!|Q2Q!#J}5!#JY<4F!z'/X!z>5YQ!#J#$4Y!{b%Zg01ji!#I|+3AO1S4[!#J#+!sk$2O3!xe$S4\!#Hh$!~i&!~^%!s2&7Q!#5E14;!#4f%4LO2S4]Q!#4Z&!#4I$O4!$6\&Q!#al/DQ3iO1S4^!u-+2S4_!#3`3Q2AQ!#?y'4ZO2S4`!#?y&Q!#?t$3kO2Q4`O3dQ!#?i&Q3qQ4Z!#?d-!#?L4!u[$O4O2S4a!#?L&Q3v!s^%4a!su$!#=SR[Q3Z!#94%Y!#8V9a!$94%!#=S9`O2S4b!#9@?!{a$\!{a1c!#:T'Q!#=S%Q!#K11!#;f'2uO2Q3]!t@+QO2S4d!t@@!{}-TfS!|L'e!#;p3O4S4f!#=FB!#@l$S4g!#;5/aO2S4hO2!yT&!#@M@ffh!yF%i!#@B-W!tO%j!#=C2]!#4''kO2S4l!tf:!#=C3S!s[%m!#<r'nQ!#A:+!sW+_!sE+oO4Q!#A/+d!#@U&S4p!{n&AQ4_f@Q1ifY!#<%3E!#6b$f0!#;`,K4S4qQ4LQ4DQ4OQ3@Q4O!#:A0!s%%Q!~Y/rO1S4sQ3EQ4OQ4s!~^%tO2S4u!#;8@!#3o6!t/%!#;0<O2S4v!#5A%FS4w!#;$3KQ4u!#;$$w!#;$&v!#;$+vQ4v!#;$0NQ1<!#;K$!s^%g01N>S4x!sp+6g01OXg01P@S4yQ4LQ3x!v5$<Q4t!#:b$zg01Pl!vV$O!s;%!#:e'zQ4v!#:e]`!y`+{fcfbfTfSfR!{#&dO2S4|Q44f0!$G\0!yj0V!se%}!~&0_!~&1!#cb'ffk!w%$50!}?6WfV!}?&51!#:e/X!sM1!#cE32bfIQ2vQ1h!#^q&OOfDQ3>fCQ1if\!#P$,52!#:e;!#3[%!~L-4jQ!|j24nQ4]Q!{~'!{m?!#;E3!#Bc=!zl=4r!{o-53!zk3S54!s955!#;p%55!|8$56g01RAQ4y!#;s%!#;k-!sf$!#^l&!sA23!#<-&tO4S57!#<-0!vDC!#<-%vO2S58!vO7!}b3DQ!#;~/59!#3]3!#;~/56O2S5:!#;~14_O2Q5:!#;~256!#;~@!uS$O4O2S5;!#;~-!s^$5;!#;~W`Q3_!#7o$!#6?+!#;~3V!#;~-S5<!#<%2aO2S5!#7~930!#8x'c!#;g:!#:/&2xO2Q43!s~+RO2S5>!s~:2!#9x3O4S5?!#;KB!#>d$S5@!tB'}O2!xg&!#>;931!#=y-]!t6%A!se'|O2S5B!t;:!sI%~!#:G&5C!#:f533!sE+DO4Q!#>O+d!#=u&S5E!zN&BQ59!#k~4!#:f'zQ4v!#:f+Q4qQ36!#:a/2I!#:=%2I!}'%FO2S5G!#:=,g01RmS5HQ1<f0g01SRS5I!#L9$T7O2S5JO3Q36!#9p&!#9m235Q5GO2!sw-Q!sr&Q!sm$!|^-!#Be&!su/g01T\S5KQ13f0O1Q13f1O1g01U:!st$3f2O1!$DR$!s6$BQ4Nf3f2O2!s/%!~h$S5L!$;o&!sI'2f1!sI%2f0!tA$!ss%3O1!sA$3!$`T%5MQ5L!sB&4O1!t$$!sB&g01UUf2!tJ%f0n20010!s#$12!s-%0i2G2b!wR%Gi2H2b!$8x$H!s+$2Q!uL3Q5MpB112G!s+$H!s+$2f0Q1<Q36g01V9Q36O1S5N!#Tp&5!#=V%B!#=D%36O2S5O!s4&5NO2O3dO4i2I1HpB212I!wI&36Q5N!#{s%!s4$!#?s,!x:-37Q5Nf0O6!sc'!xD'5O!xD'4x!xQ+!#RN'6!#>G+5FO3O3S5Pg01WG!z<$O!s;%6!x|/Q5PQ5JO3S5QQ3;!#>QYa!#}y&dfcfUfTf!#QX%feO2Q4hf0!$_'0!#>K/WO!#}v2`!#}v8lO!#}v8XfW!$$b5Y!sJ1!#>?4vfJQ1^Q1h!#v4&OOfEQ3>fDQ1if]!#Q{DS5!#_3&!#5@-5AQ!#4115CQ58Q!#3W&!#3F&S5S!#3I6!#Ra9!#Yp01;!#=M$T!#=`4U!#=`&U!}5%Vg01X]!#=B%!#3y$!#=B%T!#=]/1!#uk2!~r&3!yI$S5W!#=b%!u+$36!#5O3!#<X0VO2S5X!#<X159O2Q5X!#<X3V!#<XAW!#<X'Y!#<X/VO1Q5Y!#<XWXQ3S!#<X%d!#8R2!yX+W!#QX>bO2S5Z!#9[84T!#:C'Y!#<U95@Q3^Q4g!sv+SO2S5[!sv:V!#;;3!#g7D!#?0$S5\!sk'RO2!zC%!#>\:4U!#>\,43!uc,Q4QO!#sS?4S!s`'58!sB32b!#<A']O4Q!#?%+d!#>k-O4S5^fCf0!#\142S5_!#<C%5Q!#f6%!#4S%5R!zN:Q!$$6A5!s%X!sb%S!}%3`!}<3!sC/a!s95b!}Y'b!}Y%cQ!$$%'!}W0a!}W,!$#t$5`O1S5d!$#'%5d!se%eO2S5f!}U0!$+~4S5g!}X1cO2S5h!}X236O2Q5h!}X4c!}XBf!}X+i!}X0cO1Q5iO3dQ!#k%$!x7&4!#:L/!#sy$5eO3O3Q3>Q4CQ35Q3=!uZ$e!#<^&=!#jP$g01YI!xi'gg01ZWS5!#:F8!~eFW!zA$N!zU0!~e4X!~e?cO!#}R94!#E?&Q40!~b;\Q45Q5@!ss+T!ss;51!}P4!~_E!#57%!t]&|O2Q!}7%!#4c95!#J:+YQ4g!~\/{!~\B}!~\>v!vP,!#55+d!#4w-O4!#S~8Q!#S~4S5kQ36Q5!xV45^!#hN8!#@8$Q36Q!#k9/!#k/84SQ4TQ4UQ!#j0$!#i_WQ4v!zp$X!tH,!$=;/2}Q2xQ4v!$=212~Q30Q31Q!$<3$5<!$;e$!$;[1!~99O2!v|$!{c%5kO2eO4OBOBi2J3sfEpB212JOB!s-9Q!$?fM4kf`f_!#CP$Q4hQ2uf0!u</fGQ4mQ4cQ4iQ4e!#Bk/U!#Bk%2X!|S&4<fFQ1_Q1h!$NS&OOfAQ2t!#aP4!#Yr:2zO3ef1!#GJ$012I!s>&1IQ!$|@&Tg01[1f;Q2`f:!#Dl$!u_H8f_f^!#F/$Q44Q2af0!$;g0Q4:Q3|Q46Q4!#\e0T!#}m0!#EL4sfEQ4<Q1h!$|d&OOf@Q2t!#yC4!$@w<5g01\;fe!$VS?V!#HV$fRQ2KfP!z-&!$GL02yQ2w!$=L&!$QT$f<Q2`f;O1f1f:f8f7f6f0Oai2K3Hc!$L@$Ki2L2!s2&LOBQ1{!#Km-sQ!$x~EQ1~O7p,4GRET!s5&2O6Q2YQ12fa!vS$2O1O3g01]Z!s:$!#w+$!$[v<g01^8!tIDp,4h!s,$5gfuelfQg01_Kg01_hS5l!%1<&g01a9Q1UfMO2S5mO3O9fT!$Yb~!$Ybxb!vn'g01bP!%#F$3!yA;Q1\Q2]!z{%g01cgQ!v-,Q5mO3S5n!{#$5nOWf8O:ei2M2HA!xt$Mi2N3MST!s3$Ni2O3FDO!s3$Oi2P4ROOM!s4$Pi2Q3FR!s3%Qi2R2HW!s2$Ri2S2HB!s2$Si2T2HK!s2$Ti2U2cf!s2$Ui2V3PMc!s3$Vi2W2f!s2%Wi2X1F!s1$Xi2Y2t!~m%Yi2Z2t5!s2$Zi2[2t!$tl$[i2\2t!|k%\i2]3s9v!s3$]i2^2a7!s2$^i2_2a!so%_i2`2a!so%`i2a2a!so%ai2b2a!so%bi2c2a!}X%ci2d2a!#Vn$di2e2a!$rI$ei2f2t!sJ%fi2g2t!sJ%gi2h2t!sJ%hi2i2ra!s2$ii2j2d!|v%j!s+$Fi2k2dp!s2$ki2l4file!s4$li2m1r!s1$mi2n2Σ!s2$!$yv$1i2o1!$V~$oi2p3vsh!s3$pi2q1!v{%qi2r3sp!t_%ri2s4rsa!v5%si2t2t!tC%ti2u2g!s2%ui2v3us!s3%vi2w2lo!s2$wi2x3Σ!uG%xi2y3m0!s3%yi2z4s0s!$0U$zi2{1!x1%{i2|2f!tq%|i2}1k!s1$}g01dD!},@!~46!}C~!}CP!$f-%!}K0Q1UOLeo").
Qed.

End CaseZ.
