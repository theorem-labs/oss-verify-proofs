(* SPDX-License-Identifier: MIT *)
                                                  
(* reloc_lits: moved to the unpatched link (gzA2gzB-a2) *)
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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit R_cache_defs R_isPoisoned.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB WalkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import HarnessB HarnessProP HarnessDefsP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_HarnessCaseZ () := KReplay.lz_vm "#$3\I47Corelib4Init9Datatypes3nat00!sE<4list00I99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2Gz;GzContracts5gz_fn00I45stdpp9bitvector;definitions2bv00K!tt+7Numbers7BinNums1N02!sD=8positive!sKI3!v+<6option00C!v-n1B8RT_iface3rtsI!u[=Z!wOt6GzDefs4gzst00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!vgG1I!sw:?!s<25State5Model00!s\K3Run6config!{$45Peano2le!yL/!{a72!sEA1!s~3Logic2eq00C56Stdlib6ZArith6BinInt1Z6modulo!zl>Z02!yXo4GzBH<HarnessDefsP7hworldAC!u413Nat3subK!~MA!tkp3Lib2FP4frm0!uk~fsP6croomP!}Rz9fdfs!s;$!v<s5RzCPS:mat_stable!u8z4ASTA!|kK>!~R$!sE+=machine_state!#5Wp3Lib6M!~a$2MS!v|tFrame3mkRC!#9X?7Z_to_bv!~5<3subC!#6}xzlen!tF=add!#3r<shiftr!sF=of_nat!}/~fsP4JT_P!t1~fsP3jtPK!#=,B!#4fo6Common8PropExec7seg_rom!{`tImageA5bsegsC!#9d68eq_ind_r!tIpGzA6ImplMA6i!s,$I!}/sNodes4nod!#36rGzB<!#Dp,B4obsF!#FA<prod!#Fa>bool!tpq2Gz5GzOps4gre!}3qSpec5Monad1MK!uiA1K!uiA!#?j~fsP8at_joinA!uvz4mretC4!#5O%9micromega;ZifyClasses;rew_iff_re!#8#<2lt!#C2?1C!#4#;length!tSB5mkrel!~99!tj%flK!#E=:1!t'Eapp!uR34Znat5Nat2Z8inj_succ!soB7!vI&!vE>e!t5>6inj_!sH@9is_nonneg!tX69SatDivModCZ_mod!sP&!s,&!#F-A1I!sw5:ZM!u\,!tY$!z8$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#4`<uni!t\?4kin!~]$!t|D4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE!#NT<!ur%!t8J5!t8E3!wK<8B!uq&C!yt@CZ!sT$Checker_sound!#6wA1!sxA=!sx0C!zP<4find!#4J;3app!#Oe6add!~hB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!~p+5!}<$8PeanoNa!t[,!#38<7inj_add!}i@3!xyI!z}F4!uE+5Lists4List:!#81$_!vl5!#7J$6!#B{$!#@nr5WalkB>!#Bx$_ret_evtC!#XgM9cfg_model!#Wh9x0!#T=~fsP:loopP_join!v<y8asta_p!t,rLib4Exec3!w7$!#P@>6bv_add!tLs8StepFast;sf_evt_stepK!#dLC1!t{AD!#R=%_obligation_1K!#a#?5Instr5instr03K!#aSG4tree02!sSO1!#O>C1C!#W[X:fetch_word!shZ8is_ecallI!vHM!#duBDecodeC:d!s-$_any!yX|:sf_transMRK!uwY>!#[>&result!wQ=!xH2sext!uM|8sf_congT!t0~!t0%1!t0|7sf_btg!vCp!#WY3v_auipc!#\+Al!#3@@9bv_signed!sNA;bv_un!sP&!#78r!vU$!t+'_!#4z&add_r!u4Econca!w0~ec7b!w0%!#6OM!#]C~c6!v:$i!wMxD!wM7!~uA3Sem5alu64!v?Haluop01!v?~c8alu!vA$!wxN8!#>MEnd!sKEnot!vME2w1!#xX=N!#uG4Logic3and00!tQA5bv_eq!y1s!#l/%6ret_pc!x%~c9b_addsext!x&N4!#DRw8evt_done!#Z]9x!{'q!#Fy+3pinC:!t$m!#I4/CaseZ5!s+$:leaf!#`T%!#M359app_nil!#hisM9M!t[&P8run_op_p!#RH<fst!#i3oGzH:Gzio!#C0$3gop!#i7s!t//;dec_op_bod!#D9o!#ei5calls_of!vj=s!#R&p!#O}5case_stmtA".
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
(** The client's own memory, any part of it (plain GzH/HarnessPro's [L_csub]). *)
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
  intros k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp b d' ra t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v
    t3 t4 t5 t6 F fc PMc cf HK HB HW FRM ROOM FDO MST HA.
  cbn [dec_op_body fst snd run_op_p run_op calls_of]. rewrite app_nil_r. rewrite GRET.
  change (wz (jtP 23)) with (wz 0x86d38) in HA. assert (ZPOS : 0 < zlen ([b] ++ d')) by (unfold zlen; cbn [app length]; lia).
  replace (dp + zlen (b :: d') - zlen d') with (dp + zlen [b])
    by (change (b :: d') with ([b] ++ d'); unfold zlen; rewrite length_app; lia).
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc (cfg_model cf)); [exact MST| exact (asta_pin RT Σ PMc _ cf HA)| |].
  2: { intros c' Hc'. apply (leaf_joinA k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp [b] d'
                              t0 t1 t2 a1 a2 (wz 2147450880) a4 a5 a6 a7 (wz (zlen (b :: d'))) s6v (wz dp) s10v s11v t3 t4 t5 t6 F fc PMc
                              (cfg_model cf) c' HK ZPOS HW FRM ROOM Hc'). }
  intros ms <-. unfold loopP_join.
  do 4 zstep. apply evt_done. cbv beta. do 2 eexists. change (zlen [b]) with 1. reflexivity.
Qed.

(** Case 24, get_crc_table(): jal 0x89574 (auipc, addi, ret), then the join. *)
Lemma case24A : case_stmtA 24.
Proof.
  ltac2:(KReplay.run1z (kr_t_HarnessCaseZ ()) [] "#%M;p%1p%2p%3p%4p%5p%6p'2p'3g0000S10g000OS11g000oS12O1p,2Clp,2Stg002RS13g0035S14g003SS15Q!s%1g0048S16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=g004]S1>Q13Q14Q18!s\%?O1pB1!ta$@g005?S1Ap,2RTO1g006ZS1BQ1BQ1=!s%$1Q1=O1Q!s:&1Q!se$,2StQ1@Q!s_+Q1>g0078p,3ptrp,2DSp,2ISO3O1S1C!se'!sh%BO1!t+'!s%Qg008UQ!v;$9AS1D!v2$!v&&EO1S1FQ1=O2!uf'!v-$GO1S1Hg009fp-0!uo%g00:\S1Ig00;QS1Jf[g00;kS1Kg00<JS1LO1O2g00<iS1MQ1Bg00=CS1NfHg00=cS1O!tI$D!s+'!tR&PO1S1Q!s2%RO2Q!sM&5Q!s@%SO1S1TO1S1UO3g00>A!vg$!vR3!y'&4addrp,3zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&7dblocksp,7i!s0'3envp,5framep,6clientp,7cl_livep,9cl_!sD$s!s<%push!xF$p,5cr_ofp,4hpotg00?gQ1KQ1LO1f]O2f\f[fZfYfXfWfVfTfSfRfQfPfOfNfMfLfKfJg00@>S1VQ1BfIfHO3O[g00@^f5!z,$B6!uu3f_fNO5g00C[f6!sJ$E<f7!s/$F]S1W!th$fRf8Q1Mg00H9S1Xg00I@S1Yg00JZS1ZfLg00L4S1[Q1<g00LZS1\fW!wW-TO1!wn%]O2O2!u;$KfJfIQ!sY$f[O2S1^!s3&WO2S1_fHfGfF!s9%!so-!s%JD!s%O6!tk'`!s/%!s$/S1a!s;5!s$7S1bO2S1cfEfDfCfBQ!v''M7S1dQ1BfMO2O2!s=+NRS1eg00NoS1ffV!uY$!{A,gO2Q1b!sW0OOS1hfbO1!s:'Q!s}$Q!xZ%NfMO3!vz$A!sX,oO2S1i!sT'efO!t4$6O1!t#,fOO2f@f?f>f=f<f;OOf:!sg+QRQ1UO1O2f9g00S4S1jQ1=O1S1kfSg00SVS1lg00U:S1mO1O7O2f7!yc$VWS1nQ11Q12O1fb!s0'g00W5S1oQ1mg00XSS1pp,5nstepg00Z0S1q!#7E&[RS1rQ1Cg00\2S1sO2S1tg00\RS1ug00]lS1v!sS$O1!~154gopsQ!sW$_ES1wQ1CQ1s!u'$_eS1xO4O7fVg00`ES1y!~v~!~vvfdf0fbfaf`f_f^f]!~u/Q1\Q1efQ!y20PfO!y2%!s<%fOO2S1zO2S1{fOOWf9O:i201lpB0120Q1nQ!vx&Q1tO2S1|g00alS1}!s;'Q!vo+RQ1xO4S1~O3Q1|Q!xH$Q!xC,Q!x>&Q1tf0fVQ!w1~!w1{c!w1=!v\-11m!v\$1g00cHS20g00d3S!s6$dOS22Q1hQ1Kg00dmS23!}h$O2S24O1S25O1S26O2Q21Q22Q1eQ1hQ!sA%7!}h,S28O2g00eMS29!#=u%21Q1Bf0i221x!tN$!sj$!sB$g00f2S2:Q21f1f0O2O1i231y!sM$3!sS'2Q22g00fPS2;!sw$2O2Q26Q28g00fjS2<Q10!#?5,h!s%$Bf0!sg&!s1/0Q!sj%1hf0O1O2!s>%S2=Q25Q28Q!sr&!su+K!su+Q1ef0!u`,!s_%g00gOQ24Q27!t#&27O2O<O<O<g00h3S2>Q1Jfc!#;i&!v<$hZS2?Q1hfcO1!vZ/@Q29!tJ'J!v~$?g00i6S2Afc!sV'!u6+c!#6d$!s~%!sm'!sE'!s{,BO<f7O4Q2@g00iXS2CfdO1Q2?!x5$hfd!sm$2CQ!x`%PO2S2D!sG-Q2DO1S2E!u0$j=S2FfRQ1RO2!sH%f!s0+!s;$S2G!s4'NfT!s9$O2!#B@$!s+%!xd%jnS2Hg00kNS2IO1Q11Q2IO1g00l:S2JQ1Bf!vI%lXS2KQ1B!sB$m6g00mZS2L!s8'nES2Mg00ndS2NQ2Ng00oDS2Og00odS2PQ!sQ&Q2MQ!sG$Q2Og010HS2Q!tX$113S2R!yl'S2Sg011Vg012=S2T!vi$6O2S2UO4g012`S2VO7Q1jQ2NO1Q!t/9Q!t&$Q!sr$3@g013gS2W!s9$UQ!t;%!#;%+3O4Q2VO7O8g014J!sv,OO2S2Xg014lf0f2!xG$sg015^S2YO2Q1M!s6%6>f0f!{x$YO3dg016j!uE%f1O3O4S2Zi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!{H$7!sr$!xW$0!~[-f!zv-!xN-127f0!yJ$!yb$SO2O1f2O2i287__arith!t2$8i296__sat8!s6$9i2:5cstr0!s5$:i2;4cstr!s4$;i2<3HK!sA%<O4!tS'!t4&g017IS2[Q!#9A'OQ2H!vc$O3fNO3S2\O2O1O2e!s`'d!uK$\O!x`$]eQ2]Q1nQ10g017f!s|%!#:4&!sq,S2^O2S2_!uR&!we$`O2S2a!}i$M!#3%%R!tg+!si&Q!si/b!tX%!#;H%R!#45'Q2EO2O3i2=1n!w>$=Q2!s{-Q!s{$_O1S2cO2S2d!#<1+hQ2aO1S2eO2S2f!s6$`O1S2gO2S2hO3!sk&!sY/eQ2cQ!sG%iO2S2j!s3&kO3Q!#7\'!s]$O1!#6;/!s9+!sx$:!s7%f1f0O3O1!#7Z0d!s%$!#5h$dO2Q2hQ2kg018=S2l!t1'!s%/\!#7X:!s1-\!tI';!xf%8cS2m!s:%g019FS2nQ1\!#9@%4!#7J%1!vn'fQ2jQ!tK9e!tKFe!tK/Q!tF'Q2n!{u$!tA7fQfQ!sU%fQO2Q2eQ2iQ!#:KM2=Q2a!sZ$l!#:3&!s`,g019j!se'hQ1eg01:JQ2_!xK$!tr%cO2Q2`Q2g!s7'!xU$oOBO<OB!s=$gQ!s5%Q!#:E$d!#:E+Q!#:@$d!#:@0p!#:@4Q2Afd!sQ'!#:;'d!#:;8BO<f8O4Q2pQ2Cfe!#9~-e!#9~0QO2S2q!#9~/q!sH0!|m&S!|m/rO2S2s!s[0s!s[%F!#:'%!#4z%TO2Q!#:H-V!#:H8!xR'HQ!#:D01:!xm$!#:G$2O2f1!s2&3O2O4Q!#:P%!#8mA!#8`'!#9]$5!w'+tO3g01;Kg01<2!sQ1!s/%t!sZ'D!sZ+uO3O3Q!s,$!#9F$Q2XQ2Z!#8A$!#85$!#8+$!yr$7i2>4__x!zm%>i2?4__x!}s%?!un,!#4-'0f!#4c+0!{V%2O2O2!s+$3!#8G$!s+$>!s+$?!#8S-UO2O1!#5k2V!w|/vO2O1fWO3!#8j$!#8`&@5cstr1!s5$@!#8f$!#8^$!#8W+!sx$!#8I$2^fOO3S2wO2g01<U!s:,O6!#6G/!#8K$^!#8K$x!#KR12w!#KI$zO2O3e!#6:&xQ1{!wZ$=4S2y!sq&R!sY'b!sq%z!s>$!#Jz<Q!#Ka6UQ1xO4O3fX!#K=~!#K=xffe!#KA;0fQOWf;O:i2A1z!yn$Ag01=P!sp&2AF!vA'!v35T!v3$fW!v1~!v1z!v/=XQ2zfPOWfUf;g01?5S2{f:O1!yy$XQ1YQ1ZfO!#XT&\fZQ!#\t%]f\!#^w$!#XY%^O2S2|!s3&ZO2S2}!#]<&c!#\}$fE!#Yq-!#IG$~!#Z-+eQ1ffYQ!#Z\3!#7&+!#ZW4QfPO3O2S30O2fDQ!#ZM-R!#ZM5RO2fCfBfA!#ZS$OOf=!sW'O!#^;,!s+5!s559O1S31O1S32!#]e533!s3/4O2S35f<Q1kfVQ1lQ!#[6&S36Q1Xg01?kS37!#ga%!s/+!wH$f2!wJ&1!wJ,]!wJ&S38!x>$QfP!wi'faO2S39!s3&]O2S3:f0!wm%c!wV%fH!wM0S!sp%;!wM0\!wM/S3<!wP,hO1O2S3=!wS6TfS!#Xx$S3>fG!wS0U!sO1!#6c+O2!we-UO2S3?fF!#a<&fAOOf@!sC%g01@EO2S3@f?Q1kfY!vf-3i2B3a0'!~,$BO2i2C3ra!s5%CO2i2D2ms!s4$Df:f3g01An!#ep$Uf;Q36f:f2O6!{U$!{[-P!w7,[!{['^f]!#gV$!u$&_O2S3AQ1^!#gf$Q1cfI!#eR0d!#>r%!{N2Z!{N9f!{N:RfQ!#c#%E!vv0S!{K6SO2!v]'f@f?OOf>Q35f=Q1kfW!vT,f0O3Q2y!uf,Q!uf,\!uf'_f^!#j@$!t&&`O2S3!#et%f\O2!#jW$Q1c!yo%fG!um0R!um4[!um9g!um:SfR!yh'CfF!up0T!up6TO2S3D!yT,f@OOf?Q35f>Q1kfX!us,S3E!}/%CMS3FQ1mQ1XQ!}8N`!}8+Gfcfb!#md$!tT&dO2S3HQ3Bf0!}N%c!#mw&!v;0V!sf%I!v>0_!}-1J!vA,k!}-%K!vD6WfV!vD'LfJ!vD0X!sO1!}-:XO2S3M!zx'fEfDOOS3NfCQ3@fBQ1kf\!||/!|u'!|n'!|h&0!s@&DQ2;!v[$!tS%!#n;-DQ!#5o0OO2S3PO!#O$$=Q3PQ3PO3eS3Q!s8%g01DfS3RQ1<Q35!sx-7O1S3SO2O3S3TQ3PQ1=eS3UO3g01EKS3V!xAG!uX$!tt8!s+3!s5-!#8=6!uI/WO2S3X!vTLQ1ZfRQ!#7n/39Q3:!#<I&!#7Z+3;Q3<Q3=Q!#6[6!{q,S3YQ!#6B535!#651g01G0S3ZQ1G!se$!#r1-5!s215!v:4!s;A`!v@?!s$'S3[!s95\g01GSS3]Q1GQ3\!xN%^g01HFS3_Q3ZQ1F!#Nr'3]!s4&!sp$2O3!sF$4!t]'EO1S3`O1S3aO1S3b!xR1!u/+!u_-!sT%c!t|9dQ3]Q3bQ3d!td%eO2S3fQ3SQ1Yg01I2S3g!z#$!s+?g01I_!#rc$3hg01JLS3iQ1=fAO2Q3hO4Q!s5%JO2S3j!s8/!|8$k!sr'h!s<%Q1i!s^&S3l!sQ+`O2S3m!tK1!sW'3<!t71MO2S3n!sL2fE!s|+oO4O4S3p!se'PO2S3q!uU7!sb'H!sb+r!s[':O2!tV4?!sM&!tX+QO2S3s!u+:>!u+0Q1cO2S3t!tI3C!tI+u!u,%vO4Q1k!wY=!s_'I!s_+w!t@'9O2S3x!tW4Y!u,3_!uR,!sQ2=!w01LO2S3y!tH3D!tH+z!s{,Q38!s|3!t&2;!t&1NO2S3{!t&3F!t&+|!sP+!x-$}!u|9G!sV+~!s8&KO2S40!sN3B!sN'41O4!w/$42O4S43!#C1&!#Gs6!#6F31!#6[18!},7!}1$44!s3/5O2S46!#D23S4!#oN$>Q1HO1S48!t{$HQ3^O2S49!#9Y$48g01JnS4:Q1mQ35O2Q49O3!#aF$sQ1xO2S4;Q1!#i7%L0S4<Q3^O1Q1x!sM'>Q1rg01M0S4=Q1BO2S4>O1S4?Q3iQ4>Q1wQ!s?$Q!~{$O4O2S4@!tM&?g01M\S4A!s{%4@!#j6$NMg01P1S4B!#Bk%!we0!}2+TO2Q!{9'42O4f@Q!#;`&g01Q9S4CQ3b!s7$eO3O3S4D!#GQ42Q!t4+!ww$!sJ?47O2g01QdS4EQ!#<+$!tq9!s+441Q40!z`&}Q!#4J,aO2S4F!{<9!#A>-]!#A>/4!zY'Q3{Q3|!z2%H!sy&0O2S4I!sy1!}}'2|!#4%4!#A%$VO2S4J!~+3RO2S4K!tm@!#B,,UfT!#BV%4L!to+tQ!~%%S4M!#4+D!#81$S4N!tj0bO2S4OO2S4P!vB;!$-q%!#>2%!u=-m!u3@hfiO1O2S4Q!t~+nQ!#83%4R!sR1\f^!#Fc&4SO2S4T!u;:!v<3fT!s[%U!#3-'VQ3kQ3~O4Q!#80+rQ3yQ3uO4S4W!tN%XO4fAQ4Df@Q1kfZ!zO/i2E1tpB012EQ3TQ3Pf0O5g01SFS4YQ!zV;4HQ3qQ4MO4S4Z!|D$XO4S4[fAf0!t36!t-$3Q4DQ46g01ThS4\Q34Q45Q3bQ3e!#gj%45O2O5O4O5Q1n!#=j$VI!sY%Wmg01XMS4]Q14Q3cO1S4^Q3ZQ4^!#E83!#5R'!$581S4_O1S4`Q3]Q4^Q4`O2O3S4aO!$<P$S!x-%bO2Q!#FK%=f0!#6uP3!t4$!#@u7!tO%dO2S4eO3i2F1b!v4$FS4f!ud%!}\,4b!v%%2Q4f!#Ih%4e!#IA'4eQ4eO3e!sV/g01Y5S4gQ1<Q46!zw%g01Y_Q45Q4bO2O6!#5$%46Q4CQ1G!#UN$[KQ1G!vb$4!uw$S4hQ4aQ1[Q4hQ22!wU$3O3S4ig01\3!sd$a!st$!tZ&iQ4eQ1=eO3Q!#J8H!#OS0a!{n+jfdfcfUfTfS!}b&eO2S4kQ39f0fQfPQ1c!$>N&!{y0W!sf%l!#5;/`!#5;0m!}\,l!xT%n!#3{5XfW!#3{&ofK!#I~/Y!sO1!#OS2S4p!u'&YO2S4q!#Ta&fFfEOOfDQ3XfCQ1kf]!#K}E4[fAQ46!|U2Q!#Jn5!#J>1!s8-4_!z4/r!zG5sQ!#J$$4s!{k%tg01]W!#I}+3`O1S4u!#J$+!sk$2O3!xn$S4v!#Hm$!~m'Z!#75+4RQ!#4~14V!#4x%4!xA$w!#4^'!#4M$O4!$=q&!~$344O1S4x!u-+2S4y!#3d3Q2;Q!#?z'4tO2S4z!#?z&Q!#?u$46O2Q4zO3dQ!#?j&Q4<Q4t!#?e-!#?M4!u[$!#?M${!#?M&Q4A!s^%4{!su$!#=TQ3uQ3y!#8m%s!#=T-bO2S4|!#8O?!{?$^!{?1}!#9c'!#8T$O4Q!#Jb1!#;G'3A!#=G5_!#==2SO2S4~!tV@!{o-VfU!|@&50!#==-o!#F<%51!#==A!#@Y%S52!#==/cO2S53!#?G9Q1e!$HQ%!#=:3!#A6Ahfj!y\$54!#A'455!#=:2_!#4J&56O2S57!u89!#=:4U!s[%8!#=:&59Q4IQ3rO4Q!#A7+wQ3nQ3zO4S5:!{k&BQ4yfAQ1kf[!#<&3E!#6h$f0!#;a,^CS5;Q4eQ4]Q4hQ3ZQ4h!#:G0!#J/1Q!~e45<O1S5=Q3!sh$5=!~j$5>O2S5?!#;M@!#<^1!#4%-!#;E;O2S5@!#5M%FS5A!#;=3dQ5?!x=$5A!#;=%5@!#;='5@Q5@!#;=0!#;5$eO2!s^&g01_fS5B!sp+6g01aPg01b8S5C!vJ$C!vD$<Q5>O3O3S5Dg01bd!sA$h!s;%!#:z&5DQ5@!#:z]b!yV+EfefdfVfUfT!{G&fO2S5FQ4Of0fRfQQ1c!$RL&!ya0X!sf%G!~a0a!~a05!#n1'hfm!w&%I!}`6YfX!}`'JfL!#:z/Z!sO1!#cO3!#ss&!#:o$OOfEQ3XfDQ1kf^!#P4,5K!#:p;!{Z%!~k/55Q!|_259Q4w!|4+!{{?!#;P3!#;D-!#;P3!zk3!s+'5<!{n/L!zj3S5M!s95N!#;{%5N!|7%Og01dIQ5C!#;~%!#;v-!sf$!#^x&!sA2L!sA&5>O4S5P!#<9/!vDD!#3w$5@O2S5Q!vO7!}a3DQ!#<1/5R!#3k3!#<1/5OO2S5S!#<12yO2Q5S!#<125O!#<1@!uS$O4O2S5T!#<1-!s^$5T!#<1WzQ3n!#7d$4K!#<1-cO2S5U!#7F83!#QF&Q3}!vR$!#;o4!#9y'3B!#9o43M!#;o2TO2S5V!t<:!#Qj/|!#;S&W!#QjB!#>X$S5X!sn'H!#;I=X!#;I-S5!#^},!#?-:3K!#>l3S5Z!sC'GO2S5[!th:!sI%!#`['5\Q4IQ3wO4Q!#>k'4NQ3{Q3oO4S5]!zK&CQ5R!#kv4!#:q&5DQ5@!#:q+Q5;Q3P!#:l/22!#:9%22!}$%^O2S5_!#:9,g01e5S5`Q1<f0g01eZS5a!#LJ$f?O2S5bO3Q3P!#9l&!#9i23OQ5_O2!sw-Q!sr&Q!sm$!|[-!#?S&!su/g01fdS5cQ13f0O1Q13f1O1g01g!$5_$3f2O!$Q\$!$B2&4gf3f2O2!s/%!~e$S5d!$93&!sI'2f1!sI%2f0!tA$!ss%3O1!sA$3!$k>%5eQ5d!sB&4O1!t$$!sB&g01g]f2!tJ%f0n20010!s#$12!s-%0i2G2b!wR%Gi2H2b!$?i$H!s+$=Q!uL3Q5epB112G!s+$H!s+$=f0Q1<Q3Pg01hAQ3PO1S5!#Qi$BQ3O!#=R%B!#=@%3PO2S5g!s4&5fO2O3dO4i2I1HpB212I!wI&3PQ5f!#|1%!s4$!#?o,!x:-3QQ5ff0O6!sc'!xD'5g!xD'5B!xQ+!#R_&3P!#>C,^!#>C$hg01i_!sA$h!s;%6!x|/Q5hQ5bO3S5iQ3U!#>MYc!#~7&ffefWfVfU!#>J%gO2Q53f0!#{-$c!$io&!#>G/YO!#~,2b!#~,8nO!#~,8ZfY!$$t%M!#>;/[!sL1!#zd4!$&]%!#>=$OOfFQ3XfEQ1kf_!#R&DS5j!#6\&!#5S,5ZQ!#3o15\Q5Q!#3V'!#3E&S5k!#3H6!#Rh95!s21;!#=I$l!#=\4m!#=\&m!}4%ng01kE!#=>%!#3x$!#=>%l!#=Y/1!#us2!$T<&!yH$S5o!#=^%!u+$3P!#5N3!#<T0nO2S5p!#<T15RO2Q5p!#<T3n!#<TAo!#<T'q!#<T/nO1Q5q!#<TWoQ3{!#<T%~!#<T-dO2S5r!#8o84m!#9W's!x<$!#<T5XQ!#rZ44q!#<L2UO2S5!#ta94o!#<L-~!yB%!#<IB!#>p$S5t!sk'k!#<I=Y!#Pl8!#?C:4n!#?C5!s@%jO!#st?4l!s`'5QQ4NO4Q!#?9'52Q3k!#>{'O4S5ufDf0!#\542S5v!#<?&i!#f>%!#4O%5j!zK:Q!$$'A5!s%I!sP-3!$sTES5w!s95x!}D'x!}D%yQ!$#t'!}B0w!}B,!$#W5!#RH17!tM9z!$#O%5z!t:%{O2S5|!}m0!$,54S5}!}p1yO2S5~!}p23PO2Q5~!}p4y!}pB|!}p'60!}p0yO1Q60!su$Y!x}$!xR%3!#:c/!#tA$5{O3O3Q3XQ4\Q3OQ3W!uZ${!#<u&W!#js$g01l1!y+'}g01mOS6!%%w&!#:]0!~}F|!z\$h!zp&!~},eO!#}K95!$$L&Q4K!{Q$!~z6tQ!#qM42}!~z3V!t1<J!~w/r!~wI!#5;%!sh&F!~t>Z!~t:!#5c95I!#5c5!s@%E!~tA5G!~t-52O4Q!#5a'5XQ3}!#5K'O4!#T:8Q!#T:4S62Q3PQ!x_+!xV+5u!#hm8!#@O$!z#$!#ka-!#kW94lQ4mQ4nQ!#jX&4pQ!#i}PQ5@!zo$X!tG,!$=W/3HQ3BQ5@!$=N23IQ3JQ3KQ!$<O&5YQ!$;w2!~79O2!wZ%!{a$62O2eO4OBOBi2J3sfEpB212JOB!s-9Q!$@%M56fbfa!%-S$Q53Q3Af0!#Ch$c!%-\&Q58Q4}Q54Q50fI!#C$/W!#C$%2v!#Bq&_!uR,fCOOfBQ3@!#ao4!#Z';EO3!$b[$!$Zv$I!s>&1IQ!%/;&Vg01mif<Q2{f;!#E#$!u^G4Sfaf`!%11$Q4OQ2|f0!#]i$c!#Ds&Q4UQ4GQ4QQ4LfH!u^0V!#~?0!#E`34J!uk,fBOOfAQ3@!#yb4!$A9<5g01oCfg!$W'?!%3H$UfTQ2rfR!#_{%!$Gn13CfFQ!$FK0!%,>$Q2{f<O1f1f;f3f9f8f7f0Odi2K3Hc!$Lb$Ki2L2!s2&LOB!$lC'30O2Q2~O2!#L>+i2M4ZPOS!s4$MQ1uQ!%+FEQ1~O7p,4GRET!s5&2O6Q2[Q12fb!vs$2O1O3g0212!s:$!#wt$!$\r<g021P!tIDp,4h!s,$5gfuelfRg0233g023PS63!%<]&g0251Q1UfNO2S64O3O9fU!$ZQ~!$ZQxc!vn'g026X!%2i$3!yc;!xQ&P!{E0OfN!{?%!s<%g028?Q!vF,Q64O3S6!#~B$65OWf8O:ei2N2HA!yQ$Ni2O3MST!s3$Oi2P3FDO!s3$Pi2Q4ROOM!s4$Qi2R3FR!s3%Ri2S2HW!s2$Si2T2HB!s2$Ti2U2HK!s2$Ui2V2cf!s2$Vi2W3PMc!s3$Wi2X2f!s2%Xi2Y1F!s1$Yi2Z2t!#3P$Zi2[2t5!s2$[i2\2t4!s2$\i2]2t!}O%]i2^4s11!#@]$^i2_4s10!s4%_i2`3s6!s3%`i2a2a7!s2$ai2b2a!t3%bi2c2a!t3%ci2d2a!t3%di2e2a!~L%ei2f2a!#Wu$fi2g2a!$p,$gi2h2t!sJ%hi2i2t!sJ%ii2j2t!sJ%ji2k2ra!s2$ki2l2d!}c%!%2c$Fi2m2dp!s2$mi2n4file!s4$ni2o1r!s1$oi2p2Σ!s2$!sQ%1i2q1!$X5$qi2r3vsh!s3$ri2s1!w3%si2t3sp!t_%ti2u4rsa!v%%ui2v2t!sp%vi2w2g!s2%wi2x3us!s3%xi2y2lo!s2$yi2z3Σ!uG%zi2{3m0!s3%{i2|4s0s!$1h$|i2}1!xA%}i2~2f!tq%~i301kpB0130g028\!}U@!~\6!}k~!}kP!$gR%!}s0Q1UOLeo").
Qed.

End CaseZ.
