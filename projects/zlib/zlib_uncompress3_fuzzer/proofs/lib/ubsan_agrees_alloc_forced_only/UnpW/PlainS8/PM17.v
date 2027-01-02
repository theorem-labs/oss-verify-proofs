(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx.  (* a worker (A1) tool *)
From Stdlib Require ZArith.
From Stdlib Require NArith.
From Stdlib Require List.
From Stdlib Require Lia.
From Stdlib Require Bool.
From stdpp Require gmap.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase.
From LinuxProcessSemantics.LinuxProcessSem Require RiscvSemantics.
From LinuxProcessSemantics.LinuxProcessSem Require MemImageType.
From LinuxProcessSemantics.LinuxProcessSem Require State.
From LinuxProcessSemantics.LinuxProcessSem Require Run.
From LinuxProcessSemantics.Riscv Require Prelude.
From LinuxProcessSemantics.Riscv Require Instr.
From LinuxProcessSemantics.Riscv Require Decode.
From LinuxProcessSemantics.Riscv Require DecodeC.
From LinuxProcessSemantics.Riscv Require Sem.
From LinuxProcessSemantics.Riscv Require Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Tac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Image.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require ZBridge.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require SysStep.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Walk.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MallocTree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM12.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM07.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Malloc.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require RMallocRep.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require RMallocTree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require RMallocKit_B.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require PM02.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require PM01.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM03.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require PM21.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_PM17 () := KReplay.lz_vm "#$kLI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00!sH<4list!sF/!uq4Z00I99OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libNubsan_agrees_alloc_forced_only4Spec6M!s>$6mstate!tt45Logic2eq00C!x+@7Z_to_bvC:!tvuUnpW7PlainS8:R!u#%Rep4RATP!t>~!t>35rmrepC!wOu3Lib3Mem7mem_inv!z[;?!s<23Run<run_segments!v'~!v'$4PImg5psegsC8!t9t6RunCtx6rc_inp!t/}5rc_s!t-~5rc_mb!|W83and00C56Stdlib6ZArith6BinInt1Z2lt!#5W=Z01!s`<3pow!sa@2!zvz4Step8rw_cells!tn=add!#3G@;bv_unsigned!u@@3K!#6G@2I!u`y5Cells4cell00K!t2~!t2&5!u^<3nat!#;--!sE71!tp~!tp'1!wPB!tR~!tR+!{>{5Frame3stk!}d>e!tKz8RunConst4ATOP!|c=sub!|cAD!|c-_in_range!sYA:bv_modulus!vy~me:munch_refl!#AP<prod!#DC-!sF81!tv~me5!tv$!v%~me:wmono!v%$!uA~me5!t6$!#Ah~!#Ah1;rregions_wf!tE~!tE39rmrep_ctx!tC~!tC3=!tC%globals!w'~!w'5!tG$area!tE~!tE4<!uf&roup!tF~!tF;shadow!#@czExec3evtC<!uN~nS84PM179RF_free_C7CANSEC1:rfmun_post!vxv!#OY%4MM159!vv+2wz!vlz6MState2MS!#=B~e3mkRK!#T4B!#>mv6Common8PropExec7seg_rom!{{~!{{36RMLOCK!#3|~!#3|2RNEED_LOCKS!#Cm~!#Cm%4!{n~!{n2b8!#SM~!#SM':RPAGE_SIZE!w}~!w}38RGOT_SS!#Y-~!#Y-2:RSSP_GUARD!#GV~onst3CAN!~@}7RunDraw:atop!#Gr&!#U<58eq_ind_r!sD86!sD%!#6k~te<!#Il'lit!#J_;>pow_pos_nonneg!#WY74True!#WZ=:pow!sf+!sJ&9micromega:ZM!s1';!s_%!ua$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'0C!su;5eKind!#Kd<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!#Y>>!uO$!smJ5!t_E7!w$<8B!uN&C!yQ@CZ!sT$Checker_soundK!zk72eq!#kQ=4bool!#P]>!sF$1!tZA=!tZ0C!zg<4f!~C}8StepFast;sf_evt_stepK!#plC1!#V'A!#l1%_obligation_1K!#p7?5Instr5instr08!sRHaluop0!s~B!#q7&4tree02!sSO1!#D2C1!#j~J>!t,$!sE+:fetch_word!yYB2!t0Z8is_ecallI!w<M0!#tyADecodeC:d!s-$_any!zS~!zS$8sf_congTK!u|Y>machine_result01I!snY=!sn'!#u1%!vGA3Sem5alu64!#xjH4sext!#>=;trans!#K2~!#K2%8alu_addi!#?5~te=!~y'plus0!uN~!uN'6v!uL%!#4_?9bv_!#@t$!#U^zStep@!ur'lit_self!#AA;7add_0_r!#Pr~!#Pr&v_auipc!tZ<6shiftl!v7~pF!#E:'!v@'add_r!wzA6!sM%!xGEconcat!vi~!vi+b!vi%!#;0M!#vK~pD!vu7!~=~ate;lit!x'$lit!u}N3!#9@~Fast:sf!#6H$MR!#:S~!#:S-1!t7~!t7$7sf_btgt!yY{!{9$evt_cutC;!t2t!#cE221;RF_get_meta<runlock!#cA$!tL~!tLAspec!#=1+7Classes9MorphismsNReflexive_partial_app_m!sF&!sa?:respectful!sM-Program6Basics4flip!sD=impl!#@aJ<MemImageType7S!$1^$00!tp?@r!uS,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!s]5?Relation!s6&>flip_R!sWNimpl!sW?!tg,?eq!uk&!u;&!#65~e6ret_pc!#[+;sym!#7^~te;!tO%_even!#7^M5!sRG;branch_cond!#MI<!#G:06bv_eqb!#H7D2w0!#6f~Fast<sf_!u9&!#A]=3eqb!#Az<eqb_eq!xN89False_ind!#hh~!#hh/;wz!$58,!#Vv:1t02!#\aE8!#ZUD2!#[GH!#]wF3!#b975!vb$!#4|-!sC-3no!#c?<7eqb_neq!#EBEnd!sKEnot!zrG1!~+~!~+-fol!#Cv~ate6w1_li!#H'~!#H'&9b_addsex!#E-N4!#Y5Y=ov_read_bytes!$4UDextrac!$Ai>N!#[sL6BvBase@le!tM%_to_wor!x8{3Mem4sx3!$:^{Cells6c!vi%!u:}3le4!t,~@sext!xW'_!t:}!#V$$!$FE&!zD%at!wb~ls7cell_at!#ie;3nat00!tR~ls5csize!x-~2wa!#=5<of_n!w'|!#?//load_goal!#4tM6!sRHmsize!#SP~!#SP$?sf_install!uC$I!#;5C4core00K!sOJ!#DPI9bvmap_se!w}~!w}%7sf!$AH$!$$w~!$$w0D!$9Q$transport_high!#s$'5Lists4List2In!$^f8or!#AD97f_equalK!#tJ?!#|Q/!#CED5Psatz06!sOK2!tLN1!#Ex?3!#ETD!$1h~!$1h06W!wo%!#8hyExec8evt_done!#zT9x!#zT3!s@,0!$3U~!$3U'=rmunmap_entry!tu83and01".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module RF_am_K.
(* [comment removed for export] *)
From Stdlib Require Import ZArith. From Stdlib Require Import NArith. From Stdlib Require Import List. From Stdlib Require Import Lia. From Stdlib Require Import Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase. From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics. From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType. From LinuxProcessSemantics.LinuxProcessSem Require Import State. From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude. From LinuxProcessSemantics.Riscv Require Import Instr. From LinuxProcessSemantics.Riscv Require Import Decode. From LinuxProcessSemantics.Riscv Require Import DecodeC. From LinuxProcessSemantics.Riscv Require Import Sem. From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SysStep. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Walk. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.F_malloc_free. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM12. Import MM12. Import MM12.MallocModel_B. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM07. Import MM07. Import MM07.F_ntf_B. Import MM07.F_am_K.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import RMallocRep. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import RMallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import RMallocKit_B. Import PM02. Import PM02.RMallocKit_B3.
Import PM01. Import PM01.RunDraw.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Section CANSEC1.
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *) Context {rc : runConstT}.
Lemma rbytes_at_zeros_sub m A n off k :
  bytes_at (run_segments psegs rc_inp rc_sp rc_mb) m A (zeros n) -> 0 <= off -> off + Z.of_nat k <= Z.of_nat n -> bytes_at (run_segments psegs rc_inp rc_sp rc_mb) m (A + off) (zeros k).
Proof.
  intros (H0 & H1 & HB) Hoff Hk. rewrite zeros_length in H1, HB. split; [lia|]. rewrite zeros_length. split; [lia|].
  intros i Hi. replace (A + off + Z.of_nat i) with (A + Z.of_nat (Z.to_nat off + i)) by lia.
  rewrite HB by lia. unfold zeros. rewrite !nth_error_repeat by lia. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma rrw_cells_of_zeros m A n off cs :
  bytes_at (run_segments psegs rc_inp rc_sp rc_mb) m A (zeros n) -> wr_at (run_segments psegs rc_inp rc_sp rc_mb) m A (Z.of_nat n) ->
  cells_wf cs -> cells_bytes cs = zeros (cells_size cs) ->
  0 <= off -> off + Z.of_nat (cells_size cs) <= Z.of_nat n ->
  rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m (A + off) cs.
Proof.
  intros HB HW WF E Hoff Hsz. apply rw_cells_of_bytes; [exact WF| |].
  - rewrite E. apply (rbytes_at_zeros_sub m A n off); assumption.
  - eapply wr_at_sub; [exact HW| lia| lia].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma rmrep_set_area_next : forall st m m' a ar p,
  rmrep st m -> (s_areas st) !! a = Some ar -> is_Some ((s_regions st) !! (fst p)) ->
  munch [(conc st a + 8, conc st a + 16)]%Z m m' -> wmono (run_segments psegs rc_inp rc_sp rc_mb) m m' ->
  rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m' (conc st a) [C8 (wz SECRET); C8 (wz (conc st p)); C4 (wz (a_nslots ar)); C4 (wz 0)] ->
  rmrep (set_areas (<[a := mkArea (a_check ar) (Some p) (a_nslots ar)]> (s_areas st)) st) m'.
Proof.
  intros st m m' a ar p MR Ha Hp MU WM CH.
  pose proof MR as (WF & CX & GL & AR & GR & SH). pose proof WF as (Hres & WR & DJ & WA & WG).
  destruct (rarea_conc st a ar WF Ha) as (ra & Hra & Ca & Sa0 & Sa1 & SaL & NK & RB0 & RBAL & RBC). atop_facts.
  set (st' := set_areas _ st).
  assert (Hconc : forall q, conc st' q = conc st q) by (intros; reflexivity).
  assert (AG : forall A cs, rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m A cs -> (A + Z.of_nat (cells_size cs) <= conc st a + 8 \/ conc st a + 16 <= A) -> rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m' A cs).
  { intros A cs H HD. pose proof (rw_cells_bound (run_segments psegs rc_inp rc_sp rc_mb) m A cs H). eapply rrw_cells_agree; [exact H| | exact WM].
    intros x Hx. apply MU. rewrite wa_unsigned by lia. cbn. lia. }
  split; [|split; [|split; [|split; [|split]]]].
  - (* [comment removed for export] *) split; [exact Hres|]. split; [exact WR|]. split; [exact DJ|]. split; [| exact WG].
    intros a' ar' Ha'. cbn [st' s_areas set_areas] in Ha'. destruct (decide (a' = a)) as [->|NE].
    + rewrite lookup_insert_eq in Ha'. exact (WA a ar Ha).
    + rewrite lookup_insert_ne in Ha' by congruence. exact (WA a' ar' Ha').
  - (* [comment removed for export] *) destruct CX as (C1 & C2 & C3 & C4 & C5 & C6). pose proof (rreserved_disjoint _ _ (proj2 (proj2 (proj2 (proj2 (WR _ _ Hra)))))) as (_ & _ & DA3 & DA).
    unfold rmrep_ctx. change (rctx_head_cells st') with (rctx_head_cells st). change (actives st') with (actives st).
    change (usages st') with (usages st). change (unmap_seqs st') with (unmap_seqs st). change (bouncess st') with (bouncess st).
    change (ctx_tail_cells st') with (ctx_tail_cells st).
    split; [apply AG; [exact C1| cbn; unfold RCTX; lia]|].
    split; [eapply ru64arr_agree; [exact C2| intros x Hx; apply MU; rewrite wa_unsigned by (rewrite actives_length in Hx; unfold RCTX in Hx; lia); rewrite actives_length in Hx; cbn; unfold RCTX in Hx; lia| exact WM]|].
    split; [eapply ru64arr_agree; [exact C3| intros x Hx; apply MU; rewrite wa_unsigned by (rewrite usages_length in Hx; unfold RCTX in Hx; lia); rewrite usages_length in Hx; cbn; unfold RCTX in Hx; lia| exact WM]|].
    split; [eapply ru8arr_agree; [exact C4| intros x Hx; apply MU; rewrite wa_unsigned by (rewrite unmap_seqs_length in Hx; unfold RCTX in Hx; lia); rewrite unmap_seqs_length in Hx; cbn; unfold RCTX in Hx; lia| exact WM]|].
    split; [eapply ru8arr_agree; [exact C5| intros x Hx; apply MU; rewrite wa_unsigned by (rewrite bouncess_length in Hx; unfold RCTX in Hx; lia); rewrite bouncess_length in Hx; cbn; unfold RCTX in Hx; lia| exact WM]|].
    apply AG; [exact C6| cbn; unfold RCTX; lia].
  - (* [comment removed for export] *) destruct GL as (G1 & G2 & G3 & G4 & G5). pose proof (rreserved_disjoint _ _ (proj2 (proj2 (proj2 (proj2 (WR _ _ Hra)))))) as (_ & _ & DA3 & DA).
    split; [apply AG; [exact G1| cbn; unfold RMLOCK; lia]|]. split; [apply AG; [exact G2| cbn; unfold RNEED_LOCKS; lia]|].
    split; [apply AG; [exact G3| cbn; unfold RPAGE_SIZE; lia]|]. split; [apply AG; [exact G4| cbn; unfold RGOT_SSP; lia]|]. apply AG; [exact G5| cbn; unfold RSSP_GUARD; lia].
  - (* [comment removed for export] *) intros a' ar' Ha'. cbn [st' s_areas set_areas] in Ha'. unfold rarea_rep. rewrite !Hconc.
    change (get_meta_rec st') with (get_meta_rec st).
    assert (MC : forall r, meta_cells st' r = meta_cells st r) by (intros; reflexivity).
    destruct (decide (a' = a)) as [->|NE].
    + rewrite lookup_insert_eq in Ha'. inversion Ha'; subst ar'. cbn [a_check a_next a_nslots]. destruct (AR a ar Ha) as (A1 & A2 & A3).
      split; [unfold pw; cbn [oconc]; rewrite Hconc; exact CH|]. split.
      * intros k Hk. rewrite MC. apply AG; [apply A2; exact Hk|]. unfold meta_cells. cbn [cells_size csize Nat.add]. unfold AREA_HDR, META_SIZE. lia.
      * apply AG; [exact A3| cbn; lia].
    + rewrite lookup_insert_ne in Ha' by congruence. destruct (AR a' ar' Ha') as (A1 & A2 & A3).
      destruct (rarea_conc st a' ar' WF Ha') as (ra' & Hra' & Ca' & Sa0' & Sa1' & SaL' & NK' & _).
      assert (DIS : conc st a' + 4096 <= conc st a \/ conc st a + 4096 <= conc st a').
      { destruct (N.eq_dec (fst a') (fst a)) as [E|NE2].
        - rewrite E, Hra in Hra'. assert (ra' = ra) by congruence. subst ra'.
          assert (snd a' <> snd a) by (intros E2; apply NE; destruct a, a'; cbn in *; congruence).
          Z.div_mod_to_equations. lia.
        - pose proof (rarea_lr_lo st a ar ra WF Ha Hra). pose proof (rarea_lr_lo st a' ar' ra' WF Ha' Hra').
          destruct (DJ _ _ _ _ Hra' Hra NE2); lia. }
      change (pw st' (a_next ar')) with (pw st (a_next ar')).
      split; [apply AG; [exact A1| cbn; lia]|]. split.
      * intros k Hk. rewrite MC. apply AG; [apply A2; exact Hk|]. unfold meta_cells. cbn [cells_size csize Nat.add]. unfold AREA_HDR, META_SIZE, NSLOTS in *. lia.
      * apply AG; [exact A3| cbn; lia].
  - (* [comment removed for export] *) intros b gh Hb. destruct (GR b gh Hb) as (w8 & R & Hw8). exists w8. split; [| exact Hw8].
    rewrite Hconc. change (pw st' (g_meta gh)) with (pw st (g_meta gh)). apply AG; [exact R|].
    destruct (rgroup_conc st b gh WF Hb) as (rb & Hrb & Cb & Krb & Sb0 & Sb1 & SbA & RBb & RBCb).
    assert (NE : fst b <> fst a) by (intros E; rewrite E, Hra in Hrb; assert (rb = ra) by congruence; subst; exact (NK Krb)).
    pose proof (rarea_lr_lo st a ar ra WF Ha Hra). pose proof (lr_lo_group rb Krb).
    cbn. destruct (DJ _ _ _ _ Hrb Hra NE); lia.
  - (* [comment removed for export] *) intros rid r Hr Hk. destruct (SH rid r Hr Hk) as [HWr HB]. change (get_shadow st' rid) with (get_shadow st rid). split.
    + eapply wr_at_transport; [exact HWr| exact WM].
    + intros o v Ho Hc. destruct (HB o v Ho Hc) as [B V]. split; [| exact V].
      eapply rbytes_at_agree; [exact B|]. cbn. intros x Hx. apply MU. rewrite wa_unsigned by (destruct (WR _ _ Hr) as (? & ? & ? & RC & ?); atop_facts; pose proof (round_up_pg_ge (r_len r)); lia).
      assert (NE : rid <> fst a) by (intros E; rewrite E, Hra in Hr; assert (r = ra) by congruence; subst; exact (NK Hk)).
      pose proof (rarea_lr_lo st a ar ra WF Ha Hra). pose proof (lr_lo_group r Hk). cbn. destruct (DJ _ _ _ _ Hr Hra NE); lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma rmrep_new_area : forall st m (p : aptr) r chk,
  rmrep st m -> (s_areas st) !! p = None ->
  (s_regions st) !! (fst p) = Some r -> r_kind r <> RKGroup -> 0 <= snd p -> snd p + 4096 <= round_up_pg (r_len r) ->
  snd p mod 4096 = 0 -> lr_lo r <= r_base r + snd p ->
  (forall k, 0 <= k < NSLOTS -> (s_metas st) !! (aadd p (AREA_HDR + META_SIZE * k)) = None) ->
  rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m (conc st p) [C8 (wz SECRET); C8 (wz 0); C4 (wz NSLOTS); C4 (wz 0)] ->
  (forall k, 0 <= k < NSLOTS -> rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m (conc st p + AREA_HDR + META_SIZE * k) (meta_cells st meta0)) ->
  rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m (conc st p + 4064) [CB 32 (zeros 32)] ->
  rmrep (set_areas (<[p := mkArea chk None NSLOTS]> (s_areas st)) st) m.
Proof.
  intros st m p r chk MR Hnone Hr NK S0 S1 SAL SLR FRESH HDR SLOTS PAD.
  pose proof MR as (WF & CX & GL & AR & GR & SH). pose proof WF as (Hres & WR & DJ & WA & WG).
  set (st' := set_areas _ st).
  assert (Hconc : forall q, conc st' q = conc st q) by (intros; reflexivity).
  split; [|split; [|split; [|split; [|split]]]].
  - split; [exact Hres|]. split; [exact WR|]. split; [exact DJ|]. split; [| exact WG].
    intros a' ar' Ha'. cbn [st' s_areas set_areas] in Ha'. destruct (decide (a' = p)) as [->|NE].
    + exists r. repeat split; assumption.
    + rewrite lookup_insert_ne in Ha' by congruence. exact (WA a' ar' Ha').
  - exact CX.
  - exact GL.
  - intros a' ar' Ha'. cbn [st' s_areas set_areas] in Ha'. unfold rarea_rep. rewrite !Hconc.
    change (get_meta_rec st') with (get_meta_rec st). change (meta_cells st') with (meta_cells st).
    destruct (decide (a' = p)) as [->|NE].
    + rewrite lookup_insert_eq in Ha'. inversion Ha'; subst ar'. cbn [a_check a_next a_nslots].
      split; [exact HDR|]. split; [| exact PAD].
      intros k Hk. unfold get_meta_rec. rewrite (FRESH k Hk). cbn [default]. apply SLOTS. exact Hk.
    + rewrite lookup_insert_ne in Ha' by congruence. exact (AR a' ar' Ha').
  - exact GR.
  - exact SH.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma rfresh_page_avoids : forall st m (p : aptr) r a,
  rmrep st m -> (s_regions st) !! (fst p) = Some r -> r_kind r <> RKGroup ->
  0 <= snd p -> snd p + 4096 <= round_up_pg (r_len r) -> snd p mod 4096 = 0 -> lr_lo r <= r_base r + snd p ->
  (s_areas st) !! p = None ->
  conc st p <= a < conc st p + 4096 -> ~ rrepfoot st a.
Proof.
  intros st m p r a MR Hr NK S0 S1 SAL SLR ANone Ha.
  pose proof MR as (WF & _). pose proof WF as (Hres & WR & DJ & WA & WG).
  pose proof (conc_region' st p r Hr) as Cp.
  destruct (WR _ _ Hr) as (RB0 & RBAL & RL0 & RBC & RF). destruct (rreserved_disjoint _ _ RF) as (DR1 & _ & DR23 & DR2). atop_facts.
  pose proof (lr_lo_ge r) as LRG. pose proof (round_up_pg_ge (r_len r)) as RU.
  intros [C|[C|[C|[C|[C|[C|[C|[C|C]]]]]]]].
  - unfold RCTX in C. lia.
  - unfold RMLOCK in C. lia.
  - unfold RNEED_LOCKS in C. lia.
  - unfold RPAGE_SIZE in C. lia.
  - destruct C as (ak & ar & Hak & Hin).
    destruct (rarea_conc st ak ar WF Hak) as (ra & Hra & Ca & Sa0 & Sa1 & SaL & NKa & _).
    destruct (N.eq_dec (fst ak) (fst p)) as [E|NE].
    + rewrite E, Hr in Hra. assert (ra = r) by congruence. subst ra.
      assert (NEo : snd ak <> snd p).
      { intros E2. assert (ak = p) by (destruct ak, p; cbn in *; congruence). subst ak. rewrite ANone in Hak. discriminate. }
      Z.div_mod_to_equations. lia.
    + pose proof (rarea_lr_lo st ak ar ra WF Hak Hra). destruct (DJ _ _ _ _ Hra Hr NE); lia.
  - destruct C as (b & gh & Hb & Hin). destruct (rgroup_conc st b gh WF Hb) as (rb & Hrb & Cb & Krb & Sb0 & Sb1 & _).
    assert (NE : fst b <> fst p) by (intros E; rewrite E, Hr in Hrb; assert (rb = r) by congruence; subst; exact (NK Krb)).
    pose proof (lr_lo_group rb Krb). destruct (DJ _ _ _ _ Hrb Hr NE); lia.
  - destruct C as (rid & rg & v & Hrg & Krg & Hin & _).
    assert (NE : rid <> fst p) by (intros E; rewrite E, Hr in Hrg; assert (rg = r) by congruence; subst; exact (NK Krg)).
    pose proof (lr_lo_group rg Krg). destruct (DJ _ _ _ _ Hrg Hr NE); lia.
  - unfold RGOT_SSP in C. lia.
  - unfold RSSP_GUARD in C. lia.
Qed.

End CANSEC1.
End RF_am_K.

Module RF_free_C.
(* [comment removed for export] *)
From Stdlib Require Import ZArith. From Stdlib Require Import NArith. From Stdlib Require Import List. From Stdlib Require Import Lia. From Stdlib Require Import Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase. From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics. From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType. From LinuxProcessSemantics.LinuxProcessSem Require Import State. From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude. From LinuxProcessSemantics.Riscv Require Import Instr. From LinuxProcessSemantics.Riscv Require Import Decode. From LinuxProcessSemantics.Riscv Require Import DecodeC. From LinuxProcessSemantics.Riscv Require Import Sem. From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SysStep. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Walk. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.F_malloc_free. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM03. Import MM03. Import MM03.F_free_C.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import RMallocRep. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import RMallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainS8 Require Import RMallocKit_B. Import PM02. Import PM02.RMallocKit_B3. Import PM21. Import PM21.RF_get_meta. Import PM21.RF_mm_syscalls.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl.
Import PM01. Import PM01.RunDraw.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [comment removed for export] *)
Section CANSEC1.
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *) Context {rc : runConstT}.
Definition rffin_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (W : list (Z * Z)) (m : word -> option byte) (st : mstate) (errv : word) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))
    /\ munch W m m' /\ wmono (run_segments psegs rc_inp rc_sp rc_mb) m m' /\ mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m'
    /\ stk (run_segments psegs rc_inp rc_sp rc_mb) m' lo (bv_unsigned sp)
    /\ rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m' (errno_addr tp) [C4 errv]
    /\ rmrep st m'.

Lemma rfree_fin0 : forall (sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 ra bw q0 q1 : word) F fc
    (m : word -> option byte) (junk : list byte) (lo : Z) (st : mstate) (errv : word),
  tp = Z_to_bv 64 RATP ->
  rmrep st m -> mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m ->
  rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m (bv_unsigned sp + -48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m (errno_addr tp) [C4 errv] ->
  stk (run_segments psegs rc_inp rc_sp rc_mb) m lo (bv_unsigned sp + -48) -> ATOP <= lo -> lo <= bv_unsigned sp - 48 ->
  evt (run_segments psegs rc_inp rc_sp rc_mb) (rffin_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m st errv)
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 q0 q1 bw (wz 0) a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x19644) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
Proof.
  intros until errv. intros TP MR MI FR ERR ST LO LOLE.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m) as MU.
  pose proof (wmono_refl (run_segments psegs rc_inp rc_sp rc_mb) m) as WM.
  pose proof MR as (WF & CX & GL & AR & GR & SH). destruct GL as (LK & NL & _).
  unfold RMLOCK, RNEED_LOCKS, RATP in *. atop_facts. subst tp.
  rewrite (unsigned_lit 471088) in ERR by lia. change (471088 + -164) with 470924 in ERR.
  (* [comment removed for export] *)
  st1. st1. st1. st1.
  (* [comment removed for export] *)
  st1.
  eapply evt_cut.
  { eapply runlock_spec; rewrite unsigned_lit by lia; [reflexivity| exact LK]. }
  intros ms' ->.
  replace (ret_pc (Z_to_bv 64 0x19658)) with (Z_to_bv 64 0x19658) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]).
  (* [comment removed for export] *)
  st1. if_cases K; zify_cond K. 2:{ exfalso. apply K. reflexivity. }
  st1. st1. st1. st1. st1. st1. st1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MR2 : rmrep st mX)
      by (eapply rmrep_transport_high; [exact MR | exact MU | exact WM | intros l h [E|[]]; inversion E; subst; atop_facts; lia]) end.
  release_frame FR ST (bv_unsigned sp).
  apply evt_done. unfold rffin_post. do 16 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [| exact MR2].
  rewrite (unsigned_lit 471088) by lia. change (471088 + -164) with 470924. exact ERR.
Qed.

(* [comment removed for export] *)
Definition rfmun_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (junk : list byte) (m : word -> option byte) (st : mstate) (errv bw lw : word) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (Z_to_bv 64 0x19674) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 bw lw bw lw a2 a3 a4 a5 a6 a7
                  (Z_to_bv 64 (errno_addr tp)) (sx32 errv) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 rmunmap_entry) fc None m' (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))
    /\ munch [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m m' /\ wmono (run_segments psegs rc_inp rc_sp rc_mb) m m' /\ mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m'
    /\ stk (run_segments psegs rc_inp rc_sp rc_mb) m' lo (bv_unsigned sp + -48)
    /\ rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m' (bv_unsigned sp + -48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m' (errno_addr tp) [C4 errv]
    /\ rmrep st m'.

Lemma rfree_tomunmap : forall (sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 ra bw q0 q1 : word) F fc
    (m : word -> option byte) (junk : list byte) (lo len : Z) (st : mstate) (errv : word),
  tp = Z_to_bv 64 RATP ->
  rmrep st m -> mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m -> 0 < len < 2^64 ->
  rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m (bv_unsigned sp + -48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m (errno_addr tp) [C4 errv] ->
  stk (run_segments psegs rc_inp rc_sp rc_mb) m lo (bv_unsigned sp + -48) -> ATOP <= lo -> lo <= bv_unsigned sp - 48 ->
  evt (run_segments psegs rc_inp rc_sp rc_mb) (rfmun_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo junk m st errv bw (wz len))
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 q0 q1 bw (wz len) a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x19644) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
Proof.
  ltac2:(KReplay.run1z (kr_t_PM17 ()) [] "#,5+p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15!s2%6O1S17O1S18O1S19Q!s%~9Q19g002;Q!tw$2gS1:!tn$!tf&;O1S1<Q19O2Q10Q11Q!tm%=O1S1>!sc%3LS1?!sD'!u:&@O1pB1!v#$Ag003nS1BQ1@O1S1Cg004NS1DQ1Dg004l!sl%6TS1EQ19fVg006nS1FQ18g007TO2O3g009DS1Gp,4RCa1p,2rcf2f6O4g00;5S1Hg00<Xg00=Qg00?<!sO&O1g00@]!s4/B=!s4+O4S1If7O2g00C]S1Jg00D8S1Kg00DTS1Lf5O2Q1Kf5g00E2g00EOS1M!v?/NQ1MQ!wt%OO2S1PO2!su$EmS1QQ1If9g00GRS1Rg00GoS1SQ18f\!sJ$HYS1T!y,1:!t#+UO1S1V!s2%WO1S1X!sZ$I7S1Yg00IWS1Zg00K;S1[g00L_S1\Q!s%7g00M>S1]!sq%^!s,%_O1!s$%S1`f8O2Q1YQ!sv$M]S1afMO1!s8%Q1afN!s3/U!s3/V!s3/?!v|$OAS1bQ1ZO1O3!s$-4Q!v+%:Q1RQ!uz%[O2Q!uu,:!s/'!z0$cO1S1d!tn%e!s,%f!ts-OaS1gf5O1Q!t:,4g00QES1hQ1If;f9!t7,^O2Q1XO2!sI$RfS1ig00SBS1j!y]$O1f:O2Q1if;g00TgS1k!s_&`O2!xL$!wE$l!xG&UDQ18faO2Q1JQ1iQ1L!sT&aO2S1m!yF$Q1mg00V7Q18O1!s^&V`Q!x#$XHS1nQ!{d$O2S1og00XhS1p!s9%Q!tK+bO2S1qQ1lO2Q1qO4!ua$oO1S1rO3S1sf?!s}$YHS1tQ1sf?f?!|5$ZkQ1If@!sC$\SS1u!s5$f@O3f:Q!|O2=fAO4Q!{]$^6S1v!sC0>O3!sA%_mS1w!sA1fB!s^'abS1x!sC0B!s^'c[S1y!s^;eRS1z!sC&!s>$3g00gJS1{!s;0O2!s$%g00iBS1|Q1Ig00jbS1}fIfffefdf`f_fXfWfVfUfTfSfRfQfPfOfEfDfAfBfCf?f>fHg00ldS1~f@O1OIg00nPS20g0101S21fJQ1FQ18!yM,fO2S2!yP&2!t7$cfbfafGfFfHQ!sn%f^f]f\f[fZfY!tR8NfMfLfKOOfE!t-'M!{Y4!s2/:!s2':Q1VO1S23O1S24!}c&2!#6]$26O1S27O1S28!~#'O1O2S29fDg011RS2:Q19O1S2;fCg0124Q1IO1S2<O7O3f0Q!x[2@!w{$Q!xV2AfE!wv$Q!xQ2E!sT&y!sT:!xG+A!sQ%{!s60!xB'!t?6BfF!t?8F!t?8!sT,!t?+B!sQ%{!s60!t='|Q1IQ1}fMfjfifh!x@$!x'7IfHfEfFfGfCfBfLQ1~fDO1OIQ20Q21fN!y@3j!#3g&2!s}$g!zV$KfJ!sa+!yN$`f_!yECOOfIQ29fHQ2;fGQ!ws,!vD1DfH!vD8I!vD8EfI!vD3E!sQ%{!s60!w[-!s}1J!s}8FfJ!s}3F!sQ%{!s60!wA1Qfnfmfl!vD$!v/7MfLfIfJfK!|u$PQ1~fH!wA-R!wA3n!wA,mflfk!xH$OfN!sa+!#3&%c!wICOOfMQ29fLQ2;fK!wA-!v&1L!v&8IfM!v&3IfM!v&0!s6$!w#+!se1JfN!se3JfN!se0!s6$!vg/Ufrfqfp!uj$!uU7QfPfMfNfO!zG$TQ1~fL!vg-V!vg3r!vg,qfpfo!wn$SfR!sa+!|B&g!voCOOfQQ29fPQ2;fO!vg-!uj1LfP!uj3MfQ!uj0!s6$!vO&!sK+NfR!sK0!s6&!v5'Yfvfuft!u8$!t{7UfTfQfRfS!y;$XQ1~fP!v5-Z!v53v!v5,uftfs!w<$WfV!sa+!{6&k!v=COOfUQ29fTQ2;fS!v5-!uP+PfT!uP0QfU!z'&QQ1IfVg013_S2=!#BP&gQ1~Q1LO1!#A=-S2>!vu&!s[+5QS2?!#Aq&17Hg018l!s_6@!s_3:XS2A!#Cf'!t<$M!#F+0!s%%7O1S2BO1S2C!#:',!t+2D!t+3<HS2E!t+/g01><S2F!s`3GO!#Dk&VQ2F!sX+g01@2!yb$!sW3HO4!#8@2]fzfyfx!x0$!ws7YfXfUfVfW!{Y$\Q1~fT!y,-^!y,3z!y,,yfxfw!z4$[fZ!sa+!}T&o!y5COOfYQ29fXQ2;fW!y,'9!ug&XQ2=Q!x@1YQ2?Q!wr1YQ2AQ!w#1YQ2EQ!vX-YQ2FQ!v7/!sO'Z!su5Z!su5Z!su2Z!su/!w+,af~f}f|!v/$!ur7]f\fYfZf[!|P$`Q1~fX!w+-b!w+3~!w+,}f|f{!x3$_f^!sa+!~K&s!w4COOf]Q29f\Q2;f[!}3-!uD$\!uz5]!uz5]!uz2]!uz/g01AV!zK&!sY$i!|::!s%V:!s%:!sA>!s%5!#Pc$2IO1S2J!}\1S2K!s1,L!sB1!s$WQ!#Mn'O2!v#$!s5'!v1~!v1&:Q!u7g!x?&CCS2MQ19!#I-3!tR/!tj;!s2$!w5%NO!vx$O!tA?S2PO2S2Q!t=$!yu$`!{m,0O2Q!#R]+Q1gf[!#5G0RO4!};,gp+01Ep+01Df1!}G$!|37cfbf_f`fa!}K$fQ1~f^!}A-h!}A2!sz$!}D+S2S!t-&p+01Bp+01Ap+01@!||$!ss'!}h+!#5v&!}_:OOfcQ29fbQ2;fa!}S&i203ERRpB1120i212tppB0121!v=&_!ti+Q2QO2S2T!vA$S2U!vD,Z!#Uv21CaS2VQ1DQ2TQ1D!sq&aQ1Rf0!se&W!se,\!se1i221z!tR$2f0Q2Pg01D=S2X!s1%EhQ1NQ1OO2S2YQ1KQ1LQ1N!{g&L!s?$!s<'PO2!#^Y$!#^_%2Z!sK'NO2S2[g01FPS2\g01Fl!s|%f1O3pB0000i232Ha!tU$3S2]Q2[Q2\!sf'!t$/!sF$^Q1bg01GPS2_O1Q1BQ2_O1g01H<S2`Q1D!s3%ZS2a!s3'I8S2bg01I\S2c!s;'JGS2dg01JfS2eQ2eg01KFS2fg01KfS2gQ!sQ&Q2dQ!sG$Q!sB$LJS2hQ1Dg01M5S2i!w:$LO2S2jg01MXS2kQ!s<%!{e%l!wk$N?S2mO7Q!s}9Q!sx$Q2lg01N_S2ng01OF!s9$!t-%!w;$8O3S2oO4Q2mO7O7g01Oi!st,!xX$pg01PKf0f2g01Q=S2qg01QWS2rg01R7S2sO2Q1EQ!s6%Wf0f2O2Q2sO3dg01SC!uC%f!y2$S2ti244__ffpB2124i258__varmap!s8$5i265__wit!s5$6!#8s&L!uq$Q1KQ2P!x/$O2f0i277__arith!sT$7i287__sat12!s7$8i29!s7&3!s7$9O2S2uO6!#3C-2P!{:&vQ2R!vx$SbS2w!#3,4Q2Q!#3-U1fhQ!~f&Q2Q!~gxg01UNS2xQ1=Q1M!#6q0:!#6w6!s2+dO1S2yO1S2z!#6c-{!#6v4|g01V1S2}Q1=Q2|O2O3S2~g01VdS30g01WPS31Q2xQ1<!tS$5O1S32Q2}!s7&!s{$2O3!sI-cO1S33!sI&33!sz$34!sG$1!#Zt$35!xi$}Q!s/$!sG%6O4S37!sg$4O1S38Q20g01X<S39Q19Q!s+@g01Xi!#[8$3:g01YVS3;Q19fiO2S3<Q3:O4Q!s8%yO2S3=!s8-!wx$O2S3>!sx':!sQ&qO2!sN$S3?!sS/DO2S3@!tS1!sY'uO2S3A!s\&B!s;%!yL'2!sS3mO2S3C!sS&DO4!tr+hO2S3E!uc7!sa'wO2S3F!sa&G!s;&d!t15o!u9+H!u9/BO2S3I!t%9sO2S3J!s\&K!s;&{O2S3L!sQ3kO2S3M!sQ&NO4S3O!u<$2;!wu=!sb'xO2S3P!sb&Q!s;&fO2S3R!sQ3pO2S3S!sQ&T!u>'!#;@$3U!t,9tO2S3V!sZ&W!s;&|O2S3X!sQ3lO2S3Y!sQ&ZO4S3[!t2,S!vr,!t57vO2S3\!sb&]Q!u25n!wG+^!wG/AO2S3_!sz9r!sY+`!s8&zO2S3a!sN3jO2S3b!sQ&cO4!s$%fc!#C86:Q28O1S3d!~[+2S3e!#?[-Q2qQ1?Q1>O1S3f!t1$>Q2~O2S3g!#8Y$3fg01Z8S3hQ1IQ29O2Q3gO3dQ2q!#8u$[:S3!}#$j!#90'[ZS3kQ2~O1Q3i!sR&1?Q1ng01\ZS3l!#lv$3mO1S3nQ3;Q3mQ1pQ!s?$Q37Q38O4O2S3o!tR&ng01]FS3p!s{&o!#:/$^7S3qQ!#wv%1_`S3rg01`hS3sQ20!zL=!s+%cQ3a!~p&_Q3`!wo/EO2S3t!sO']!y,&1~f_!vb%uQ3^O4O4S3vQ3<!s}1!{<'eO2Q!zv,p+01CO2S3wQ3[!sa%x!|@C!#4^$S3y!sx&0O2S3zQ3?O4S3{Q!{k,!#3y%f}O2S3|Q3DO4S3}!{5+!#FU4F!#FU'O2S3~!tH1!#3_&gO2S40Q!#3J$IQ3OO4S41!z+$dQ3efcQ2;fb!#F:$2i2:1tpB012:g01aoS42Q31ffg01bWS43Q35Q18Q36O3S44O3S45!sC$cBS46Q19Q45!tv,22!#8o$2!sI%`S47ffQ35!se$g01eLS48ffO1O6O5Q2M!xn%g8S4!#6u&g01hbS4:!s[&2S4;O2S4<!v,$E!vk$!x='3i2;1b!u1$;S4=!su$D!#H5%!#7j&S4>!s;$E!vm+!wS$4?!sk+!#GK$!tZ%!s]&Q4=!{_$!#8Y,!uX%4>O2g01iJS4@!sB'1O6Q1RQ4>!up$g01k7S4AQ4>!s@%E!x604>Q4;!#W,$!sd%3e!sI&4<!s9-!wI$!t[+!w;$BQ47!s8'!vn&!t,+4B!s@'19eO3Q!#Am'h!yI$!{~$!#A+%@f~!#@e7dfcf`fafbf^f]fg!v<'!#9j'!{Y;yQ40!{>$!{;$!zx$~Q41O4S4C!z,4Q!#ASA!#Ae::!#|V$4D!#AG34E!s95FQ!#AU$4FO2O3S4GQ30Q!#AK/:!#@B$4HO1S4I!#AS+!st$!#AS/4DO1S4J!sI&4J!sD$36O4S4KQ38!#4Z3!#3[7u!#3T%!#3G&Q2;Q!v<&!#vc4!#8A+S4LO2S4M!}e/Q2qQ!#8<'4GO2S4N!#8<&Q!#87$3eO2Q4NO3dQ!#8#&Q3kQ4G!#7z-!#7b4!uF$O4O2S4O!#7b&Q3p!s^%4O!su$!#7X%Q3rQ!#7NGNQ3L!#7N%IQ3K!#6P-FO2S4P!#4g1Q1~f`!}l%QQ3HO4O4S4RQ3b!sN'{Q3@!y|$S4S!#@FD!#8r$S4TQ3E!#8u%!#6w'!#8h%f~O2S4UQ3^O4S4VO4S4W!#6z;G!#6z-4X!xV4E!xV2S4YO4feQ4MfdQ2;fc!#6p%!#6k$!~C,_!~C&!s2&f0!#5q,kXQ4Mg01mCQ4:Q11!#JK$4ZQ2xQ4Z!yP'!|>$!#^h&S4[O1S4\Q2}Q4ZQ4\!{m%]O!$+M$V!w#%^O2S4_Q!#6T-!zJ4!}P9:!sD3!|V%`O1S4a!tQ'b!}N3!{<,cO2S4d!#6w%;S4eQ!#]O/RQ4^Q4LO2O2Q4e!#7-%4d!#7&'!sG%!#84$4M!wT'fg01mcQ4LQ4^O2!#5p+fQ4d!#6c,_!s5%g01oVS4g!sj%Q43Q1=Q18g020;Q1=Q4ZQ35Q4]Q1F!#Lb'5O3O3S4hg020c!s\$]!t7/hQ4d!#6}2i!yL$!{U$!#6}%!#P~%!#Pi6efdfafbfcf_f^fh!{r'IS4i!z$0!{w0!s+%yQ4Q!#7'%!|,%O4S4jQ2;Q!z@6!#7'3:Q!#6q2!s8-4[!x%/k!x<5l!#6l&l!y}%mg022N!#6@%!#Pe'1MQ!sc$2O3!vV$S4n!#6=/!t|%!s2&WQ!|k6;!xu+!|s1O4S4ofe!#c};27O1S4pO1S4q!u-+2S4r!}J/!#6U0mO2S4s!#6U14MO2Q4s!#6U3m!#6UAn!#6U't!#6U/mO1Q4t!#6UWZQ3X!#6U%wQ3W!#6U-GO2S4u!vU31~fa!ul%v!v\$O4S4wQ3M!yn1TQ4v!#5}%tQ!#5b$xO4S4y!#6fB!#82$S4zQ3<!#85%!#6f'GQ3>Q3HO4S4{O4S4|!#6\;H!#6\'S4}O2S4~Q4S!tz$50ffQ4rfeQ2;fd!#6C1hQ4d!#60$!}+$4iQ!x}$!xN/Q!#Z2D!{j5!s>;!|B123!{v25!s302!sD1O1S53!s954!|Q&54!|Q$55!#@?/!|R/!sd$!#@/+!sA02!sA,35!s8$!t'$6!#ZV%56!t'%7O4S58!}3W!#Q]71!#8k6!#8L=59O2S5:O2S5;!~$4!}}6:Q!}m,S5<O2S5=!}p<55O2S5>!}p3rO2Q5>!}p355!}pA!vC$!}p$5?!}p/!s^$5?!}p9!zi$5=!zi92Q31Q4dQ!#Mj'57O3O3S5@Q5:Q!#Mc$5@!|%2!#;A%!$Dh0!$;h$S5A!v7'B!#Jr$!#;g'cQ!s9&47Q4d!xn$7O3g023:S5C!sF+!#NC'!sa,5<Q38!st%!#>Y<!w_%pO1S5!#Hb'S5EO2S5F!#=o&!#=P%5FO2Q!#<X$5=!so&38O2S5GO3S5Hg024kS5I!tG+!#<@&5HQ5F!#<@2jp+01Hp+01G!#fE/!#f,7ffefbfc!$Aj%i!#5]&IS5J!{T'!#52,4|Q4!#SV1yQ5;!#<F25KO4!xR2!#<@6:Q!#332!#3H7!s%5!s_25O1!s$IS5!#yB3S5M!#3`&M!~[%Ng026US5O!#L{,3O1!#3L,L!#3g,1!tP$c!sq%P!#DH0!u>8:Q!#y5$!s$7S5QQ2}Q5PQ5Q!t[%RO2S5S!#M\54w!#3x%5FO2S5TQ4x!#Ic$5KO4S5Uff!#4:<!#44,!s+,6!tc;O1S5VO2S5W!}h/S5X!#3]0NO2S5Y!#3]15=O2Q5Y!#3]3N!#3]AS!#3]'Z!#3]/NO1Q5ZO3dg027AS5[!#>N8!v;,HO2!v80ff!|v,43Q5P!s2$R!#3i$\!#4A0!#4`,UffQ!sE:5XO2!#@,TDQ3|!#@,%@Q3B!#@,-HO2S5]!|m,!#@,'bO1O2S5^!||$O4S5_Q3z!un1zQ5^!#?D$4PQ4{O4S5`!#OjD!#A_$S5aQ3b!#Ab%!#@&'QQ3_Q3TO4S5bO!#_Y<I!#@#+5c!#h,14TQ5;!#Ak/O4S5dO4fgQ5\ffQ2;fe!#8U05HQ5Ff0O5g028lS5eQ!vz;5_Q5TQ!u\'!s|%f0!s{1i2<1y!t$$<Q5\Q5Wg02:US5fQ5<Q5V!|~$RQ2q!z9$VO2O5O4!tI$<=Q1Ig02=aS5g!$<s%Q5FQ4}!#6\-!#vq$p+01C!#6?'Q5:!#L4$~!$4V,!#v'<ffefdORQ5JQ5Xg02?_!t<S!s0&!tCT!#aG%59!#a8&Df0Q2=!#a%+!v4$2=O2!#<Y%!#?~$hQ2XQ59Q2YQ2ZQ2]Q2^Q1bQ!$#z-Q!$#u%Q!$#p%Q2b!#~<8!#~S?jQ!$#8'!#AM$i!#~A%!s^A5iQ2nQ!#~n,Q2pQ2!#}@$4!#}U$!#}L259O2Q1K!v%$!#}L%!#}A$!#}6$!#}''5jO6!vT1QQ1Ifef0Q2>O4!$+~%;Q5hQ5jO6OUQ3sQ!yU05c!~F$!x?&F!xD,fj!~F&!yU&A!x=M!$:w$0OS!t91!}`5J!}`+p+01I!tS&G!tX,fkQ1~fc!tS+B!tXP!$<Q$1OSg02A]S5kQ3sp-!$/?%!s2%i2=2mspB112=Q1E!sG/O1S5lg02BXS5m!s?%!sH%O1g02C?p-0!s%%g02C]S5nO4S5oO4S5p!$5E$O1Q5kQ1Bg02D;S5qO1!tN5!tH%!$0y%5r!{\$BQ5q!#;1$sQ!tH'!sZ5Q5lQ5pO4S5tQ1|g02E:!sa'Q5r!sx'uQ5m!s=-Q5sQ5tO4S5vg02EgQ5uQ!s1$F]S5w!sO0tQ5w!tJ=p!sD+Q5og02GT!s1$ng02HEO3!#J=$O3Q1|O4!#4f$I6S5x!t0+1IO2O8Q1}fmp+01K!x|$!#3\/!xJ8ifhfefffgfcfbflQ1~fd!#DP$yQ5x!t}05yO2f2!$9#$!z<9K!#8v,z!tO/H!zD,!t2+!#5,$Q1L!#5-$C!zLROOS5{fig02IbS5|Q5FO1S5}fhQ2;fgQ2<O7f0O;i2>5lemm!$6A$>f0g02KGS5~Q19Q5}Q5Fg02KcS60Q5E!#5G~!#5G4EO2S61!#5GG61!#5GTE!#5G%E!#5G=!#8O%1LO2S62!$k}$!#KA$FQ5}O3Q2V!s4&19!$?X+np+01L!x_$!#5</!ww8jfi!yu$!$_d$mQ1~fe!$?_+!y^9L!y^,63!t6/I!yc,!sq+!y^2D!ycUOOfjf0fiQ2;fh!$?v%!#O$&wQ1IQ5yQ5{fiQ5F!yu,!#YI92!s572!#Hs97O1O1S6!#R%$6!#LWCS66!#L<%6!#Wq$67g02MMg02N9!#L>%!#r'-!sx$!#r',L!sA,16!#LT3UO1S68O1S69Q1MQ2yO1S6:Q2}Q69Q6:!t?%;O4S6<!#rV6!s+5HQ3>!#G+$4PQ3G!#G+-JO2S6=!#FV+!#G+&!$WL$2S6>Q3KO4O4Q5T!#FU9!#H/$S6?!#Gi+dO1O2!#H>$!#H1/I!$#]$6@O!$1aD4U!s~&AQ3YQ3]!#GU-4TQ3wQ3`O4S6!#IK'Q5z!#G815aQ5;!#H8$4uQ5b!#Zx%iQ2rQ19g02NkS6C!{Z$!#5_$!{g&!};$DO3S6E!#fJ9!y[-2!yD6S6FO2S6G!#\15!#WK,6HO2S6In010!s#$20000S6J!#68-!#Oc/67O2S6K!#Oc2FO2Q6K!#Oc267!#Oc@!yS$O4O2S6L!#Oc-!s^$6LO3dQ!#J-=!s+6TQ3_!y|&uQ3Q!y|/KO2S6M!w\,6>!w\$!yl56A!y[,e!y[%]!so/IO2S6NQ6B!yWF!{Z&S6OQ3C!{]&!yW+zQ3@!{@'!t@%63!yT26?!yT$!{'&!zr%O4!#4O3!#Mb$<!yj%Q!ye/g02OXO3!#Rh&FQ43Q69Q18Q6;O3!s?/5GO3!xu-101Q6Jg02P=Q6EQ5EQ6FQ6HQ38!~`$!#]e$DQ6FO!#JW&6HO2O9O4Q6!xm$2qQ2r!$Qt$!s6$!td+eO1Q6DO3f0O3!u$$!sE1g!sE/!#9\'qp+01Op+01N!#8L3!#7|9mflfifjfkfgfffpQ1~fh!#9b&!y]BK!w`$:O4Q6=Q4z!xl/NO2S6!#}?&6O!y]$G!#4K@I!xr&!#n=,h!yn%y!t$/!~P$R!xg,4P!xg$!y|Gw!t0&SQ3SQ4T!y|/6A!{q$]!y|-!#<Q4O!#<Q'!$>,;!|e%S6!#U7$QO4Q!|[/3t!|[&!z]$m!zG%f1Q6GQ!#3c2flQ2;fk!#<H%i2?1KpB112?f1!xy3f!xy&S6UQ2sO3Q6!yc$1D!%&U'Q6DO2S6VO3S6WdS6XQ6W!#No%6V!#RE%2rg02QjS6Y!$4z+iO1O2f0O2S6Z!t%$!#O1%1Q1Lf0!#eJ$2rQ!sY/!wy%!wl%[!t]%!%':%J!sT+f1!sz%\!sF&EQ1Df2f1O3S6]!#JR%6^!s>&1f0O3S6_!sd,2f1O2S6`!sd$S6a!#H9%6a!sX&3f2O3S6b!s>%g02RG!t@%f1n20!w+'1!w,$000i2@1m!uO$@i2A1n!s1$A!u+&6^!w<$@!s+$Af0!u_,j!#<c$c!$R>%S6d!w;&!s9$O3S6eg02Rg!}S,tp+01Rp+01Q!}S&!#D>$p!#B`EpfoflfmfnfjfifsQ1~fk!}\J]!{@$!$L7/MO2S6fQ6A!s;/QO2S6g!{v'SQ6>!|2$!}i?t!{T&h!}i,k!xn$5a!t$/OO2S6!$#u&6TQ6N!|%$S6j!#?CF!$It%6kQ3JQ6?!}l0QQ6=!~~$S6l!}o>R!}oE!#4w$S6mQ5;!#4z$!#4m-5]!#4m%!}o$pQ6GfoQ2;fn!}V&Q!$^p$!y3+!u|%!#\-,!y$%!yr%2f0fkg02SFfk!#MT0D!#MW2g02U;S6o!{o$O2S6p!#Ma&g02UYS6q!#Lo8!#M}Yng02V=S6r!tY$3O2S6s!#MU%S6t!#N,As!#N,/S6uO7Q2:Q2e!#O^_!tO+Q6uO7O8!#O':i2B4__x1!w$$B!#3w&K!#4W$2Q1Kf0!#O:%!#OU'f!wj$Kf1!s?&!$aM,Bf0fnfhO2!#^-6!#sr%Dfk!xE$!x1/!#Z%$!x76Q!x$,Q!w{;!v|Ag02V`Q2j!#RZ'!vy&!xqQ6tg02WGS6v!sE7f3O6!t%/!sK94O6O8!wP=!wH%i2C4__p!wV%Ci2D4__p!#B_$D!vD,6n!wm,1O2f2O2f4!$fw-!wT%!s+$C!s+$Df0g02WkS6wQ1Kfo!x&$fof3fiO5!wt5!s+$?!x6&?i2E1H!s1$E!s7%!s2'012?!#9W&UQ3iO3Q!#;k9Q6Z!sF$!#;P9[!sc%!#;92\!s=$g02XHS6xQ6]!%I0'6yQ6xQ6!yA$!sR%`!sR$S6z!#:v&z!sH$b!sY'g02Xa!#:o>!#Fd$i2F1x!s1$F!t]&6y!v`$<!s+$FQ6d!s~$!}U$!#}c06H!#}cH!#Mn'6O1S6{O1S6|O1S6}!#MN+~O2S70!$<d'71!#}v%70O2S7!#}y&6IQ5GO3S73Q5I!tM+!#}i&73Q70Q19eS74!#}l-up+01Sp+01R!#<>%M!#<C'E!#<CDqfpfmfnfofkfjftQ1~flO1OIS75!#:-<!s+%GQ5]!#Fw%PQ6O!#;2-RO2S76!#90&mQ6>Q4zO4O4S77!#MY3k!#;~+lO1O2!#:}%!sr'PO2S78Q6lO4S79!#;pD!#=}$S7:Q3V!#=s%!#;p'SQ6MQ4TO4S7;O4S7<!#;s;S!#;s,S7=!u$1hQ5;!#=t$6iQ!#=V$S7>O4fqQ6IfpQ2;fo!$$j]!s%5!#[D1!s/$68O1S7?!#T{4!s$9S7@!s95A!#[\%7AO2O3S7BQ!$$m<!sf$!#[?%!$$`5!s/4!$~j+!tD3C!$$[%7C!tD%DO2S7E!#[a577!wf&!|7%FQ79O4S7GQ2;Q7>O4S7Hfq!#X@D1:Q!$1d&!tO%IO1S7!%$j'S7KO2S7L!x#,O7S7M!#Wp/7BO2S7!$OU26IO2Q7!$OU37B!#Wp@!ub$O4O2S7!$OU/!s^$7OO3dQ!$$P:!v0,3O2Q!{u'!z:&!#3M'!$$P'7DO3O3S7P!uR/!$$P-!v_$!sE:7M!$$PVQQ6N!~t&iQ6!$`X/SO2S7Q!|S,6>!|S$O4S7R!$$A27:!~t,m!~t%AO4Q6gQ!}p%!$Q9D!#4K%S7TQ3A!#4N%!~g+mQ6RQ4zO4S7UO4S7V!~g<T!~g0W!t406kQ5;!#4]$!#4P%O4S7XO4frQ7PfqQ2;fp!$$P073Q70f0O5!#]C>7RQ7FQ7SO4S7Y!xO$!sz$f0!sy6<Q7PQ7LQ5fQ6HQ7K!|g$D!#Y]%7K!$$D&!#9#%75!xa&L!#4U=!~+2!s2$!#h9%7Z!~,5[!#3K&[!~,%\!$Ay;!sd$!$Ay,8!sA&38O!$Zz'7]!~g0!~K%!s2&<Q!#7043U!#701O4S7^!~u6:Q!~Q,O2S7_!{[/!~K1\O2S7`!~K27LO2Q7`!~K4\!~KB]!~K+a!~K0\O1Q7a!$KK>!xj%!s2&VQ!z;53z!z;2O4S7bfrQ7_!z;8!$A<$2Q!$c]$7c!s1$6!t,$!$op'RQ2T!$gn%!s9-P!s9'47Q2Q!$d3&Q5C!sA+6!yz0^fqQ!w$/Q!$I}v!$R~/7d!s3/eO!ze4f!s95g!zx'g!zx%h!zx=fO!$Is:!t:$!$Is/7dO1S7iQ!$Is$7i!t'%jO4S7k!{CR!#4C-!$[c7!v,-!s>+!%8OA7lO2S7mO2S7n!|J4!#<>8:Q7I!sj-2S7o!|L=hO2S7p!|L3_O2Q7p!|L4h!|LBk!|L+q!|L0hO1Q7q!|L9!{i%o!{iB!$J#&7j!#;j$rQ7m!{t'r!u{&2UO2S7s!s4'vO2S7t!{j,7j!{j,f!$II/49Q70Q4;O2S7uQ!#J_&g02YBS7vQ18f0g02YgS7w!$^:$ZLS7xO2S7yO3Q!#JJ+Q!%>V23!wE%z!sz+Q!su$Q7uQ!sq$f0!zJ$!sh;RQ6~!$ol'!sh0f0!sg%Q7zO2S7{!sk75|Q70O1S7|Q71Q!$%@$7|Q70Q60Q6~!$%;~!$%;3!#Mk$}!$%;G7}!$%;S6~O2Q1KQ6~!$%;>!$%0$S7~!vh'0Q7|O3S80!$%6%70Q71Q72Q7|f0O6!#Sp$!wy'0Q7{O3g02[1!vv$O6!#?f1Q70O2!wu&S81Q5C!x,+6!xl081Q!wx+e!y-4!s@,7xg02\[O6!#DZ%70!#8Y$82g02^@S83Q70!$u93!t2&2Q7yO3S84Q!#Q80vp+01Tp+01S!#Q8%N!#Q='F!#Q=Grfqfnfo!%\R%u!#Cz&I!#;NJ7n!#;N485!~c2!#NL6!#6?,!%VP2O1S8!$%k&8!$%k$87g02_m!$%K5!sc$!%7@0!#MR/1!$\&&36O3S8!$[I&!tr%!#C\/!#6I/87O2S89!#6I2oO2Q89!#6I28!#|-A8!$YJ'8:!#6I-!s^$8:O!$d<VyQ6!%8,%78Q6!#|1/TO2S8;!wj,6>!wj$O4Q7F!sk07T!#I`+n!#I`$OO4Q76Q7U!x8%<!#I`A!#K7%S8=Q3\!#K:%!#I`'hQ6fQ5aO4S8>O4S8?!#I`;U!#I`-8!%9k07:!y{$!#KI,!ti%Afsf0frQ2;fq!#9_084!#I_&7~Q80!|=,w!t:$!vA$!|=&O!|B+G!|BKsfr!|>$qfmflfv!vZ'IQ8AfsQ7!ta-!#BXK!s/$!%@S/8B!{y5C!{y'!#Tj$8D!$}w24`!{_/!si$!{_$4!#IU$8!#U>0!xJ/8?Q!w<2!xP+7n!xP&F!wM7fs!#AY5!#_f+O2S8G!wj/!|r1DO2S8H!|r30O2Q8H!|r4D!|rB!#U0'8I!|r0DO1Q8I!|rW4TQ6!%>5$Q6gQ6SO4S8J!|u,UO2S8K!zd,6>!v=$!|u58=!|u,o!|u%TO4Q7QQ!{~%LO4S8M!|xC!%5s%8NQ3F!~O&!|x+kQ6P!~B$S8OO4S8P!|x<V!|x0Q!t:93z!#3`%n!~o2O4ftQ8GfsQ2;fr!#Ce67m!#:u%R!#CZ+8!%r/2Q7mO2S8S!#L[37l!#L[,7m!#L[-!sA'!#Co0m!#Co$8TQ!#B1%?!%GE$8U!s1$CQ8Ug02`YS8VQ1Ifrf0Q1_!#wO'!${G,a^S8W!s1%bGS8XQ1=g02beS8Yf0O1O!uJ$ZO2S8[Q2;i2G2bsn10112F00021112G00!s~%g02ceS8\!#Y4$S8]!#hM'8^!#DB27l!#DB&!sB&?Q1CO1S8_!sr$Cg02eEQ1gfl!|^%Q8_Q1EQ!uV-f0Q!tb$!t\68]O3i2H1o!tM$H!tJ&8\flO1!vO&8UQ3zQ!tq,Q2q!s:$;!sP,O2S8`O2!vL+Q!vG$Q!vB$Q8Yg02fi!tm&4O3g02hH!s5$6Q!w;%qQ7m!w<$g02j4!s8&l!%Yy+l!%]~/8aQ1]!s=+_Q7mf@Q!%B,%ZO1!th$!s]'O2S8b!~K%!sE&g02kaQ!sj$O2Q8bO3eQ2qg02mFS8cQ1_!sT%!s1$g02me!vy,3!%&S%g02oH!wa%g030fQ1]O1O2O1S8d!t:&!z7$8dO3eO<!#Dh-8S!#D`'e!zr&!#D`+!wy-!v7+8e!zM%!x/<`!#E'%!sc8T!scG!#ED%!}M'fQ83!|h-!ti'g031F!s}&fQ1_!t9$Z!y%$GS8gO5S8h!t\0!s5$Q8U!$ne/xp+01Vp+01U!#<N%P!#<S'H!#<SMtfsfpfqfrfnfmfw!#66&IS8!$'K&!#6,-8PQ!#4w1!#:J%!#@Z1j!#4l3!#=79!#U51!s2+!#X$,S8!%+B48!%+B&8!%+B$8mg0333g033_Q2s!#Ew,:Q4HO1!#=C/!%+T%S8n!#=F%5S8o!$HA;8JQ!#9p'!#7\'8!#rq&!#9~-!#9S$pQ2;Q8jO4S8qft!#Ve86|O1S8rO!#=Q,s!#87-S8t!#=T0mO2S8u!#=T18GO2Q8u!#=T3!%+^A!ub$!#=T$v!#=T/mO1Q8vO3dg034KQ1IQ2<fr!zc&8gQ!#6d$!ux$rQ1ng036;S8wQ1AO2Q1pQ!s1$g036dg037M!w5$9Q8nf!#>;CzQ6R!#;M%6Q6mO4S8x!#>;+VO2S8y!sR&7T!w;$O!#>;7N!#>;+p!vu%z!#=U$8;Q!#=D${!#joC!#?m%S8|Q3PQ6S!#>;-7:Q6i!x`$S8}O4S8~!#>;;W!#>;-9!ux1!|B&!#@#,!s$$5fu!#3I%8GQ5GO3ftQ2;O5fsO4!#>9%F!#B-%8tO2S91f0g038=Q91O1O!$SS&8iQ!z8$!yi/!#bwM2B!|p$92!s,%!%+{49!%+{&9!%+{$9!%+{<9!%+{1!%`t&32!#j$+96!#GQ0p!#3tA3F!#A_6!#G@4!|m097!|m/!|j095O2S98!|j3sO2Q98!|j39!%'XA!uC$!|j$99!|j/!s^$99!#G@J8xQ!{W+!zW+!#>f'!#PM$!zc$9:!{t18{O4S9;!va-~Q!z;53z!z;4fuQ97!z-$fs!#EB5fw!#:r$9<fw!#E@%9<!{\2fwO!%Sa'wQ47fw!#E&'48fw!%SW-Q4!#Ho&!#E&$9=Q1!%SB/p!%RU';S9>!$0h%!$;x'o!xB%?Q!$;{%9Q!%S3$p!%S36oO1Q9>Q!%S3'!#J4$!u1%9?O2Q!%S-$o!y@$6Q1RQ9?!u=$Q4AQ9?!%S%69?!%S%,o!%S%-9=!s9-!%Gd'o!%S%&9@!%S%%o!%S%59!tV'!%,h2yp+01Wp+01V!#>%%!#>-+I!#>-Puftfqfrfsfofnfx!vS'!#\q&!yPEP!yP2S9A!yS4!#3sB!s;+!s8'!%Hb&!#3g&!#T?49!#T?&9!#T?$9!#T?0!%R]'1MQ9B!#3z/!$`>'4I!#3z,E!#>,<!}1-9:Q8z!|l2Q2;Q!uj&!#=q5!#=t${!u&%F!u5,GO2S9H!|n/!#420DO2S9I!#42197O2Q9I!#423!#TLA9!#TL'9J!#42/DO1Q9J!#TLV5aQ6f!#=7%QQ6hO4S9K!#=7+WO2S9L!s^1!#4^,o!#4^,M!#4'&!#=T5!%BW'~fq!~@%N!#<n$8KQ8}O4S9O!#=TD!#?-$S9PQ3=Q6m!#=T/TQ78!x=$S9Q!$Ix=XO2S9R!$I{88F!s~$!#?:,O4S9SO4fvQ9HfuQ2;ft!#T[6!|x%!%SK'p!%SK-!#3`,G!$<<E:Q!yq,O2S9T!%:n19T!%:n'9H!$;s$9UQ5I!t++!#3x'UQ9T!#3t2z!uy$!xE$!#3t%!$Q=$p+01Jp!#3yNfvfufrfs!&D+%y!xG'I!x%69KQ!yX+9MQ9N!y;&S9VQ7FQ!xh'!w06!#ig6:!#3n,!#@r,9!%Fk'S9WO!#3j3X!#3j&X!#3j$Y!$85=!sf$!$856!s%2!t56ZQ!$7~$9Z!t5%[O2S9\!#4?59!$0}&9TO2S9]!u|0S9^fv!#41;!#6w2!s%$!$;L>S9_O2S9`!{$/S9a!#4T0YO2S9b!#4T2HO2Q9b!#4T3Y!#4TA\!#4T'c!#4T/YO1Q9cO!$8+=!v6,UO2!y13!{^+!$8+'9[O3O3S9d!}T1!t&,!vh$!sE:9a!$8+U6?Q6!$W0$Q8;Q6k!#mG-XO2S9e!s[1!#6&,p!#6&'!#5c+r!~E%fQ6Q!{y%g!$8U29PQ9f!#5D$8yQ9QO4S9h!#6&D!#7y$S9iQ3aQ6h!#6&-8=Q6g!}:$S9j!#6&=!y%$kQ!uM%lO2S9m!#605a!#7n/O4S9nO4fwQ9dfvQ2;fu!#6009UQ9T!$8LB9gQ9]Q!u]'9nO4S9ofwf0!sy6<Q9dQ9`Q5fQ9GQ9_!}5$[Q!$8L$9_!%9j+39e!&Rs/pftftQ1YQ1oQ!&g8-9R!&g-$9RO4Q1rO3S9pfmfdfc!sJ%g03;eS9q!s^/f1f0O4!ss6!vk+ZO2S9r!t$&r!t$+sO3g03<<Q1E!sa<[O2S9t!sa&tO4S9u!tG,2f1O4S9vO3Q!ta%9v!t%$!&D;/f3O2f0!t2?\O2S9w!t2&wO4S9x!t2,3f2O4S9y!$ez%!si:]O2S9z!si&zO4S9{!sU%f1!sq,6f5O4S9|!to37!$Ym&!tu+9{!s\,4f3O4S9}!tOA^O2S9~!tO&~O4S:0!si,5f4O4S:1!w6%VS:2!sn$D!s+$!&m9%Q1Df0f0i2I1pn200112I!$SW$122122i2J1e!z3$J!tP9_O2S:3!tP%:3O4S:4Q9|!$Un&1DQ:3f5O3Q!tK=1!tF7!tA?`O2S:5!tA$S:6Q:5O4S:7!un,7f6O4f1!tP,6f7!$k2&!so0aO2S:8!so&9f8!&Nr$!sM4bO2S::!sM&;f9!$cz+!sK-cO2S:<!sK&=!sD$!so%!sG'dO2S:>f:O3S:?!xx11!$_g+0122!u,'<f9!t`$:?!$e:-p+01eO2S:@!s9$!&Ln/!t^-fO2S:A!t^&B!#3?%2!u/,:@!sB&C!tz'!yy-:BQ:AO4S:D!vt,0f<!%8_$!t@;gO2S:E!s|&FO2i2K1EpB112Ki2L1l!tP$L!t94CQ:@O4S:G!s:/f;!t:$!t|%:A!tq7FQ:EO4S:H!s:/f0!trAhO2!to$!w7$!tg$M1h!tg$M!t/&:DQ:D!$c`0!t+&1DQ1YQ2_g03=3g03=_S:I!#5s$>HS:J!sG$^O2Q!s<$Q!s7&\!#ls%!s6']O2O3!}H$?1O2!$6/&O3!$im+3?]S:K!si$!s+$!$iy$3!%;S$!$6N$O4f!$6Z'O4!$e4`!$ig$4O2S:LQ2kg03@;!s?-!'#p%2!&F}&!#ho$:M!$ebJ!$jVBkQ:L!sr3!s[G!tO'!$eeFN4__x!{h%Ni2O4__x!#K%$O!xI-if2Q1kf1!y6&Q1if1f3!s/%!s@$3!yP,!$ez6N!s+$Of0p+01E!z1,jO2!~I-xfy!$f&8012Kf<f2f0O7!s4+3f8O7f;f0O6i2P2H!$fJ$Pi2Q2H!$h,$Qf:!$9Y'Qi2R2H!#3K$Rf0O1!s<$!s0-!s@$E!s6%012En2002!#6w$000101!|p$EQ1of0Q:1!#:O26!#4U/IQ9}O1f0Q2q!|F$1O2!t6&!$g{$Kf0O1!#=7&y!#=7$6w!sx15O2f0!$~;'0!tn,n21!$~Q'110!$fg%!sF%!}e%!#3T$g03@^!st$Q9pO2eO!'#i3pftO4g03BN!#Ow%{p+01Yp+01X!#Ow%!$dv$p!%FD'p!#O|Ifwfvfsftfufqfpfz!#F[&IQ20Q9ofwQ9`!#CD-S:Ng03D3S:OQ19Q19g03DMS:P!s4%Q!s/~!s//A!s%$JQ1E!#ItG9P!#Id+\O2S:Q!#IF,p!#;e&!&Bu,8;!#HV$:S!sL/f!$yu2!#JD,~!#JD4p+01AO1O2S:!$g_':Q78!t%&UO4O4Q9]!u+7:!tC,ZO2S:!&Ez%:WQ!sq06!s=&X!tt/dO2S:Y!sv38y!sR&Z!sP,^O2S:[!sJ,!#M8%S:\O4S:!%/s$!#Kv@!sq+[O2S:^!uv%6N!tq-!w0%S:_!#L9-!sE+9!%xT%:`!sq,_O2S:!&FF,6i!sJ&bO!%1T5:E!#LX$:cO2S:d!#LX4!t\/6g!sq&e!vO/!s`$f!vO4K!sR&g!sP,]O2S:hQ9iO4S:i!#km$!|i$Q9`!|l$Q2;!|o$!#b-%0Q21Q9TQ:d!yU$Q2Qf=f<f!sJ$I!y8,!s52f:f9f8f7f6f5Q7s!yt&p!#h@'p!$<u'p!~X0!#hQ$f4f3f2f1OO!th%!vH$g03DgO2S:j!tu'f0!#NL$!&v<$!#Mg&:HQ1rO3!u:$!%9Q$JQ1uQ!#3Q$!s8,HQ1If0O2S:k!s6$h!s6$p+01BQ:c!&m$-0Q:c!$-j&[Q1!vD$CO!&e}'ap+01XO1!s60Y!s62`!s62a!s62J!$/h-!';V0!tU,!&c{-~!sW04!#6m1p+01@f0O!&rf%!s$'i2S2m'pB012SO2i2T2t!#=3$TO2i2U2t5!s4$UO2i2V2t!%^5$VO2i2W2t!#=A$WO2i2X2a!#;c$XO2i2Y2a!sl%YO2i2Z2a!sl%ZO2i2[2a!sl%[O2i2\2a!sl%\O2i2]2a!#>K$]O2i2^2t!s4%^O2i2_2t!#;c$_O2i2`2t!#9k$!wB$VQ!#7_&!#7Q~!#7Q]8|Q!#3N&!},+aO2S:lQ:_!s;/e!#73=}!#738@!#73$mQ!#3Q%!#6zCYO2S:!$CH%:oQ:mQ:eO4Q:fQ!~\%!#5t8:WQ5]Q!#7;$UQ:]!#4c5A!#4c%pO2S:q!#4c45]Q:UO4Q!#:2':SQ:QQ9PO4S:r!#4#+E!#4#%D!#4#%C!#4#2q!vI$!#>c%c!#4&&H!v/,!s52!#4&5}!sK%!#3}Ap+01O!#4&0EQ!#3u$D!#3u<D!#3u'C!#3u3!s8+!#3k3AQ:p!#3k1p!#3k2B!#3k1W!#3;1!#3{2_!#3{AI!#3kR}!#3k?f~!#3h4!#3b&!#3\&!#3V&!#3P&!#3J&!#3D&!#3>&!#38&!#32&!#3+&!~~'!~x'!~r%p+01U!~d~!~d0!~[SNQ!#@y%!}:,`O2S:s!|]%!#@e4!~Q+|!#e|5~!~N%tQ:\!~N@9e!~A&uQ:t!}/+!|v%!~A:oQ4u!~k%3U!~k$!~A4@!~A&vO2S:w!~A54uQ:bO4Q:l!sz'_Q:^Q8|O4S:x!~A,D!~A&C!~A&B!~A3wp+01d!~A&bp+01a!~D%G!uz&!s2/!~>6|!sH%!~9Bp+01N!~>1D!~>&C!~>=G!~>+B!~>4B!~><@Q:v!~>2v!~>3A!~>2V!}f2!~N3^!~NBH!~>S|!~>A}!~>~!~>8p+01T!~6~!~,W=Q!#<+%Q:a!#<%'!}x;{!}x6}!}x%yQ9i!}x7:`Q:y!|U+!|D%!}g:uQ4P!~9%3U!~9$!}g4>!}g&zO2S:{!}g6PQ:\O4Q:s!sz'XQ:VQ8NO4S:|!}g,C!}g&B!}g&A!}g3{p+01c!}g&!#9c$!zP$p!#H~$~!#<`&!s2'!}j6{!sH%!}eBp+01M!}j1C!}j&B!}j<!#h}-:>!#j3%>!#o`%p+01A!~$4A!~$8f~Q:z!}}2z!}}3@!}}2U!}M2!~53]!~5BG!}}S{!}}A|!}}~!}}0!x-$!}uy!}lR7T!#;W&Q:[!#E]1!}l5z!}l6|!}l%}Q9P!}l8ZQ:}!|Z+!|I%!}l:`Q3t!~>%3U!~>$!}l4<!}l&~O2S;0!#{/5tQ9i!#4/$!sz&eQ:nQ8=O4S;1!}l,B!}l&A!}l&@!}l2;0p+01b!}l&!}g,^p!#dY$~!#<6&!s2/[!}o4z!s?%!}jBp+01L!}o1B!}o&A!}oE:=Q:<!}g-@!}g4@!}g9}Q:~!}g2~!}g/!'D[$!||-T!}42!}t3\!}tBF!}dSz!}dA{!}d~!}d$!ws$!}\p!}SS!#^r'Q:h!#Do1!}S5y!}S6{!}S$;2Q8|!}S8gQ;2!|A+!|0%!}S:ZQ3@!}}%3U!}}$!}S4:!}S%;3O2S;4!}S6@Q9P!#3n$!sz&UQ9eQ7TO4S;5!}S,A!}S&@Q2;f~!}P3!sI$a!}P&!}K,]p+01D!ui&!s23Zp+01Y!}S2y!sB%!}NBp+01K!}S1A!}S&@!}SF;Q::!}S&f~!}P0!s5,!}M1|Q;!{y2;3!}M0}!}M2S!|u2!}]3[!}]BE!}MSy!}MAz!}M{!we$!}Eg!}<R6k!#jn&Q:Q!#DD1!}<5x!}<6z!}<%6Q8N!}<8SQ;6!|&+!{q%!}<:gQ3w!}f%3U!}f$!}<48!}<&7O2S;8!}<6w!~j$Q:h!sz'bQ9LQ7:O4S;9!}<,@Q9`f~Q2;f}!}93!$-R$!}9&!}4,\p+01C!uf&!s23!#tn$p+01W!}<0x!sE%!}7Bp+01J!}<1@Q:j!tn%!}9B9Q:8!}9'}!}91}!}99{Q;7!}927!}90|!}92R!|a2!}I3Z!}IBD!}9Sx!}9Ay!}9s!wZ$!}1^!}$Sh!#qG&Q:^!#CX1!}$5w!}$6y!}$%:Q8=!}$8_Q;:!{n+!{]%!}$:SQ3I!}R%3U!}R$!}$45!}$&;O2S;<!}$6I!~V$Q:!$d9&:\Q8yQ6kO4S;!tm$O4f~Q9`f}Q2;f|!|}3<p+01_!|}&!|x,[p+01B!uc&!s23!|x%p!#fH'!}$-w!sH%!|{Bp+01I!}$,f~Q:j!tn%!#[B87!|o%|!|o1|!|o9zQ;;!|o2;!|o0{!|o2Q!|?2!}#3Y!}#BC!|oSw!|oAx!|ok!wA$!|gU!|^Sm!$$r&Q:V!#Bc1!|^5v!|^6x!|^%>Q7T!|^8XQ;>!{L+!{;%!|^:_Q3_!}0%3U!}0$!|^43!|^&?O2S;@!|^6_!~4$Q:^!s:&9iQ8K!$]l$;A!|^&}Q9`f|Q2;f{!|^3@p+01^!|^&!|Y,Zp+01A!uc&!s23!#|z7!|a+v!sK%!|\Bp+01H!|a-}Q:j!tq%!|a9!#:R%{!|a1{!|a9yQ;?!|a2?!|a0z!|a2P!|12!|q3!#}>BB!|aSv!|aAw!|ac!w9$!|YL!|PSS!$-[&Q:n!#Aw1!|P5u!|P6w!|P%BQ7:!|P8eQ;B!{>+!{,%!|P:XQ3!|z&3U!|z$!|P39~!|P&CO2S;D!|P6!}~%Q:V!|P'PQ8;!$}O$;E!|P&|Q9`f{Q2;fz!|P3Dp+01]!|P&!|K,Yp+01@!uc&!s23!#yH<!|S&u!sN%!|NBp+01G!|S-|Q:j!tt%!|S90!|S%z!|S1z!|S9xQ;C!|S2C!|S0y!|S2O!{{2!|c3!#y~BA!|SSu!|SAv!|S[!t[$!|KC!|BSQ!$9j&Q9e!#A91!|B5t!|B6v!|B%FQ6k!|B8UQ;F!{0+!zw%!|B:eQ4U!|l%3U!|l$!|B4z!|B&GO2S;H!#m#5U!}p$Q:n!s:'|Q7Q!%F$$;I!|B&{Q9`fzQ2;fy!|B3!zx$\!|B&!|=,Xf~!u`&!s/+p!#wF?!|<&t!sN%!|7Bp!&\%+!|?'{Q:j!tq%!|?89{!|?%y!|?1y!|?9wQ;G!|?2G!|?0x!|?2N!{g2!|O3!#x#B@!|?St!|?Au!|?S!tS$!|7:!|-ST!$?I&Q9L!#@a1!|-5s!|-6u!|-%JQ6h!|-8bQ;J!zt+!zc%!|-:UQ3|!|X%3U!|X$!|-4w!|-&KO2S;L!#9J5|!$jG$!$j:'8NQ76Q6QO4S;M!|-&zQ9`fyQ2;fx!|-3!{'$[!|-&!#V+-}!u`&!s/+p!#ub?!|-&s!sN%!|%Gp!$LS'!|1&zQ:j!tt%!|19x!|1%x!|11x!|19vQ;K!|12K!|10w!|12M!{Y2!|A3!#v3>!$@;1!|-Fs!|-At!|-Kf~!{{1!{rSO!$LY&Q8y!#@'1!{r5r!{r6t!{r%NQ6m!{r8\Q;N!z`+!zO%!{r:bQ3X!|D%3U!|D$!{r4t!{r&OO2S;P!{r6X!$qD$9LQ9!%sw&yQ9`fxQ2;fw!{a3!zw$Z!{a&!#Th,f|!uO&!s/+p!#sT?!{a&r!sN%!$U1Pp+01A!{d$yQ:j!tw%!{d9u!{d%w!{d1w!{d9uQ;O!{d2O!{d0v!{d2L!{D2!{t3!#t3>!$<41!{dFr!{dAs!{dCf}!{\$!{SSA!$Q]&Q8K!#?<1!{S5q!{S6s!{S%!#?e$!{S59iQ;Q!zA2!{S:\Q3L!${$%U!{}$!{S4r!{S&RO2S;S!{S6L!$zW/!{S$xQ9`fwQ2;fv!yZ$S;T!{V-!{$$Y!{V&!#];-{!uR&!s/+p!#qW?!{V&q!sN%!{QQp+01@f~OOfxQ:j!tz%!{V29sfv!{K1v!{K9tQ;R!{K2R!{K0u!{K2K!{'2!{[3!#r1>!$9A1!{KFq!sW/S;U!{N5r!{N;fug03FZS;V!{B&:N!x6,9mp!$b2,!#OF,!$aO'!s/+p!#lQ?!x6&p!sN%!x1Sf}OOfwQ:j!$~v/!#4c0!$4U-9k!$y4%kO!#YX%ufuO3S;W!xW,!s8&X!s8$H!s8$O2S;Y!xd,ufsQ9lO4S;Z!w>,uQ9l!xg0t!xg2J!xG2!xw3!#m_>!$4'1!xg-S;[!tR/!xj/p!#570S;\!xj3qfuO4S;]O2S;^O2S;_O2S;`O2S;aO2S;bO!%Gr$DQ2P!v`$!xv$!~-y!#3{$2WO2!~6p!#42$!'<B-!#7L$!{,tt!{,t2Q2TQ2uO6Q;VQ;WQ;bfe!s1$XQ;afd!s1$YQ;`fm!s1$ZQ;_fi!s1$[Q;^fk!s1$\Q;]!x21!y@$vQ2WQ;U!';z'D!t:'!~l$!s$J!$mw~!$mw'Q:NOJeO4i2a3MR!$rr$aOBi2b3sf!&Z<$bOB!s-'!s0,!$qS$!s@/!s2'!s+$!&Zp'!&Z|2n0112;01!&wZ$!$sU'!sJ%;OBQ5}!&-e+!#6&%Ei2c3ms!$a&$cO6!t^<!s-'!$_N$!$WI$fYfTO7i2d5ATOPR!sF$d!&l{+dp!yD2{fz!+=H7`f_f\f]f^fZfYfcQ1~f[!+Jc,!']R'!%7g,BO!'?w-!&--/bfa!sj+!+>kD!'?b$OOf`Q29f_Q2;f^!}/&ei2e2_H!ug$ei2f2NL!s2$f!&]0$n2011!$w7%21!$up-i2g2LK!s2$g!sR=i2h2S!t+%hi2i2G!$xF$i!sX+0!t+;j2A!sR%j!sREk2G!u+%k!sREl2CX!s2$l!sREm2WF!s2$m!sR?2!sR$n2WM!s2$ni2o2MU!s2$oi2p3S!yL&pi2q4LOL!{0%qi2r2LO!s2$ri2s2ST!s2$s!s+$0i2t2F!uw%ti2u2H!uW%ui2v2MI!s2$vi2w2M!sJ%wi2x2TP!s2$xi2y4errv!s4$yi2z2s!+0q$zi2{3le!&n}${i2|2l!%uj$|i2}4junk!s4$}!s+$@i2~2fc!s2$~i301!v%$30i312q1!s2$1i322q!vM$32i332bw!s2$3i342ra!s2$4i352!&l>$3!$j2$!u^%U!s+$V!s+$Wi363s1!sK%6i373s1!s|%7i382s9!s2$8i392s8!s2$9i3:2s7!s2$:i3;2s6!s2$;i3<2s!t6$3<i3=2s4!s2$=i3>2s3!s2$>i3?2s!~y$3?!tN$!y#%Y!s+$!%rL$[!s+$\!s+$]i3@2s!tk%@i3A2s!tj%A!sD$^!s+$_!s+$`!s+$1i3B2gp!sJ$Bi3C2s!s2%Co").
Qed.

(* [comment removed for export] *)
Lemma rerrno_avoids_repfoot : forall st m a, rmrep st m -> 470924 <= a < 470928 -> ~ rrepfoot st a.
Proof.
  intros st m a MR Ha. pose proof MR as (WF & _). pose proof WF as (Hres & WR & DJ & WA & WG).
  intros [C|[C|[C|[C|[C|[C|[C|[C|C]]]]]]]].
  - unfold RCTX in C. lia.
  - unfold RMLOCK in C. lia.
  - unfold RNEED_LOCKS in C. lia.
  - unfold RPAGE_SIZE in C. lia.
  - destruct C as (ak & ar & Hak & Hin).
    destruct (rarea_conc st ak ar WF Hak) as (ra & Hra & Ca & Sa0 & Sa1 & SaL & NK & RB0 & RBAL & RBC).
    destruct (WR _ _ Hra) as (_ & _ & _ & _ & RF). destruct (rreserved_disjoint _ _ RF) as [D1 D2]. pose proof (round_up_pg_ge (r_len ra)). lia.
  - destruct C as (b & gh & Hb & Hin).
    destruct (rgroup_conc st b gh WF Hb) as (rb & Hrb & Cb & Krb & Sb0 & Sb1 & SbA & RB0 & RBC).
    destruct (WR _ _ Hrb) as (_ & _ & _ & _ & RF). destruct (rreserved_disjoint _ _ RF) as [D1 D2]. pose proof (round_up_pg_ge (r_len rb)). lia.
  - destruct C as (rid & r & v & Hr & Hk & Hin & HC).
    destruct (WR _ _ Hr) as (_ & _ & _ & _ & RF). destruct (rreserved_disjoint _ _ RF) as [D1 D2]. lia.
  - unfold RGOT_SSP in C. lia.
  - unfold RSSP_GUARD in C. lia.
Qed.

Lemma rmrep_transport_frame_errno : forall st m m' (sp : Z),
  rmrep st m -> munch [(sp - 48, sp); (470924, 470928)]%Z m m' -> wmono (run_segments psegs rc_inp rc_sp rc_mb) m m' -> ATOP <= sp - 48 -> rmrep st m'.
Proof.
  intros st m m' sp MR MU WM HS. eapply rmrep_transport_unowned; [exact MR | exact MU | exact WM |].
  apply ivs_avoid_cons; [| apply ivs_avoid_cons; [| apply ivs_avoid_nil]].
  - intros a Ha. pose proof MR as (WF & _). pose proof WF as (Hres & WR & DJ & WA & WG). atop_facts.
    intros [C|[C|[C|[C|[C|[C|[C|[C|C]]]]]]]].
    + unfold RCTX in C. lia.
    + unfold RMLOCK in C. lia.
    + unfold RNEED_LOCKS in C. lia.
    + unfold RPAGE_SIZE in C. lia.
    + destruct C as (ak & ar & Hak & Hin).
      destruct (rarea_conc st ak ar WF Hak) as (ra & Hra & Ca & Sa0 & Sa1 & SaL & NK & RB0 & RBAL & RBC). atop_facts. lia.
    + destruct C as (b & gh & Hb & Hin).
      destruct (rgroup_conc st b gh WF Hb) as (rb & Hrb & Cb & Krb & Sb0 & Sb1 & SbA & RB0 & RBC). atop_facts. lia.
    + destruct C as (rid & r & v & Hr & Hk & Hin & HC).
      destruct (WR _ _ Hr) as (_ & _ & _ & RBC & _). atop_facts. lia.
    + unfold RGOT_SSP in C. lia.
    + unfold RSSP_GUARD in C. lia.
  - intros a Ha. eapply rerrno_avoids_repfoot; [exact MR | exact Ha].
Qed.

(* [comment removed for export] *)
Lemma rfree_fin1 : forall (sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 x1 ra ew bw lw e' : word) F fc
    (m : word -> option byte) (junk : list byte) (lo : Z) (st : mstate) (errv : word),
  tp = Z_to_bv 64 RATP ->
  rmrep st m -> mem_inv (run_segments psegs rc_inp rc_sp rc_mb) m ->
  rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m (bv_unsigned sp + -48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  le4 ew = le4 errv ->
  rw_cells (run_segments psegs rc_inp rc_sp rc_mb) m (errno_addr tp) [C4 e'] ->
  stk (run_segments psegs rc_inp rc_sp rc_mb) m lo (bv_unsigned sp + -48) -> ATOP <= lo -> lo <= bv_unsigned sp - 48 ->
  evt (run_segments psegs rc_inp rc_sp rc_mb) (rffin_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo [(bv_unsigned sp - 48, bv_unsigned sp); (470924, 470928)]%Z m st errv)
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 bw lw a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 (errno_addr tp)) ew s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x19674) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
Proof.
  intros until errv. intros TP MR MI FR EW ERR ST LO LOLE.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (470924, 470928)]%Z m) as MU.
  pose proof (wmono_refl (run_segments psegs rc_inp rc_sp rc_mb) m) as WM.
  unfold RATP in *. atop_facts. subst tp.
  rewrite (unsigned_lit 471088) in ERR by lia. change (471088 + -164) with 470924 in ERR.
  rewrite (unsigned_lit 471088) by lia. change (471088 + -164) with 470924.
  (* [comment removed for export] *)
  st1.
  (* [comment removed for export] *)
  st1. st1. st1. st1. st1. st1. st1. st1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MR2 : rmrep st mX) by (eapply (rmrep_transport_frame_errno st m mX (bv_unsigned sp)); [exact MR | exact MU | exact WM | atop_facts; lia]) end.
  release_frame FR ST (bv_unsigned sp).
  apply evt_done. unfold rffin_post. do 16 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [| exact MR2].
  rewrite (unsigned_lit 471088) by lia. change (471088 + -164) with 470924.
  eapply rw_cells_congr; [| | | exact ERR]; [cbn [cells_bytes cbytes app]; rewrite EW; reflexivity| reflexivity| cbn; tauto].
Qed.
End CANSEC1.
End RF_free_C.
