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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MallocTree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM12.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM07.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Malloc.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require RMallocRep.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require RMallocTree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require RMallocKit_B.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require PM02.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require PM01.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM03.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require PM21.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_PM17 () := KReplay.lz_vm "#$kLI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00!sH<4list!sF/!uq4Z00I99OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libNubsan_agrees_alloc_forced_only4Spec6M!s>$6mstate!tt45Logic2eq00C!x+@7Z_to_bvC:!tvuUnpW7PlainU8:R!u#%Rep4RATP!t>~!t>35rmrepC!wOu3Lib3Mem7mem_inv!z[;?!s<23Run<run_segments!v'~!v'$4PImg5psegsC8!t9t6RunCtx6rc_inp!t/}5rc_s!t-~5rc_mb!|W83and00C56Stdlib6ZArith6BinInt1Z2lt!#5W=Z01!s`<3pow!sa@2!zvz4Step8rw_cells!tn=add!#3G@;bv_unsigned!u@@3K!#6G@2I!u`y5Cells4cell00K!t2~!t2&5!u^<3nat!#;--!sE71!tp~!tp'1!wPB!tR~!tR+!{>{5Frame3stk!}d>e!tKz8RunConst4ATOP!|c=sub!|cAD!|c-_in_range!sYA:bv_modulus!vy~me:munch_refl!#AP<prod!#DC-!sF81!tv~me5!tv$!v%~me:wmono!v%$!uA~me5!t6$!#Ah~!#Ah1;rregions_wf!tE~!tE39rmrep_ctx!tC~!tC3=!tC%globals!w'~!w'5!tG$area!tE~!tE4<!uf&roup!tF~!tF;shadow!#@czExec3evtC<!uN~nU84PM179RF_free_C7CANSEC1:rfmun_post!vxv!#OY%4MM159!vv+2wz!vlz6MState2MS!#=B~e3mkRK!#T4B!#>mv6Common8PropExec7seg_rom!{{~!{{36RMLOCK!#3|~!#3|2RNEED_LOCKS!#Cm~!#Cm%4!{n~!{n2b8!#SM~!#SM':RPAGE_SIZE!w}~!w}38RGOT_SS!#Y-~!#Y-2:RSSP_GUARD!#GV~onst3CAN!~@}7RunDraw:atop!#Gr&!#U<58eq_ind_r!sD86!sD%!#6k~te<!#Il'lit!#J_;>pow_pos_nonneg!#WY74True!#WZ=:pow!sf+!sJ&9micromega:ZM!s1';!s_%!ua$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'0C!su;5eKind!#Kd<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!#Y>>!uO$!smJ5!t_E7!w$<8B!uN&C!yQ@CZ!sT$Checker_soundK!zk72eq!#kQ=4bool!#P]>!sF$1!tZA=!tZ0C!zg<4f!~C}8StepFast;sf_evt_stepK!#plC1!#V'A!#l1%_obligation_1K!#p7?5Instr5instr08!sRHaluop0!s~B!#q7&4tree02!sSO1!#D2C1!#j~J>!t,$!sE+:fetch_word!yYB2!t0Z8is_ecallI!w<M0!#tyADecodeC:d!s-$_any!zS~!zS$8sf_congTK!u|Y>machine_result01I!snY=!sn'!#u1%!vGA3Sem5alu64!#xjH4sext!#>=;trans!#K2~!#K2%8alu_addi!#?5~te=!~y'plus0!uN~!uN'6v!uL%!#4_?9bv_!#@t$!#U^zStep@!ur'lit_self!#AA;7add_0_r!#Pr~!#Pr&v_auipc!tZ<6shiftl!v7~pF!#E:'!v@'add_r!wzA6!sM%!xGEconcat!vi~!vi+b!vi%!#;0M!#vK~pD!vu7!~=~ate;lit!x'$lit!u}N3!#9@~Fast:sf!#6H$MR!#:S~!#:S-1!t7~!t7$7sf_btgt!yY{!{9$evt_cutC;!t2t!#cE221;RF_get_meta<runlock!#cA$!tL~!tLAspec!#=1+7Classes9MorphismsNReflexive_partial_app_m!sF&!sa?:respectful!sM-Program6Basics4flip!sD=impl!#@aJ<MemImageType7S!$1^$00!tp?@r!uS,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!s]5?Relation!s6&>flip_R!sWNimpl!sW?!tg,?eq!uk&!u;&!#65~e6ret_pc!#[+;sym!#7^~te;!tO%_even!#7^M5!sRG;branch_cond!#MI<!#G:06bv_eqb!#H7D2w0!#6f~Fast<sf_!u9&!#A]=3eqb!#Az<eqb_eq!xN89False_ind!#hh~!#hh/;wz!$58,!#Vv:1t02!#\aE8!#ZUD2!#[GH!#]wF3!#b975!vb$!#4|-!sC-3no!#c?<7eqb_neq!#EBEnd!sKEnot!zrG1!~+~!~+-fol!#Cv~ate6w1_li!#H'~!#H'&9b_addsex!#E-N4!#Y5Y=ov_read_bytes!$4UDextrac!$Ai>N!#[sL6BvBase@le!tM%_to_wor!x8{3Mem4sx3!$:^{Cells6c!vi%!u:}3le4!t,~@sext!xW'_!t:}!#V$$!$FE&!zD%at!wb~ls7cell_at!#ie;3nat00!tR~ls5csize!x-~2wa!#=5<of_n!w'|!#?//load_goal!#4tM6!sRHmsize!#SP~!#SP$?sf_install!uC$I!#;5C4core00K!sOJ!#DPI9bvmap_se!w}~!w}%7sf!$AH$!$$w~!$$w0D!$9Q$transport_high!#s$'5Lists4List2In!$^f8or!#AD97f_equalK!#tJ?!#|Q/!#CED5Psatz06!sOK2!tLN1!#Ex?3!#ETD!$1h~!$1h06W!wo%!#8hyExec8evt_done!#zT9x!#zT3!s@,0!$3U~!$3U'=rmunmap_entry!tu83and01".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module RF_am_K.
(* [comment removed for export] *)
From Stdlib Require Import ZArith. From Stdlib Require Import NArith. From Stdlib Require Import List. From Stdlib Require Import Lia. From Stdlib Require Import Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase. From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics. From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType. From LinuxProcessSemantics.LinuxProcessSem Require Import State. From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude. From LinuxProcessSemantics.Riscv Require Import Instr. From LinuxProcessSemantics.Riscv Require Import Decode. From LinuxProcessSemantics.Riscv Require Import DecodeC. From LinuxProcessSemantics.Riscv Require Import Sem. From LinuxProcessSemantics.Riscv Require Import Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SysStep. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Walk. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.F_malloc_free. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM12. Import MM12. Import MM12.MallocModel_B. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM07. Import MM07. Import MM07.F_ntf_B. Import MM07.F_am_K.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM09. Import SM09. Import SM09.STree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Malloc. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require SM08. Import SM08. Import SM08.MallocCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RMallocRep. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RMallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RMallocKit_B. Import PM02. Import PM02.RMallocKit_B3.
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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM15. Import MM15. Import MM15.F_malloc_free. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MM03. Import MM03. Import MM03.F_free_C.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RMallocRep. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RMallocTree. From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.PlainU8 Require Import RMallocKit_B. Import PM02. Import PM02.RMallocKit_B3. Import PM21. Import PM21.RF_get_meta. Import PM21.RF_mm_syscalls.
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
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x1a91c) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
Proof.
  intros until errv. intros TP MR MI FR ERR ST LO LOLE.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m) as MU.
  pose proof (wmono_refl (run_segments psegs rc_inp rc_sp rc_mb) m) as WM.
  pose proof MR as (WF & CX & GL & AR & GR & SH). destruct GL as (LK & NL & _).
  unfold RMLOCK, RNEED_LOCKS, RATP in *. atop_facts. subst tp.
  rewrite (unsigned_lit 475904) in ERR by lia. change (475904 + -164) with 475740 in ERR.
  (* [comment removed for export] *)
  st1. st1. st1. st1.
  (* [comment removed for export] *)
  st1.
  eapply evt_cut.
  { eapply runlock_spec; rewrite unsigned_lit by lia; [reflexivity| exact LK]. }
  intros ms' ->.
  replace (ret_pc (Z_to_bv 64 0x1a930)) with (Z_to_bv 64 0x1a930) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]).
  (* [comment removed for export] *)
  st1. if_cases K; zify_cond K. 2:{ exfalso. apply K. reflexivity. }
  st1. st1. st1. st1. st1. st1. st1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MR2 : rmrep st mX)
      by (eapply rmrep_transport_high; [exact MR | exact MU | exact WM | intros l h [E|[]]; inversion E; subst; atop_facts; lia]) end.
  release_frame FR ST (bv_unsigned sp).
  apply evt_done. unfold rffin_post. do 16 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [| exact MR2].
  rewrite (unsigned_lit 475904) by lia. change (475904 + -164) with 475740. exact ERR.
Qed.

(* [comment removed for export] *)
Definition rfmun_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (junk : list byte) (m : word -> option byte) (st : mstate) (errv bw lw : word) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (Z_to_bv 64 0x1a94c) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 bw lw bw lw a2 a3 a4 a5 a6 a7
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
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x1a91c) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
Proof.
  ltac2:(KReplay.run1z (kr_t_PM17 ()) [] "#,5#p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%~:Q1:g002;Q!tz$2gS1;!tq$!ti&<O1S1=Q1:O2Q10Q11Q!tm%>O1S1?!sc%3LS1@!sD'5!s^%AO1pB1!v&$Bg003nS1CQ1AO1S1Dg004NS1EQ1Eg004l!sl%6TS1FQ1:fVg006nS1GQ19g007TO2O3g009DS1Hp,4RCa1p,2rcf2f6O4g00;5S1Ig00<Xg00=Qg00?<!sO&O1g00@]!s4/B=!s4+O4S1Jf7O2g00C]S1Kg00D8S1Lg00DTS1Mf5O2Q1Lf5g00E2g00EOS1N!v?/OQ1NQ!wt%PO2S1QO2!su$EmS1RQ1Jf9g00GRS1Sg00GoS1TQ19f\!sJ$HYS1U!y01;!t#+VO1S1W!s2%XO1S1Y!sZ$I7S1Zg00IWS1[g00K;S1\g00L_S1]Q!s%7g00M>S1^!sq%_!s,%`O1!s$%S1af8O2Q1ZQ!sv$M]S1bfMO1!s8%Q1bfN!s3/U!s3/V!s3/?!v|$OAS1cQ1[O1O3!s$-4Q!v+%:Q1SQ!uz%[O2Q!uu,;!s/'!z0$dO1S1e!tn%f!s,%g!ts-OaS1hf5O1Q!t:,4g00QES1iQ1Jf;f9!t7,^O2Q1YO2!sI$RfS1jg00SBS1k!y]$O1f!{D$jf;g00TgS1l!s_&`O2!xL$!wE$m!xG&UDQ19faO2Q1KQ1jQ1M!sT&aO2S1n!yF$Q1ng00V7Q19O1!s^&V`Q!x#$XHS1oQ!{d$O2S1pg00XhS1q!s9%Q!tK+bO2S1rQ1mO2Q1rO4!ua$pO1S1sO3S1tf?!s}$YHS1uQ1tf?f?!|5$ZkQ1Jf@!sC$\SS1v!s5$f@O3f:Q!|O2=fAO4Q!{]$^6S1w!sC0>O3!sA%_mS1x!sA1fB!s^'abS1y!sC0B!s^'c[S1z!s^;eRS1{!sC&!s>$3g00gJS1|!s;0O2!s$%g00iBS1}Q1Jg00jbS1~fIfffefdf`f_fXfWfVfUfTfSfRfQfPfOfEfDfAfBfCf?f>fHg00ldS20f@O1OIg00nPS21g0101S22fJQ1GQ1!yM-fO2S23!yP%2!t7$cfbfafGfFfHQ!sn%f^f]f\f[fZfY!tR8NfMfLfKOOfE!t-'N!{Y-;!{_-!{k/;!s+'VO1S24O1S25!}h'O1S26O1S27!s8,!s$$2S28fDg011RS29Q1:O1S2:fCg0124Q1JO1S2;O7O3f0Q!xZ2@!wz$Q!xU2AfE!wu$Q!xP2E!sT&z!sT:!xF+A!sQ%|!s60!xA'!t?6BfF!t?8F!t?8!sT,!t?+B!sQ%|!s60!t='}Q1JQ1~fMfjfifh!x?$!x&7IfHfEfFfGfCfBfLQ20fDO1OIQ21Q22fN!y?3j!#3f&2!s}$g!zU$KfJ!sa+!yM$`f_!yDCOOfIQ28fHQ2:fGQ!ws,!vD1DfH!vD8I!vD8EfI!vD3E!sQ%|!s60!w[-!s}1J!s}8FfJ!s}3F!sQ%|!s60!wA1Qfnfmfl!vD$!v/7MfLfIfJfK!|t$PQ20fH!wA-R!wA3n!wA,mflfk!xH$OfN!sa+!#3%%c!wICOOfMQ28fLQ2:fK!wA-!v&1L!v&8IfM!v&3IfM!v&0!s6$!w#+!se1JfN!se3JfN!se0!s6$!vg/Ufrfqfp!uj$!uU7QfPfMfNfO!zG$TQ20fL!vg-V!vg3r!vg,qfpfo!wn$SfR!sa+!|B&g!voCOOfQQ28fPQ2:fO!vg-!uj1LfP!uj3MfQ!uj0!s6$!vO&!sK+NfR!sK0!s6&!v5'Yfvfuft!u8$!t{7UfTfQfRfS!y;$XQ20fP!v5-Z!v53v!v5,uftfs!w<$WfV!sa+!{6&k!v=COOfUQ28fTQ2:fS!v5-!uP+PfT!uP0QfU!z'&RQ1JfVg013_S2<!#BO&hQ20Q1MO1!#A<-S2=!vu&!s[+5QS2>!#Ap&17Hg018l!s_6?!s_3:XS2@!#Ce'!t<$N!#F'0!s%%8O1S2AO1S2B!#:/0!t+/C!t+3<HS2D!t+/g01><S2E!s`3FO!#Dj&VQ2E!sX+g01@2!yb$!sW3GO4!#8@2]fzfyfx!x0$!ws7YfXfUfVfW!{Y$\Q20fT!y,-^!y,3z!y,,yfxfw!z4$[fZ!sa+!}T&o!y5COOfYQ28fXQ2:fW!y,'9!ug&XQ2<Q!x@1YQ2>Q!wr1YQ2@Q!w#1YQ2DQ!vX-YQ2EQ!v7/!sO'Z!su5Z!su5Z!su2Z!su/!w+,af~f}f|!v/$!ur7]f\fYfZf[!|P$`Q20fX!w+-b!w+3~!w+,}f|f{!x3$_f^!sa+!~K&s!w4COOf]Q28f\Q2:f[!}3-!uD$\!uz5]!uz5]!uz2]!uz/g01AV!zK&!sY$j!|::!s%V;!s%:!sA>!s%5!#Pb$2HO1S2I!}\1S2J!s1,K!sB1!s$WQ!#Mm'O2!v#$!s5'!v1~!v1&;Q!u7g!x?&CCS2LQ1:!#I,3!t^;!s822Q!w5%M!s~'S2N!s,%O!tD7S2PO2S2Q!t@$!yx$`!{p,0O2Q!#R_+Q1hf[!#5J0RO4!}>,gp+01Ep+01Df1!}J$!|67cfbf_f`fa!}N$fQ20f^!}D-h!}D2!sz$!}G+S2S!t-&p+01Bp+01Ap+01@!}#$!ss'!}k+!#5y&!}b:OOfcQ28fbQ2:fa!}V&i203ERRpB1120i212tppB0121!v=&_!ti+Q2QO2S2T!vA$S2U!vD,Z!#Ux21CaS2VQ1EQ2TQ1E!sq&aQ1Sf0!se&W!se,\!se1i221z!tR$2f0Q2Pg01D=S2X!s1%EhQ1OQ1!x4$YQ1LQ1MQ1O!{j&M!s?$!s<'QO2!#^[$!#^a%2Z!sK'OO2S2[g01FPS2\g01Fl!s|%f1O3pB0000i232Ha!tU$3S2]Q2[Q2\!sf'!t$/!sF$^Q1cg01GPS2_O1Q1CQ2_O1g01H<S2`Q1E!s3%ZS2a!s3'I8S2bg01I\S2c!s;'JGS2dg01JfS2eQ2eg01KFS2fg01KfS2gQ!sQ&Q2dQ!sG$Q!sB$LJS2hQ1Eg01M5S2i!w:$MO2S2jg01MXS2kQ!s<%!{e%l!wk$N?S2mO7Q!s}9Q!sx$Q2lg01N_S2ng01OF!s9$!t-%!w;$9O3S2oO4Q2mO7O7g01Oi!st,fO2S2pg01PKf0f2g01Q=S2qg01QWS2rg01R7S2sO2Q1FQ!s6%Wf0f2O2Q2sO3dg01SC!uC%f!y2$S2ti244__ffpB2124i258__varmap!s8$5i265__wit!s5$6!#8v&M!uq$Q1LQ2P!x/$O2f0i277__arith!sT$7i287__sat12!s7$8i29!s7&3!s7$9O2S2uO6!#3C-2P!{:&vQ2R!vx$SbS2w!#3,4Q2Q!#3-U2fhQ!~f&Q2Q!~gxg01UNS2xQ1>Q1N!#6h0;!#7-6!s2+eO1S2yO1S2z!#6c-{!#6v4|g01V1S2}Q1>Q2|O2O3S2~g01VdS30g01WPS31Q2xQ1=!tS$5O1S32Q2}!s7&!s{$2O3!sI-dO1S33!sI&33!sz$34!sG$1Q1WO1S35!xi$}Q!s/$!sG%6O4S37!sg$4O1S38Q21g01X<S39Q1:Q!s+@g01Xi!#[;$3:g01YVS3;Q1:fiO2S3<Q3:O4Q!s8%yO2S3=!s8-!wx$O2S3>!sx':!sQ&qO2!sN$S3?!sS/DO2S3@!tS1!sY'uO2S3A!s\&B!s;%!yL'2!sS3mO2S3C!sS&DO4!tr+hO2S3E!uc7!sa'wO2S3F!sa&G!s;&d!t15o!u9+H!u9/BO2S3I!t%9sO2S3J!s\&K!s;&{O2S3L!sQ3kO2S3M!sQ&NO4S3O!u<$2!wu>!sb'xO2S3P!sb&Q!s;&fO2S3R!sQ3pO2S3S!sQ&T!u>'!#;@$3U!t,9tO2S3V!sZ&W!s;&|O2S3X!sQ3lO2S3Y!sQ&ZO4S3[!t2,S!vr,!t57vO2S3\!sb&]Q!u25n!wG+^!wG/AO2S3_!sz9r!sY+`!s8&zO2S3a!sN3jO2S3b!sQ&cO4!s$%fc!#C;<;Q27O1S3!}X$eO1S3f!~k+2S3g!#?k-Q2qQ1@Q1?O1S3h!tA$?Q2~O2S3i!#8i$3hg01Z8S3jQ1JQ28O2Q3iO3dQ2q!#9,$[:S3!y9$l!#9@'[ZS3mQ2~O1Q3k!sR&1@Q1og01\ZS3n!#m0$3oO1S3pQ3;Q3oQ1qQ!s?$Q37Q38O4O2S3q!tR&pg01]FS3r!s{&q!#:?$^7S3sQ!#x0%1_`S3tg01`hS3uQ21!z\=!s+%cQ3a!#3$%_Q3`!x#/!tl$v!sO']!y='0f_!vb%wQ3^O4O4S3xQ3<!s}1!{L'eO2Q!{-,p+01CO2S3yQ3[!sa%z!|PC!#4n$S3{!sx&0O2S3|Q3?O4S3}Q!{{,!#41%f}O2S3~Q3DO4S40!{E+!#Fe4F!#Fe'O2S4!vH2!#3o&gO2S42Q!#3Z$IQ3OO4S43!z<$dQ3gfcQ2:fb!#FJ$2i2:1tpB012:g01aoS44Q31ffg01bWS45Q35Q19Q36O3S4!s'$7!sC$cBS48Q1:Q47!tv,23!#9#$2!sI%`S49ffQ35!se$g01eLS4:ffO1O6O5Q2L!xn%g8S4;!#7,%g01hbS4<!s[&2S4=O2S4>!v,$F!vk$!x='3i2;1b!u1$;S4?!su$E!#HE&!#7z%S4@!s;$F!vm+!wS$4A!sk+!#G[$!tZ%!s]&Q4?!{_$!#8i,!uX%4@O2g01iJS4B!sB'1O6Q1SQ4@!up$g01k7S4CQ4@!s@%F!x604@Q4=O2O2!sd'3e!sI&4>!s9-!wI$!t[+!w;$DQ4!uL'!vn'!t,+4D!s@'1:eO3Q!#A}'h!yI$!{~$!#A<%@f~!#@u7dfcf`fafbf^f]fg!v<'!#9z'!{Y;{Q42!{>$Q3UQ!zx$41Q43O4S4E!z,4Q!#AcA!#Au:;!#|h$4F!#AW34G!s95HQ!#Ae$4HO2O3S4IQ30Q!#A[/;!#@R$4JO1S4K!#Ac+!st$!#Ac/4FO1S4L!sI&4L!sD$36O4S4MQ38!#4Z3!#3[7w!#3T%!#3G&Q2:Q!v<&!#vu4!#8A+S4NO2S4O!}e/Q2qQ!#8<'4IO2S4P!#8<&Q!#87$3gO2Q4PO3dQ!#8#&Q3mQ4I!#7z-!#7b4!uF$O4O2S4Q!#7b&Q3r!s^%4Q!su$!#7X%Q3tQ!#7NGNQ3L!#7N%IQ3K!#6P-FO2S4R!#4g1Q20f`!}l%SQ3HO4O4S4TQ3b!sN'}Q3@!y|$S4U!#@VD!#8r$S4VQ3E!#8u%!#6w'!#8h%f~O2S4WQ3^O4S4XO4S4Y!#6z;G!#6z/Z!xV4E!xV2S4[O4feQ4OfdQ2:fc!#6p%!#6k$!~C,_!~C&!s2&f0!#5q,kXQ4Og01mCQ4<Q11!#J[$4\Q2xQ4\!yP'!#Zq$!#^{%S4]O1S4^Q2}Q4\Q4^!{m%_O!$+_$W!w#%`O2S4aQ!#6T,!zJ5!s/J!|V%b!tL'c!}I3!s$,S4dO2S4e!#6t%;S4fQ!#]_/SQ4`Q4NO2O2Q4f!#7'%4e!#7#'!sG%!#81$4O!wQ'gg01mcQ4NQ4`O2!#5m+gQ4e!#6`,a!s5%g01oVS4h!sj%Q45Q1>Q19g020;Q1>Q4\Q35Q4_Q1G!#Lo'5O3O3S4ig020c!s\$_!t7/iQ4e!#6z2i!yI$!{R$!#6z%!#Q3%!#Pv6efdfafbfcf_f^fh!{o'IS4j!y}0!{t0!s+%{Q4S!#7$%!|&%O4S4kQ2:Q!z=6!#7$3;!x>12!s804]!x%/l!x<5m!#6i&m!yz%ng022N!#6=%!#Pr'1NQ!sc$2O3!vV$S4o!#6:/!t|%!s2&YQ!|h6;!xu+!|p1O4S4pfe!#Gx6;Q3!|8$q!t~+2S4r!}?/!#6J0nO2S4s!#6J14OO2Q4s!#6J3n!#6JAo!#6J't!#6J/nO1Q4t!#6JWZQ3X!#6J%yQ3W!#6J-GO2S4u!vM320fa!ul%v!vT$O4S4wQ3M!yf1VQ4v!#5r%vQ!#5W$xO4S4y!#6[B!#8#$S4zQ3<!#8&%!#6['GQ3>Q3HO4S4{O4S4|!#6Q;H!#6Q'S4}O2S4~Q4U!tz$50ffQ4rfeQ2:fd!#681iQ4e!#5}$!||$4jQ!xu$!xN/Q!#Z7D!{b5!s>;;!s+1;!#Xu$5!{v352!s3/3O!sF44!s955!|Q&55!|Q$56!#@</!|R/!sd$!#@++!sA03!sA,35!s8$2O1S57!#Zc%57!t'%8O4S59!}3W!|p8!s%3!#3>'!#8Q>5:O2S5;O2S5<!~,4!~&6;Q!}z,S5=O2S5>!}}<56O2S5?!}}3rO2Q5?!}}356!}}A!vH$!}}$5@!}}/!s^$5@!}}9!zv$5>!zv94Q31Q4eQ!#Ml'58O3O3S5AQ5;Q!#Me$5A!|62!#;F%U!w>12Q!z=1S5B!#{8$!#;n'dQ!s9&49Q4e!xu$8O3g023:S5C!sF+!#NG'!sa,5=Q38!st%!#>]<!#6e'dO1S5DO1S5E!t[,FO2S5G!#=~&!#=_%5GO2Q!#<g$5>!sw&38O2S5HO3S5Ig024kS5J!tO+!#<O&5IQ5G!#<O2jp+01Hp+01G!#fa/!#fI7ffefbfc!$B0%i!#5t&IS5K!{c'!#5I,4|Q4~!{o1{Q5<!#<U25LO4!x\2!#<O6;!|=12!|R72!s%7!s_2!$A\,!s$AS5M!s95N!#3o&N!~j%Og026US5P!#M/,3O1!#3[,M!#3v,1!tP$d!sq%Q!#DT3!tr'!#y=$!tG1RQ2}Q5QQ5R!tG%SO2S5T!#MT54w!#3s%5GO2S5UQ4x!#I[$5LO4S5Vff!zC:!tU2!vR/6!t^3!tj1WO2S5X!}c/S5Y!#3X0OO2S5Z!#3X15>O2Q5Z!#3X3O!#3XAT!#3X'[!#3X/OO1Q5[O3dg027AS5\!#>V8!v@,IO2!v=0ff!|g,45Q5Q!s2$S!#3d$]!#4<0!#4[,VffQ!sE:5YO2!#@5TDQ3~!#@5%@Q3B!#@5-HO2S5^!|^,!#@5'bO1O2S5_!|m$O4S5`Q3|!un1zQ5_!#?L$4RQ4{O4S5a!#OgD!#Ag$S5bQ3b!#Aj%!#@2'QQ3_Q3TO4S5cO!#_V<I!#@/+5d!#h:14V!~r$!#As,O4S5eO4fgQ5]ffQ2:fe!#8P05IQ5Gf0O5g028lS5fQ!vz;5`Q5UQ!u\'!s|%f0!s{1i2<1y!t$$<Q5]Q5Xg02:US5gQ5=Q5W!}'$SQ2q!z9$WO2O5O4!tI$<=Q1Jg02=aS5h!$='%Q5GQ4}!#6M-!#v~$p+01C!#60'Q5;!#L4$~!$4f,!#v8<ffefdORQ5KQ5Yg02?_!t<S!s0&!tCT!#aD%5:!#a5&Ef0Q2<!#`~+!v4$2<O2!#<T%!#?y$iQ2XQ5:Q2YQ2ZQ2]Q2^Q1cQ!$$/-Q!$$&%Q!$#}%Q2b!#~I8!#~`?jQ!$#E'!#AH$j!#~N%!s^A5jQ2nQ!#~{,Q2pQ2!#}M$4!#}b$!#}Y25:O2Q1L!v%$!#}Y%!#}N$!#}C$!#}8'5kO6!vT1RQ1Jfef0Q2=O4!$,3%;Q5iQ5kO6OUQ3uQ!yU05d!~F$!x?&F!xD,fj!~F&!yU&A!x=M!$;/$0OS!t91!}`5J!}`+p+01I!tS&G!tX,fkQ20fc!tS+B!tXP!$<a$1OSg02A]S5lQ3up-!$/L%!s2%i2=2mspB112=Q1F!sG/O1S5mg02BXS5n!s?%!sH%O1g02C?p-0!s%%g02C]S5oO4S5pO4S5q!$5R$O1Q5lQ1Cg02D;S5rO1!tN5!tH%!$1-%5s!{\$CQ5r!#;1$tQ!tH'!sZ5Q5mQ5qO4S5uQ1}g02E:!sa'Q5s!sx'vQ5n!s=-Q5tQ5uO4S5wg02EgQ5vQ!s1$F]S5x!sO0uQ5x!tJ=q!sD+Q5pg02GT!s1$og02HEO3!#J8$O3Q1}O4!#4f$I6S5y!t0+1JO2O8Q1~fmp+01K!x|$!#3\/!xJ8ifhfefffgfcfbflQ20fd!#DA$zQ5y!t}05zO2f2!$94$!z<9K!#8v,{!tO/H!zD,!t2+!#5,$Q1M!#5-$C!zLROOS5|fig02IbS5}Q5GO1S5~fhQ2:fgQ2;O7f0O;i2>5lemm!$6N$>f0g02KGS60Q1:Q5~Q5Gg02KcS61Q5F!#5G~!#5G4FO2S62!#5GG62!#5GTF!#5G%F!#5G=!#8O%1MO2S6!$l4%!#K2$GQ5~O3Q2V!s4&1:!$?e+np+01L!x_$!#5</!ww8jfi!yu$!$_t$mQ20fe!$?l+!y^9L!y^,64!t6/I!yc,!sq+!y^2D!ycUOOfjf0fiQ2:fh!$@'%!#Nq&wQ1JQ5zQ5|fiQ5G!yu,!#YQ92!s572!s57;Q18O1O1S6!$vP$6!#Ht?!sI%7!#L,%6!#Wq$68g02MMg02N9!#L/%!#r$-!sx$!#r$,M!sA,17!#LE/24O1S69Q1NQ2yO1S6:Q2}Q69Q6:!t7%;O4S6<!#rK6!s+5HQ3>!#F|$4RQ3G!#F|-JO2S6=!#FN+!#F|&!$WT$2S6>Q3KO4O4Q5U!#FM9!#H#$S6?!#Ga+dO1O2!#H6$!#H%/I!$#R$6@O!$1fD4W!s~&AQ3YQ3]!#GM-4VQ3yQ3`O4S6!#IC'Q5{!#G015bQ5<!#H0$4uQ5!$-k%fiQ2rQ1:g02NkS6CQ!#}-$dO1!{_'!}3$DO3S6E!#\P<!s/$2!y9$S6!#xQ/S6GO2S6H!#[z5!#W2,6IO2S6Jn010!s#$20000S6K!#6--!#OY/68O2S6L!#OY2GO2Q6L!#OY268!#OY@!yQ$O4O2S6M!#OY-!s^$6MO3dQ!#I|=!s+6TQ3_!yz&uQ3Q!yz/KO2S6N!wZ,6>!wZ$!yj56A!yY,e!yY%]!so/!vP$OQ6B!yUF!{X&S6PQ3C!{[&!yU+zQ3@!{>'!t@%64!yR26?!yR$!{%&!zp%O4!#4E3!#MX$<!yh%Q!yc/g02OXO3!#R^&GQ45Q69Q19Q6;O3!s?/5HO3!xu-101Q6Kg02P=Q6EQ5FQ6GQ6IQ38!~^$!#]L$EQ6GO!#JM&6IO2O9O4Q6EQ2rQ2qQ2r!$Qw$!x}$!td+eO1Q6DO3f0O3!u$$!sE1g!sE/!#9R'qp+01Op+01N!#8B3!#7r9mflfifjfkfgfffpQ20fh!#9X&!y]BK!w`$:O4Q6=Q4z!xl/NO2S6Q!we'P!y]$G!#4I@I!xr&R!yn,h!yn%{!t$/LO2S6S!xg,4R!xg$!y|Gy!t0&TQ3SQ4V!y|/6A!{q$]!y|-!#<G4O!#<G'!$>0;!|e%S6U!zO$QO4Q!|[/3v!|[&!z]$m!zG%f1Q6HQ!#3c2flQ2:fk!#<>%i2?1KpB112?f1!xy3f!xy&S6VQ2sO3Q63!#Qd$!%&Z'Q6DO2S6WO3S6XdS6YQ6X!#Ne%6W!#R;%2rg02QjS6Z!$4m+iO1O2f0O2S6[!t%$!#O#%1Q1Mf0!#e1$2rQ!sY/!wy%!#7<$\!t]%!%'?%K!sT+f1!sz%]!sF&FQ1Ef2f1O3S6^!#JH%6_!s>&1f0O3S6`!sd,2f1O2S6a!sd$S6b!#H/%6b!sX&3f2O3S6c!s>%g02RG!t@%f1n20!w+'1!w,$000i2@1m!uO$@i2A1n!s1$A!u+&6_!w<$@!s+$Af0!u_,j!#<a$d!$RA%S6!#~b$EQ!s9$O3S6fg02Rg!}S,tp+01Rp+01Q!}S&!#D4$p!#BVEpfoflfmfnfjfifsQ20fk!}\J]!{@$!$L:/!wd$gQ6A!s;/QO2S6h!{v'TQ6>!|2$!}i?v!{T&i!}i,k!xn$5b!t$/OO2S6!$#k&6UQ6O!|%$S6k!#?AFR!t3&lQ3JQ6?!}l0RQ6=!~~$S6m!}o>R!}oE!#4w$S6nQ5<!#4z$!#4m-5^!#4m%!}o$pQ6HfoQ2:fn!}V&Q!$^s$!y3+!u|%!#[|,!y$%o!|N&0fkg02SFfk!#MJ0E!#MM2g02U;S6p!{o$O2S6q!#MW&g02UYS6r!#Le8!#MsYng02V=S6s!tY$3O2S6t!#MK%S6u!#M{At!#M{/S6vO7Q29Q2e!#OT_!tO+Q6vO7O8!#Ny:i2B4__x1!w$$B!#3w&L!#4W$2Q1Lf0!#O0%!#OK'f!wj$Lf1!s?&!$aP,Bf0fnfhO2!#]|6!#sY%Efk!xE$!x1/!#Yw$!x76Q!x$,Q!w{;!v|Ag02V`Q2!#`q+!vy&!xqQ6ug02WGS6w!sE7f3O6!t%/!sK94O6O8!wP=!wH%i2C4__p!wV%Ci2D4__p!#B_$D!vD,6o!wm,1O2f2O2f4!$fz-!wT%!s+$C!s+$Df0g02WkS6xQ1Lfo!x&$fof3fiO5!wt5!s+$?!x6&?i2E1H!s1$E!s7%!s2'012?!#9W&VQ3kO3Q!#;k9Q6[!sF$!#;P9\!sc%!#;92]!s=$g02XHS6yQ6^!%I5'6zQ6yQ6`O!#=m'a!sR$S6{!#:v&{!sH$c!sY'g02Xa!#:o>!#Fd$i2F1x!s1$!#>I$EQ6z!v`$<!s+$FQ6e!s~$fO1!#}R26I!#}RH;Q5DO1S6|!#M>+}O2S6~!$<J'70!#}M%6~O2S71!#Gn%6JQ5HO3S72Q5J!t=+!#}@&72Q6~Q1:eS73!#}C-up+01Sp+01R!#<-%M!#<3'E!#<3DqfpfmfnfofkfjftQ20flO1OIS74!#9v<!s+%GQ5^!#Fg%QQ6P!#:z-RO2S75!#8x&nQ6>Q4zO4O4S76!#MI3l!#;n+lO1O2!#:m%!sr'PO2S77Q6mO4S78!#;`D!#=m$S79Q3V!#=c%!#;`'TQ6NQ4VO4S7!sJ$;!#;c;S!#;c,S7!$JY06iQ5<!#=d$6jQ!#=F$S7=O4fqQ6JfpQ2:fo!$$A]!s%5!#[&12Q!%Bw$S7>O1!s$ES7?!s95@!#[=%7@O2O3S7AQ!$$?<!sf$!#Zx%!$$25!tl5JO!tW:B!$$A%7B!tD%CO2S7D!#[J576!#R5&!|2$EQ78O4S7FQ2:Q7=O4S7Gfq!#X%A!s8+!vE,S7H!s/'!%$`'S7JO2S7K!x#,O7S7L!#W`/7AO2S7M!#W`16JO2Q7M!#W`27A!#W`@!ug$O4O2S7N!#W`-!s^$7NO3dQ!$$6:!v5+72O2Q!{u'!z:&!#3M'!$$6'7CO3O3S7O!uR/!$$6-!vd$!sE:7L!$$6VQQ6O!~t&jQ6U!~$/SO2S7P!|S,6>!|S$O4S7Q!$$#279!~t,m!~t%AO4Q6hQ!}p%R!~gD!#4K%S7SQ3A!#4N%!~g+nQ6SQ4zO4S7TO4S7U!~g<T!~g0V!t406lQ5<!#4]$!#4P%O4S7WO4frQ7OfqQ2:fp!$$6072Q6~f0O5!#]3>7QQ7EQ7RO4S7X!xO$!sz$f0!sy6<Q7OQ7KQ5gQ6IQ7J!|l$C!#YM%7J!$$&&!#9#%74!xa&K!#4U=!~12!s2$!#gw%7Y!~25Z!#3P&Z!~2%[!$A_;!sd$!$A_,8!sA&38O!$Z]'7\!~l0!~P%!s2&;Q!#7043U!#701O4S7]!~z6;Q!~Q,O2S7^!{[/!~K1[O2S7_!~K27KO2Q7_!~K4[!~KB\!~K+`!~K0[O1Q7`!$K9>!xj%!s2&UQ!z;53|!z;2O4S7afrQ7^!z;8!$X#%Q!$c@$7b!s1$8!t,$!%;N,2T!$gQ%!s9-P!s9'49Q2Q!$cn&Q5C!sA+6!yz0]fqQ!w$/Q!$Ikq!s%$!$Rd/7!$FY,S7dO!ze4e!s95f!zx'f!zx%g!zx=eO!$IY:!t:$!$IY/7cO1S7hQ!$IY$7h!t'%iO4S7j!{CR!#4C-N!uv3!v6/!%8-97kO2S7lO2S7m!|64!#</8!|<+H!st22S7n!|B=gO2S7o!|B3^O2Q7o!|B4g!|BBj!|B+p!|B0gO1Q7p!|B9!{_%n!{_B!$IV&7i!#;`$qQ7l!{j'!v,'2UO2S7r!s4'vO2S7s!{`,7i!{`,g!$Hv/4;Q6~Q4=O2S7tQ!#JE&g02YBS7uQ19f0g02YgS7v!$]n$ZLS7wO2S7xO3Q!#J@+Q!%>B23!wE%y!sz+Q!su$Q7tQ!sq$f0!z@$!sh;SQ6}!$oE&!sh1f0!sg%Q7yO2S7z!sk75}Q6~O1S7{Q70Q!$$t$7{Q6~Q61Q6}!$$o~!$$o36}O2S7|!$$oG7|!$$oS6}O2Q1LQ6}!$$o>!$$d$S7}!vh&6~Q7{O3S7~!$$j%6~Q70Q71Q7{f0O6!#SV$!wy&6~Q7zO3g02[1!vv$O6!#?\1Q6~O2!wu&S80Q5C!x,+6!xl080Q!wx+e!y-4!s@,7wg02\[O6!#DP&~!#8O$81g02^@S82Q6~!$tj3!t2&1Q7xO3S83Q!#Q-0vp+01Tp+01S!#Q-%N!#Q3'F!#Q3Grfqfnfo!%\>%u!#Cp&I!#;DJ7m!#;D484!~c2!#NB6!#6D,!%V<2O1S8!$[?&8!$[?$86g02_m!$%#5!sc$!%7%0!#MM/1!$[C&3!w4$7!#8J%!tr$6~!#4W-!#6I/86O2S88!#6I2nO2Q88!#6I28!$XyA8!%+$'89!#6I-!s^$89O!$cxV{Q6!%7n%77Q6R!#IY-TO2S8!wj-6>!wj$O4Q7!%6U07S!#IV+n!#IV$PO4Q75Q7!$dA$8;!#IVA!#K,%S8<Q3\!#K0%!#IV'iQ6gQ5bO4S8=O4S8>!#IV;U!#IV-8?!ts19!y{$!#K?,!ti%@fsf0frQ2:fq!#9_083!#IU&7}Q7~!|=,w!t:$!vA$!|=&O!|B+G!|BKsfr!|>$qfmflfv!vZ'IQ8@fsQ6~!ta,!#BNK!s/$!%@</8A!{y5B!{y'!#Te$8C!$}P24b!{_/!si$!{_$4!#IK$8!#U90!xJ/8>Q!w<2!xP+7m!xP&E!wM7fs!#AO5!#_\+O2S8F!wj/!|r1CO2S8G!#T~2~O2Q8G!|r4C!|rB!#T~'8H!|r0CO1Q8H!|rW4VQ6N!#SM%hQ6TO4S8I!|u,UO2S8J!zd,6>!v=$!|u58<!|u,o!|u%UO4Q7PQ!{~%KO4S8L!|xC!%5L%8MQ3F!~O&!|x+lQ6Q!~B$S8NO4S8O!|x<V!|x0P!t:93|!#3`%m!~o2O4ftQ8FfsQ2:fr!#Ce67l!#:u%Q!#CZ+8Q!#<K27lO2S8R!#LQ37k!#LQ,7l!#LQ-!sA'!#Co/7l!#Co$8SQ!#B1%@!%G-$8T!s1$DQ8Tg02`YS8UQ1Jfrf0Q1!%:p'!$z{-a^S8V!s1%bGS8WQ1>g02beS8Xf0O1O4O3S8YO2S8ZQ2:i2G2bsn10112F00021112G00!s~%g02ceS8[!#Y&$S8\!#hC'8]!#DB27k!#DB&!sB&@Q1DO1S8^!sr$Dg02eEQ1hf!$yV$2Q8^Q1FQ!uV-f0Q!tb$!t\68\O3i2H1!#x'$H!tJ&8[flO1!vO&8TQ3|Q!tq,Q2q!s:$;!sP,O2S8_O2!vL+Q!vG$Q!vB$Q8Xg02fi!tm&4O3g02hH!s5$6Q!w;%qQ7l!w<$g02j4!s8&k!%Yb+l!%]g/8`Q1^!s=+`Q7lf@Q!%A^%[O1!th$!s]'O2S8a!~K%!sE&g02kaQ!sj$O2Q8aO3eQ2qg02mFS8bQ1!#UT%!s1$g02me!vy,!sP$!x+%oH!wa%g030fQ1^O1O2O1S8c!t:&:Q7lQ8cO3eO<!#Dh-8R!#D`'d!zr&!#D`+!wy-!v7+8d!zM%!x/<_!#E'%!sc8S!scG!#ED$!}M+eQ82!|h-!ti'g031F!s}&eQ1`!t9$Y!y%$GS8fO5S8g!t\0!s5$Q8T!$n2/xp+01Vp+01U!#<N%P!#<S'H!#<SMtfsfpfqfrfnfmfw!#66&IS8!$+3&!#6,-8OQ!#4w1!#:J%!#@Z1i!#4l3!#=79!#X21!s2+f!#<|-jO!#=73k!#=7&k!#=7$lg0333g033_Q2s!#Ew,;Q4JO1!#=C/j!#=C$S8m!#=F%5S8n!$G};8IQ!#9p'!#7\'8!%NH$!#9~0!#9S$oQ2:Q8iO4S8pft!#Vo;6FO1S8qO1S8rO!#=Y,s!#8?-S8t!#=\0lO2S8u!#=\18FO2Q8u!#=\3l!#=\An!#=\'v!#=\/lO1Q8vO3dg034KQ1JQ2;fr!zk&8fQ!#6l$!v$$tQ1og036;S8wQ1BO2Q1qQ!s1$g036dg037M!w=$:Q8mf0!#;I6!s+-4zQ6!%T+$Q75Q6nO4S8x!#>C+VO2S8y!sR&7S!wC$P!#>C7M!#>C+p!vu%z!#=]$8:Q!#=L${!#jmC!#?u%S8|Q3PQ6T!#>C-79Q6j!xh$S8}O4S8~!#>C;W!#>C-9!ux1!|J&!#@/,!s$$5fu!#3Q%8FQ5HO3ftQ2:O5fsO4!#>A%F!#B6%8tO2S91f0g038=Q91O1O!$S7&8hQ!z@$!yi/!#buM2A!|x$92!s,%!%+r494!}:&94!|]$95!#b+;93!#PG/!%`e'32!#i~+96!#GY0o!#3|A3F!#Ag6!#GH4!|m097!|m/!|j095O2S9!#Q<28sO2Q9!#Q<395!|jA!uC$!|j$9!#Q</!s^$9!#Q<K8xQ!{W+!zW+!#>n'!#PU$!zc$9:!{t18{O4S9!#K<-~Q!z;53|!z;4fuQ97!z-$fs!#EJ5fw!#:z$9<fw!#EH%9<!{\2fwO!$CA$O2fwQ49fw!#E2'4:fw!%S8-Q!%S3$oO1!#E2$9=Q1!%R{/p!%R6';S9>!$0V%!$;f'o!xB%?Q!$;i%:Q!%Rl$p!%Rl6oO1Q9>Q!%Rl'!#J<$!u1%9?O2Q!%Rg$o!y@$6Q1SQ9?!u=$Q4CQ9?!%Rb69?!%Rb,o!%Rb-9=!s9-!%GE'o!%Rb&9@!%Rb%o!%Rb59@!s@'!%,=1yp+01Wp+01V!#>1%!#>6+I!#>6Puftfqfrfsfofnfx!vS'!#\y&!yPEP!yP2S9A!yS4!#3sB!$$H42Q!%HK&!#3l+!#]G49C!#4#&C!#4#$D!#4#/!%RC'1NQ9!#]H0!$`#'4K!#4#,E!#>:<!}6-9:Q8z!|q2Q2:Q!uo&!#=~5;Q8qO1S9!$[p'S9GO2S9H!|n/!#420DO2S9I!#42197O2Q9I!#423D!#42AE!#42'J!#42/DO1Q9J!#TTV5bQ6g!#=7%PQ6iO4S9K!#=7+WO2S9L!s^1!#4^,o!#4^,M!#4'&!#=T5|!#=T+q!~@%N!#<n$8JQ8}O4S9O!#=TD!%l4%9PQ3=Q6n!#=T/SQ77!x8$S9Q!$If=XO2S9R!$Ii88E!s~$!#?:,O4S9SO4fvQ9HfuQ2:ft!#qJ7!|x$!%S+'p!%S+-!#3`,G!$<&E;Q!yq,O2S9T!%:C19T!%:C'9H!$;q$9UQ5J!t++!#3x'UQ9T!#3t2z!uy$!xE$!#3t%!$Q'$p+01Jp!#3yNfvfufrfs!&Cx%y!xG'I!x%69KQ!yX+9MQ9N!y;&S9VQ7EQ!xh'!w06!#io6;!#3n,!#3k,9!%F\'S9W!#3e4X!#3e&X!#3e$Y!$88=!sf$!$886!s%2X!t55ZQ!$8%$9!$+u$9[O2S9\!#4:59V!za&9TO2S9]!u|0S9^fv!#4+8!s/0!#N002!%<E3!tj1_O2S9`!{,/S9a!#4Y0YO2S9b!#4Y2HO2Q9b!#4Y3Y!#4YA!$+b'9c!#4Y/YO1Q9cO!$8/=!v;,UO2!y63!{c+!$8/'9[O3O3S9d!}Y1!t&,!vm$!sE:9a!$8/U6?Q6Q!#62$8:Q6l!#mT-XO2S9e!s[1!#6/,p!#6/'!#5h+r!~J%fQ6R!{~%g!$8X29PQ9f!#5I$8yQ9QO4S9h!#6/D!#7~$S9iQ3aQ6i!#6/-8<Q6h!}?$S9j!#6/=!y%$kQ!s-%lO2S9m!#655a!#7s/O4S9nO4fwQ9dfvQ2:fu!#6509UQ9T!$8OB9gQ9]Q!u]'9nO4S9ofwf0!sy6<Q9dQ9`Q5gQ9GQ9_!}:$[Q!$8O$9_!%9S+39e!&Rl/pftftQ1ZQ1pQ!&g0-9R!&f~$9RO4Q1sO3S9pfmfdfc!sJ%g03;eS9q!s^/f1f0O4!ss6!vk+ZO2S9!&h$%9r!t$+sO3g03<<Q1F!sa<[O2S9t!sa&tO4S9u!tG,2f1O4S9vO3Q!ta%9v!t%$!&D4/f3O2f0!t2?\O2S9w!t2&wO4S9x!t2,3f2O4S9y!$em%!si:]O2S9z!si&zO4S9{!sU%f1!sq,6f5O4S9|!to37!$Y`&!tu+9{!s\,4f3O4S9}!tOA^O2S9~!tO&~O4S:0!si,5f4O4S:1!w6%VS:2!sn$E!s+$!&m1%Q1Ef0f0i2I1pn200112I!$SJ$122122i2J1e!z3$J!tP9_O2S:3!tP%:3O4S:4Q9|!$Ua&1EQ:3f5O3Q!tK=1!tF7!tA?`O2S:5!tA$S:6Q:5O4S:7!un,7f6O4f1!tP,6f7!$j}&!so0aO2S:8!so&9f8!&Nk$!sM4bO2S::!sM&;f9!$cm+!sK-cO2S:<!sK&=!sD$!so%!sG'dO2S:>f:O3S:?!xx11!$_Z+0122!u,'<f9!t`$:?!$e,-p+01eO2S:!%|;$!&Lg/!t^-fO2S:A!t^&B!#3?%2!u/,:@!sB&C!tz'!yy-:BQ:AO4S:D!vt,0f<!%8H$!t@;gO2S:E!s|&FO2i2K1EpB112Ki2L1l!tP$L!t94CQ:@O4S:G!s:/f;!t:$!t|%:A!tq7FQ:EO4S:H!s:/f0!trAhO2!to$!w7$!tg$M1h!tg$M!t/&:DQ:DO3!$h^3!s%%ZQ2_g03=3g03=_S:I!#5s$>HS:J!sG$_O2Q!s<$Q!s7&]!#m$%!s6'^O2O3!}H$?1O2!$6<&O3!$i`+3?]S:K!si$!s+$!$il$3!%;<$!$6[$O4f!$6g'O4!$e#`!$iZ$4O2S:LQ2kg03@;!s?-!'#h%2!&Fs&!%mt$:M!$eUJ!$jIBkQ:L!sr3!s[G!tO'!$eXFN4__x!{h%Ni2O4__x!#K-$O!xI-jf2Q1lf1!y6&Q1jf1f3!s/%!s@$3!yP,!$em6N!s+$Of0p+01!}b-jO2!~I-xfy!$eu8012Kf<f2f0O7!s4+3f8O7f;f0O6i2P2H!$f=$Pi2Q2H!$gx$Qf:!$9f'Qi2R2H!#3K$Rf0O1!s<$!s0-!s@$E!s6%012En2002!#6w$000101!|p$FQ1pf0Q:1!#:O26!#4U/IQ9}O1f!$c_$pQ:1O2!t6&!$gn$Kf0O1!#=7&y!#=7$6x!sx15O2f0!$~-'0!tn,n21!$~D'110!$fZ%!sF%!}e%!#3T$g03@^!st$Q9pO2eO!'#a3pftO4g03BN!#O|%{p+01Yp+01X!#O|%!$dy$p!%F,'p!#P%Ifwfvfsftfufqfpfz!#F[&IQ21Q9ofwQ9`!#CD-S:Ng03D3S:OQ1!&;u$3DMS:P!s4%Q!s/~!s//B!s%$KQ1F!#ItG9P!#Id+\O2S:Q!#IF,p!#;e&!&Bk,8:!#HV$:S!sL/f!$yh2!#JD,~!#JD4p+01AO1O2S:T!sX,77!t%&!#Ym$9]!u+7:!tC,ZO2S:!&Ep%:WQ!sq05!s=&X!tt/dO2S:Y!sv38!%/W%:Z!sP,^O2S:[!sJ,!#M8%S:\O4S:!%/f$!#Kv@!sq+[O2S:!$jv&O!tq-!&I%%:_!#L9-!sE+9!%xE%:`!sq,_O2S:!&F<,6j!sJ&bO!%1G5:E!#LX$:cO2S:d!#LX4!t\/6h!sq&e!vO/!s`$f!vO4!&LB%:g!sP,]O2S:hQ9iO4S:i!#kr$!|i$Q9`!|l$Q2!sN$D!#b3%1Q22Q9TQ:d!yU$Q2Qf=f<f;p!%VP$!y8'!s52f:f9f8f7f6f5Q7r!yt&p!#hE'p!$=&'p!~X0!#hV$f4f3f2f1OO!th%!vH$g03DgO2S:j!tu'f0!#NL$!&v5$u!#Lr%:HQ1sO3!u:$!%9D$KQ1vQ!#3V$!s8,IQ1Jf0O2S:k!s6$i!s6$p+01BQ:c!&ly-0Q:c!$-w&\Q1ap!&F<$!&tI'p+01XO1!s60Y!s62`!s62a!s62J!$/u-!';N0!tU,!&cq-~!sW04!#6m1p+01@f0O!&r_%!s$'i2S2m'pB012SO2i2T2t!#=3$TO2i2U2t5!s4$UO2i2V2t!%]v$VO2i2W2t!#=A$WO2i2X2a!#;c$XO2i2Y2a!sl%YO2i2Z2a!sl%ZO2i2[2a!sl%[O2i2\2a!sl%\O2i2]2a!#>K$]O2i2^2t!s4%^O2i2_2t!#;c$_O2i2`2t!#9k$!z`$VQ!#7_&!#7Q~!#7Q]8|Q!#3N&!},+aO2S:lQ!#3J$!s;'e!#73=}!#738@!#73$mQ!#3Q%!#6zCYO2S:n!~f&oQ:mQ:eO4Q:fQ!~\%!#5t8:WQ5^Q!#7;$UQ:]!#4c5A!#4c%pO2S:q!#4c45^Q:UO4Q!#:2':SQ:QQ9PO4S:r!#4#+E!#4#%D!#4#%C!#4#2q!vI$!#>c%c!#4&&H!v/,!s52!#4&5}!sK%!#3}Ap+01O!#4&0EQ!#3u$D!#3u<D!#3u'C!#3u3!s8+!#3k3AQ:p!#3k1p!#3k2B!#3k1W!#3;1!#3{2_!#3{AI!#3kR}!#3k?f~!#3h4!#3b&!#3\&!#3V&!#3P&!#3J&!#3D&!#3>&!#38&!#32&!#3+&!~~'!~x'!~r%p+01U!~d~!~d0!~[SMQ!#@y%!}:,`O2S:s!|]%!#@e4!~Q+|!#e|5~!~N%tQ:\!~N@9e!~A&uQ:t!}/+!|v%!~A:oQ4u!~k%3U!~k$!~A4@!~A&vO2S:w!~A54uQ:bO4Q:l!sz'_Q:^Q8|O4S:x!~A,D!~A&C!~A&B!~A3wp+01d!~A&!#;g$!~D%G!uz&!s2/!~>6|!sH%!~9Bp+01N!~>1D!~>&C!~>=G!~>+B!~>4B!~><@Q:v!~>2v!~>3A!~>2V!}f2!~N3^!~NBH!~>S|!~>A}!~>~!~>8p+01T!~6~!~,W<Q!#<+%Q:a!#<%'!}x;{!}x6}!}x%yQ9i!}x7:`Q:y!|U+!|D%!}g:uQ4R!~9%3U!~9$!}g4>!}g&zO2S:{!}g6RQ:\O4Q:s!sz'XQ:VQ8MO4S:|!}g,C!}g&B!}g&A!}g3{p+01c!}g&!{3$!sV$_p!&NZ$0!#<`&!s2'!}j6{!sH%!}eBp+01M!}j1C!}j&B!}j<!#h}-:>!#j3%>!#o`%p+01A!~$4A!~$8f~Q:z!}}2z!}}3@!}}2U!}M2!~53]!~5BG!}}S{!}}A|!}}~!}}0!x-$!}uy!}lR7S!#;W&Q:[!#E]1!}l5z!}l6|!}l%}Q9P!}l8ZQ:}!|Z+!|I%!}l:`Q3v!~>%3U!~>$!}l4<!}l&~O2S;0!#{/5vQ9i!#4/$!sz&eQ:nQ8<O4S;1!}l,B!}l&A!}l&@!}l2;0p+01b!}l&!}g,^p!#SW$0!#<6&!s2/[!}o4z!s?%!}jBp+01L!}o1B!}o&A!}oE:=Q:<!}g-@!}g4@!}g9}Q:~!}g2~!}g/!'DT$!||-T!}42!}t3\!}tBF!}dSz!}dA{!}d~!}d$!ws$!}\p!}SS9!#^r&Q:h!#Do1!}S5y!}S6{!}S$;2Q8|!}S8gQ;2!|A+!|0%!}S:ZQ3@!}}%3U!}}$!}S4:!}S%;3O2S;4!}S6@Q9P!#3n$!sz&UQ9eQ7SO4S;5!}S,A!}S&@Q2:f~!}P3!sI$a!}P&!}K,]p!#Q2$0!#;t&!s2/Zp+01Y!}S2y!sB%!}NBp+01K!}S1A!}S&@!}SF;Q::!}S&f~!}P0!s5,!}M1|Q;!{y2;3!}M0}!}M2S!|u2!}]3[!}]BE!}MSy!}MAz!}M{!we$!}Eg!}<R6l!#jn&Q:Q!#DD1!}<5x!}<6z!}<%6Q8M!}<8SQ;6!|&+!{q%!}<:gQ3!#GE$Q3U!}f$!}<48!}<&7O2S;8!}<6y!~j$Q:!$gR&:bQ9LQ79O4S;9!}<,@Q9`f~Q2:f}!}938p+01`!}9&!}4,\p!#P,$0!#;>&!s2/!#tn$p+01W!}<0x!sE%!}7Bp+01J!}<1@Q:j!tn%!}9B9Q:8!}9'}!}91}!}99{Q;7!}927!}90|!}92R!|a2!}I3Z!}IBD!}9Sx!}9Ay!}9s!wZ$!}1^!}$Si!#qG&Q:^!#CX1!}$5w!}$6y!}$%:Q8<!}$8_Q;:!{n+!{]%!}$:SQ3I!}R%3U!}R$!}$45!}$&;O2S;<!}$6I!~V$Q:!%s]&:\Q8yQ6lO4S;!$`R&~Q9`f}Q2:f|!|}3<p+01_!|}&!|x,[p!#O@$0!#:h&!s2/!|x%p!#fH'!}$-w!sH%!|{Bp+01I!}$,f~Q:j!tn%!#[B87!|o%|!|o1|!|o9zQ;;!|o2;!|o0{!|o2Q!|?2!}#3Y!}#BC!|oSw!|oAx!|ok!wA$!|gU!|^Sn!$$r&Q:V!#Bc1!|^5v!|^6x!|^%>Q7S!|^8XQ;>!{L+!{;%!|^:_Q3_!}0%3U!}0$!|^4!++H$S;?O2S;@!|^6_!~4$Q:!&?Z&9iQ8J!$]q$;A!|^&}Q9`f|Q2:f{!|^3@p+01^!|^&!|Y,Zp!#N/$0!#:2&!s2/!#|z7!|a+v!sK%!|\Bp+01H!|a-}Q:j!tq%!|a9!#:R%{!|a1{!|a9yQ;?!|a2?!|a0z!|a2P!|12!|q3!#}>BB!|aSv!|aAw!|ac!w9$!|YL!|PST!$-[&Q:n!#Aw1!|P5u!|P6w!|P%BQ79!|P8eQ;B!{>+!{,%!|P:XQ3!|z&3U!|z$!|P39~!|P&CO2S;D!|P6!}~%Q:!%K6&9PQ8:!$}T$;E!|P&|Q9`f{Q2:fz!|P3Dp+01]!|P&!|K,Yp!#M+$0!#9Z&!s2/!#yH<!|S&u!sN%!|NBp+01G!|S-|Q:j!tt%!|S90!|S%z!|S1z!|S9xQ;C!|S2C!|S0y!|S2O!{{2!|c3!#y~BA!|SSu!|SAv!|S[!t[$!|KC!|BSR!$9j&Q9e!#A91!|B5t!|B6v!|B%FQ6l!|B8UQ;F!{0+!zw%!|B:eQ4W!|l%3U!|l$!|B4z!|B&GO2S;H!#m#5W!}p$Q:n!s:'|Q7!%,;$S;I!|B&{Q9`fzQ2:fy!|B3!zx$\!|B&!|=,Xf~!u`&!s/+p!#wF?!|<&t!sN%!|7Bp!&[j+!|?'{Q:j!tq%!|?89{!|?%y!|?1y!|?9wQ;G!|?2G!|?0x!|?2N!{g2!|O3!#x#B@!|?St!|?Au!|?S!tS$!|7:!|-SU!$?I&Q9L!#@a1!|-5s!|-6u!|-%!#A2$!|-6bQ;J!zt+!zc%!|-:UQ3~!|X%3U!|X$!|-4w!|-&KO2S;L!#9J5~!$jG$!$j:'8MQ75Q6RO4S;M!|-&zQ9`fyQ2:fx!|-3!{'$[!|-&!#V+-}!u`&!s/+p!#ub?!|-&s!sN%!|%Gp!$LS'!|1&zQ:j!tt%!|19x!|1%x!|11x!|19vQ;K!|12K!|10w!|12M!{Y2!|A3!#v3>!$@;1!|-Fs!|-At!|-Kf~!{{1!{rSP!$LY&Q8y!#@'1!{r5r!{r6t!{r%NQ6n!{r8\Q;N!z`+!zO%!{r:bQ3X!|D%3U!|D$!{r4t!{r&OO2S;P!{r6X!$qD$9LQ9j!{a&yQ9`fxQ2:fw!{a3!zw$Z!{a&!#Th,f|!uO&!s/+p!#sT?!{a&r!sN%!$U1Pp+01A!{d$yQ:j!tw%!{d9u!{d%w!{d1w!{d9uQ;O!{d2O!{d0v!{d2L!{D2!{t3!#t3>!$<41!{dFr!{dAs!{dCf}!{\$!{SSA!$Q]&Q8J!#?<1!{S5q!{S6s!{S%QQ6T!{S79iQ;Q!zA2!{S:\Q3L!${$%U!{}$!{S4r!{S&RO2S;S!{S6L!$zW/!{S$xQ9`fwQ2:fv!yZ$S;T!{V-!{$$Y!{V&!#];-{!uR&!s/+p!#qW?!{V&q!sN%!{QQp+01@f~OOfxQ:j!tz%!{V29sfv!{K1v!{K9tQ;R!{K2R!{K0u!{K2K!{'2!{[3!#r1>!$9A1!{KFq!sW/S;U!{N5r!{N;fug03FZS;V!{B&:N!x6,9mp!$b2,!#OF,!$aO'!s/+p!#lQ?!x6&p!sN%!x1Sf}OOfwQ:j!$~v/!#4c0!$4U-9k!$y4%kO!#YX%ufuO3S;W!xW,!s8&X!s8$I!s8$O2S;Y!xd,ufsQ9lO4S;Z!w>,uQ9l!xg0t!xg2J!xG2!xw3!#m_>!$4'1!xg-S;[!tR/!xj/p!#570S;\!xj3qfuO4S;]O2S;^O2S;_O2S;`O2S;aO2S;bO!%Gw$EQ2P!v`$!xv$!~-y!#3{$2WO2!~6p!#42$!'<'-!#7L$!{,ts!{,t2Q2TQ2uO6Q;VQ;WQ;bfe!s1$XQ;afd!s1$YQ;`fm!s1$ZQ;_fi!s1$[Q;^fk!s1$\Q;]!x21!y@$vQ2WQ;U!';c'D!t:'!~l$!s$J!$mw~!$mw'Q:NOJeO4i2a3MR!$rr$aOBi2b3sf!&Z/$bOB!s-'!s0,!$qS$!s@/!s2'!s+$!&Zc'!&Zo2n0112;01!&wM$!$sU'!sJ%;OBQ5~!&-r+!#6&%Ei2c3ms!$a&$cO6!t^<!s-'!$_N$!$WI$fYfTO7i2d5ATOPR!sF$d!&ln+dp!yD2{fz!+=>7`f_f\f]f^fZfYfcQ20f[!+JY,!']6'!%7g,BO!'?`-!&-;/bfa!sj+!+>aD!'?K$OOf`Q28f_Q2:f^!}/&ei2e2_H!ug$ei2f2NL!s2$f!&\{$n2011!$w7%21!$up-i2g2LK!s2$g!sR=i2h2S!t+%hi2i2G!$xF$i!sX+0!t+;j2A!sR%j!sREk2G!u+%k!sREl2CX!s2$l!sREm2WF!s2$m!sR?2!sR$n2WM!s2$ni2o2MU!s2$oi2p3S!yL&pi2q4LOL!{0%qi2r2LO!s2$ri2s2ST!s2$s!s+$0i2t2F!uw%ti2u2H!uW%ui2v2MI!s2$vi2w2M!sJ%wi2x2TP!s2$xi2y4errv!s4$yi2z2s!+0W$zi2{3le!&ud${i2|2l!%uw$|i2}4junk!s4$}!s+$@i2~2fc!s2$~i301!v%$30i312q1!s2$1i322q!vM$32i332bw!s2$3i342ra!s2$4i352!&l1$3!$j2$!u^%U!s+$V!s+$Wi363s1!sK%6i373s1!s|%7i382s9!s2$8i392s8!s2$9i3:2s7!s2$:i3;2s6!s2$;i3<2s!t6$3<i3=2s4!s2$=i3>2s3!s2$>i3?2s!~y$3?!tN$!y#%!%rS$Z!s+$[!s+$\!s+$]i3@2s!tk%@i3A2s!tj%A!sD$^!s+$_!s+$`!s+$1i3B2gp!sJ$Bi3C2s!s2%Co").
Qed.

(* [comment removed for export] *)
Lemma rerrno_avoids_repfoot : forall st m a, rmrep st m -> 475740 <= a < 475744 -> ~ rrepfoot st a.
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
  rmrep st m -> munch [(sp - 48, sp); (475740, 475744)]%Z m m' -> wmono (run_segments psegs rc_inp rc_sp rc_mb) m m' -> ATOP <= sp - 48 -> rmrep st m'.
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
  evt (run_segments psegs rc_inp rc_sp rc_mb) (rffin_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo [(bv_unsigned sp - 48, bv_unsigned sp); (475740, 475744)]%Z m st errv)
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 bw lw a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 (errno_addr tp)) ew s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x1a94c) fc None m (seg_rom (run_segments psegs rc_inp rc_sp rc_mb))).
Proof.
  intros until errv. intros TP MR MI FR EW ERR ST LO LOLE.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (475740, 475744)]%Z m) as MU.
  pose proof (wmono_refl (run_segments psegs rc_inp rc_sp rc_mb) m) as WM.
  unfold RATP in *. atop_facts. subst tp.
  rewrite (unsigned_lit 475904) in ERR by lia. change (475904 + -164) with 475740 in ERR.
  rewrite (unsigned_lit 475904) by lia. change (475904 + -164) with 475740.
  (* [comment removed for export] *)
  st1.
  (* [comment removed for export] *)
  st1. st1. st1. st1. st1. st1. st1. st1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    assert (MR2 : rmrep st mX) by (eapply (rmrep_transport_frame_errno st m mX (bv_unsigned sp)); [exact MR | exact MU | exact WM | atop_facts; lia]) end.
  release_frame FR ST (bv_unsigned sp).
  apply evt_done. unfold rffin_post. do 16 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. split; [| exact MR2].
  rewrite (unsigned_lit 475904) by lia. change (475904 + -164) with 475740.
  eapply rw_cells_congr; [| | | exact ERR]; [cbn [cells_bytes cbytes app]; rewrite EW; reflexivity| reflexivity| cbn; tauto].
Qed.
End CANSEC1.
End RF_free_C.
