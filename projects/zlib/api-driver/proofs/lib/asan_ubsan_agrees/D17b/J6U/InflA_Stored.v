(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Segs6u Callee6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require IS6 InflRod6 InflCtx6 InflArmLib6 InflArmLib6b InflNeed6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_InflA_Stored () := KReplay.lz_vm "#%W^I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00!t4y5icall!t+}regs00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option!sH45Logic3and00C56Stdlib6ZArith6BinInt1Z2lt!v#>Z01C!wwx9is_length!th>e!th@2!ya\4D17b3J6U8InflCtx64LMEM00K!ubx2iw!ve^!t{6RETCC=!svc!tr$A_Stored:!s3%Copy3FXG7ArmCOPY4CREG!u1oLFIX!svn5LVARS!zal:!w}&Inv4RINV!txocv_NI!swsO!uqxCINV!#3R72ex!#46=4bool!#3q=3eqbC<!zu~G4cminI8!t1Z6CatSim6msteps00!wsbD6U6Segs6u8s6u_segsC!ti[8PropExec4mkstC!#8{?7Z_to_bv!u5l7s6u_rom!z{n9pc6_leave!s{n:LREG!s|&!#5t~!#5t+M!#5tp6ic_ret!y<\5Hoare6ret_ok!z&fgetr!#4`qR0K!#@xC!#B5,!#4&,4True01!{bA4BvWf!u%oic_sp!#5$<add!t<n8IMG6_TOP!|xoINF_FRAME!s{n;INF_SCRATCH!y7r!w4?pow!#:59q!#:5-!#DZ5!#:3<6modulo!yJrZP!v5r!swp4ic_S!svocv!svp5ic_I0!v`r!swqic_P!tpsP!tpsWB!tpr!swuN!~/9or0!v'o8ic_flush!szocv!szt7ic_TOT!uqo7cv!sys8ic_hooks!x{rfa!sws!#>In6cv_opq!sxn9ic_nofastI!#A#<!x#o6ic_o_Z!sxooffimg!trtS!sxtI!sxtP!sxtW!#3Qqd_fZC9!syZ2E16SymAux3se!#Bs=sub!u,uS!syuI!syuP!syu!xquZ!vjuZ!vjuZO!syu!vjuS!uouS!y[uS!uouI!ttuI!ttuP!syssp47!syn9ic_Sbelow!s{n6lm_ro!#W,jRod6:rod6_clea!#[Dolm_sc!swe3IS6;is6_scalarsK!#;#Z3J6S8ISLayout7is_ptrs!#uF}et_head!t-y3w_!#H]rh!#]qn7lm_lens!#?u_MemRel5cellsK!#nD:3nat!#|c-!sE7!xSm6ZIface7arr_get!xKy7!#{s$s!wVrwork!u#}!t+`!u#58lm_codes!u$y8is!t,b!#7@8winC!$&t7not!#3p{_wind!#9[o5lm_in!wA{c_input!#5p{c!xCro!tz{6ir_!v#~_r!z1{c_outbuf!z1rz!}Eo4izs6!torf!#AXn7iframe!tro7!zl%c!#<ee4cell!{]}!|b_!#8|8leftc!u#y7ir!t,$!u$rmap_f!wqf6mapped!tlvZ!szvS!szvP!szvW!w`_:SymEx2Expr2zw!zT}h!$/y^!t+Eold!t+}bits!t+}nex!#<Gy5ir_in!#dP;=pow_lt_mono_r!#K_;4list01I4!sm&9micromega:ZM!s1';!t&%!u1$!$<8>!sr$0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_soundK!$-~:1K!$B5@1!t:A=!t:0C!y1<4find!v>I3!{x<>pow_pos_nonneg!sN<:pow!sJ&!|EB2K!|EM2!u5D5Psatz06!sOK!tLO1!}K@3!sD@2!}KF8!{FE!#Xk<!$U`&2!skE7!tZF5!#6nk!#Y]-le!#Q?y:ic_next!#RH{;ic_avail!t0~!u9&!#QY{<!u:+!t1|;ic_tota!vE}<!t0+!u;|8ic_adler!#|$<opp!uU}data_type!#7r'5Lists4List2In!#<`<prod00K!sFA!$\~n;saved_slots!$Hm@;bv_unsigned!$`j?3!tme;InflArmLib6<pins_of_reg!#W9e4IS6h<is6!$cI%_h!$W}~XG:cmin_range!#bk75proj1!#c-8iff!yX+!{$&:!s,%_dec;Z_lt_le_dec!yh26Specif7sum!$ZvA8ltb_sp!sh4!z2,8BoolSpec!$[d>ltb!#@F59SatDivModCZ_mod!#?6%!#?='!#:cC9!#@|H1!sqF6!sJF3!wM88eq_ind_r!sD86eq_sym!#D0A2!vY<7eqb_neq!tmF7!$9a75False00!tl<i!#F8-!#47$7ListDef6Forall02I!$3paEx28sidecond00C!stgc_denot!sr_9!sr%Tac3mkEC!wi;3app!t5i6NoVals!ssi2F0!usjF0'K!xOo5K!#Z+h4e!#G9$!tjo1K!$y=?5Instr;branch_!sX&!uDo!tNU5!sXT2!#c-e<cell_read_at!#8#<mul!$Yu<of_n!sc>9mod_small!#8j5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_!#<--!sL95mkrel!#8E8!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#=B;3nat00!$gdd3rdn!#eHjed!#RQC1!%+%:?!s<26BvBase=bytes_le_to_Z!#S6D3!#;FB1!#:Pe9scs!#:Qn=!tj%!#Fx$v!#\j73a!#4ms3!u3i7!#I'$kI!tjo0!xXE4!#[}J4!sr>3Po!y%b!{f/vv!vqi8vb_go!#?Dk8f!sup7rg!su$!#Dwe6region00K!srm!~?g7flat_ok!#Dv<snd!t6f6sok!t5@fs!#3ii8!w{&!xrj;symex!#jJ$!#UZp3ilS!tri4RVal!yof9sym!%Ak%1!{Zgsentry00I!tip!#NHf3run!y6j!uZ$!ti%!{D<6!%>X%!}ffregs_ok!}Ih!#\l$!u}h6reg_i!vrj7changed!stjsr_pi!$I`a!st%5sr_i!#5eginv!x4i4s_pc!snf9mem!#Cpd!vF+_log!%%7=N00!#eo@5bv_eq!#z;9x01!#]k;tra!xYh6s!$MV$!#P6;eq_de!$7uy6ir_ret!#9fp8mod64_!%,1f!s}6hi!w;cAux:zw_neg_mod!#gJAe_gt!wF$!wf;2gt!#W%S6!#epH6".

Module InflA_Copy.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.SeqExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.RomRead.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Prog OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inflate OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvKit.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Segs6u OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.Callee6u.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.IS6 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflRod6 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6b.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition cmin (s : inflate_state) (r : iregs) : Z :=
  let copy := is_length s in
  let copy := if ir_have r <? copy then ir_have r else copy in
  if ir_left r <? copy then ir_left r else copy.

Definition copy_s (s : inflate_state) (k : Z) : inflate_state := iset_length s (wrap32 (is_length s - k)).
Definition copy_c (c : icall) (r : iregs) (k : Z) : icall :=
  icset_outbuf c (arr_blit (ic_outbuf c) (ir_put r) (ic_input c) (ir_next r) k).
Definition copy_r (r : iregs) (k : Z) : iregs :=
  irset_put (irset_left (irset_next (irset_have r (wrap32 (ir_have r - k))) (ir_next r + k)) (wrap32 (ir_left r - k))) (ir_put r + k).

Lemma arm_COPY_eq : forall s c r,
  arm_COPY (mkW s c r)
  = if is_length s =? 0 then ARun tt (mkW (iset_mode s TYPE) c r)
    else if cmin s r =? 0 then ALeave (mkW s c r)
    else ARun tt (mkW (copy_s s (cmin s r)) (copy_c c r (cmin s r)) (copy_r r (cmin s r))).
Proof.
  intros s c r. unfold arm_COPY. mstep1 (@gs_eq inflate_state).
  destruct (is_length s =? 0) eqn:E; cbn [negb].
  - rewrite set_mode_eq. reflexivity.
  - mstep1 (@gr_eq iregs). unfold cmin.
    destruct ((if ir_left r <? (if ir_have r <? is_length s then ir_have r else is_length s) then ir_left r
               else if ir_have r <? is_length s then ir_have r else is_length s) =? 0); [rewrite aleave_eq; reflexivity|].
    mstep1 uc_eq. mstep1 ur_eq. rewrite us_eq. reflexivity.
Qed.

Lemma cmin_range : forall s r, 0 <= ir_have r -> 0 <= ir_left r -> 0 < is_length s ->
  0 <= cmin s r <= ir_have r /\ cmin s r <= ir_left r /\ cmin s r <= is_length s
  /\ (cmin s r = 0 <-> ir_have r = 0 \/ ir_left r = 0).
Proof.
  intros s r Hh Hl HL. unfold cmin.
  destruct (Z.ltb_spec (ir_have r) (is_length s)); [destruct (Z.ltb_spec (ir_left r) (ir_have r)) | destruct (Z.ltb_spec (ir_left r) (is_length s))]; lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section ArmCOPY.
  Variable v : icv.
  Hypothesis C : ictx v.
  Hypothesis MEMCPY : memcpy_run6u.

  (* [comment removed for export] *)
  Definition CREG (w : iw) (R : bvmap 5 word) : Prop := LFIX v R /\ LVARS v w R.

  (* [comment removed for export] *)
  Lemma copy_zero : forall s c r R M,
    is_mode s = COPY -> is_length s = 0 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> CREG (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x6e0))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r) M (ARun tt (mkW (iset_mode s TYPE) c r)) R' M' pc'.
  Proof.
    intros s c r R M Hmode HL HM HRC HX (HF & HV) RI CI.
    open_ictx C. open_lmem HM. open_retc HRC. open_lx HX. open_fix HF. open_vars HV. open_rinv RI. open_cinv CI. open_frame Mfr.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P27 & P13 & P8 & P11 & P1 & P24 & P9 & P22 & P18 & P25).
    unfold mapped in *.
    pose proof (is6_length_h _ _ _ _ Msc) as C92. rewrite HL in C92.
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    arm_symex ilS 8%nat [true] [RVal (ELit 0)] (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals F0
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x6e0))) M s6u_rom) R' HR' Hfr Hms.
    all: try arm_side.
    all: match goal with |- ?G => idtac "LEFTZ" G end.
    set (M2 := wbytes M (zw (cv_S v + 8)) (Z_to_le_bytes 4 16191)) in Hms.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    assert (HM2 : LMEM v (mkW (iset_mode s TYPE) c r) M2).
    { apply (LMEM_store_scalar v C s c r _ M 8 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6_upd_mode_h M (cv_S v) _ s TYPE (lm_sc _ _ _ HM)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    arm_disp C HM2 Hfr R2 Hms2 G26' Hfr2.
    exists R2, M2, (arm6_pc (is_mode (iset_mode s TYPE))). split; [eapply msteps_trans; [| exact Hms2]; subst M2; by_run Hms|].
    cbn [arm_post]. split; [reflexivity|]. split; [| split; [apply same_blocks_mode |]].
    - split; [exact HM2|]. split.
      { subst M2. retc_tower C HRC. }
      split.
      + apply (LX_step0 v s c r _ c r HX NH NB); try reflexivity; [live_mode_tac | exact Xret | exact Xmsg | bk_side].
      + unfold LREG_arm. split.
        { lfix_close2 Hfr2 Hfr HR'. }
        split; [| cbn; unfold TYPE, BAD; intros; exfalso; lia].
        unfold LVARS; cbn [w_r]. regs_via2 Hfr2 Hfr.
    - subst M2.
      apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r) M M); [apply MFRAME_refl | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
  Qed.

  (* [comment removed for export] *)
  Definition MREG (r : iregs) (k : Z) (R : bvmap 5 word) : Prop :=
    getr R 10 = zw (cv_P0 v + ir_put r) /\ getr R 11 = zw (cv_I0 v + ir_next r) /\ getr R 12 = zw k /\ getr R 1 = zw (addr! (AddrU.f_inflate + 0x72c))
    /\ getr R 27 = zw k /\ getr R 20 = zw k
    /\ getr R 2 = zw (cv_sp v - 256) /\ getr R 8 = zw (cv_S v) /\ getr R 18 = zw (cv_ZP v)
    /\ getr R 23 = zw (ir_have r) /\ getr R 9 = zw (cv_P0 v + ir_put r)
    /\ getr R 25 = zw (ir_hold r) /\ getr R 19 = zw (ir_bits r) /\ getr R 26 = zw (cv_I0 v + ir_next r)
    /\ getr R 3 = getr (cv_R0 v) 3 /\ getr R 4 = getr (cv_R0 v) 4.

  Ltac mreg_close HR Hfr :=
    let G10 := fresh in let G11 := fresh in let G12 := fresh in let G1 := fresh in
    let G26 := fresh in let G19 := fresh in
    symex_reg HR (10%bv : reg) as G10; symex_reg HR (11%bv : reg) as G11; symex_reg HR (12%bv : reg) as G12; symex_reg HR (1%bv : reg) as G1;
    symex_reg HR (27%bv : reg) as G26; symex_reg HR (20%bv : reg) as G19;
    unfold MREG; repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | rewrite G10; f_equal; lia | rewrite G11; f_equal; lia | rewrite G12; rewrite ?Z.mod_small by lia; f_equal; lia | rewrite G1; reflexivity
          | rewrite G26; rewrite ?Z.mod_small by lia; f_equal; lia | rewrite G19; rewrite ?Z.mod_small by lia; f_equal; lia
          | match goal with |- ?G => idtac "MREG LEFT" G end ].

  Ltac lreg_leave_close HR Hfr :=
    let G26 := fresh in
    symex_reg HR (27%bv : reg) as G26;
    unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r]; repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | rewrite G26; apply zw_neg_mod
          | match goal with |- ?G => idtac "LREG LEFT" G end ].

  (* [comment removed for export] *)
  Lemma copy_pre : forall s c r R M,
    0 < is_length s <= 65535 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> CREG (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R1,
      if cmin s r =? 0
      then msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x6e0))) M s6u_rom) (mkst R1 (Z_to_bv 64 pc6_leave) M s6u_rom) /\ LREG_leave v (mkW s c r) R1
      else msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x6e0))) M s6u_rom) (mkst R1 (Z_to_bv 64 A6U_MEMCPY) M s6u_rom) /\ MREG r (cmin s r) R1.
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflA_Stored ()) [] "#Dy[p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np'2p'3p'4g0000g001Vg0034g004Rg005>S10g005\S11g006AS12g006fS13O1O1S14O1S15g007KS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g007nS1?Q!sv&8!sd%@O1pB1!tv%8PS1Ag008kS1Bg009GS1Cg009eS1Df4O1O2g00;ES1EQ!s7%g00;aS1FQ11!s%O!u0&GO1S1HO1S1IO1S1JO1!s$7S1KO2!tH$<?p,1vg00=QS1Lf5f4f3O3f1O3g00>lS1Mp,1vQ1Lf6f5f4O3f2!sA$@<Q1Lf7f6f5O3f4O2Q!u]$AgS1Np,1vf5!t,$C7S1O!sh'8f7f6O3f5!sh$DHS1Pg00EaS1Qp,1v!uq$G2S1R!s4%f7!sN$HCS1SQ!sI'Q!sD+9!sD$I\S1TQ1>Q1>g00J6S1Up-0g00JVS!y:$K3S1Wf<f:O2S1XQ1C!ty'LVS1Yg00M_S1Zg00O1S1[p,2fxf9g00P8S1\Q1<Q1F!y3'1!s+'1!s8:1!xq$S1]O1S1^!w3,_!wH7`O2S1af8g00P^S1bO5S1cQ!tQ'0Q!tL$g00QoO2S1df8Q1bO!vY%SDS1e!vt'<f;f:O3f0O3!uQ$Q1YQ1ZQ!sr5!u@1!s%22!u@4!s8+!yp&fO1S1gO1S1h!s7%i!uL5!uR'jO2S1k!u%/TZS1lf:Q1X!tw%n010!s#$20101i202R1pB0120O2!|K%!s+%f0Q!yg&7O2Q!yb,;f:f9O3f8O3Q1P!y56:O3Q!yN8<!t^$VEp,1vp,1C!zf$WWg00X]S1mg00YdS1n!zP+[5S1oQ15!v]$3!s9%XS1pg00\4S1q!sA-O2dO3S1rO2!sM$\W!t2,!w_$Eg00]hS1sQ1sg00^Eg00_YS1t!tR$`nS1u!s0$bES!s^$vO1!s`&BQ!s7'g00cVS1w!x<'!wd&x!s6$JO1S1yO2S1z!so$d3S1{g00dMS1|g00dkS1}!sq+!sY$9O1S1~O2S20Q1CO3S21O2S2!~|%eK!u82BQ1Cg00f\S23!to'S24!sB'sQ!s='!z'-!s%%GO1S25!t{$26O1S27O1S28O2Q1zO2Q1{Q1|Q1}!sg18O1S29O2S2:!tk&;O2S2<!tk$gm!tk9i=S2=!tk,>!tk-=!tk7!{R'27!tl%?!{0-2@O2S2A!tr3!sn+!vW$B!tj&CO2S2D!tj$jM!tj9k^S2E!tj,F!tj-!s=&!zp+!v8&S2G!yR%!u'$!vS$H!sJ-S2I!sg$!{M+wQ!xz&IO1S2JO2S2KO2S2LO2O2S2M!tm$lo!tm9n@S2N!t%,O!tm-!s=&!|V+!tm+P!tm'C!sB-S2Q!s_$!s7&Q!tR%RO2S2SO2S2T!tU$oQ!tU2E!tU$10bS2U!sq,V!tU-!s=&g0123S2W!tZ0g013DS2X!sU$!wr$!sG'!wg&Y!s='U!s=-!tI&!u{&Q!sz/E!sg-!vv+!#5z$4O1S2ZO1S2[O1S2\O2S2]O2!vm-!t4+!yP0!tH+!yP$^!tP&!s$%S2_!u;%^!v5952S2`!v5,a!to$!s7&!ti$fO1S2bO2S2c!so$6F!so97YS2d!tk,BQ!s4'!u]-;O1S2eO2S2f!#>i$18l!st2!sw,:@S2g!sw0!s4&Q!sd%!sU2;QS2h!sU0h!sU5!sR&<bS2i!sR0i!sR0!tk&>4!tk,g01?IS2jg01?e!s=0A7S2k!#3i+28!s<$BI!uO-2k!~=,2@!sF$C[!uo/!xJ$!}7/l!sZ$!}u5!#D2&1Dm!sf5!|8-m!sf$!|n5!sf+F?!tn2!y['!zj,g01GQ!ua0HdS2ng01IkS2oQ2o!#8D,tO2S2pQ1uO2S2qQ1sQ1t!s4&r!v;04g01JH!tK/nQ2qQ2r!vA04g01K!vA/2l!sO-!v644!uN+Ln!s[/m!s[-!v'4!s[,NA!t^8!v144g01OT!sR2!uR,!u84Pg!sR>!u;5g01R:!sX>!u85g01SM!sX>!u88T`p!vv4!u/,!v|@V3p!v|4!sa/!w&>WF!tv2!s^/!tv8XY!sX2!tg3!v0:Y!#3Z-!uV&!sa5!tA5!ty+[!|&0!u\%!t83!sg@\R!sg-1E!|5-!#8@,2[!#>L$sO2S2t!|n$]e!s^12AQ2q!s@$_!y-$Q1Lf_f^f]O3f[fY!ud$`Lf[O1g01ab!sI'`f_f^O3S2uf\fZ!sL$c3f\!w9+g01dE!y?-!#;],vg01eUg01g5S2wQ2u!sT$hOS2x!sK'!sv$i`!t;'af`f_O3S2yf]f[!sC$k3S2zQ1Zf]!#AWB4O1S2{O1S2|!v'%}O1!tW%~Q1xg01l<S30Q30g01l[S3!#Aw$32!#D832Q!sm$33O1S34O1S35O1S36O1!u7$m:S37Q1|g01nRQ2wQ2y!t7%O7g0200!uC'bfaf`O3S38f^f\O4Q!u>%^!u>=!#Kw+2S39Q1xQ!tl811!#BF$3:O1S3;O1S3<O1S3=!sc%Q!tl&21CQ2wQ38!tl-2a!tl'cfbfaO3S3>f_f]!tl+_!w+C1Q!v}%!s$-2S3?Q2HQ!v{$Q32O1S3@O1S3A!sg-!#QI02ZO1S3B!so1!u/+45!u/$>!u/-5T!u/'dfcfbO3f`f^O4g026fS3CQ2YO1S3D!u<&a!#@V,!#Lh$!th$1!|p-!t;+7?Q2wQ1LfefdfcO3S3E!tF'!}:'28_!tL$3Efaf_!vJ+a!~i-!t42!~y+!t4':0S3Fg02;OS3GQ!t1,g02<i!uQ'ffefdO3S3Hfbf`!t6+b!#38,!t61g02>;S3Ig02?XS3JQ3H!vg0A2S3KQ3G!s>&!t?&BR!t?'gfffeO3S3Lfcfa!vm$Ccp,1vfc!s\$LO1O3g02E3!sX'hfgffO3fdfb!sU$FDS3M!sX$dO2g02GW!sP'ifhfgO3S3Nfefc!sS$HjS3OQ1Zfe!y|$p!y5,!xy+2!y\'!s%%AO1S3PO1S3QO1S3RO1S3Sg02J2S3TQ3JQ3N!s]$5g02K!#T&'jfifhO3S3UfffdO4Q!tD%f!tD&28O2Q!sm$LcS3V!sm$U!sm+!#=V$Q1LfkfjfiO3fgfe!u5$OUS3Wfg!#=h$!v6$P_!sR'lfkfjO3fhffO4Q3Wfh!#@7/3g02R!vc+mflfkO3fifg!sS%i!#>+/3g02SG!sS'nfmflO3fjfh!sS%j!#:I53g02T[!sY'ofnfmO3fkfiO4Q3DQ3Wfl!#9[53!#Wi%iQ!#_++pfofnO3!tA$f!#X%&n!#Fq%{Q1=Q1mfoQ!#Vp%xQ1pO3S3X!xk$UoS3Y!#CQ0!~^+;O1S3!~T$[O1S3\O2S3]O1S3^O3!t&829!t&&_O2Q3Y!v@+O1S3`!sZ:!#Lm%fO1S3aO1S3b!sj&c!sj&3!sj,d!sj=!#6R$e!sb&fO2Q!sT?!#4z$g!sT&h!t8&`!t8,i!t|>3O1!s_&j!s_%!u9&!#6t312!#Y4$3kO!#63/O1S3lO1S3m!v2A3!~w$!t9%!x=$mQ!#\2&Q3nO2S3oO3!wL6H!sZ&p!sZ3pO2S3q!#P'+!#M-$!#cq%Q1Up-0Q1VQ1WftfrO2S3r!#cb&!#a7&!#a4%qQ1afpQ1bO5S3s!#aK-d!s=&O3Q!#b,+tfsfr!#b,4!s`1k!s`-lfrQ3r!#`d6!#`^&f0!uo,qQ3XO2Q!zU4rQ!zG%`!s>5c!y77rQ!yO9rQ!y9%i!s>5!xp$m!s>5nO2Q!wd1r!wE$Q!wE5!s_-s!u#:s!u#:s!u#:s!u#:s!u#:s!u#7s!u#7!yD9xfvO2S3t!yD:uQ1aft!yD&u!yD1t!yD5xfwfv!yD6!s`0k!s`-lfvQ3t!yDKu!w':v!w':v!w':v!w':v!w':v!w'7v!w'9!s]-w!te:w!te:w!te:w!te:w!te7w!te5!xh9|fzO2S3v!xh:yQ1afx!xh&w!xh1x!xh5|f{fz!xh6!s`0k!s`-lfzQ3v!xhKy!vi:z!vi:z!vi:z!vi:z!vi7z!vi7!s[-{!tK:{!tK:{!tK:{!tK7{!tK3!x48p+01Af~O2S3x!x7:}Q1af|!x7&y!x71|!x74!sw$p+01@f~!x=6!sf0k!sf-lf~Q3x!x=K}!vX:~!vX:~!vX:~!vX7~!vX5!sY,!uQ$!t49!sA&!t77!sA&!t:4!s>&!t=/!wm<Ep+01CO2S3z!wp9p+01BQ1a!wI$!wv&{!wv0!s@,!wy3!t'$D!t0%!w|5!sl0k!sl1l!s[$Q3z!x&J!tt%!v_<C!v_=C!v_:C!v_3!s]1D!sx=D!sx:D!sx/!wW<Ip+01GO2S3|!wW=F!wW&E!wW&}!wW4E!wW8!t'$H!t0%!wW5}!wW4E!wW1GQ3|!wWNF!vB=G!vB:G!vB1!s[1H!s[:H!s[,!vu<Mp+01KO2S3~!vu=J!vu&I!vu%40!vu4I!vu8!t'$!s0$K!vu5!sl1k!sl1!vu$KQ3~!vuNJ!u}:K!u},p!{#$!$#o'p+01Op+01N!t|$!sF%L!w\5M!#Ig&\!#Ig$41O2Q3Yg02W9S42!sh$O1O1!s`=1FQ3:O1S43!sh&4!sh$!#wC/3I!so'2!sqB1hO1S45!sq&6!t['XWS47!t[I11!t^&8O1S4!#P\%4:!sp'Z5S4;!sp0!sm:2Q3aO1S4<O1S4=!sm&>!uR,!#[J%g02[SS4?!uW0!#;oARp+01PO2S4@!zX=O!zX&N!zX&A!zX4N!zX8!t'$Q!t0%!zX5A!zX4N!zX1PQ4@!zXNOQ!yH&Q!yC%P!wf9PQ!y,=Q!y,;PQ!xo&Q!xj%Q!t&<!xL%Q!xG%Q!xG6PQ!x%6Q!w|%Q!w|3!t,1Q!u1>R!u1;Q!u12R!u19Q!u12R!u16Q!u1>R!u1/!z,<Vp+01TO2S4B!z,=S!z,&R!z,&C!z,4R!z,8!t'$U!t0%!z,5C!z,4R!z,1TQ4B!z,NS!wS>T!wS;T!wS2U!wS9T!wS2U!wS6T!wS>U!wS1!t'1U!tR2V!tR9U!tR2V!tR6U!tR>V!tR,!x}<Zp+01XO2S4D!x}=W!x}&V!x}&E!x}4V!x}8!t'$Y!t0%!x}5E!x}4V!x}1XQ4D!x}NW!vt2X!vt9X!vt2Y!vt6X!vt>Y!vt/!t%1Y!t%2Z!t%6Y!t%>Z!zs,!wu:^p+01\O2S4F!wu=[!wu&Z!wu&G!wu4Z!wu8!t'$]!t0%!wu5G!wu4Z!wu1\Q4F!wuN[!vK2\!vK6\!vK>]!vK'p!#4_$!$AV5!uK$!xp&EQ1C!s`&_O!$?X&!s;%2!s;1!$4u$s!sS,!sH1!$$S&!s}-!#3y$!s}23V!s}9!sS+!sH1R!s}0{!#qr$]1S4H!sU'!tH2!t6$!si+Q3T!ss-E!s5,!$0z,!tl+2o!sF-!tT/!u?3!vA+;!s>-B!s5,Q2e!s}-1C!}0&!sO,!s5'!$$7%!sn-!s$9!{_<cp+01aO2S4I!{_=`!{_&_!{_&J!{_4_!{_8!t'$b!t0%!{_5J!{_4_!{_1aQ4I!{_C!z=-a!z=7b!z=:b!z=+b!z=Bb!z=7b!z=:b!xg+b!z=;Q!z8%b!z8@b!z8+b!z81b!z8B!tO3!u:3!z81b!z81b!z8<b!z81b!z82b!z8?!wW1c!wW:c!wW+c!wWBc!wW7c!wW:c!v-+c!wWBc!wW@c!wW+c!wW1c!wWB!tO3!u:3!wW1c!wW1c!wW<c!wW1c!wW2c!wW;!~g<gp+01eO2S4K!~g=d!~g&c!~g&L!~g4c!~g8!t'$f!t0%!~g5L!~g4c!~g1eQ4K!~gI!yW$e!yy:f!yy+f!yyBf!yy7f!yy:f!xP+f!yyBf!yy@f!yy+f!yy1f!yyB!tO3!u:3!yy1f!yy1f!yy<f!yy1f!yy2f!yy=!w@4g!w@+g!w@Bg!w@7g!w@:g!uo+g!w@Bg!w@@g!w@+g!w@1g!w@B!tO3!u:3!w@1g!w@1g!w@<g!w@1g!w@2g!w@9!~9<!|a$iO2S4M!~9=h!~9&g!~9&N!~94g!~98!t'$j!t0%!~95N!~94g!~91iQ4M!#F[E!yb-i!yb+i!ybBj!yb7j!yb:j!x9+j!ybBj!yb@j!yb+j!yb1j!ybB!tO3!u:3!yb1j!yb1j!yb<j!yb1j!yb2j!yb;!vi1k!vi7k!vi:k!u@+k!viBk!vi@k!vi+k!vi1k!viB!tO3!u:3!vi1k!vi1k!vi<k!vi1k!vi2k!vi7!}K<op+01mO2S4O!}K=l!}K&k!}K&P!}K4k!}K8!t'$n!t0%!}K5P!}K4k!}K1mQ4O!#<^G!vw%m!y37n!y3:n!wb+n!y3Bn!y3@n!y3+n!y31n!y3B!tO3!te+!y38n!y31n!y3<n!y31n!y32n!y39!vR1o!vR:o!u%+o!vRBo!vR@o!vR+o!vR1o!vRB!tO3!te+!vR8o!vR1o!vR<o!vR1o!vR2o!vR5!|];23p+021O2S4Q!|]<20!|]&o!|]&R!|]4o!|]7!t'%2!t0%!|]5R!|]4o!|]021Q4Q!|]IV!t2%!xt822!wK'22!xtA!sP$!xt<!sn%T!sn-E!s5,!xt?!tO4!te+!xt7!s>'B!s5,!xt9!sO-!s5'!xt/!sE%O!|F5!v;13!tj+3!v;B3!v;@3!v;+3!v;13!v;B!tO3!te+!v;83!v;13!v;<3!v;13!v;23!v;3!|/<!se$5O2S4S!|/=4!|/%23!|/&T!|/3!s@&!|/3!t'$6!t0%!|/5T!|/3!sl-!|/$5Q4S!#D3J!vv%5!w4+5!x]B6!x]@6!x]+6!x]16!x]B6!tO+6!x]-6!x]:6!x]16!x]<6!x]16!x]26!x]5!ud17!ud@7!ud+7!ud17!udB7!ud+7!ud-7!ud:7!ud17!ud<7!ud17!ud27!ud1!{A<!sS$9O2S4U!{A=8!{A&7!{A&V!{A47!{A8!t'$:!t0%!{A5V!{A47!{A19Q4U!{AH!x-%9!x-@:!x-+:!x-1:!x-B:!x-+:!x--:!x-::!x-1:!x-<:!x-1:!x-2:!x-3!uD1;!uD+;!uD1;!uDB;!uD+;!uD-;!uD:;!uD1;!uD<;!uD1;!uD2;!uD/!zJ<?p+02=O2S4W!zJ=<!zJ&;!zJ&X!zJ4;!zJ8!t'$>!t0%!zJ5X!zJ4;!zJ1=Q4W!zJC!wf-=!wf+=!wf1=!wfB>!wf+>!wf->!wf:>!wf1>!wf<>!wf1>!wf2>!wf1!ta1?!ta+?!ta-?!ta:?!ta1?!ta<?!ta1?!ta2?!ta,!yG<Cp+02AO2S4Y!yG=@!yG&?!yG&Z!yG4?!yG8!t'$B!t0%!yG5Z!yG4?!yG1AQ4Y!#F7D!w'+A!w'+A!w'-A!w':B!w'1B!w'<B!w'1B!w'2B!w'/!t44C!t41C!t4<C!t41C!t42C!t4'!x7<Gp+02EO2S4[!x7=D!x7&C!x7&\!x74C!x78!t'$F!t0%!x75\!x74C!x71EQ4[!~XH!vV+E!vV1E!vV<F!vV1F!vV2F!vV'g02^M!s>,G!sw$g02_4S4]g02_TS4^O1g02`@S4_Q!s3'`S4`Q1|!s3$a>S4a!s3+\S4bg02b@S4c!s;'bkS4dg02cJS4eQ4eg02cjS4fg02dJS4g!#~=$e5S4hQ1|!$fd&!tl$eXS4iQ!s>&xO2S4jO4g02f?S4kO7g02f_Q!t8&Q4fO2S4lg02gAf0f2g02h3S4mQ1Ug02hMS4nO2S4oQ1{!s9&mf0f2O2Q4nO3dg02iY!t7$Cf1O3O4S4pi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q1B!$hs+xO2f0i247__arith!sI$4Q4]!ve$Q!vm&Q!vh&Q!vc&Q4b!uG,dQ!vO$Q4fQ!vE$!v$'CO2S4qg02j8S4r!s<&2eO2S4sO4Q4kO7Q4lQ4!tt%1!tz%!tq'!y>$!sS%tf0!td%O5!ym,!xt%!yV%!yL/H!yk$2f!%46+2j_S4u!sH3!%4~%!wt$v!z~0I!sF/!t$-J!zN%!%I\-!s^&!sl%wQ2jg02kGS4x!s\,KO1f1O3pB0000i252Ha!|I$5Q!sW$!sh'w!sX0!t60!sR$!u6$!v,%yQ4vQ4t!tp&!u`,!s+%S4z!t$&!tT%2e!tM,!tG%S4{!tJ02!zO$|!t>/S4}!x0$|!{[%kkS4~Q4^g02lKS50g02m7S51!sD%m`S52Q1|Q3PO2S53Q!s?$Q!s:&@O2!s1'1O2S54O3O3g02nIS55O2!z#'O3Q!}p,o5S56!t'%oSS57Q1|f2O2S58f1Q!s5%3O2S59O4!zO'g0301S5:!zT8!s=:!{&?g030US5;!uz$!%Ku%2S5<Q4iQ!z|+S5=g0318S5>Q4e!{|C!ss&1!ss+?Q4ig031ZS5@!|E$jQ1<O3S5A!t-&O8Q!t$'!u99g032=S5B!uUTQ4qQ4r!ta'!vk$C!uK+D!u>BCQ4iQ5?!sV+EO7!tvBQ!tq^<!t6+FQ5=!t9/!sz9!u5J!w&'S5GO7S5HO8O8O8!#4>:i264__x!#;<$6i274__x2!s4$7i284__x3!s4$8!|F+Q1Bf!#4Q$S5IQ1Bf3!|x%5J!#3B&!#;T%f!x{$K!sV$f3!#;o/!{M%L!sd&!#<3'5LQ5J!~U1!}t-6!s+$7!s+$8f0!#3b/MO1O2!s2,!#<h%MO1f5f6f7O6!#6g$i296__sat!#6w$9i2:!s6%!v3%:i2;!s6%!v=%;i2<!s6%3!s6$<i2=1H!s1$=!#>32G!#>30GO!%G7&p!#LL$!%XI5!#7;$!#Z=+g032aS5MQ1|Q3F!#7A'!#R\2{!x\$!sL%K!sL-!#[60EQ1Cg0349S5N!sK-!s@,5ZS5O!s@1!#\?&!sX+Q!sH0Q!t/77<S5P!t/88^S5Q!t/:!sX'Q!sH0!u81|!yE,0O2S5RQ1Bf0!tU,2O2S5S!wN,37!vW,L!#:<$S5T!w[%5TQ3\!#9t+i2>1i!y_$>!t9,!t/+!#O-,S5U!t/4K!t/0V!t/&V!t/0!t&-!v/,:AS5W!ue-BQ!s5+!%NV73;cS5X!sW1X!sW@=FS5Y!sW1Y!sW6Eg03>eS5ZQ2KO1S5[g03?BS5\!sa1!s5'Q2KO2!s$=!#Iu;Mp+02KO2S5]!#Iu<!$cO%2!$cO%5^!#Iu3!$cO7!t'%!s0$!$cO5!sl1k!sl1l!s[$Q5]!#\sG!}E/L!}EHM!}E;!|f&M!|70!|q&M!};:M!};+M!};;!|\&!s}3Q!s}:!sS'!sH1!}13!|g;O!{^'_!y;&_!{^;|Q!|J;!sj+`!sj&`!|JB!|6&M!|E1M!{l8!|1&M!|@1!sR;Y!sR1Y!sR6EQ5[!{r&M!|%1M!|%F!y77N!y7BN!y77N!y7:N!y7+N!y7BN!y77N!y7:N!y7+N!y7QP!xK'a!vI&a!y7U!sj+b!sj&b!y7IN!y71N!y7?N!y71N!y7?N!y71N!y7<N!y71N!y7B!#68;!w?$OO2S5c!#68<N!#68%M!#68%d!#683M!#687!t'$!xS$O!#685d!#683M!#680OQ5c!#68N!x@'O!{Y?Q!{Y7Q!{Y:Q!{Y+Q!{YBQ!{Y7Q!{Y:Q!{Y+Q!{YQS!zm'!#Te%5e!{YU!sj+f!sj&f!{YIQ!{Y1Q!{Y?Q!{Y1Q!{Y?Q!{Y1Q!{Y<Q!{Y1Q!{YD!xg1R!xg7R!xg:R!xg+R!xgBR!xg7R!xg:R!xg+R!xgQT!w{'g!uy&g!xgU!sj+h!sj&h!xgIR!xg1R!xg?R!xg1R!xg?R!xg1R!xg<R!xg1R!xg@!#5@;Up!{c$2S5i!#5@<R!#5@%Q!#5@%j!#5@3Q!#5@7!t'$T!t0%!#5@4j!#5@3Q!#5@0SQ5i!$3kG!z\%T!{17U!{1:U!{1+U!{1BU!{17U!{1:U!{1+U!{1QW!zE'k!xC&k!{1U!sj+l!sj&l!{1IU!{11U!{1?U!{11U!{1?U!{11U!{1<U!{11U!{1B!xP1V!xP:V!xP+V!xPBV!xP7V!xP:V!xP+V!xPQX!wd'm!ub&m!xPU!sj+n!sj&n!xPIV!xP1V!xP?V!xP1V!xP?V!xP1V!xP<V!xP1V!xP>!#4Y;!t1$WO2S5o!#4Y<V!#4Y%U!#4Y%p!#4Y3U!#4Y7!t'$!ug$W!#4Y5p!#4Y3U!#4Y0WQ5o!#4YH!zP$X!zr:Y!zr+Y!zrBY!zr7Y!zr:Y!zr+Y!zrQ[!z-'q!x+&q!zrU!sj+r!sj&r!zrIY!zr1Y!zr?Y!zr1Y!zr?Y!zr1Y!zr<Y!zr1Y!zr@!x94Z!x9+Z!x9BZ!x97Z!x9:Z!x9+Z!x9Q\!wM's!uK&s!x9U!sj+t!sj&t!x9IZ!x91Z!x9?Z!x91Z!x9?Z!x91Z!x9<Z!x91Z!x9<!#4';]p!{1$2S5u!#4'<Z!#4'%Y!#4'%v!#4'3Y!#4'7!t'$!th$[!#4'5v!#4'3Y!#4'0[Q5u!#OxG!z[+\!z[+\!z[B]!z[7]!z[:]!z[+]!z[Q_!yo'w!wm&w!z[U!sj+x!sj&x!z[I]!z[1]!z[?]!z[1]!z[?]!z[1]!z[<]!z[1]!z[>!wb1^!wb7^!wb:^!wb+^!wbQ`!vv'y!tt&y!wbU!sj+z!sj&z!wbI^!wb1^!wb?^!wb1^!wb?^!wb1^!wb<^!wb1^!wb:!#3=;!~m$_O2S5{!#3=<^!#3=%]!#3=%|!#3=3]!#3=7!s[$`!t0%!#3=4|!#3=3]!#3=0_Q5{!#@BH!yW$`!z+7a!z+:a!z++a!z+Qc!y@'}!w>&}!z+U!sj+~!sj&~!z+Ia!z+1a!z+?a!z+1a!z+?a!z+1a!z+<a!z+1a!z+<!wK1b!wK:b!wK+b!wKQd!v_&60!t]%60!wKU!sj+!uI&61!wKIb!wK1b!wK?b!wK1b!wK?b!wK1b!wK<b!wK1b!wK8!~O<ep!z?$2S62!~O=b!~O&a!~O%63!~O4a!~O8!t'$!sF$c!~O5!sl1k!sl1!~O$cQ62!~OI!yK$d!ym:e!ym+e!ymQg!y%'4!y%&4!ymU!sj+5!sj&5!ymIe!ym1e!ym?e!ym1e!ym?e!ym1e!ym<e!ym1e!ym:!w44f!w4+f!w4Qh!vH'6!vH&6!w4U!sj+7!sj&7!w4If!w41f!w4?f!w41f!w4?f!w41f!w4<f!w41f!w46!}y<ip!y~$2S68!}y=f!}y&e!}y&9!}y4e!}y8!t'$h!t0%!}y59!}y4e!}y1gQ68!#IaK!yV$h!yV+h!yVQk!xj':!xj&:!yVU!sj+;!sj&;!yVIi!yV1i!yV?i!yV1i!yV?i!yV1i!yV<i!yV1i!yV8!v]@l!uq'<!uq&<!v]U!sj+=!sj&=!v]Ij!v]1j!v]?j!v]1j!v]?j!v]1j!v]<j!v]1j!v]4!}3<mp!yM$2S6>!}3=j!}3&i!}3&?!}34i!}38!t'$!|V$k!}36?!}34i!}31kQ6>!}3C!y#=n!x;'@!x;&@!y#Uo!sj'A!sj&A!y#Im!y#1m!y#?m!y#1m!y#?m!y#1m!y#<m!y#1m!y#6!uo?30!uo'B!uo&B!uoIn!uo1n!uo?n!uo1n!uo?n!uo1n!uo<n!uo1n!uo2!{n;31p!x]$2S6C!{n=n!{n&m!{n&D!{n4m!{n7!t'$30!t0%!{n5D!{n4m!{n1oQ6C!{nF!x9:2!x9'E!x9&E!x9H31!x90!&R{$!x9:!sR-X!sR?Y!sR1Y!sR6!x9,!sO-!s5'!x92!u%42!u%12!u%?2!u%12!u%?2!u%12!u%<2!u%12!u%0!z:<5p+033O2S6!%fx<32!z:%31!z:&!%fx3!s@&!z:3!t'$4!t0%!z:5!%fx3!sl-l!s[$Q6!%fxC!wK14!wK14!wK?5!wK15!wK?5!wK15!wK<5!wK15!wK2!tS46!tS16!tS?6!tS16!tS<6!tS16!tS-!xv<9p+037O2S6H!xv=6!xv&5!xv&I!xv45!xv8!t'$8!t0%!xv5I!xv45!xv17Q6H!xvL!vf$8!vu18!vu?9!vu19!vu<9!vu19!vu0!s}4:!s}1:!s}<:!s}1:!s}+!wr<=p+03;O2S6J!wr=:!wr&9!wr&K!wr49!wr8!t'$<!t0%!wr5K!wr49!wr1;Q6J!wrL!v8$<!vG1<!vG<=!vG1=!vG+p+02FQ!&`z$!v9&!sb$!$g`$3@eg03A<S6L!s9%O2g03A\S6M!s6%f1f0O4g03B<O3S6N!&_y$p+03?Q1sQ3]f1O2S6OQ3Sg03CSS6PQ1<!&Vp/1\Q15f!~E&S6QO5!#;#$i2?1opB112?i2@1r!s1$@Q1A!t2,<!t2%!&\},!':[%S6RO2S6SQ3S!&ZQ+5!sb;3ZO!tt$T!sU$~!sO=!&Z]+!&eN$!t8$UO2S6VQ3SQ5ZQ!&k+21Q!&nm&O1S6W!t%C4<!sz%X!t_%Y!vU%D=S6Z!&\#3!s/$!&[}56[!u7GgO1S6\O1S6]!tn%S6^Q3S!sK-1!&]G0!s;-!z5$!t=+!'>c1S6`!w0>5!t9%aQ3SQ3l!sO>!zo$S6b!wY$o!$b2+2HO2S6c!s`=!%;/$S6d!uD$!&o[=!s%13aO1S6e!uB1O!v8&f!t==!v]$2S6g!tw&!'/>/4!sB%h!u^>!sI&i!t|6!#:&$S6j!x>>:O1S6kO2S6l!vq$9!tx>\!su%m!sO$?!sO;~O2S6n!t]3!|^%oO5!sX529O2S6p!w5=1Q1]!vl/qO5O2!s$;!#7_;Bp+03@O2S6r!#7_<?!#7_%>!#7_%s!#7_3>!#7_7!t'$A!t0%!#7_4s!#7_3>!#7_0@Q6!&bgC|Q1|Q!#5w-AQ6OQ3SQ!#5H+!#5C$!#5>5?Q!#4y??Q!#4i9?Q!#4G$!#4#3?Q6Y!s?$[!s?5!~e$!}{4?Q!}k:?Q!}[%!}J4?Q!}:%!|L4?Q!|<%!{~4?Q!{n%!{X4?Q!{E:?Q!{5:?Q!{&%!zq1?Q!zf%!zAC!so-@!wAA@!wA;@!wA;@!wA;@!wA;@!wA;@!wA;@!wA;@!wA;@!wA;@!wA;@!wA;@!wA8@!wAF!~Z<Fp+03DO2S6t!~Z=C!~Z&B!~Z&u!~Z4B!~Z8!t'$E!t0%!~Z5u!~Z4B!~Z1DQ6!&g}B!u{+B!ycAC!yc;C!yc;C!yc;C!yc;C!yc;C!yc;C!yc;C!yc;C!yc;C!yc;C!yc;C!yc8C!ycH!sm-D!vx;D!vx;D!vx;D!vx;D!vx;D!vx;D!vx;D!vx;D!vx;D!vx;D!vx;D!vx8D!vxD!}[<Jp+03HO2S6v!}[=G!}[&F!}[&w!}[4F!}[8!t'$I!t0%!}[5w!}[4F!}[1HQ6v!}[KF!yB;G!yB;G!yB;G!yB;G!yB;G!yB;G!yB;G!yB;G!yB;G!yB;G!yB;G!yB8G!yBF!sk-H!v];H!v];H!v];H!v];H!v];H!v];H!v];H!v];H!v];H!v];H!v]8H!v]B!|w<Np+03LO2S6x!|w=K!|w&J!|w&y!|w4J!|w8!t'$M!t0%!|w5y!|w4J!|w1LQ6x!|wKJ!y#;K!y#;K!y#;K!y#;K!y#;K!y#;K!y#;K!y#;K!y#;K!y#;K!y#8K!y#D!si-L!vB;L!vB;L!vB;L!vB;L!vB;L!vB;L!vB;L!vB;L!vB;L!vB8L!vB@!|A<Rp+03PO2S6!&ui<3!&eg%3!&eg%6!&ui33!&eg7!t'%Q!t0%!|A5!&ui33!&eg03PQ6z!|AKN!xd;O!xd;O!xd;O!xd;O!xd;O!xd;O!xd;O!xd;O!xd;O!xd8O!xdB!sg-P!v#;P!v#;P!v#;P!v#;P!v#;P!v#;P!v#;P!v#;P!v#8P!v#>!{c<Vp+03TO2S6!&yu<3!&gE%3!&gE%6!&yu33!&gE7!t'%U!t0%!{c5!&yu33!&gE03TQ6|!{cKR!xI;S!xI;S!xI;S!xI;S!xI;S!xI;S!xI;S!xI;S!xI8S!xI@!se-T!ud;T!ud;T!ud;T!ud;T!ud;T!ud;T!ud;T!ud8T!ud<!{,<!s^$XO2S6!&~,<3!&iM%3!&iM%7!&~,33!&iM7!t'%Y!t0%!{,47!&~,33!&iM03XQ6~!{,KV!x-;W!x-;W!x-;W!x-;W!x-;W!x-;W!x-;W!x-8W!x->!sc-X!uI;X!uI;X!uI;X!uI;X!uI;X!uI;X!uI8X!uI:!zO<^p+03\O2S71!zO=!&l#%3!&l#%72!zO4!&l#7!t'%]!t0%!zO52!zO4!&l#03\Q71!zOKZ!wk;[!wk;[!wk;[!wk;[!wk;[!wk;[!wk8[!wk<!sa-\!u-;\!u-;\!u-;\!u-;\!u-;\!u-8\!u-8!yq<bp+03`O2S73!yq=_!yq&^!yq&4!yq4^!yq8!t'$!s`$`!yq64!yq4^!yq1`Q73!yqK^!wP;_!wP;_!wP;_!wP;_!wP;_!wP8_!wP:!s_-`!tk;`!tk;`!tk;`!tk;`!tk8`!tk6!y;<fp+03dO2S75!y;=c!y;&b!y;&6!y;4b!y;8!t'$e!t0%!y;56!y;4b!y;1dQ75!y;Kb!w5;c!w5;c!w5;c!w5;c!w58c!w58!s]-d!tP;d!tP;d!tP;d!tP8d!tP4!x]<jp+03hO2S77!x]=g!x]&f!x]&8!x]4f!x]8!t'$i!t0%!x]58!x]4f!x]1hQ77!x]Kf!vr;g!vr;g!vr;g!vr8g!vr6!s[-h!t5;h!t5;h!t58h!t52!x#<np+03lO2S79!x#=k!x#&j!x#&:!x#4j!x#8!t'$m!t0%!x#5:!x#4j!x#1lQ79!x#Kj!vW;k!vW;k!vW8k!vW4!sY-l!sr;l!sr8l!sr0!wI;42p+040O2S7;!wI=o!wI&n!wI&<!wI4n!wI7!t'%1!t0%!wI5<!wI4n!wI040Q7;!wIKn!v<;o!v<8o!v<2!sW,40!sW740!sW-!vk<6p+044O2S7=!vk<43!vk%42!vk&>!vk3!s@&!vk3!t'$5!t0%!vk5>!vk3!sl-!vk$4Q7=!vkJ42!uy83!uy-g03D!+8/$+048p+047!tr0!}/'7!tq$!'4S+45!'u_-Q!+MB%xO2d!uF$!'m[2!sX/29!sX,29!sX+`!sX=3b!sX,3b!sX+d!sX>e!sX-e!sXHg!sX-g!+OU$7?O!'YP745Q1rO!'U:7!u\,\!u\-\!tP+!'JC%46O1!$jW'!sd643!sd,43!sd-!'Cz3!sp$2!sr@5!sr-5!tX/7!tXG!wt-49!sd/;!sd0!sa7=!sa-=!u;2!':u/!u;,!#F-+O!#F8/!t-/6!'tW8!sA&_!yc:6!'i,8!sA&f!sA=!'_E946!'[/;46!'Oy047!w&96!'IA<!sY$2!s[:!'Cw-!t&>!'?O-!sM,!sJ1!'?O:!tN,!wV7!#659!t7$9O2S7!'U'<4!&V%%4!&V%%7!'U'34!&V%7!t'%:!t0%!#654!'U'34!&V%049Q7!'U'M48!yz=9!yz=9!yz=9!yz=9!yz=9!yz=9!yz2:!xv99!yz>:!yz;9!yz2!t&=!yz0:!yz69!yz>:!yz?!t91:!w;=:!w;=:!w;=:!w;=:!w;=:!w;2;!v79:!w;>;!w;;:!w;2!t&=!w;0;!w;6:!w;>;!w;;!~5<!s]$=O2S7!'Y3<4!&Yl%4!&Yl%7!'Y334!&Yl7!t'%>!t0%!~55!'Y334!&Yl04=Q7!'Y3M4<!y]==!y]==!y]==!y]==!y]==!y]2>!xY9=!y]>>!y];=!y]2!t&=!y]0>!y]6=!y]>>!y]=!t71>!vv=>!vv=>!vv=>!vv=>!vv2?!ur9>!vv>?!vv;>!vv2!t&=!vv0?!vv6>!vv>?!vv9!}S<Cp+04AO2S7!']a<4!&]x%4!&]x%7!']a34!&]x7!t'%B!t0%!}S5!']a34!&]x04AQ7!']aM4@!y@=A!y@=A!y@=A!y@=A!y@2B!x<9A!y@>B!y@;A!y@2!t&=!y@0B!y@6A!y@>B!y@;!t51B!vY=!'~z<4B!vY=B!vY2C!uU9B!vY>C!vY;B!vY2!t&=!vY0C!vY6B!vY>C!vY7!|q<Gp+04EO2S7!$zc<4!&bZ%4!&bZ%7!$zc34!&bZ7!t'%F!t0%!|q5!$zc34!&bZ04EQ7!'b]M4D!x{=E!x{=E!x{=E!x{2F!ww9E!x{>F!x{;E!x{2!t&=!x{0F!x{6E!x{>F!x{9!t31F!v<=!+'w<4F!v<2G!u89F!v<>G!v<;F!v<2!t&=!v<0G!v<6F!v<>G!v<5!|7<Kp+04IO2S7!$}|<4H!|7&G!|7&!$}|3!s@&!|73!t'$J!t0%!|75!$}|3!sl-!|7$IQ7H!|7NH!x^=I!x^=I!x^2J!wZ9I!x^>J!x^;I!x^2!t&=!x^0J!x^6I!x^>J!x^7!t11J!uw=J!uw2K!ts9J!uw>K!uw;J!uw2!t&=!uw0K!uw6J!uw>K!uw3!{U<Op+04MO2S7!%%_<4L!{U&K!{U&!%%_3!s@&!{U3!t'$N!t0%!{U5!%%_3!sl-!{U$MQ7J!{UNL!xA=M!xA2!+3E84M!xA>!+4d:4M!xA2!t&=!xA0!+3~54M!xA>N!xA5!t/1N!uZ2O!tV9N!uZ>O!uZ;N!uZ2!t&=!uZ0O!uZ6N!uZ>O!uZ1!zs<Sp+04QO2S7L!zs=P!zs&O!zs&M!zs4O!zs8!t'$R!t0%!zs5M!zs4O!zs1QQ7L!zsNP!w|2!+5384!+4+=4!+4+:4!+4+14R!t&<!w|0!+4+54!+4+=4R!w|3!t,1R!u1>S!u1;R!u12S!u19R!u12S!u16R!u1>S!u1/!z,<!s'$UO2S7N!z,=T!z,&S!z,&O!z,4S!z,8!t'$V!t0%!z,5O!z,4S!z,1UQ7N!z,NT!wS>U!wS;!+4c14!+4c84!+4c14!+4c54!+4c=4V!wS1!t'1V!tR2W!tR9V!tR2W!tR6V!tR>W!tR,!x}<[p+04YO2S7P!x}=X!x}&W!x}&Q!x}4W!x}8!t'$Z!t0%!x}5Q!x}4W!x}1YQ7P!x}NX!vt2Y!vt9!+5414!+5454!+54=4Z!vt/!t%1Z!t%2[!t%6Z!t%>[!zs,!wu:_p+04]O2S7R!wu=\!wu&[!wu&S!wu4[!wu8!t'$^!t0%!wu5S!wu4[!wu1]Q7R!wuN\!vK2]!vK6]!vK>^!vK'g03F6!sT%!+yq+vp+04aQ!,0m&p+040O6!$&Q+!,0Q9!%;T&S7TO2S7UQ3AQ1D!sr$!+|B$3GJp+04bp+04`p+02kp+02_g03I!'3j$C!sV&!+,_'!s5+Q1KO2!v|&!$/q$1!%FX&!xK%!s{%O2S7V!sa%7V!#<7%`!ub$!wT%!s=$3V!s=+!s;,!tG-g03INS7W!vl$|!sC$CO3Q2X!s7&!s}+!s>%!s;%!s{+Q!,Fh-!t0&!ty1c!v1%2S7X!ty&X!sz&a!ty1X!s|&!+34-7X!ty&!+&t$!tt,X!tt8a!tt7a!tt2!|@<e!t7%2S7!'D_<4!%|c%4!%|c%7Z!|@4!%|c7!t'%!sF$!%|c5!sl1k!sl1!|@$cQ7!'D_C!w>'7Y!w/&!#B;&c!w/0!uc%f!t^$O2S7[!vF&d!w>/[!w>&f!w>2[!w>8d!w>7d!w>4!tM-g!v2$O2S7\!sU&e!tM/\!tM&g!tM2\!tM8e!tM7e!tM0!xc<i!t5%2S7!&z<<4!%wM%4!%wM%7!&z<34!%wM7!t'%h!t0%!xc5!&z<34!%wM04gQ7!&z<CEQ7]!uh&!+'h/!uS$j!tN$O2S7_!vo&j!vo2_!vo8h!vo7h!vo2!t6-!u3$iO2S7`!t6&k!t62`!t68i!t67i!t6-!w}<m!t3%2S7a!w}=!%r?%4!%r?%7b!w}4!%r?7!t'%!wH$!%r?5!sl1k!sl1!s[%Q7a!w}Fa!vI&m!vI1!uV%n!tQ$O2!vU8l!vU7l!vU-g03IgS7c!t0&oO!+'_%!t:%g03JNS7dQ1B!sG9Q1E!s5,!sI,!wW$!s]-50!s]+n!s]1n!s]'50!s?%!x4952!sI%2S7e!x4=!$F7%4!$F7&f!x44!$F77!t'%1!t0%!x45f!x44!$F7050Q7e!x4C!v#'1!v#+!'vw$!w@'5!'r7'!v#&!v\/!sB3!'[e&!vu$!sI+!w;4!'ou'51!s]11!s]+3!w;@5!sI%2S7g!w;<5!%k^%5!%k^%7h!w;35!%k^7!t'%4!t0%!w;5h!w;35!%k^053Q7g!w;?S7i!w>/4!v&+2!{?'nS7j!wR%!vH$!sN%5!sD&KPS7kQ1B!sG9Q!#Ba&55!x>'!vi%g03L4S7l!s]9O3Q!sA+4!sA+!%jH%UQ!t?/5!sE+7!t?17!t?+!tX&!~i%UQ1|Q7l!uZ&7O1!s9%f!sS'7!sv+9O1!vP-000S7mO2!s_-7m!sF1!s^,O3f1!tq,6!sy+8O1O2S7ng03LQS7o!,By,9O2S7p!#?U%!,mI,7q!s:'9!uT&CQ2:!%w:,!tg$rQ7o!,da17sQ2V!sW&!s7%t!se'^!se3u!'OU%1yO2S7vQ!'QV'1!&P%%1CQ1z!s\3w!'O]/1yf!'O]27x!'Q%0!sh/!sF$y!'Pu&sO2S7z!tF,2s!tF+2t!tF3{!'P}0s!tF5|!'P}0t!tF3}Q7!,DJ-!v<$~!tt'!s=&O2Q!vP,!,vj1S80Q!'U7,5>!wq$81Q!'U/05!'eI'!'Sw05@!#43$!sy12!uM0!sO%A!%}%$!uT083!'Tw:5A!tV%4!uf28!'T}'\O2S86!w--\!w-,]!t_37!w-1\!tX58!w-1]!tF39!tF'JO2S8:!tF-J!tF,K!tF3;!tF1J!tF5<!tF1K!tF3=Q4yQ4zQ4{Q4!xZ$!#Pz+~O2S8>!s`'!,IA&2S8?!x]-B!ta3@p-0p-!%_;&!s%%!']G256Q1|!s+6!']_%f4!s<'7Q1|f4O2S8Af3!sE'O4S8BO4f4!s7,f1!sh;8!sM/O4S8C!s`1S8D!'^v'!'W1U!'TT%3BO2S8EQ4i!'Rr,8F!'T$B!t$A<Q4iQ8E!su+G!'VoDMBS8H!u;\!w/$Ig03MfS8JQ4q!tI+Kg03NMS8L!t&U8EQ!sr1M!tZG6!}5$N!sa2OO7S8P!'Wx~8I!t;&g03O1S8Q!sX7f6O6S8RO7S8S!xQ`!tB&N!uW+T!sug!yH,U!su+!u?:7O6S8V!'YU$O8O8S8W!'Y^<pB0126!s+$7!s+$8i2A4__x4!s4$Ai2B4__p!#Ae$Bi2C4__p!'Y~$C!~s61Bf1f0O2S8X!s2%2!#KO,f5Q1CO3S8Y!#KE'f3!s9&Z!s6&4!s6&[O2O2S8\!#W&'f6O2S8]f7O2S8^Q8]Q8]f;!#4U-!s+>!'ZB1!s+$A!s+$B!s+$Cf0!#AW8HO!#AO&!'i;$!s<6!#A;7J!#b+$!#R+%5J!sR%2S8_!su/S8`Q8_!s{7!sm,fAfHfKfTp+03Gp+03SO<!'[z&D:!'[j$6225!s:$Di2E!s:,!'\J$Ei2F!s:,7!s:$Fi2G!s:,8!s:$Gi2H!s:,9!s:$Hi2I!s:+3!']2$Ii2J!s:,!yc%Ji2K!s:,!yq%Ki2L!s:,!']>$Li2M!s:,4!s:$Mi2N!s:,!u>%Ni2O!s:,!u>%Oi2P!s:,!u>%Pi2Q!s:,!u>%Qi2R!s:,!u>%Ri2S!s:+4!u>%S!{'$=f0O1!wo$!#Ex&!#F4+O2S8aQ7j!#GS-!#Fa'2!#HU%!sB9!sw+9!#Jn'!#Hn$!#HI0!sX,!#Ii$!sA%8!sA+!&0=%U!t:09!sE+;!t:1!+0:'!tS'!{8,f!s@';!sc+=!zy:=!#I6+!sY%:!sY+<!v2%bQ7pQ7rQ7sQ7uQ7vQ7wQ7xQ7yQ7zQ7{Q7|Q7}Q7~Q!#DU1B!se%c!#DU2C!#DU9D!sV%d!#?t2e!#DX5E!#DX6f!#DX;E!t%%g!#Ap2hQ86Q87Q88Q89Q8:Q8;Q8<Q!#B018>Q8@!#AFN!#@P&2!#@`:9!#@`0O4S8i!#A6;!sd4!s+$8A!#A90j!sy5kO4S8l!#AQ`C!#AF1m!#AFe!'oq'!srC!#A>\11Q4!#Q5$8n!#?g1oQ!#A99!#@dCC!sp2pO7O7S8q!#@Y}n!t;+rQ!#@<$s!t<DD!vuD!#?:+!ugF!xk-tO8S8u!#?Q+!#?LL!#?D$!#?<$!#?'50f!wq$vQ1Bf2!s2%wQ7WQ!#>y$8[!#>l%!#cS$S8xO2O2Q8^!#>i%4O2S8y!s3&7O2S8z!sW&6f7!,p|&!#>s^!#eF$!#=r$Np+05LO2S8{!#91%L!y~%|Q!s8/!#6A%N!#7J'LO1fAfIfOfXp+0!&PQ$WO;!vO$!#;`$D!s+$E!s+$F!s+$G!s+$!'rG$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$Si2T2H!#5~$T!#;H0<!to+:!u=%}!#8<M8cQ8eQ8fQ!#6GNQ!#6DD!#5H&!s6'8C!#5c;8B!#P'2~!s,$90!#5NB!#3c9!~~=!#3}E2|O2S91!#3-092!saH[O2S93!sa24O7O7S95!}gP!+#P'96!}ZUS97!wh07WQ8Z!#I7+!#m9$S98Q!}<%S99!s@'f1O3S9:!|_AS9;f0Q8{!{|,!|B7fOO!#DH$!|$~!|$%!{z,i2U1bn200212U!#A^%11000!s'$i2V2b!#Dx$V!s+$U!#D~+!s[<!sU/!#tv&g!u\&5O!vM$<eQ9<g03OUS9=!w9$!sD$6O1!s3$!#kH2!wF%2S9>!#k;75!#k;%4!#k;$9!&gw3!s@&!#k;28p+057!tG%!#k;%S9@!t1,9!&gz3!so+S9A!#kA%6f!%Rq?i2W1z!s3$Wg03P3S9BQ1UQ1V!ui/!uR$Cg03POS9D!zD'!$4h$U!uv$f0O2Q9DO3Q3C!#8e&f1O3O1S9E!z:%!s@,!t_%1!se,2f1!se&!#E4%9FQ9E!sF,3f2!sF0g03Po!tC%f0n20!uP'12!s-%0i2X1y!uL$Xi2Y1x!s1$YS9G!u2&9F!{^$X!s+$YS9Hf!#HG&7!uf$!#H&Y!#Hi$9I!#H&2=!#H&9!+MX%!#H#/9J!#H#5?!#H#59K!#H#;?!s~2!sU$L!#G|l!#7mD!#5r,!#B]q!#F#,S9M!#B]$9N!t<'g03QPS9O!#9;8pO6S9P!#AZ\S9Q!v9399!{o$B!+4@&9Rf5O2S9SQ8xg03R4S9T!xH'U!#@jLS9V!#@m%!zT$HO!$8J$!#@|%Hp+05FO2S9W!#7X%F!#7X'F!#7X'HO1fIp+05CO!#TW$!#7]~B212SS9XO!#Vb$=O4!}u&9DQ9CO3g03RQS9Y!s9&1U!#6D1f1!#697!&a6%5!&a6%9!$6U35!&a6759p!#6>'!#zN49!$6U35!&a6057!#Ul+!#6;>!s-$Ug03RmS9[g03SNS9\g03T\S9]!$>f$53g03UhS9^p+054g03W2S9_!{5$~Q1|Q3]!s/&!#m6'!s5&3!s51`!s50!#yo+!sE&N!sE03I!sE1!y<%!s6,47!s62;!sV2T!t,2E!tL1?!sE1!#6:+4]!#C{$3!s$=g03WOS9`!s0$X\S9ag03YeS9bO4S9cO3S9dg03ZoS9eg03\=S9f!-@W0!s%bSO1S9gO1S9hO1S9iO1S9jO1S9kO1S9lO1S9mO1S9nO1S9oO1S9pO1S9qO1S9rO1S9sO1S9tO1S9uO1S9vO1S9wO1S9xO1S9yO1S9zO1S9{O1S9|O1S9}O1S9~O1S:0O1S:1Q7TQ3AQ!uOJ!s[%2O1S:3O1S:4O1S:5O1S:6O1S:7O1S:8O1S:9O1S::O1S:;O1S:<O1S:=O1S:>O4S:?Q4~Q!z^$]KS:@Q9Dg03^YQ:>g03_KS:AQ1CO1O4S:B!sQ%Q:@Q4ng03`YS:CQ:>Q9fQ!tM%DO4S:E!sM&9eQ9fQ!uW%FQ28Q3S!sP$!th$GO4S:H!sw/Q!sr%!s@%I!t92aKS:J!sE$!t],KQ4]Q9\O1O3S:LO3S:MO3S:NO3S:OO3S:Pg03b=S:Q!}''Q!$HH,!#`u,7O1fEQ!#CZ-7!#CZ%{!s9,8!~T%!#AL$!#>IM9IQ9JQ9KQ!#<ZNQ97Q9;f0Q!#7rD!#HL~!#HL-Q1}!v;/wQ1xg03cMS:RQ29g03cjS:S!-Jn$:TO2S:UO2S:VO2g03dJS:W!se-:Vg03dmS:X!#m\'!sD,O2S:Y!$1n+!sV%O2S:Z!#7V$!sC3!#@s$!tU$!&cZ$:[O2S:\O2S:]!tM$eXS:^Q:YQ:Z!s+$]g03fAS:_!s4$YQ4mp-0Q:YO2O3g03fgS:`Q!#=d%BQ1|f!#B=$!tF%|!&l=$gLQ8XO!#8D$X!#Dy%:a!yr7Q4m!yp0O2Q:VQ:\g03gjS:bQ!#>y-!s%&w!tD0!s19w!sS&!t,$g03hPS:c!tn+i3S:dQ1w!#G8$O4O2i2Z1m!sc$Zi2[1n!s1$[S:eQ1!#E+$!tu%xO2S:fQ:UQ:[Q!tl8:R!tlE!sJ$!tl+Q!tg'Q:dQ:R!tb,!t]%!tX'g!x1$9!sZ&29O2S:hQ:TQ2Hg03iWS:ig03j<S:j!t\-SQ:S!tT;j!tN'Sf0O1!t>&YS:kQ3AQ2H!t8'HO2O<OBOBS:lO<O6!~>Z!#Im$!z=%m!#If+:[!#I_':\!#IP1:n!#IP/:[!#II3:o!#II/!sh0!sF$p!#Zoi!#I7}9!#f-D!+c\'1KO2S:!#YN':r!+WNk!+[`'0Q1:O1O3!t2&O7!#ItVS:s!vm0!#Ik$9RQ1Ef!#Hg$S:tO!$Lj'Cf2O2S:uQ1Bf2!#4b%6k!$M6$!#IyFS:vf0!#z2DKp+05E!+V{&!s+$!#c3~2\!#wc+!vT%\i2]!s:,!vb%]O4O3O6O8Q1TQ4_Q1@O1S:wQ:w!#V/&?Q:wO1S:xg03j[S:y!#=I%4!$`3$g03kaS:zQ!#GW$5Q!#GRj6O!#GR?!sE,!w<%!s6,!#GR$!s6-;!sV2T!t,2!#GR6!sE,!#?J'!#GRFQ9`O3Q9aQ9bO4S:{Q:1O2Q7TO2O1Q3AO4g03lkQ:wf0O2S:|!$Oc&g03mMS:}f0O1Q:zQ:{Q:>O2O3O2i2^2bs!{?$^O2eQ!#Ko+Q9cQ:?O4eQ9[Q9\Q9dQ:BQ:OQ9X!#Z['Q:z!sM$>O2S:~!s4'!#C0%2O3O1eS;0!s{3B!s{1EQ:Nf5Q1BQ!si,DO2!t\6E!s_1HQ:MQ!#Ck,!&vJ%8O2S;1Q3S!#LV,!s0+p+04<!#Cy%!sE,1!#Cy&!x\+!#Cy~!#Cy1!#7>;!#zM63!s6:58!$<g-O4!$<Z5!sa<!#{6&!sg-!ss3S;2O4S;3!#kwC!#vg+!#iOPS;4!v#,7WQ8xQ2XQ98!#a[%!/9V%;!%v'$!#i7<S;6!#Gc$!#GY+!#Gm'fIO!#5n$!#GY~!#GY'!ys-!#E},:S!#Q#$;7O2S;!zh$9O2Q:W!sV-;9Q!#GE-!s?+O2S;:!$+2+!sQ%O2S;!'36%!sC3!#GE/!sO$<O2S;=O2S;>O2Q:^Q;:Q;;!s+$>Q:_!s/$:!#G;%;:O2O3Q!#G6<:a!|n7!#B7%!u'-Q;9Q;=Q!#Fm^!#F$':fQ;8Q;<!#Eu_!#ED':hQ;7!s/$iQ!#E/KkQ3S!sc%!#Dg%;?!#Dg]!#3+F!#E3$!x'%@!#E3+;<!#E3';=!#E31;A!#E3/;<!#E33;B!#E3/!sh0!sF$C!#f{'!s%;!x>7!s%-4~Q4^Q50!+zi/9gO2S;D!+z}0RO2S;E!s:1AO2Q54O3S;FO3S;GO3S;HQ55O2S;I!t&&;I!+{@+S;J!+{E+!#5/0!#5K/:!$Ks%!so$KO4f:!sM@!|E$LO4S;M!sP,!s@$!}w$Nf:!$1V,;OO4S;P!#6y,!#6o3!sa$6O2S;QO4S;R!$3E<!t9-:O2S;Sf8!#7E,:!#|>/;T!s,%U!#7EM!#I>P8r!$Eq:<O6S;VO7S;W!$02|!#|m$4<O2!#J<&;X!t_;=O6S;YO7S;Z!$4v^g03nJS;[Q1|Q93Q5CO3Q8J!$4%&!{,$\!t[+]!$1gd!u|F9!#K~&S;^!$2^M!wTz3a!wT-_!wT;>O6S;`O7S;a!z9[!t#9?O6S;b!s[R@O6S;c!s[RAO6S;d!v7A;\!#Pw3I!#4E$e!vB+fO7O7O7S;g!#ud}!z]%G!wa-h!uN;BO6S;iO7S;j!t_~!t_%4!t_-k!t_;CO6S;lO7S;m!t_w!~&%!s+%!,>~+2!s%?!/T~-!s$/S;nO2!sk&3\O2S;oO3!s{06X!sN%pO2O3S;!|F%!,1e';!#6M;DO6S;sO7S;t!uz,H!$<}+!s$1S;u!#WdRi2_4__x5!s4$_i2`4__x!sN%`i2a4__x!sV%ai2b4__x!s^%bi2c4__x9!s4$ci2d5__x1!#?5$d!s+$B!s+$Ci2e4__p!tO%ei2f4__p!$Vy$fi2g4__p!tK%gi2h4__p!tK%hi2i4__p!tK%ii2j4__p!tK%ji2k4__p!tK%k!#?z\!$W]'9!#Jn%v!$5L+6!s9&wQ;5!%$J-C!#<n$xf;O2S;yQ1AQ;xf=O2S;!$?i%Q1sf:f3O2f7O3Q!$@4'<O2S;{Q;{!sY${fCO2S;|Q1AfEQ1AfFQ1AfGQ1Bf<Q2KO2S;}!#[[$S;~!$#++<O2S<0fIO2S<1Q1AQ<0fKO2S<!tn+sQ1sQ;!+Xk$Q;pO2S<3!s]%4fMO2S<5!tN%!t8&f!#\f5!s+_!$$E<_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$!$ZJ%!s+$e!s+$f!s+$g!s+$h!s+$!,/c$j!s+$kf0Q22Q2<Q2DQ2QQ2PQ2OQ2_Q!,Ej&5HO!,Ej%!$Z#$!s;,!#Zw$!#^}0!$sf+!+#P%!%=H,!#\3&!$pc'!#_f'!$ZZ&3p+03C!$Zd'Kp+03Sp+!$z~%6p!$#[&9p+05:O!#P=$!$;4~!$;4%212\!s+$!#_e/!#_]-:xQ!#_P2!#[^&FO2Q28!#\@$SO4Q!#\4+Q!#\/0G!#\/$!}I$!#\%6H!#ZK0IQ:Lf2!#[+0G!#[+7I!s_1!#x<'Q!#\84KO4eg03nmS<6!sV%O2O6!s$,g03oNS<7!s[/!#yV%?Q:PO3O4S<8eQ<8g040[S<9!sl$!t3'4Q:{O3!sX'K!s/'!#zB'!#ze'!#{@&!#{p+?!#zB+O3S<:!s,%;!s,%<f0O4Q!te+4Q:{Q<<O4S<=eQ<=g041oS<>!w=$!%EQ%5!&?z$S<?!&9%65!&?}$S<@Q3`O3S<A!sG6cO2S<BQ3dO3S<C!sG6fO2S<D!sG&E!sG6hO2S<FQ3iO3S<G!sG6jO2S<HQ3mO3S<I!sG541O2S<JQ!%Z0&5!&>s%S<K!sS64O2S<LQ!%SV65!&>|'S<M!sa66O2S<N!%N:'!t6,O!sS6:O2S<P!%Ip'!sS,Q!sS6>O2S<R!%Iy7!tc/SQ2!v'$TO2S<UO2S<VO2S<WO2S<!x6$YO2S<ZO2S<[O2S<\O2fmQ<>Q<AQ<\fi!s1$CQ<[fe!s1$EQ<Zfa!s1$GQ<Yf]!s1$IQ<XfY!s1$KQ<WfU!s1$MQ<VfQ!s1$OQ<UfM!s1$QQ<TfI!s1$SQ2jfHQ1p!#`k$!s$3!ul,<?Q3YQ!#kE'6!#kEk7O!#kE?!sE,!#6s$!s6,!x=+Q!#kE-!sV-T!t,2!#kE6!sE,!#kE$9O!#kEU<]Q:F!%Zr2<@!vO&<]Q:1!sD4B!sD,9fQ:2O1S<^O!s,$_!sO0DQ!s72F!s`13O1S<`!t-4H!tL-AQ3lO1S<a!sL4J!sL-D!sD4L!sD+g042JS<b!t@$5O1!s-$!$jc$<c!s^4N!tp18O1S<d!sL4P!sL19O1S<e!sL4R!sL,!tM&;!tM&!$G;$<f!sY&2jO2!s$7S<geQ<geg043XS<hQ<]!}v&~Q6LQ1|g044fS<iO2S<jQ!'pY$<iQ1xQ:FO4Q4~Q!s=/29Q:1!s=53bQ<^!s=6e!s=9gQ<`!s=5!,a<&<a!tF6\Q:D!s=543Q<c!s=65Q<d!s=69Q<e!s=6=Q<fO4Q4]Q<j!{_;S<kO3S<leQ<lQ<!$QG$!#hd$]O2S<mQ1B!'o=3!s%~!s%c3[!#O03<n!s93!sG3o!sGA!s$ES<pO1S<qO2S<rO2S<s!vf$AQ8?Q1B!#6=+!sH%tO2S<u!sH&7q!sH$3!sH0vO2S<!#CQ$AQ2a!sH$!'oY-GO1S<xO2S<yO2S<z!sP&!$PR%2p!%<e'<{Q!%=%'8!sc%<oO1S<|O2S<}O2S<~!sc0!#7S&O2S=0!tF$N!th/=!s?$2!sY0!#7w$!t>%=3!yF$!s8'Q!t6$=4O2S=!%\n0!#8D$!s[&6!#o=+!s[,7O2S=8!uP17!s[-9Q!,X,&!uP'12Q<p!wU$=:O2S=;O2S=<!sh1;!sh-=!#Jr+8!#Jr%S=>O2S=?!tz1T!s[-@!tz$T!tz1AO2S=B!vg1E!vg,C!vg$E!vg0DO2S=E!tk1?!t6-F!tk$?!t61GO2S=H!s[0!#:~$!$fu$=!0't$!s8'!x\$nO1S=JO2S=KO2S=L!#@D$=MO2S=NO2S=OO2S=PO2S=QO2S=RO2S=SO2S=TO2S=UO2S=VO2S=WO2S=XO2Q<>Q<mQ<r!$XCY?!ty%Y!$XC2@O!$XC+!%=d/000S=Z!$X45B!$X45=[!$X4;!,y~%!#ok/=\!$X4~!$X4~!$X4+!#\i%!$w5'8RO7S=!#i#+!#fnDg0464Q!$5d$;oO3S=^!ss&!$XJ]=_!$XJ9EQ<3f1O2f5O2S=`!|>'of2!#_P$=a!$5MH!#V]$S=b!#V0$!$X9$Kp+05IO2S=c!#3X%IO!#Uf&I!#UB,fLp+05;!$X8~!$X8-!|:N=YQ=ZQ=[Q!zZR!z]~!z]C8R!zwX!$<j5JO1O3S=d!{2+VO7O7S=e!{4I=^Q!,~a'!#6e$f!{/d!s+$CS=g!w&6!{8$f!#:x$Bf1Q1zO2f6O2O2S=hQ1BQ=a!tV$!{5M!s+$CS=if0Q21!|;%!%N],S=jQ!{@J!%5o$!{@~!{@%O4Q<>Q<uQ=XQ<>Q8?Q<t!{T~!{T'!{Q~!{Q%!$gJ+Q5D!#5]^k!yK69SQ:u!#5:Nlf0Q2D!xi;!#E6&!xi%9!#5'~!#5'~!#5'~!#5'~!#5'/!#t+$5C!-0W&@O2O3Q4iQ!#5'4m!#5'H!#5}$!#4x'S=n!#4{do!#4{BQ1sf!0@1$!#5'/p!$Kj$!#6Z$q!#5,Trf0Q2CQ2>!{1K!#4t~!#4t4wQ=WQ<>Q7qQ<v!{E~!{E$Q=kQ!~7%<!v+<3!v+/:!~7~!~7~!~7~!~7~!~7D8O2S=sO3S=t!~=7!tk+!}egu!}eJ8!}e0Q!}XWvf0Q2;Q24!zRK!}X~!}X6zQ=VQ<>Q2aQ<y!#?N~!#?N~!#?N-!zI:5DQ8R!$]u-DO8S=w!#?m\x!#NL85Kf5O2!#?tQyf0Q2c!y7<`!y7/5!#4c~!#4c~!#4c5Q!#4`~!#4`@!#>`C!-I0'b!$6G'!yU-!#?GE!#ML%x!se,!#Fs]z!#4\;Ef1!tr%2!#?1%x!#UDP{f0Q2a!z:~!z:W!#4K%~Q=!#wF${Q<}p+03C!#<8~!#<8+!$5BY1!$NA93SO2S=|!s:&!$N6+3!$N-$=}O3O3Q!-J6$!sf0g046WS=~!s1%7@Q1|Q6Z!-Gp&>0!$OI&lO2S>1O3S>2!$Ob0jO2S>3!tU'!0GM$O2S>4O3S>5!tC+!$O9&!$O69!$M@&2!s<86Q;SO4f;!$M6-!$NM9!%tl08O2S>6f7!s_0!$^q25!$N\5;O2f9!$NY,!tI-S>7O4S>8O4O4S>9!%ZD_!%X2$!%TW+>:!#3uB!%LkS8pQ!%KS%>;!#4zZrQ;YO7S><!sgZ;XQ;`O7S>=!sgC!$LrD!#CwE91!$O@12{O2S>>!w++?!t3`!$Nv%1!su+@!v5[_Q;bO7S>A!sg[!$Ld;;d!s@<i!uTA>>Q4iQ!$LP+>B!$LP%>C!tt[hQ;lO7S>D!sg[kQ;sO7S>E!sg[!$Hh;EO6O7S>F!t#Z!$MBF!~;,G!tT;FO6!#>7W|!$N?+>!$Jm'S>I!s/'J!$Ju-!#>VW_!s+$`!s+$!-_E$b!s+$c!s+$di2l5__x1!%/_$l!#?1$!s+$C!s+$e!s+$f!s+$g!s+$h!s+$i!s+$j!s+$ki2m5__p!$K=%m!#;fb1{Q1|f:f1O3S>K!$J<+;!$J%$>L!$nB%;v!#@`$AQ;{f=O2S>M!s3&?O2S>NQ;{!s`%Q1sf<f5O2!1+q$EQ1C!sV%OQ1AQ>OfDO2S>P!$Iu-AfHQ1Bf=!,&F,S>Q!#O^&!se&RfJO2S>S!sl$RfLO2S>T!#p}+!sJ$UfNO2S>V!sJ&P!#Ba$=!#yR$>W!#Bd1!s+>S>X!sSJ!$Ir`l!#C{$!s+$!$IxM!s+$m!%L>-KO!%&U%>Y!$J;,IQ2GQ2F!$J;/I!#~G&>ZQ1EQ=c!#E3+O2S>[!s8$!sP+!#EY,?!sd+!$JP'!+ud'!$JP<!tm,!t5+fEfLfUp!,2v&Hp+03Pp+03Xp!$JR5p+05!t]$FO!#Eb$!#Fj~!#Fj,=2Q=T!s/$0Q=1!#^i~!#^i0T!#Ip;N!#Ip-7!#^i~!#^i~!#^i8!#IQe!#H92hO2S>\!s:&=|Q=}O3S>]!#IQ'S>^!#J<33Q;F!sE+_!sE&>_!$pr,>`O3S>a!$pwG;Q;QO4S>bf;!sF;!#Hw$!s=%>6!#I&0S>c!$pV>!s6$;N!#I^1!#J1&;Kf4Q>7!$FL$S>d!#Tid!#FND!#F/D!#EeE8EQ93!#Ee/ZO2S>!#B@+f!#G<d!$m0D!#E|[!#G2E!$pC+>g!#FQ%h!#FQs!#fhH>e!#qq1S>i!uP^!wl+Q;d!#G-$!wrD!$k>C!$j#D!$gM,!#hY$O8S>jO!$gP4>k!#C\v!s+$!#CST!#5M[!#C%'!1Br%>lQ2XQ;w!s<&8!s<&mO!$f?/;O2S>nf<O2S>oQ1AQ>nf>O2S>p!#C=+:f;!$f?%!$f2$!$f5'DO2S>q!#C9&!#kT%8f<!#kS%!sL&G!#CA$Q<1Q<2Q<5!$eD$!$+L5!s+_!#BN~!#BN5!$eB/R!$e?%>ZQ!#A^<!$Ca$!#=Q1!$e:N!#=~+!#A[,D!#A`'Lp+0!%AW%p+!%t|%!#A`,!$e9~!$e9-!#A[%5Q=S!s/$3Q=!tw$;!#aG~!#aGu=~Q1|Q!#`H+mO2S>rO3S>sQ!#_w'S>t!#?T3!/,6&;D!#?@%u!#ai0>t!#`U-!#>n9>bf2Q!#=}=4Q;NO4f3Q!#_#&v!#=^B!#^RD!#S7@<Q4i!%&D+!#<7C!#_FSM!#_F'w!#?W~!#?WM5C!#?W'!#=0,x!#?L~!#?L'!#]a~!#]a5!%&^'>y!tG+!#XN&O8S>z!s1,{O!#XSy!s+$!#XJY!s+$!#XAc>K!&<-$9!&T3-<!#;}%|Q2XQ;vQ>l!#W,$}!#W\%>O2S>~!s3&@O2S?!,vy+f5f=!#X>/>O2S?1Q?1Q1AQ?1fEO2S?2!#X<-AfIQ1Bf>!#XA-?3!#XA+!sh$4fKO2S?5!sl$!$zh$?6!#XA+!sJ$7fOO2S?8!sJ&Q!#XA$>Q<|!#<eNS?9!sGC:!#<w~!#<wD!s+$!#XG+!#X5/!${J,!#=1?!#=#Y!#Wi+!#=r'fEfF!#=69!#=1<p+05FO!$z;$!#=6~!#=6-8Q=R!s/$6Q=7p+037!#=6~!#=6u;DQ>]!#<u&?;!sE&?;!#uz7!#;ef!%CfD!#:6f!%@},!#6t+!#6o~!#6o~!#6oE7WQ!#gq$>mQ98O2O2Q>MQ>N!#gZ-4O2f9O3Q>OQ!#eU~!#eUm!#44NI!#44lVp!#dw7D!#J=Ep!#dw~!#dw9<Q=Q!s/$9Q=;!$43~!$43F!#`<4!#H@259!&vo14Q8CO4f1Q8kO4S?<!&MH]PO7S?!~{,!$:M]?>Q=y!'0q$!$lQ$IO!/\e/5I!$fK$!#gt:!s[+f!yH$3!$9{~!$9{~!$9{R!x,E?=!#HcY8RQ5G!#z8V=:!$9If??!$9I;Bf!,p_+Bf2!t?$!#6GKBS?@f!0P,'!yM'!ypL2!$9Y~!$9Y4=?Q=P!s/$=Q=>!#qm~>Q8@Q!}='>Z!v,<;!v,04!|w~!|w~!|w~!|wX!|jG!/]u'?A!}L-?A!|r_B!|r;5I!|k'2e!|kQC!|k,;!|kE!yd~!yd?!|k&BQ=O!s/$@Q=A!#xh~!#xh]!#xeAiO2S?DQ>4!#xW+?E!s[4r!s/'1!sd1kO2S?F!#yK+!/g-$!$Cu2?E!#a2E!#?d6:Q>6O4S?G!%hl-f2Q!%j0=4!#y[$?H!$BHA;S!sz0!%k;-?I!%@C%!#b:~!#b:&!'1y'!srC!~}E!%jMD!%i6D!#uCV8N!%#6/S?JQ;`!#d[E!'4aC!#ah~hQ;c!'8][;kQ;d!sd]rQ;i!sd\>GQ;l!$[/1!s$;!#SF{!#x$~!#x$%!%_;$f1O3!#b}$8O2S?!#S@0!$<3$S?L!#SC&AQ1E!$;t%AO2Q>OQ!$;m'EO2S?M!$:h%GO2S?N!s3&IO2S?!sM%U!#b@$P!s@&M!sj$!#T%I!s+M!#TS`!#wTP!#TA/_Q!06p&!#M5$!-]b&2!#a^S!#TGH!t8'!#aU3<!#aU5!#TD3!#w`~!#w`,!#a7~!#a7c!#wD2|Q;FO3S?Q!#=@%R!#<P&!s//!#<Y+S?S!#<\??Gf:Q!&$B%!#<B/!&#,7!#;^&S?T!#FJd!#:K};`!#G6D!$3=,!#:H~!#:HN!#t3,!sH;!$QzC!$Q[D!$P|,!$Nt&S?U!#9/2S?V!#92~!#92KB!#eLi7WQ!%qO$!$26'7!#u7$?W!#99$XQ;yQ;zQ1Af?Q1Ef3f7!#el$nQ>nQ!$2>$CO2S?YQ!%p|4;!-QH2B!$3%&?Z!#9U$[Q1AQ?ZfK!$3J'<3!sG%\fM!#M@$;!$Mm$?]!#9Z~!#9Zt!s+$!#g%+!%pX8E!$2/-T!#O<+!#tMv!#9l+!#9hB!$2J~!$2JEEQ=N!s/$CQ=D!$M#~!$M#0M!$M#;!%P>%!$M#$8!$M#~!$M#~!$M#i!$Kr'!$KcI:Q;Q!&=R,;M!&;W0!#Qd1;Kf3Q;O!#R'$!&;q$?^!$Jrd!#<Cf!$1?D!$IC[>g!#P#G!#=m:b!$Hk`!&8r%:O2S?_!%;i2!$HsW!$|-$HO2Q4rQ?_!$H{'c!$H{H!#QQ=d!#QQ_i!#QQ_!#Pk-!$Iw&!#>\2`!#Ph~!#Ph~1|Q!#>&';xQ;xQ!&0K$AO2Q1AfC!#=U&sf6f:!$H^,1EQ2Hf:O2fD!#=~2!yg$afF!s:%?afH!#={-:O2f!'q>$f:!$I3f!#PK~!#PK2!#=c+L!$c}%!#=GS!$cYE!#9n+!$cL2!#=A+!$cG2O!#9W$!#=A~!#=A-HQ=M!s/$FQ=Gp+03G!#PD~!#PDA!{EB!#fq5!#f3&!#f$+!$Ht&?DO3S?bQ;GO3S?c!#g&,d!$Hp5;G!sE+e!#P~&d!#fY9!%$&D!$H%h!${O'?!$]_C!$_z~!$_z+!%#'g5CQ91!$Gk$!$~x+?g!#=0d!#Q=E!$|X+!#O~4O!$6S~!$6SZ!|9_>KQ?KQ>}Q>~Q?0Q>O!$6@+6f=O2f;O3S?hQ?1Q?2Q?3Q?5Q?6Q?8Q!$uVN!#8&~!#8&'!$6|Y!#86/!$u8,!#89v!$tl,!$uU&fEfI!$tn9!#8M=!#7K$!#8M~!#8M-LQ2j!s/$IQ=K!#Nh~!#Nh/>Y!#Nh:!ve+!#Ni$FO7S?i!u$$!%Fs~!%Fs~!%Fs~!%FsM!''g/!$3vLJ!$3vgj!$&&:!''A$Bf2!t8$!#3:KBS?k!+Dc%C!yI,!$&&<!yl5!u-$!|s~!|s+!&>5:O!&>;+!$k?%g047aS?l!&>=%7!&>=k8O!&>=?!sE,!vY%!s6,!&+@+!&>=-!sV-T!t,2!&>=6!sE,!&&'+!&>=S?mQ9~O2S?!0,u%?nQ<q!#Kr'!&'F&?lQ?mQ:0O2S?o!sO&o!sO>2O2S?p!sO&p!sO>3O2S?!0$8%?q!%O?$!sO84O2S?!0#u%?r!%8W$!sO85O2S?!+E;%?s!tI>6O2S?!/{\%?t!sx>7O2S?u!sO&u!sO>8O2S?v!sO&v!$?9$!sO89O2S?!/v6%?w!0zq-!sO2:O2S?!/us%?x!tI>;O2S?!+II%?y!ul><O2S?!/r1%?z!sx>=O2S?{!sO&{!#4^$2!&@7;!s$%S?|eQ?|eg048kS?}Q?mQ!&@8$:jQ1|O2S?~Q6M!&zD%9~Q<qO4S@0Q4~Q!s@/:0!s@&1!s@42!s@&2!s@43Q<xO4S@3!s@44Q<|O4S@4!s@45!st&5!s@46!sZ&6!s@47!s@&7!s@48Q=:O4S@8!s@49Q2eO4S@9!s@4:!st&:!s@4;!tj&;!s@4<!sZ&<!s@4=Q=JO4S@=Q4]Q?~O1S@>!~j?S@?O2S@@eQ@@Q1pQ2jeQ2jeS@Ag04::S@B!#62%8!#62k9!#62@9!#6219!#6219!#6219!#6219!#62@9!#621;!#62V@CQ@>O2S@DeQ@DQ<>g04;IS@E!&XW%8!vS&9!vSl:!vSA:!vS2:!vS2:!vS2:!vS2:!vSA:!vS2<!vSXFQ6Mg04<WS@GQ1Ug04=cS@HQ!'[>$28O3S@IQ9DO4S@!{'$KQ1AQ!vs-!sh$Q!sc$Q@HQ!'YJ$6UO3S@L!s^&MO4S@NQ2j!&=X$!#5#$7UO2S@O!s4$!+z;,28!1'c%S@P!#ExM!&=|-!+TD$@Q!&=|2BO!'oA8CO!'oA4@R!&>35D!&>35@S!&>3/!+93/!sF$T!#GX~!#GXT!&,r,!%6OF!%tg07TO2!'Kf+!#GG\@U!#GG59S!vb&1sf!'Df%!#GHN@V!&-f$!&<z$Mp+05KO2S@!':[&!%GO+K!#R8,fNp!&<z~!&<z]@QQ@RQ@SQ!yX2!yL0!yd-!#bJ,!y[~!y[%!&,UJ=tQ4r!1&h+O!%zkb@X!uW699Q=!+fG$sf2!#3F+!yQM!s+$CS@Y!&,7'!yKJ!%z]~!%z]0!#D5'!&pY$@FQ:1O2S@Z!|6&!#6D%@Z!uv,O2eg04>oS@[Q@FQ@IO2e!'tn$g04@:S@\!#7[&JO3S@]g04@WS@^!#8#,g04AaS@_!sO0`O4Q!sy&`!'ss2eQ@KeQ<>Q@N!#Y^%!u+%;!t{$aQ1EQ6V!#8+%b!{rf!#6L~!#6LG!&LYO!#6L%=^Q=s!#6Dgc!{q7`!y@,=a!&vk$!#6EOd!#a|$!{i:!&Cp'!{i$=!#66~!#66~!#66~!#66>!&JjI!y?+!#<e$6U!&=_$!#6Ioe!#6I9h!#3R%=a!tF$!#6JYf!&Jb$=j!y_K!#6J~!#6JCFO2S@g!|;&!#6J&g!uv,O2e!#5J&L!#6E'Q!#6@+MO3S@hQ!#6;/Q!#66+!sE$i!#66+i!#665Ne!#^y%g04B>S@j!sq/!#T\$!st$O2S@kQ@JQ4~Q@kQ@MQ4]Q@kO1S@lO3O3S@mO4S@neQ@ng04CMS@op,2fxQ1Zg04D_S@pQ9rQ4~!+-]%!s/%4n!s/7]Q1UO1O3S@qO3S@r!t/%s!sH$?Q<iO1g04F1S@tQ:>O1S@u!sA-Q@tQ:GO1S@v!sp$!s<%O1S@w!sn%xQ<kQ@?Q@mp+05:!#Lj&!#NO];O!#NO?!sE,!zP%!s6,!#NO$!s6-;!sV2T!t,2!#NO6!sE,!#NO$=O!#NOGS@yQ9`!#NP$Q!2R,&59Q1bg04G<S@zQ:AQ1jO1S@{Q4~Q<iQ9f!3JM$!s4%:A!&p2<1Q1!3wK6@|O1S@}!sg'F!s~-@O1S@~!s7-AO1SA0!s7-PO1SA1!s7-QO1SA2!s7-RO1SA3!t+'!sQ'<c!s/4f!sJ'>!s8'^!sm,9lO1SA4!s7-mO1SA5!s7-nO1SA6!s7-oO1SA7!ss3<e!t639fQ9sO1SA8!s7-tO1SA9!sQ'D!s@-vO1SA:!st'd!u5<9fQ9zO!v:-9{!s40|!s40}!y8%!{~$!x|'A;!yC?!s$?SA<Q4]g04HKSA=O1Q30Q:=O1SA!tl$?~Q!#`b'!#`Q'!#`@'!#`/'!#_v'!#_e'!#_T'!#_C'!#_2'!#^y'!#^h'!#^W'!#^F'@=Q!#^O131Q=:O!#a-3!&1'%!sB92!s=9@!s=9A!s=9P!s=9Q!s=9R!s=9S!s=89g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=%!#fR@!s$GSA?!sEA@Q4~Q@GQ@I!s/'LQ4]Q@G!$`r%AAQ4]!#>i%@GO2O1SAB!sH'Q!#?+$!s%%<iQ1|O2SACQ:jO2SADQ<iO2SAEQ6MQ!s4$!s/$CQ:jQ6M!sV%!#`k$O4!'BZ%G!v&%!sYB1Q7TO4Q3AO4Q:>O4Q4]QAE!u#'FO9SAGQ<<Q4mQ6Lg04IWSAHQ4_!'@-$2SAI!s|$!s9+Q!sU$O4SAJO2Q1{QAIg04JfSAKQ1ZQ!#@l%nQ@sQ@xg04KmSALQ1`!#?S$g04M?SAMQ1|Q@yO2Q@mO5Q!'AD&8QAJO3dQ4oQ4mQ1=Q3YQ1`O1SANO2SAOf4f3f2f1f0OL!+IK,Ag04M_SAP!#h0%;!#h0k<!sE,!#@_6!sE,!#@_$!s6,!#@_$!s6-;!sV2T!t,2!#@_6!sE,!#@_$>O!#h0UAQg04NjSARQAGO1SASf0!'6M%6Q15O1SATQ1!1o0$4P4SAUf0g04QASAVg04ROQ<kg04S]O2SAWQASO2!+Xo%SA!'R|$=Q1m!+k{%AY!'AB%=f1O2!+k@,!/p?$g04TfSAZ!#H&%:QAQQAGO4!+NK4;!#Be%:Q1bO5!+MZ,!'8I$!uK$V0SA[!uK&\O2O1g04W8SA]QAQ!sb$g04XESA^!sJ&_O!29Q&!#w>$i2n1RpB012nO!,Kr-AQ!y`+<!y`l=!y`A=!y`2=!y`2=!y`2=!y`2=!y`A=!y`2?!y`X`Q!yS,ATQ!xm+!xd+>!xd8Q!x_+;QA`!x_:!-To%5;!x_:`Q!xR%QA]QA`!ss&!x@3!x;%!x90!t74=!t7&<!+U=$Aa!+TO3<!+TO0>!vR&@!+TO&!t4$!,T,%!yE1>!yEl?!yEA?!yE2?!yE2?!yE2?!yE2?!yEA?!yE2A!yEXb!yEC@!yE%SAc!yH<=QAb!yH:>!x7&=!x7&d!yK5b!yK/b!sv&!yK3!x00?!x0l@!x0A@!x02@!x02@!x02@!x02@!x0A@!x02B!x0XeQAS!%'}$!x011mf3!#8>$f!x9&A!s5%g!~[>>QAe!x9:!0+D%5!0+D%A!,ZC+1!x9'e!x9/e!sv&!x91!~VAA!t2&@!t2&i!~V4@!~V1!';T&D!~V6!yF+A!yFlB!yFAB!yF2B!yF2B!yF2B!yF2B!yFAB!yF2D!yFXjQASf3!yF86!y7%k!yF&D!s5%l!yF>A!w%&B!w%lC!w%AC!w%2C!w%2C!w%2C!w%2C!w%AC!w%2E!w%Xm!|Q:!3[5%5!3[5%An!{E+4!|Q'm!|Q/!}l%!|Q5!x#47!wp%o!x#&E!#=yA!$51&C!w|lD!w|AD!w|2D!w|2D!w|2D!w|2D!w|AD!w|2F!w|Xp!w|:!0/9%5!0/9%Aq!w|+5!w|'p!w|/p!sS%!w|0!#5M@E!t0&D!t0&r!#5M3D!#5M0F!u_&H!#5M6!y119!y1%s!y1&G!s5%t!y4>E!y4&F!y4lG!y4AG!y42G!y42G!y42G!y42G!y4AG!y42I!y4Xu!y4:!3ah%5!3ah%A!1@N+8!y4'u!y4/u!sS%!y42!wE-F!wE&G!wElH!wEAH!wE2H!wE2H!wE2H!wE2H!wEAH!wE2J!wEXw!wE:!0/1%5!0/1%Ax!wE+9!wE'w!wE/w!sS%!wE-!}QAI!t-&H!t-&!/}R3!s@&!}Q+J!u]&L!}Q7!xR'H!xR&I!xRlJ!xRAJ!xR2J!xR2J!xR2J!xR2J!xRAJ!xR2L!xRXz!xR:!2';%5!2';%A!/x[+<!xR&!vl%J!vllK!vlAK!vl2K!vl2K!vl2K!vl2K!vlAK!vl2M!vlX|!{]/|!v^%!{]0!w,3!0-k%5!0-k%A!/s}+!#`r$jO1SA~!sH,O3SB0!+M8+!su$!s[3!wb+K!wblL!wbAL!wb2L!wb2L!wb2L!wb2L!wbAL!wb2N!wbWB1Q@{!wb'B1!vq%4]QA=O1!wg>!-a^%5!-a^%B!/i6+>Q!w_%!-`p&!#=r$ef0O1QB0g04YNSB3Q16!,J5$6f1O!,0-${Q16f2O1!,<2$!$r'%6P!,;h%!s/$!#UU$B!4RR%!sI,!,<S$!s/$0O2!sc&6f3O1!,=A$!sV%SB5QB!,1r$6f4O1!t$$!,<e'4Yl!#gQ%3!,<g:o2b!#6A$oi2p2b!&n;$p!s+$[SB6Q!uM4B5pB112!0c;$p!s+$[SB7f0Q1<Q1o!s+$j!3n#$B8QA~!+uS&jO!,_C&!0dL$B8!uU$Q1<QA~O2O3d!+\'%=SB9!#B>&!su,Q1q!s2%O2dO3QA~O3SB:Q9=Q1=QA~!sT$!x?3!2&2%5!2&2%B;!x?+@f0!s?,!+bf%Uf1QB8f0O6!sp5M!sp&L!sp&!/S6+?QB8!s@,O3g04ZPSB=!#;:=!019%5!019%B!/P>35!00K05P!{s&R!#;:0f@Q<>!t,&!uR/!sk&!2'p05O!sk&QO1f@O3QB6Q!w|2`!w|&?QAN!w|'`!w|3?!w|,N!w|2@!w|1`!w|-`!w|&NO3SBAQ9YQ1=QB?!w|8P!wb%!-bw$!uL+B!}9&O!wy0QB9QB:!sv'8!sv8QQB?!vd&!w5$B!sz+C!t8%P!sy2@QBA!yo'N!sy8R!s_%!1z`%B!/;%+D!x|&Q!yo13QB?!yo-!tQ/!sW&!tR'f0i2q3Hms!vs$q!vy%QA~f0!+t#%=QAN!s3,g04ZjSBD!#KS%@!3xH+2{O1SBE!/N}+BE!wJ&TeSBFO2SBG!#98/N!#98kO!#98@O!#981O!#981O!#981O!#981O!#98@O!#981Q!#98WHg04[HSBIQA<QBFO2O2O1Q!+6#7!-le%SBJf!sQ$1SBK!#wa%BJO2O6!{}&BGQBJO3Q!wt+AQ7?!wU%LO2SBM!wU0O!wUlP!wUAP!wU2P!wU2P!wU2P!wU2P!wUAP!wU2R!wUVQ!wM&L!wM1!t=+!t7'!wM%Nf=QBLO1SBO!wM'N!wM/MQBN!wM/B!4%e,gO1SBP!|C-P!|C-QO2SBR!wl0P!wllQ!wlAQ!wl2Q!wl2Q!wl2Q!wl2Q!wlAQ!wl2S!wl^Q!wl-!ss'O1SBSf>QBQO1SBT!w^'S!w^/RQBS!w^/CQ1r!w?%UO2SBV!w?0Q!w?lR!w?AR!w?2R!w?2R!w?2R!w?2R!w?AR!w?2T!w?VSBW!wB'U!wB,@|O1SBXf?QBUO1SBY!w;'XO2SBZ!w>,VQBXO3SB[!wA,D!{y,6eO1SB!/d8,B\!{y-]O2SB^!w`0R!w`lS!w`AS!w`2S!w`2S!w`2S!w`2S!w`AS!w`2U!w`X_!w`']!{|3U!{|%`f@QB]O1SBa!wg'`!{|/^QB`!{|/E!wa,33O1SB!/jw,Bb!wa-cO2SBd!wa0S!walT!waAT!wa2T!wa2T!wa2T!wa2T!waAT!wa2V!waXe!wa'c!wa3V!wa%ffAQBcO1SBg!wa'f!wa/dQBfO3Q!+PU,fF!wd&BE!#Gr%hO2SBi!#>w8!-zP%SBjO!+By,!sl$3!s^$k!#;08!s^+lO3SBm!sa2!tO&P!tO&nO2SBo!uR,W!uR%!sB$q!tD3jO2SBr!~n&s!t#9!4AY%BtO2SBuQ!sp%v!sR9!4hP%BwO2SBx!sR&y!tD3XO2SBzQ3^O3SB{!sD3_O2SB|!+S|$B}!sD3fO2SB~!+SX$C0!sD241O2SC!xG$!zu%!44{%SC2!sP34O2SC3QBjO3SC4!sD36O2SC5Q!+RK'!sn+6!sP3:O2SC7Q!+RH'!sP+8!sP3>O2SC9Q!x3$C:!uN3nO2SC;Q3oO3SC<!sA0pO2SC=Q3qO3SC!sl$?O2SC@O2SCAO2SCBO2SCCO2SCDO2SCEO2SCFO2SCGO2SCHO2SCIO2SCJO2SCKO2!#LZ%Bj!t2${Q1=!$+l$!zp5!/$r'!#LF$SCL!|#'jO2QBif5O6Q<>QBmQCK!s}'l!s}6!{71!s}4M!s}'lO2QBkf4!s}&qQCJ!s}'p!s}3!{E$!45R%!so'N!so'!vS$OQBof3!sr&sQCI!sr'X!sr/BX!#Oq+ZQBrf2O6SCP!s[$vQCH!tO,CNQCOQBuf1!sz&yQCG!sE4xf0!sE&{QCF!sE&!#s4$T!/na$!u?/^!u3,Qp+01LQBzf>Q3X!u@$UQAU!s2$~QATQ3j!s/&Bh!s8'!s/'Bn!s/'w!s/'tQ4]QAT!#5z$SCR!#5m&SCS!$1{$SCT!tw&}QCE!tw3_!tw2`!tw,Up+01HQB|f>Q3_!tw-_Q!t&,V!t&%C0QCD!t&3f!t&2d!t&,Wp+01@QB~f>Q3f!t&-f!t&-X!t&&2QCC!t&241!t&2!~j'!#83$CY!#TS'sQC1f>Q41!t3,41!t3-Z!t3&4QCB!t334O2QCLfoQC3f>Q44!si-4!si-[!si&6QCA!si36!tv57!tv+!ts+kQC5f>Q46!t0-6!t0-\!t0&8QC@!t03:!t05;!t05gQC7f>Q4:!t0-:!t0-]!t0&:QC?!t03>O2QCMffQC9f>Q4>!si->!si-^!si&<QC>!xy3n!ts2o!xy,_p+04:QC;f>Q3n!xy-n!t&-`O6!sy3p!sy2q!sy,ap+049QC=f>Q3p!sy-p!sy-bO6!%IF>O4!#_H%U!#<Q+fFO3ei2r2H!#^\$ri2s2H!,pz$si2t2H!$oN$ti2u2H!$o`$u!s+$T!#Zw$O4!#_>%!#[I%i2v4__rc!s4$v!u5$qi2w4Hin!s4%!,\<%n211100001012!#fl%!sF$=i2x3Hfr!s3$x!sSEy3HR'!s3$y!sSEz2!sR&z!sR'0!sR-12Y000i2{1e!u5${i2|4Hsok!s4$|i2}3Hfb!s3$}i2~3Hv!s3%~i305HpinspB2130i314Hsc0!s4$1i323Hs!v/$32!-%7+7O!-%7$!#^o,!%/t$6p+054!s?%i332EK!sa$3i342A1pB0134!-7<&!#F4$2!%PT'!5fH%4\RSC!%P|&3!t7&SCdQ7d!yt$|!sA13SCeQ3CQCeO1O2SCf!sN34!sN+g!sN$gO1SCh!-rP;8!u=$O2SC!2^\%!-,3$!-+i+QC!2]8?SCjf0!tO05!tO+kQ!-p~'!-mQ2ClQ7kQ7nQ8a!-p0+!sK2O3SCm!sD,!,e;+9!si%nQ!-pQ1!-N,1SCoQ1E!s8,!sL,O2SC!'?''!-U~0:O!-pW2!-ML/!-pW1Cq!-VI':O1QCq!sF3r!v%&s!-pV-!-O^1SCt!%'y~!%'y%!$}]B!-e@D!-d`D8O!sH+8W!$|xb!u&68XQ8Z!&Kq$3!'/p$;w!-Du%8Y!#6V$uQ1AQ8zf8O2SCvQ8zQ8zf<!$}>1!s+A!$}\Cf!-\R9!$}_/!y/+!s<0!y63w!y6$Q1EQ@W!sb/SCx!$~_;!yP$MO1fAfEfKfNfWp!17N&VO=!w#$!$~m~B2!-Yi9;!tu+!}W&y!-Yi+!-Vy2CzQ7kQ8bQ8}!}22!sK,O3SC{!sD,!-X?/O2SC|Q!-YF1<!sH+!-tv$C}!tk,!3]u'!tO'~!x2/!-YL'>!si+@!ws4D!,W5%D1!-YK-=!sX+!+^C$D2!%H+Y!-Wp$D3!%H+2!3TZ'!%H+1G!sV%!+_<2D5!%H/5H!%H/5D6!+_<;HO!+_<4D7!%8pY!#3o2!,\=Ep!#3oC!,L@t5O6O7SD!3InB!-T3P8p!%x`&SD9!#5eS!&lh0;5!-I$+8x!'-Q%SD:Q1AQ8yf5O2SD;Q5L!x>%!s6%<Q8Y!#5FW!-Rw/Qp+05OO2SD=!~?&O!z:%>Q!s8/!{w&OO1fIfRf[p!1:s&ZO!-f;$!#4D~B212SSD?!vW$Tf0O1SD@!~],!3gq'!#3C%D!&maND3QD5QD6Q!{jR!%|[P!&,h>!&mP,DB!sP=D!+2'$DC!sS+DQ!'9k6!&BA<3Q;KO4SDE!+0w99!&mD$DF!-TJ0!&m?99!&Bi&Q!+0:-SDGO4!sB+!sR3!sX&L!+1J-!sd1H!#M7$SDI!#3OB!&WIE!,Sd+DJ!%U9C4!sHC!%ufE!&0\'!t<D5!#5:s;O6SDKO7SDL!t&Z;XQ;VO7SDM!sgC!&Fb~gQ;Y!&B^[!%JnC!,Qu'f!+&\+DN!&G}^!tAM7O2SDO!y8';b!tAy;!3Z~0!&q]^9MQ;dO7SDP!#;;5!s$/SDQO!&52z!&4~H!#77R1Ef0f6O2SDRQ?W!#K=$7O2Q!&or'!'hA%|Q!,N_$E!$U'$<0fG!s0&4fIO2Q<!$:L%f=Q1CO3!#KRO!s+2SDS!#=YK!&5+F!&4xG!+';-QO!+';%DT!&o[0B!$5o,2eO2SDUQ!#>^%;!#>^3!#>r,!&oULQ!-k,'!#?B%:!#?G+p+05<p+05?p+05@p+05Ap+05LO!#>v$!#L~~!#L~+T!-aiK!sU$!-b@S!#ZA$3SDVeQDVQ9!-EX$C!s+$!#Z}0!-a{9!0^b%5!0^b%DW!$Ck-d!s@,O!-Rh1!x0$:p+05!0^b5!sl1k!sl1l!s[$!-au@!s-$WSDX!,Oe&!,NG&5!$#I%!,EW~!,EW~!,EWG!s6%}g04]2SDY!sN'2fO2SDZ!$#iF!$#k2D[O3SD!,QD$!,QV1!,Qh'!-Ma,9D!-Ma-D]!s@1JQ:G!-M\,D^Q!-Nl':FQ2e!-Nd%A>O1SD_O4SD`Q!-M~+DaO3SDbO3SDcO3SDdO3SDeO3SDf!-19+5!-M~/9!#`u-fG!{L'!sB,!-M~0:!-1'Y81Q82Q83Q85!&>vM!-M~&!-<FD!-M~~!-M~89!-Lg%Q!-MQ'!s8%Q!-ML4!#Z>$DgQ!,8h'!sc'SDh!~:%!sC4\O2SDi!-+o$DgQDh!s+$iQ:_!s/$g!-+o%Dg!-+oD!xW6Q4m!xU0!-Lc&Q!-H/S!xG/:mQ:nQ:oQ!-FsO:sQ:vf0!#R[%L!xA%2SD!#]b&J!xb+J!u9+LO1fMp+05G!-B&~!-B&-!s+$!,a#M6Q!,a#'!#6T$!&=n~!&=n~!&=nG!#6T%Q!#6O$8!#6O%!#6LWk!-Af3!,dL8Dk!-AU'!{T$!,dL05QD[!-AO$SDl!#;/%D\Q:BQDe!#4e~!#4e$QQ!-lz0J!#CM%!-J?K!%nM~!%nM-!-DQ-D[!-DQ$Dm!s4'!-DQ&SDnO3O1!v}4B!v}$o!v}-EQDdf7Q1BQ!sl,DO2SDp!wd6!-DW,D\Q:HQDc!#:D-!-DL-7!#FM'7!-DL$!$#Z$!#>w-1!-DL0!-aG/SDq!xc~!xc%;4Q;6!#:J$!xG,!x[+fK!-@e~!-@e-SDr!-@h+7!-?e&Ds!-@M+7!-@M:!-`l$DtQ!/H,/!sf%uO2SDvQ1AQ!sF4=O2SDwO2SDxQ:^QDtQDu!s+$wQ:_!s/$t!#:L&tO!-@=I!x_0!#:L%!ts-!-@=%!-=l$SDy!xL~;@Q;AQ;BQ!-<[,!u5'!#k4~!#k4>!#jUq!-%1-!#jRbD:Q!#j5$D<!yC$<Q1Bf5!,{XJ!#j:=Dj!#>D+O2SDz!s80!#>j+fDfMfVp!2/l&U!#j'~!#j'-!s+$!#>_XDk!%wa$D{!,xcDDk!,xc3SD|!#6Z3HO4SD}eSD~!#6`+D]QDbf4Q1E!#7A&GO2SE0QDm!#7D4D]!#7D/D^QDaf!/1v$|QE0QDnO3!sZ4^!sZ1!#Ka'!#7}-!-UV%eO2SE1Q3SQ!#NC+DZp+048!#Es&}!sA-;9O2O2!vpID{!&Qj$!veBD_!#>|@D`O4eQ!,{9$D\O2O6SE!s'$3!,{A+!,yU+!sY$!,z5'DfO3O4SE4eQE4Q!,{716QDkO3SE5!sV&D`!s/'!#OT&D]Q<;O3SE6O3O3SE7!,zi06QDkQE7O4SE8eQE8Q!,zd1!14d$SE9!,zd78!$Mf$E:!$Mf$E;!sG6cO2SE<!$Mi$E=!sG6fO2SE>!sG&?!sG6hO2SE@!,zd$EA!sG6jO2SEB!,zd$E!,{o38!$Nw$ED!$C3+9!$M]%EE!sS64O2SEF!$Kx8!/[-$!sa$G!sa66O2SEH!$BK+!t6+I!sS6:O2SEJ!$An+!sS+K!sS6>O2SEL!$L^8!tc-M!,aF$ENO2SEOO2SEPO2SEQO2SERO2SESO2SETO2SEUO2SEVO2foQ<>QE;QEVfk!s1$=QEUfg!s1$?QETfc!s1$AQESf_!s1$CQERf[!s1$EQEQfW!s1$GQEPfS!s1$IQEOfO!s1$KQENfK!s1$MQ2jfJ!,zdEE!%7s&!#L]$!&TA~!&TA~!&TAG!#L]09!#L]]EW!,z~5E:!vi&EW!,z~5E<!sD,!,zv%EX!sG0>Q!s72@!sX-!,zn3EB!sD-!,zf3!}8%!tZ&!,zf3EF!sb-!,zL3EH!sD-!,zD3EJ!sD-!,z<3EL!sD-!,z#CEYeQEYeQ<hQE!$A^$Q<kO3SEZeSE[QEZQ<>Q!,rp$!,rT$!,r8$!,ql7!$?s$E\!$>?+:!,lk&E]O2SE^Q1AQ!,q77!sa&_Q!,q7'!sa,`O2SEa!s[1V!s[-bQ!/fw/!s[%cO2SEd!ts17!s[-eQ!+'d':!&#X$2SEfO2SEg!s[1;!s[-h!#mU+:!#mU&EiO2SEj!tm1T!s[-!$7^$T!tm1lO2SEm!v,$!,pU6!sa&nQ!,pU'!sa,oO2SEp!s[0!|o%!$8>$Eq!#^N+<O1Q=JO2SErO2SEs!s[1!}<':!#fD&EtO2SEuQ1BQEt!v1&vO2SEw!#6f%xO2SEyO2SEzO2SE{O2SE!tb$}O2SE~O2SF0O2SF1O2SF2O2SF3O2SF4O2SF5O2SF6Q!,q6U!$D7-7o!u'&C!u''F7!uF&!s>+O2Q4|!u[3E!sV+8!$9>1F9!&ClLQ=_Q!,ky&!/UW:!&?}&Op+05>!#W70SF:!s/$!#Gn}!vwZF7Q!v#QgQ!,fe&=j!v&K!&C%/SF!/ap$!v&~O4SF<!z1$uQF5Q!,f`U!vA`!'S+&D!v>;!#=j&!v>%<!yB3!$Fa$!yB~!yB~!yB0oQ!,^z,!v&J!yB2>!s/$!yB~O4SF?!yB$wQF4Q!,_-U!yBh<!v><3!v>/!&S>1SF@!s/$!yB~!yB~!yB0uQ!,Zd,!v&J!yB2A!s/$!yB~O4SFB!yB$zQF3Q!,ZpU!vA`xQ!,Wk&!v>;`!v>/!'_d1SFC!s/$!yB~!yB~!yB0zQ!,SX&!v#Y!#]k~B!y?'EQ<>QE^QF2!s/$\QE]p+03E!vC~!vC-!$8[7!$8aE!$Hu3!-z`2QO2Q;FO3!,R63SFF!$HN7!'cc+!s<75Q;L!-xG2!,0-D6!sU0!'d,'FG!&_PC!$F`C!,P2D!'dO~!'dO,!,NaC!$E5D!-tK[!'dU<!+oL?!,M@&!tfD!,,8p!'yz'F!s/+I!$Bv,FJ!+43~!+43MB!'Px`?WQ7WQ!,,1$98Q!,+|%>oQ>pQ>nQ1!$3;$sf;f5!+`D%!$CC$;~!,+,2|O2SFK!$BnGFL!sGCM!#nJ?!'x~}!'Q':!#TZ'L!#TZ&FNQ!0-b%!s>+!#9+,?!sR+!'Q=N!#9c'fF!0/?&7p!-jM-3[p+!'Q#%!tD$<p+05=p+05>OOSF!#98$!#ps~!#ps,!,F}'F1!s/$!,F}Q!#F`gT!#=C;N!#=C-!,~n1SF!uK%!v;~SFQ!#=&~!#=&D!~VB!#=&4>2Q;H!,iD8!'em,FO3SFR!sP/!$^h5!,DtE!#;yC!'dB~!'dB+!,DS~!,DSN!,C_u>i!,B;%!#:q+!,@z6FS!'dg~!'dgS!{4\>m!+Gh+?W!+Gh&FT!+t,2;f<O2f8O3SFU!+Gn%>OQ?M!,';&Q!'vc$9f=O!7Y0%FVfH!#;\$SQ>TQ>VQ!,[r$!'v17SF!'eTb!#;7`!,@G`S!+5-%!#:z?!#jq$!#6m1!,@GW!#;'0!-~W+Op+03W!#;0':!#;02!#6t$!#;,~!#;,/SFXQ<>QEaQF0!s/$_QE`p+03=!#N5~!#N5G!#87VFRQ!,?j2!$pN7!+^x,!#848v!#84d!0l/,!,9@~!,9@~!,9@GmQ?KQ!,5q~!,5qU!$FV'N!$FV%SF!,$u9!#Fi@!~cY!tI,!#3V'fFfL!~p:!~k=p+05I!,6'~!,6'-!s+$!#Fw%EdQE~!s/$bQEcp+039!~m~!~m1!yp,!$@H~!$@H^!#AK,!,vB+!$?|h8yQ1Bf4Q!,@H2SFZ!|nFBf0Q!0VZ2!{3+!#:0+W!'7i~!'7i-!s+$\O4SF!$24$gQE}!s/$eQEf!#Me~!#Me,!,,:3LO!,,:0LO1O2O!#zE;!s[+fOp+036!#N+2!$B-$!#gJ~!#gJ~!#gJ+??Q!,%Y3!5D&$!v7I!-<41SF]!s/$!yn~O4SF^!ye$jQE|!s/$hQEi!yn~!yn7FN!v?<;!v?0!,t[1SF_!s/$!yP~!yP~!yP0BQ!+~>3!yPA!v7B`!s/$!yP~O4SFa!yG$mQE{!s/$kQEl!#Fp~!#FpA!#B?>!#WV:>3O3SFb!#n5,4O3SFc!#F}9?bQ!sB-!%7jG!%6N2;N!%680!%6a'DFf9QDG!#nJ/!%8@,!sh'4!%7829!%789Fd!%78%Fe!#>1CO!#=EB!+iMD!%4kD!%4LD!#WP9?J!%3`G!+h{f!#n{\h!%2v^;k!+}'_r!+S>1!+{_7SFf!%2E~!%2Eq;w!+Qe+1AQ1Ef:f4O2f?!+hi'?YQ!+h%$EO2SFg!s3&GO2SFh!s3$\fI!sS$!#Yfa!#NI`!%2&J!+zJ7L!#MB,O2SFi!#N$S!#Mw=!t1+!#Y]1?!#Mk5!#YS-!#8~$!#Fv~!#Fv,!#Y7~!#Y7i?S!#8L'!+xmD!#6h,?V!#xp~!#xpSB!#Wnc!#xy-?W!#xy%SFj!#x|%1Af@Q1Ef4f!'\f$!%=>$!,~L+!,iI&!/eQ&Q!%=L$J!s0+L!%=V'NO2Q!#yAH!s+ASFk!~?d!+s>~!~?&T!#D<+!#Y`v!~gO!#eA4SFl!zr$!#Rg~!#Rg1mQ!+sL$EzQ!+sLU!#yNgM!#yN;!$\L%!#yN$!'|X1SFn!s/$!#yN~Fo!#yN~!#yNc>a!#6++^!#gFM?`!#6+~!#6+M!#5r[!#5_'!,&8-BO2SFpQ1AfD!#sb+7f;O!+kG2;O2fE!#5o%FhQ!,&6%\!,&6$Bf;!+k$cSFq!#5b~!#5b8f!+k16!#5:S!+k1N!$/^5!#54+!$/Y3MSFr!yz$!#54~!#541sQ<>QEpQEy!s/$nQEop+03I!#sR~!#sR{!#s6'!-oK'!6:n'>4!#Ss%tO3O3SF!#sy&SFv!#t@6]!#sq?9!#sqd!+je~!+jep!+j,,!-ab0SFw!#ux~!#ux~!#uxH!+h}-?hQ!-,CB!#50&x!#50i!#vPbF!-^R9!#5Hv!#v>+!$>j'!#v>3!$>5+!#5Z<p!#v>$SFy!y]$!#vA~!#vA4sQEx!s/$qQEr!#Cj~!#Cj5FYQ!1A,D!v<%!#Ck1z!s/$!#hc~!#hc~!#hc,jQ!+dw3N!#W0${!v:[|!s/$!yP~!yP&w!+<@%EuQEvg04^O!$sG+O1g04_f!s7/!+ea'SF}!%%76O!%%=+!+\Q,!%%:$!+S$~!+S$~!+S$G!s6$Et!%%'VF~!+el$G!5H\%G0!+`a9F~!+el$G!&/y%G1!sO>2O2SG2!sO&2!sO>3O2SG3!sO&3!+el9F~!+el$G4!sO&4!+b+9F~!+el$G!5CF%G5!tI>6O2SG6!sO&6!sx>7O2SG!5@2%G7!sO>8O2SG8!sO&8Q!+el8F~!+el$G9!sO&9!+el9F~!+el$G:!sO&:!tI>;O2SG!5;N%G;!ul><O2SG!0]_%G<!sx>=O2SG!58i%G=!+el&!sO5A>O2SG>!sO&>!ul'!+f=@O2SG?eQG?eQ?}QF~Q!'z^$!++:~!++:MA!u<$4SG@!'|/CSGAO2SGBeQGBQ@AQ!+cM':!#3vk!+8O~!+8OY!s6%!%%?&;O!%62[!+cd$GCeSGDQGCQ<>!+_m+:!vh&!'zX~!'zX~!'zXG!vh1<!vh]SGEQ@JO4SGFQ!+cS-:QGEQ!+cS2e!+cS$GG!+cS$GHO4SGI!+cS'@OQ!+c/[!%\S$GJ!&B%2DO!&B%+!1s9/000SGK!&Ao5F!&Ao5GL!&Ao;F!tG%M!&Ar1GN!%1X+!%1$'G!+ey$C!s>,!%1X7!6ZE,!t|0P!#B}M@UQ!+`T0Pp+05NO2SGQ!y~&NO!#Bz&N!#JL,fQp!%1d5G!#A}$!#F5~!#F5LGJQGKQGLQGNQGOQ!v6QXQ!+]3,!v&J!$<|SSG!uL%!#E}\!#;4'!%U5$GE!+]<$GT!+]<0GT!+]</Q@[QGE!+]7-Q@]!+Mb+!}K$!+\d&!s1%!+MT3GFeQ<>Q!}M$Q!+\d'E1O2Q!+\VO!wk^!#UJ2!+\\~!+\\Q4!+\\f!uV3!+\Y5eO!+\YO!#dY$!{4:!%9r'!{4$@O7SGU!tu$!#}=~!#}=X!~8`eQ!+Xy,!v&J!~8V!&1W$!~8pFO2SGW!#H^'!~8%W!+Y&3GEQGG!+Y&5GHO3!~C3_!sB-SGX!~Q+GX!~Q6I!+Y#&Q!+Xz'!sl$!+Xf%!+Xo&GHQ!+Xg%GYO4SGZeSG[QGZQ!+Xe+Q!+X`@!s8+9DQ4!+X`'G\O3SG]!t$%^!sH$!+XE&!+XS0v!s40tQD_O1Q!+XQ$O3SG_Q<kQGAQG!#@c$!#A[&!#C@]!+88~!+88Y!#C@0=!#C@OSG`!+Xm5;Q1bQ!+Xh%!59G71Q!59-2O1SGaO1SGbQ!+T0'!+Y;,<a!s/&!+X['!+XS'!+XK'!+XC'!+X;'!+X3=:G!s8'`!t?,9jO1SG!+XM'!+WF&!+X3'!+X''!+W{'!+Ws>!t0'!+Wk'!+Wc4!+W[=D_Q!+Vk2SGdO3!s$KSGeQ!'aP%Q30!&6Z$G!t'$!#QU~!#QUGG@Q!+Mb@O3SGgQ!+Md1GGQ!+Md-GhQ!+MT0!+M3De!+M3&D_O4QAFO3SGiO9SGjQE7Q4mQ!+L<3!s@$O4SGkO!+L<%Q!+L71G^QG_Q!+L2'GAQ!+L,$G`O2QGYO5SGlQ!+L0+Gk!+L0%!+Ku<!+3E+=!#P>k>!#3|@>!#3|1>!#3|1>!#3|1>!#3|1>!#3|@>!#3|1@!#3|4>!#P>^mQARQG!}r$n!+?9,1{!'%j$f0QAVQAWQGnO2!+Kd&G!7<O$!+?V,?!'i#%Gp!#AV,!+$o0<QGmQGj!'sq'!+DM/!%aO$GmQA[!t[&qO!'kp%G!t/$<QA^!s@&rO!+Eq6O2SGs!xy9!+Dj~!+Dj~!+DjG!xy1?!xy_tQ!xq0GoQ!+Dm?Gt!x=0!+DS4GtQ!x5-t!s\&!x,9!'~N5A!2tE4!5EX75Bp!&P|&!5EX'!s{$0O2SGuf!+Jj3@!x~lA!x~AA!x~2A!x~2A!x~2A!x~2A!x~AA!x~2C!x~5A!x~_v!x~4!~T2B!~T'w!y=<?QGv!y=/!&Rj,!3tj%5!3tj%Gx!yW5v!yW/v!sv&!yW3!xJ0!+Dd~!+Dd~!+DdG!xJ1B!xJ_yQGn!+KF,!xJ,!+K=&!2//$GzO3SG{!xM<@QGy!~d0!+Ir+!+J~&Gy!x3/y!s\&!x31!~\7q!~\4!5EZ75Fp+05E!vB%!~\4|!+Jp-!+Ao~!+Ao~!+AoG!y21D!y2_}QGn!+K2,!y2,!+K%&F!~V'~!y/<C!w:&D!w:lE!w:AE!w:2E!w:2E!w:2E!w:2E!w:AE!w:2!+@,+F8!w'WH0!#5l9!3ye%5!3ye%H1!{m+!+K4&H0!|_-H0!sS%!|_4!x%2oQAtO3SH2!wx<D!wx&E!wxlF!wxAF!wx2F!wx2F!wx2F!wx2F!wxAF!wx2!+@`,!|4'F!|4^H3!#5N/!+Is+!+J}&H3!wm/3!w%%!wm0!#5L6x!#5L3!5IK7!2o,$!ve$H!#5L3H4!+Jo$!xl,!+Jf&I!}o&H5!xu<G!xu&H!xulI!xuAI!xu2I!xu2I!xu2I!xu2I!xuAI!xu2K!xu5I!xu_6!}~:!3{T%5!3{T%H7!xG+!+K$&H6!y7/6!sS%!y72A!+ET~!+ET~!+ETY!w_1J!w__8!}V0!+Ix+!&:3&H8!wE/8!w%%!wE-!}T7!58$35!5J$7!2bg$M!uL%!}T49!+Jr-J!xD&!+BH~!+BH~!+BHG!xD1L!xD_:!xD/!+B&,!+Jr0L!vllM!vlAM!vl2M!vl2M!vl2M!vl2M!vlAM!vl2O!vl5M!vl_;!{i/!to$K!{i1!w,%!+?~+=Q3YQGaO1SH<!w/%!sP%SH=!+Jr1!s[3!wb+M!wblN!wbAN!wb2N!wb2N!wb2N!wb2N!wbAN!wb2P!wb5N!wb_>QGb!wb+>!w3%!+K49!+C,,>Q!w_%!+EZ+1!+Jr&SH?QH=!+C$4Ga!'w6$H@QH<!&Sp%GaO!+C$0H@!+C$'H<!+C$0H!&LT'!su,!+C$%Ga!+#a$H<O3SH!'j>&H<!sT$!#;x2!4$&%!+Bj%SH!+A6+@!+CB-!'ha'1QH@f0O6SHD!u~'!+Fr+?QH@!wI$!z_+EQ!+Ge?Q!tL&!+CV%HF!#893P!#897!yA$Sp+05RO3SHG!#8<-SHH!+Gt-!uH/!sz&!uI'SHI!s}1!sx%!tg$O3f@O3SHJ!+Dr&!+Fe3!+DY,B!xn&!+DY0QHAQHB!s`&H@!wE8S!+FO%!5L4%H!43P+!+FO%R!sy1!+FOET!s_%!3}4$!su+D!wa&S!x=1!+FL1!tN/!sW&!tO'f!'0i$!+FE&H<!+FE9SHL!+/H+@QB]O2SH!+AF0!+<X~!+<X~!+<XG!#4;0Q!$:U&HN!#4>WOQBIQGe!+3z/HNO1SHPf<!+3s$HQ!'|G%HPO2SHR!+/;'HMQHPO3SHSQ!+/>-A!&]+$HT!+'l$H!6NL$!sD-_O2SHV!&]+$HW!sD3cO2SHX!&\`$HY!sD3!ua$Z!sD&[!sD3hO2SH\!&\{$H]!sD3nO2SH^!+&F$H_!sD3pO2SH`!+&I$H!&N~'!sG,41O2SHbQ!&]>'!42[%SHc!sP34O2SHdQ!&];7!42a%SHeO3SHf!sa36O2SHgQ!&];'!t3+h!sP3:O2SHiQ!&]8'!sP+j!sM0>O2SH!+2{9!44='SHlO2SHmO2SH!vD$oO2SHp!so/BtO2SHqQ3Y!z8&!t>+rO2SHsO2SH!sI$uO2SHvO2SHwO2SHx!+,J'!#Qc$Q!+%=$!+%#$IQHTf9!+%#8BhQCRO3SHy!#g7$!'y>$HWQHx!sw3_O2Q!+$#$EQHVf9!+$#2!si2YQHw!si3cO2Q!+#f$AQHXf9Q3c!si-c!si3[QHv!si3f!si$f|QHZf9!+$N2!sf2]QHu!sf3hO!'zY0i!#6C'xQH\f9Q3h!sy-h!sy3_QHt!sy3nO2Q!'|9$7QH^f9!'|92!si2aQHs!si3pO2Q!'|%$6QH`f9!'|%2!si2pQHr!s/$cQHo!sr2!+&};!4:&%!ud&pQHbf9!+&z2!t62fQHn!t,34!t,4!}55!4:e'!t;&lQHdf9!+'L2!t;2hQHm!t;3!+'I:!uB1hQHgf9!+'I2!t,2jQHl!t,3!+'F:!t,1dQHif9!+'F2!t,-!s|2>!v@8!~s1!v@&SHz!t5+cQHkf9!+'j2!t5,!$e4'!t=%3Y!#:>+!7[L'1!tG2!sE%!uE0g04a=!#3d-QHqf0!+&o4Q1AQ!#9L$!#94$!#8t$!#8\$!#8D$!#8+$!#7l1!#7b&Q3JQHGO1SH{!tL%!sI-!#7[5Q!sM$!&c<1!#7I&Q!sj6!#7:%!sA-!s>%!#7'5!t&-!vj&2!sT'!#6h%!sl+!sF'!s$'e!#E0&HGfAO3eSH!$k_$!++|3!s+$!++t%!s+$!++lC!s+$x!sLHy!sLH!++X=SH}!to${!s+$!u9%!s8%~pB21!3R1$!3Q{$3!3u67!6hs<57!#Is%6!#Fz%~!#Is36!#Is7!'Mh$p+058!'Mm4!sl1k!sl1l!s[$Q1!6hs?SI0e!$UF%!t3$7O2SI1!#F_&33i352Z!v]$35f0O1Q3CQCkO1SI2QClQCmQ!+&A'CoQ!+%g'Cr!#E[%:O1O3SI3f1Q!+$P~!+$PK!%X`B4Q8j!3h#3!s2,4Q8iO4!'gy_93Q!8<N-!%+TCO!t1U5<!3>F0I4O6SI!$R@C!szA?!0;HgK!0;H:94QI4!/CKG!3eGC5F!%/;M!3d&-O!+,duwQ98Q!30i'I6Q1Bf!:tH$!+,p+YQ8ZO2O2QCvQD<!$OS$f8O2SI7!+,m{Cw!}X&KO1O3Q!++y$!#A8$!++o/!sL,!++y~!++yMCyQCzQC{Q!+'b'C}Q!+'0'D0!$@r+O3SI8f1Q!+&LO!'wnW!'A~'!'{19R!'A~~!'A~/I!2:g$!'z{$I:Q!'zb~!'zb'Q!#6p>!3\1e!8JE-I!&VZC!#5?b<!/d40I<!#5BZ!0Id>!#5B$SI!%<nC!3ZPE!#5E+!3YT-!$bJj1E!3YV%I>Q9U!/Mj$2O2SI?!#4p0[O2SI@!#4s$8]QI7!}H%f7f8O3SIA!#4vjf0Q!+,&;!#4e%!'lt&L!+,81!3oq%!s+$!#4[~B!'lV~!'lV+!um%6!#5?$BeQIB!'Pn3DXQ!3M>'!s<,1CO2SICQ9DQ9GQ9Hf!#63&8O!3JsQ!-yRd!&20T9P!|BD!'KRp9PO8SID!|cX!&233!#>I+E!'K=+8[!s>+!{{RBf0!/+M&!$/0'!$-c'fC!/'X&H!-C%~!-C%/!3G}'SIF!zi$UQ9DQICO3SIGQ!3G~S9!#MM%!;1&$SIH!#MM38!#MM7<p!'tA'!3W9'II!t1,!so1k!so/SIJ!#MS%:!#L3+!'tJCUSIK!'tJ26Q?mO3SIL!'puG!'pd-4n!'pd3IMQ!'pB+INO3SIOO3SIPO3SIQO3SIR!'Kx+6!'p=/:!#5p':O1f!+g-$|!sB/!'p=0;!'p=Y!/05X!'p=&!/%DD!'p=~!'p=8:!'p=3:!'p=-!2%m2:VO2SIS!#TP$!sC4\O2SIT!'p'$=IQIS!s+$TQ:_Q=IQ=I!'\]%=I!'p'J!xE0!'Q6&!s6'!'p'\!x5/!'p'`!+PkCNp+05H!'ot~!'ot^7Q!'X;'@C!'lOI@C!'lO>6Q?m!'lO%IU!#34%ILQ:BQIQ!|w~!|w&QQ9VQ!/9W~!/9W/!'kl-?m!'kl$IV!s4'!'kl'IW!'kl1!vB%B!vB$X!vB-EQIPf8Q1BQ!sl,DO2SIY!w%6!'kl,ILQ:HQIO!#5s-!'kl-8!#;x'8!'kl$?!#A|/8!#5v-!s9%9!'kl/IZ!x$~!x$%!#Pl&!#=|9L!#Pl~!#Pl0[Q!'kl'8!'k+&I\!'kl+8!'kl-!2<M2!sT%]O2SI^!sF8=O2SI_O2SI`Q:^Q=6QI]!s+$_Q:_Q=6Q=6!#5{&6!'kZJ!xM0!#5{%!s6+!'kZ2Ia!x:~!'kZ6!%bZP!&=U2FQFt!&]p:3!sB,SIbQ!',9+Ic!1XLIDF!+Mr+N!&<z-O!&=j-!0<O7!&=C'Id!#US_!1W@%!#T:+e!#I,B!#J;D!#V?D!#J]E!&>\f!'oSO!sj:!&<09_!1Xy$If!sg[h!1Xy$I!2yFZ;k!17$$I!&rG[rQ;cO7SIi!sg[d!#[,F!3O:'O7SI!'/x,!2um5SIk!#YO_!+J|~!+J|;{Q1|f8f0O3SIlQI6Q1E!+o>$SI!&sG,;v!#hO%SIn!&sG%8]!0;y+CO2SI!153$RfEO2SIpQ!0;|%UfIO2SIqQ1AfKQ1Ef=Q!;_j$!sa%!&sA$!%9G$SIr!#[IO!s++SIs!#RsQ!+K\o!%h<,M!#@@$t!+K\8KO!'/Q%Iu!#jm&!s>+!#F{+!+KRL!#kC0DfEfH!#kC&6!#kH+p+!+|N%!t:$!%p8+H!+K\~!+K\0!#G|_!2rsG@C!'y64Iv!#C|3HO4SIw!#D#,D]QINf5Q!'y3$?m!'y3$IxQIV!#Dc4!'y3-ILQ!#Sv+f2!#FK+IxQ!#F08IM!'vw+ILO2SIyO6SIz!'vu66!/HS%!'vu$IRO3O4SI{eQI{!'vu27Q@CO3SI|!sV&IMQE6O3SI}!'v\07Q@CQI}O4SI~eQI~Q!'v\19!$@V$J0!'v\7!6+E$SJ1!$@V$J2!sG6cO2SJ3!$@;$J4!sG6fO2SJ5!sG&6!sG6hO2SJ7!$@_$J8!sG6jO2SJ9!'v\$J:!sG541O2SJ;!$6j+!%p;$3SJ<!sS64O2SJ=!$688:!$>k'J>!sa66O2SJ?!$5^+!t6+@!sS6:O2SJA!$5++!sS+B!sS6>O2SJC!$4[8!tc-D!'ft$JEO2SJFO2SJGO2SJHO2SJIO2SJJO2SJKO2SJLO2SJMO2fpQ<>QJ2QJMfl!s1$4QJLfh!s1$6QJKfd!s1$8QJJf`!s1$:QJIf\!s1$<QJHfX!s1$>QJGfT!s1$@QJFfP!s1$BQJEfL!s1$DQ2jfK!'v\EJ0Q3YQ@g!$3Z0J!,ZD$Z!s<23Q!$Ld$@F!'s#&JN!sG05Q!s727!sX-!'s#3J9!sD-!'s#3!y[%!/##%!'s#3J=!sb-!'s#3J?!sD-!'s#3!xx%!sD&!'s#3!xi%!sD&!'s#CJOeQJOeQ<hQ@F!yW%<kO3SJPeSJQQJ!w`$!'s#I!,1|$JRQ!'s#';!'o=&JSO2SJTQ!'s#:!sa&UQ!'s#'!sa,VO2SJW!s[1V!s[-X!#OI+!s[,YO2SJZ!ts17!s[-[Q!&qQ';!'s#&J\O2SJ]!s[1;!s[-^!#<x+;!#<x&J_O2SJ`!tm1T!s[-aQ!'s#'!tm,bO2SJcQ!'s#:!sa&dQ!'s#'!sa,!tC$f!s[0!#=c$!+x`$J!+RO,=!'s#&JhO2SJi!~P&!s'$kO2SJlO2SJmO2SJnO2SJoO2SJpO2SJqO2SJrO2SJsO2SJtO2SJuO2SJvQ!'rAU!4M\R!'pU~!u,~!'oX~O4SJw!wB$uQJuQ!'oRU!uDT!'n^}!u,~!'ma~O4SJx!wK$wQJtQ!'m[U!uDT!'lg}!u,~!'kj~O4SJy!wK$zQJsQ!'kdU!uDT!'jp}!u,~!'iv~O4SJzQ<>QJTQJr!s/$RQJSp+03F!uI~!&N/B!#WO?|Q!'i1,!'gjE!$FT894O6SJ{!#Zf'!'bU~!'bU~!'bU5!$+f'J|Q!'`~~!'`~@Q!'^r~!'^r-!'^l'JqQ!'^lU!}ETP!uA}SJ}!}+~!}+@!ymB!#mi4>1!']l<>3!']^c!#l[E!,;2+J~!#fyB!~H/SO8!'Z8~!'Z8~!'Z801{!28H$8O3Q;v!~V+Q7WQ!1_+$>m!1_+%!&V;%1!'ZJ&<f=!'n3%!1^c$!1^f'!0QI$f!316$B!1tA$>O!2`@%I!sq$!0@]'!1]|$!1scp!#f-f!'ZN~!'ZNyE!'ZP[!#3F$!#6c~!#6c%SK0Q<>QJWQJ!#\,$UQJVp+03>!#>g~!#>g`!#{L4?QO3SK1!':B8D!sE$!#{O$K!#4g8!3z<D!#4:O!sH:!1qPD!+$df!1pp~!1pp+!'8gD!3sQ,F!2IL+K3!s1,4!#7X~!#B|~!#B|2!#7X$9f7O3Q>m!#C0+K5!,Be+!#7K'5f<!1_v,OQ>PQ>Q!'jJ+!0P\HSK6!sGC7!#6vo!'~W`!'^Z~!#7X-!#6p=!''z?K!/hN~!/hN/SK9Q<>QJZQJo!s/$XQJYp+03:!#6n~!#6n;!{<?!#6F$Ib!#6O5FtO3SK:!+932K;!#6R,!$1pD!$1C~!$1C~!$1C6!#60D!$0ZD!$0;D!$/tD!$/UD!$-d,!'bH+O8SK<!s/'=O!$-e~!$-ev!$-Y$ImQ!$-='!2;i'B!$,a$<0fD!s0+FO2SK>!s3$4!0q[%fJQ1Ef<!$-;&!'<<TSK?!sG>!$,{~if0QF{!$,i/!#6c5!#6Y5!$,WCN!#7C-fEfF!5>>+7p!'G7:p+05I!0qM~!0qM4J]QJn!s/$[QJ\!#U|~!'ep}!u,~!'df~O4SK@!wB$`QJm!s/$^QJ_!uD~!'ck~!u,~!'ba~O4SKA!wB$cQJ!$+&$aQJb!#?9~!#?9]!$K&/cO3SKB!#\^8\!'b<A!'`XD!#\^E!1^vK!56&:OO6SK!0v&+FfO!$Ch~!$Chz6O3QJ|!'Bt+1AQ1E!+KM%@!'QU-!#<#%0!1-\&<4fJ!sF$!#;xR!#<+0D!#;x~!#;x5!#;u/!'\7yE!'\9Q!#;{~!#;{,!#Zx~!#ZxA!#oPE!'\,N!},-!'\,~!'\,~!'\,;J|Q!'Z,~!'Z,FQ!'Wr~!'Wr-O4SKEQ!'Wl$JkQ!'WlU!#<|S!'Vx}SKF!#rN~!#rN]!'VlO!#cW,!'Vl~!'Vl~!'Vl%J|Q!'T|~!'T|:Q!'S3~!'S3-O4SKGQ<>QJfQJj!s/$dQJep+03J!#8;~!#8;c!#DA'!'RB4>rQ!'Ra'Q!'RBX!#xl-!'Oo~!'Oo~!'OoCK5Q!'O6~!'O6LQ!'M$~!'M$-!#UJ%i!&~+%JgQJh!#8x~!'L,}!u,~!'Jx~!'J<%SKH!$To8O!'J:;!'=B&@y!%vx0KI!'GB$K!6DX%KJ!'B79KI!'GB$K!'fg$QKK!sO>2O2SKL!sO&L!sO>3O2SK!1j]$QKM!'GB9KI!'GB$KN!sO&N!'CZ9KI!'GB$KO!sO&O!tI>6O2SK!3:o$QKP!sx>7O2SK!2a}$QKQ!sO>8O2SKR!sO&R!'GB9KI!'GB$KS!sO&S!'GB9KI!'GB$K!:f@%KT!tI>;O2SKU!sO&U!ul><O2SK!:f1%KV!sx>=O2SKW!sO&W!1-0IKXeQKXeQ?}QKIQ@?O2SKYeQKY!'Df%AQ!'AD$KZeSK[QKZQ!'AD-;QA`!'=w$K\Q!'=w-!s?%MO4SK]!'=Xg!62P$K^!'=X2!;-`'1CQ!'<U/000SK_!'=X5G!'=X5K`!'=X/D!6P62Ka!#3OG!';N~!vVNK^QK_QK`QKaQ!'9aZ!'-I4A`!'9[$Kb!'9[0Kb!'9[3A`!'9[;!y/%!'9[%!s1%!'-03K\eQ<>Q!yP$!yN$a!'9SP!uv/!#B{KQ@cQ@dQ!'5S~!'5S-!x=[!'3fY!x=9FO2SKc!0ed0Kc!'3`3A`!0ed0h!x=3i!x=,!0eH5K]!'3G4!s^%mO4SKdeSKeQKd!'3-O@qO3SKfO3O3SKgQ!0ch1=Q4!&7#c!&}=~!&}=Y!&6dDSKh!'1y5<!'1y%!0c[9!0b{4!'1Fa!0bS5!'1X'!'1>~!'1>C:GQ!0a']Ki!&GW&QA>QA@QAA!'-u-AFO9SKjQI}Q!'-=6!s@$O4SK!'-=;!{-%!0SI,!'-=%Kh!0SD%SK!'-=-K!'-=HAbQARQKjO1SKm!'&p>K!,5v$9DO3SKnQ!0C1BK!&}B?AbQA[!tD&oO!&K=%!0Bw'^!s@&pO!'&Y9Kq!u=4eQ!u50K!,7g$=QAYQAgO3SKr!t~<>!sd$!t~-h!t~5eQ!tv-!0?\%!tn:!&Zh5!&yc/!%WH$!7na&SKs!%WH%A!#31%A!0J}>Aj!u^=GzO3SKt!u^<@!sd$!&v<7!u^+j!u^/j!s\%!u^4!tZ'mQKm!&w|,!tZ,fQAlO3SKu!tZ<A!sd$!tZ-!0:E+!0Cp'm!tZ/m!s\%!tZ2!w26!&o%,!w2'!7hz&SKv!w2&!+@S&E!0CY>!&sS~!&sS~!&sSG!#8{D!#Pe1wQKm!&wM,!x[,k!&rJ$Kx!x[<!&rJ~!&rJ~!&rJO!voTy!{f0!&r0+!&vw&Ky!{f-Ky!vg%!{f4!wS2!0B|&H!&q1%Kz!w\<EQAu!tQ0!09L+!0?Z'u!}9/!09L%!tQ0!}777!}74!7iz&SK{!}7&I!w`&I!0?C8!uG,!&sR&J!uG'|!uG<HQAz!uG0!&kL+!0;m'z!uG/z!s\%!uG2!sx-IQA|!sx0!02t+!08H'|!sx/!0/i%!sx-!v?6B!8m&3!0&r'SK}!v?&M!v?&M!081>K!&hO~!&hO~!&hON!|gT~!wy/!&g?,!&k{0!&g?~!&g?~!&g?G!vRSL0!{+-L0p!yj$!{+0!vk%!&fx+=!0$Y%!&fx&SL1!&kY2!sS/!w@%BH!04B-H!sf%!&h4:!&e4+!04$&!&e4&!~`%!&h4$L2QL1!0%x&!&aT$!0/n,!&e-,@!0%^6!0/T'SL!tF'!&de,!0/=&!&de'L4!&fT@!:}l%!&d=%!~D4!&dT&SL5!~D&!%c?&S!0/;<!u9/!sn&!u:'SL6!sn&R!sn&R!0/>&!&f99!tz-S!&e=-!t1+!0,x&!&eT2!0,xDT!&fO%!7dk%L!#8T+C!&en-!&fONU!s_%T!tq1!0,u&T!x81!&fO1!tN/!sW&!tO'!&fO1!0,n;SL8!&fO%!0,<'!/tS$Ki!0&++HeQ!0%`'HeO2SL9!0%c-HeO3SL:!sn'!&g5&!/pa$Ki!/~M+HzQ!/~%'HzO2SL;!/~+-HzO3SL<!sn'!/}W&!/ln$Ki!/zO/!xy%TO1O1SL=Q!/zH'L=!/zH0L=!/qJ'!/z71T!#5rkU!#5r@U!#5r1U!#5r1U!#5r1U!#5r1U!#5r@U!#5r1W!#5rW>!w&'!/z7&BXQBYQBZO6Q!/yg'!/y71U!v`lV!v`AV!v`2V!v`2V!v`2V!v`2V!v`AV!v`2X!v`X?!v`']!zd3!/cG$L@Q!/y0'L@!/y00L@!zd,!/xX0V!w&lW!w&AW!w&2W!w&2W!w&2W!w&2W!w&AW!w&2Y!w&XA!w&'c!w&3!/v+$LBQ!/xQ'LB!/xQ0LB!/xQ-!/x9:X!%R2$SLCO3SL!+aL$!sW%!&l59!sW+EO3SLF!sW-o!tl,!5]X$LGO3SLHQ1AQ!/wZ-BuQ!s@%!-L9,Bx!s:&J!sT${!s+$}Q1AQ!/v:-!/v0-!t1&KO3SLL!sI-3Q!uA%!5IQ,!/uw-!/q=%SLN!sF-!/um,!sF+!5Id,C9Q!ud%PQC?O2SLQO2SLRO2SLSO2SLTO2SLUO2SLVO2SLWO2SLXO2SLYO2SLZO2SL[O2SL\!&n\'LCQ1!&gbA!=$c'!#;Q$SL]!xV'C!/u$'SL^Q<>QLFQL\!t$'E!t$6!x01!t$4_!t$'E!/u''SL`!t$$HQL[!t$'G!t$2!xY%Y!&e'-SL!~P+GO2SLb!/u-0LZQ!/t]$LIQLY!s~,LaQLb!/t],LJQLX!sE4!/t]-LW!&h</W!&rF-OQBzQ!/s8,LV!sR3!&qy+KQB|Q!/r`,LU!sR3f!&qb'CQB~Q!/r0&LLQLT!sR2!&n1;!vB2cfvQC1Q!/qn&LMQLS!sq34O2QL]frQC3Q!/qT&LNQLR!sO3!&m1:!tB0fnQC5Q!/q:&LOQLQ!sn3!&lr:!sn1jQC7Q!/px&!{v$!sn3>O2QL_fiQC9Q!/p^<W!&s5-=QC;Q!/p-3W!&rm-<QC=Q!/oV8SLd!$0#0lp+05X!#48+fFO3!/lN$!$>n$!0KH$!<&'$!/oA?!s+$!&iC~!&iC`L!/ns%!s+$!&iCC!&J>&!&Iy$O2SLf!#GI,!&g9-p!&g3'i361sn200113601021112{1112[i372s!t1%7i382A2!s]$8!s]%91l!s]239!s'$!sW':1A!sV$:f!/a4%!|7$4o!$j:'1O!/o?$bK!u-&0O!$V#&!7c0+E!sB9g04c2SLg!sD9!sb2!7dI'!7c5%!s]+!s?3!7`h$!/q9-!sD%2!sD$CdQ!/pU$CgQChQCjf0QCk!&ja8Cs!&jL%!/c_-!ss%!-QS$Lh!/bq/!sE2!vM+!s?$!sI+!7>M-!sX2O3SLi!/d30!sD%!%^i$LjQ!/d35!sH%!-RW$Lk!tC,<!tC+!sB&lQ1!%&[$!/d33!sW%>!/d33Lm!/?j$Ln!/d32!sX%!%_s$LoQ!/Z%-!tP,=!tP+!sO&p!$&8M!/Y~iQ!$D_:!$eZ4!$eD'!/Yx$SLq!$HD1!&1d?8!s<:;NO4!61N-!,HUN>6!-8+-!sl1O!3G7E!/X4f!4a^^!/W@9:!4X//!s|Q;XQDK!-6TE!%7BC5!4\n[_Q;V!u6]h!/Wu^;k!2x?_r!,Jk0!/Tj8!$P0q!$OvB!$ORMEf0f5O2SLrQ;w!33I+8xQ!33<$!2t5+8]Q!,/o$AO2SLsQ!,I;$CO2SLtQ!,IK%\fGO2SLuQ>!-7}A!s+J!$Q&T!$PpA!$kd1!/Sj?!$kWF!#7;$O!&ej%!/S^HO!$;O$!&-{~!&-{%!&f%Y!&t5;D1f1QD@Q!/lk~!/lkh?FQ!/l3'!sB6!#:>+!,{_A!/jAD!#8^O!/`Q$!$wg~!$wgo!/`F$!,;T1Fp!~Y&!%4c%?Z!3#='\!$w_&?ZfJO2Q>|!~dh!~j[!$w\P!/_w1!/_e{!/_cN!$w\~!$w\,!y5$!&r3|!/_U2!/]?'!/YZ8!/YH-DO4SLvQ!&gt1!7$4%4cNSLwQ:D!/Yp$LxQDbO3SLyO3SLzO3SL{O3SL|Q!/JO1L{Q!/Fb-LvQLzf7Q1EQDp!/697LvO4eSL}!/FZ/LyQ!/72-!tL$!/72$E0Q!/GE6LxO4eQ!/3sFL|O3O4SL~eQL~!&;|%!/3c=Lx!v?3LvQ!6/b%M0O3SM1!s2%2!/3|5M2O4SM3eQM3Q!-}/-F6Q!-oJ-!-i:-!-c&-!-\u~!-\uZ!#5%>K;!&UvL!#J~6!&Ui7!/|@'M4!,@kd!%JUD!#J]D!%JUf!#Ie,!%HN&O8O8SM5!#:`~!#:`q;wQ1E!7v;+!,^0$8x!-X'3LsQ!#FD$LuQ!4H7$Ef;!%H@&!3Qe`SM6!#:b~!#:b/!%H:D!#:b$!%H:T!#;8$!,@$:!%H89KSM!/XF~!/XF,!s+$!-W,/!-C/~!-C/`!zn?!#FH4FR!%gJ+!sB4b!sB/!%gcW!#4>,K4!&#w~!&#w~!&#w3!%>i+!%ca&4f;!-OR$Q;{Q!-bS&SM8!}xD!%54~!%545!%bz~!%bz<!%bxU!}A%!~7~!~75!-BE$!-;c-!-5#-!--a-!,hF-!,ZD~!,ZD`!{-B!~K5!3Er+M9QFF!%K5-!-tHe!3Yq~!3YqN!,Y&,!-pv/M:!#4N~!#4N~!#4N<!-pf-5!5LB$O3Q!-o{CM;!#4N~!#4NK!,Xf~O!,X\0!,XZROOSM!'FQ~!'FQ/!#4Q%!,QF?!,Fh&!,DT%!,@x$!+~/H!$r0-G\!$5C$SM=Q!+}93!+z/<GjQM2Q!+rE9!#Oi$>!$k-:!t8%!+r%/M>!$jj8GsQ!'gMOI0e!#|m9Q!'dr:!'d]&LhQLiQ!#we'LkQ!#w3'Lm!#w-+O3f1QLoQ!'UR-Q!#v3~!#v3'!#7o,!'e>88f1Q;!wA$?!%t=C!'U/e!'TZvp!'TZ&M!-o=C!'JtE!5OJD!#sf+8t!#pn_!'KA0!'Tl$I?Q8\Q!8FP&Q!'TDe!'T>+!#aq5!'T47!8-3~!8-3,!{r,!#m1jI8f1Q!'_:~!'_:-!#<aP!#lm4K:!#Mg0DB!#MT+SMA!%~hP!'_Z~!'_Z+!8Q,+MB!su`8E!'`Q/!u3D!-J+~!-J++!0u0D!&$S~!&$So!0T7-!#4S1!#4a_!&$Q~!&$QA!'cc+8O2Q1Ef9!0xM&!&I+%l!0xM%!&I+%I7!&Hn+!#s+&4!#s+'!&$f&Q?7!#s+$!%&;$|f>f?O!0TL_!#7EQ!#sD~!#sD4!#s:P!#9#+!#sD0L!0T,Q!#8W$!#sH~!#sH~!#sH&!'f@<IFQ!'^y-!'\V'!'\F7!#sP4LxQINO3SMCO3SMDO3SMEO3SMFQ!'Q:1MEQ!'N0-LvQMDf8Q1EQIY!'0@7!#s:$MG!'N$/MC!'N$]IZQI[Q!'Jp8I^QI`Q!'Hq~!'Hqt!4_L'>\!&<d$M!&Z<;sQM!&Z<?!&=#~!&=#+!&<]D!%}jB!'wT/MI!su+!'Au~!'Auy!&:6$!#pb'>m!8EL&MJ!%}4$4O2SMKQ!'@/~!'@/C!'?u1!'?c{NfO!'?c~!'?cmIveQ!'>E/Lx!'>E'IxQ!'[w6!$$F$!'=DFMFO3O4SMLeQML!$$F%!'=4-M1O3SMM!'=45MMO4SMNeQMNQ!'1t-JvQ!'#d-!&{K-!&w2-!&rq~!&rqT!|E@c!#4c'!#~kD!%m<,!#|d~!#|dv!&V#'MOQ!#{G~!#{G-Q!#yd~!#yd-!&qw-!&bC-!&R_~!&R_v!#y[-!s/%;!&R_%MP!#<y:2Q!sB-!#<y~!#<ya!#<L,!&O\~!&O\~QMJQMKQ!&N<~!&N<~!&N<OOfP!&N<~!&N<_!&I{-!&Eb-!&26-!&$s~!&$sZ!yw?!~b+!4@4'M9!#^C-Q!#ySO!#:G-!#wL~!#wL~!#wL1J|Q!#vd~!#vd@Q!#tj~!#tj-O4Q!%{p?!%t]&!%tR%!%t@$!%geH9DQ!3M-%MR!%gW4!%dg<KjQMM!%`a:!#DV$S!#tY;!t8$!%`E/MS!#tY8KqQ!$rcO!$rQE!$rL8p!$qm%;2B!1b/$;!#t2$!$p:&!$ot3!'zg&!1b&&!1aW+!s>03SMTQ3CQMT!$r2'!sK-!1a|'MU!sK$UO1Q!1`x,!sK%!1`x'MV!$p|@!#vk7Ln!#vY$!#vI~!#vIB!+@`D!+LoC!9CK,!#?\CM!#UW_5Cg04d@SMW!tA6D9!#@1W!#tw08vQ8xQLg!'o-%MXQ!8}@-!'o-%MYQ8^QD<Q8zQ?!/bAP!#u;@!#ch+!#cD'!#u;8SMZ!uK$!#bu~!#bu1!#~2~!#~2L!$OY&!s63!87JC2!$sy,!87J1O4SM[!{lC!/TXD!$O{E!#}XC!$r@O!$oP-!{[`;5Q99!/T|%8y!1Y#^!#}B<!1X^~!1X^=!z~,!$kIp2!$~3~!$~3Q!#}87Lq!#Pr3!#PpM!9:iD!#|3D!#8:D!+/1~!+/1p!#{a~!#{a7!$zd:!#T0~!#T0;!zIP8v!++5$7O2Q>!&|c,!+'z$IoQ!+'f$Iq!$n[~!$n[k!$zMD!$nHY!#=x/E!$zYL!#5X$!#>6~!#>62!$3W~!$3W_DD!#_l;>3Q?D!$yOb!+lhE!1cQL2!sHC!+},BMW!4nE,M\!su+!1\C~!1\Cw!%-g$Lgf8f7O2SM]Q!1Zq~!1Zq=!$yf~!$yf&E!#I4-!1ZM~!1ZM~!1ZMU!$yhP!$yW79DQ!$yR,M^!s@0:J!s@$!+b^'M_QDaO3SM`O3SM!s0$bO3SMcO3SMd!$yv2Mc!$yv2MbQ!$yT1Ma!1A0]DqQDrQ!1=x8DvQDxQ!1;g~!1;g7!s%;!}a?1|Q;J!$iBM!#Cy,;u!#cL~!#cL~!#cL0!%<B$!/So'!2#Z%Me!$iU2;f4!0:%%MfQD<!'N>8!+E;Z!s+5SMg!#5~c!$j?q!+/G'JO!89@%!1>O%!s;+!$ie$!1V;0!$jNPV!s]&!1?8+5p!<R`&Ip!<><&U!}#$p!$+m&!4wt$p+05<!09d~!09d4!s+$!$+h+D|eQD}!1<|,M^QM`!~e~!#YKD!$XGD!$M0BMW!$L9L!$WJ~!$WJ8m!#MN[BSMh!vY0Lg!%]d$!#Xy/1Bf5f6O!1GlYSMif0Q!9uO;fE!9uC1!#Y&~!#Y&,Q1BQDpQE0!%5X4M!1D}0M_!1EY-Dp!1EY7M_O4eQE!8?F/!%66:Md!$4n$jeQMj!%66;M_!s/'^Q!%5u$k!#p5$l!%5u6lO4SMmeQMm!%5u~!%5u|!}t>!#c<~!#c<X!08nl99Q!08RQ!$%F'!$&0+!$nv+K!08R~!08R6Q!0_64!0\5~!0\5h!'1z,!0[>E!#R2+>k!#Ct}!'{e~!'{e1;wQ!0Vd'!0VQ9F!73/$O!0VF$O2Q!0U{ZSMn!{?@!'&y}!#CI/R!0U~~!0U~mSMo!yg$!%-p~!%-p4!%9u~!%9u~!%9u'>2QK1!%9u<!sB-!%9uW!#}ha!#]o$!#}c4!'wf~!'wf~!'wf4;wQM]Q!'v0~!'v0~!'v0`!'fR2!'v0H!xR$!%:6~!%:69<!0UU~!0UU;!~Di=|!%9R+!$?+-p!~%p!#wWD!%9Wg!/9B+!+'X,Mq!~n~!~n~!~n7!#\+&MfQ!%F?<SMr!#34~!#34j!#>Wb!$KL+!#>X5!#>SBOSM!&5#$!#35~!#354!%F9?<!0Mt~!0MtsFRQKB!%pv:b!sB/!#>]5!0KtE!#>]`8N!#>]8FfO8SMt!#uL~!#uLq8YQLgf7f6O2Q!'h^~!'h^~!'h^?!#>&2?p!'h^~!'h^K!s+$!0Eq~!0Eq~!0Eq<!|e,!'hj~!'hj~!'hj;;w!'hj~!'hj~!'hjT!s+$!#[s&!0A[0!0>Z~!0>Z~!0>Z7!#[p+!'fl~!'fl~!'fl%;w!'fl~!'fl~!'flH!s+$!#@u&!%_X~!%_X~!%_X'>2!#M+,!$e$Q!$6pD!$6C,M:!#WU~!#WU~!#WU8!2kg-!$$q'6f<!7@?%!+OGCMu!#X=~!#X=Q!%]{~!%]{1I!%]}T!#X=~!#X=6!%]z}!/\b%Mv!%]oN@zQ!/XE~!/XE@!/X=kDQ!/WEOMwQ!'M0&GfQGgQ!/U#0GiO9SMxQMl!$kM7!s@$O4SMy!$kM;v!%a$4y!'LlG!/P^$MxO1SMz!'Ll>MzO!'Ll'M{Q!/PGBMx!'9&+!/PG:!tD%|!'/u&!/PG,!s@%}!'J|7O!4tO3GtQ!u20M{!/LwC!tm/!/Lw7!te-!/Lw%!t]:Q!/Kx0Gv!tZ4!/H<B!tZ-!/Gz8!tZ-!/Gz%!tZ4!tL'yQMz!'KW,M{Q!/D;B!v$/!/D;7!tL-!/D;%!tL2Q!/C<&G}QMz!'GH,M{Q!/?X?H0!tL/!/<$8!tL,!/<$&!tL3!t:+!/;r?H3!u`0!/8M7!t:-!/8M%!t:0Q!/7N&M{Q!/77?H6!uN0!/3P7!t:-!/3P%!t:1!sx/HQH8!u40!/0'7!sx-!/0'%!sx-Q!//+2H:!sx/!/'_5H;!sx/!%B]$!sx1?QH=!-u?%HDQ!-x>'!-w&&HIQHJQ!-rq'!-rg'!-o?$Mw!'&&+HPQHQQHRO6QHSQ!-X|~!-X||!tl$!%pRc3CQMVO1!-VKA!#@G$:!%p:%!%piC!sU%!%pi,!$qM~!$qMB!$?$D!$grD!%evbCQMW!%O=-!+vMC!%pvSI4Q!:zp%N0!t'C!2a@f!-Ft-tO8SN1O!$g%\!${$39UQMXQ!$zd-!%py&SN!,&xJ!$717Q!$z5~!$z5~!$z5?!{c>!$<oC!$<M,!:1NP!tC,!:1K';5!7Y<&!:1><!-TT$!$w#6!-TT~!-TT/!wb,!$vqj!$E5%0!#5P1!$w'~!$w'e!7?5/!&c+,!%u5/!%$4/!s+$;Q!-ev/!&R-,5Q;NO!:9WF9!-$q'!z]C5E!#6x`?!3G+0!#86c!#7aD!#6~E!$y&~!$y&'5!8R-{!9~f&25!3MS'!3Nk~!3Nk+8!t>-!&vN\DN!3N3~4rQ!3OC,!1Be-!%x9>!${z~!${zf1B!@;+%I?Q8Z!,B4+Lg!-jl+>|QI@!%x/'8z!+-Z$f9!#Jz$!s3%?!6lh$!s7$B!s7&SN3!%xG&N3!6ld0?!6ld&{Q1|f=f>!%xKu!#{ay!$}-D!$||P!%<$8!$qtN!&lY~!&lY8!-iu~!-iuI!&;O,!#9y04Q!;8z$!#9wB!&;^~!&;^]I4!83x%!t$D!-i7C!$Xk,!#I<_!#4C$!-i73!&;@'CuQ!3}D$!#I9_!}Q%!%<y?!$z|1O!-hU~!-hU~!-hUH!um%!-hU$N4eQN!/69$!%O#&!-hU2!s<,1CO2SN5!-hU-!sC%!-hU~!-hUI!#K~D!%g#D!$aoq!-hP&!#R<aIE!%Ea1!-hIF!{u=!-hO+!{o%!-`L/!-hO,p+03T!$kf~!$kf-O!;1S5N5O3!-hN@!-gF$!-f|,!#\d'!-f|D!&1IP!%'1-!-fi%!%'1-N6!#o<'3SN7O3SN8O3SN9O3SN:O3SN;!&1r2N:!&1r2N9Q!&1P1N8!&1P~!&1P~!&1PJ!#DvE!%'6Q!,,L:MO6SN!#<D+!%'R~!%'R~!%'R2MOQ!%%m~!%%mX!&/95!$Mj$!&/C9!$MjLKO1fE!-G{/Fp!&/C&Np!&/H/!$$i2!%%^~!%%^C!&/H3M^QN!8?i~!#`t$MhQMi!#8>?F!#8>~!#8><Q1BQIYQIx!&284!$|~-ILQ!#6Y+!-IL/Y!-IL9N6O4eQIy!$}08!&2x0N;O3O4SN=eQN=!&2x2N6QMkO3SN>!&2x5N>O4SN?eQN?!&2x~!&2x~!&2xH!&'Y=!#a6-!-c%/!&3ID!&'3OM5O!&&C~!&&Cx!-ZK-8Z!9+c&!&&S~!&&Se!$9,+!'0UZE!'0WN!#V[~!#V[,O!-$g6!,~`~!,~`h>^Q>`!,'E-d!#A0Y92O6SN!%9]+!%$f~!%$f~!%$f2MOQ!%#T~!%#T@Q!$}O~!$}O-!&2Q%!,x}~!,x}xK!&=<6!%kQ'!%\xB!#I^D!,PxF!&hm'N!7GcC!#J9,!,u~~!,u~~!,u~<6O3SNBQJ|!$}J~!$}JGQK!9g'~!9g'3!&Ft~!&FtN!wtH!$zwO!zn-!$y<~!$y<~!$y<2MOQ!$xm~!$xm@Q!$vs~!$vs-!&CJF<!,b-~!,b-n!#7x,>\!#7x,!$vr1D!sM,Fc!#8G@!$v}D!#7rOMt!#J[~!#J[s!#7W$8f5O3!{u$!$]L,1AQ1Ef<f6!8;%/?MQ?NQ?OQ?P!8:O~!8:OR!$wk~!$wkRE!$wmS!}~%!#XR~!#XR$!#:$~!#:$@!#73D!$waO!}#-!$wa~!$wa~!$wa;MO!,aM~!,aM~!,aMVQ!,aJ4!,_C~!,_C~!,_C0!#R_,!$wU~!$wU~!$wU%MO!,_C~!,_C~!,_CJQ!&]K~!&]K~!&]K%!#AV+1Q?!,|?@G!#REe!&0?K!{j-!$x'~!$x'~!$x'4!#R6$!$wC~!$wC~!$wC`E!'VBV!#u]~!#u],!&`S~DQ!,I+%NC!&`SN!,F<~!,F<D!,E1&!$w=d!sJ&!,F<XD!,F<^NDQ!,F<CNEQN>!$x27!s@$O4SNF!$x2:!x>%!&dY/NF!,ExMNEO1SNG!$x2>NG!$x2+NH!,ExCNE!$vC>!,Ex$!tD%I!$m_&!,Ex,!s@%J!$x2IAeQ!u20NHQ!,EgB!tm/!,Eg7!te-!,Eg%!t]:!t[0!,EE,!#4S$!,EEB!u-4!,E7A!u-/!,E77!u--!,E7%!u-4!tL'mQNG!$x^,NHQ!,E%B!tL/!,E%7!tL-!,E%%!tL2!vL1!,D_+!vL%!,D_9KwQNG!$y2,NHQ!,AF?Ky!tx0!,>;7!tx,!,>;&!tx4!t:+!,=|A!t:/!,=|7!v4-!,=|%!t:0!v21!,=Z+!$,C+!,=Z5NHQ!,=CB!tf/!,=C7!tf-!,=C%!tf2!,=C2!sx/!,=C7!sx-!,=C%!sx-!u^1!,<y+!u^%!,<yAK~!tL/!,9n5L0!tL-!,6c&!tL/!,4z-L3Q!,3t1!,3;,!t^%!,3;7!,2q,!sL%!,2q&!,/3:ND!,/32L9O6Q!,-r:ND!,-r2L;O6Q!,-Y:ND!,-Y/!ta%!,-Y$NK!,-Y+NK!,-Y0NK!,-Y4!,'N$ND!,'NI!,$C$ND!$}?+CY!,$4+CY!,$40CY!,$44!+}%$ND!+}%/!u8%!+}%$NL!+}%+NL!+}%0NL!+}%$!+|V$!+|'1LKO3SNMQ!+{t5!s@$!+zO,Bx!s:&OQLXO2SNPO2SNQO2SNRO2SNSO2Q!+xi'NSQ!+ws$NMQN!+sE&LKQLc!+wQ&KO2SNT!+wQ0NQ!+wQ%NNQNP!s\0NT!+wQ,!tQ$!sE4!+wQ$!+qO9!vL%!+qO~!+qO~!+qOD!tl$!+qLK!v+%!+qL&!&}va<2B!+q>$<f0O1i3=1g!+q>7=!sW'>1B!sV$>!t&6!+qi1?2K4!sR$?i3@2K!tb%@!u}+0!vK9i3A2K!tb%A!sREB2K!'$-$B!sR?2!sR$C3C92!tk$C!$OQ1Q1V!=lU%!$fh$YQ!,?%/4!?68%4!?68%NU!#?x,!=Yg$!?687!=nS$!s`$!?685!sl1k!sl1l!s[$Q7V!$Pw>ei3D3P25!uw$Di3E3P18!s3$E!vXEF3P2!w,%F!zX7!sS1G2P9!sR$G!sREH3P2!xf%H!sSEI2P!x-%I!|SCi3J3P!:Bp$3J!t#EK2P!v%%K!sREL3P1!z\%L!sSEM3P!#XC$3M!sSEN2P!w&%N!sR?!z]%O6Fdistb!sV$Oi3P5Flen!s5%P!v<EQ6Fcodes!sV$Q!sVER5Fwork!sU$R!sUES5Fnext!sU$S!sUET4Ffl!zW%T!sTEU5Fsane!sU$U!sUEV3Fin!sS$V!sSEW4Fbad!sT$W!sTEX5Fjta!w;%X!sUEY7Fm162!{V&Y!sWEZ6Fnlen!wl%Z!sVE[!xs$!sU%[!sUE\6Fflush!sV$\!sVE]3Fsv!sS$]!sS?!z_%^3Cd!xo%^i3_3C!vt&_!{A+!#3r;`3Cto!sS$`!{n?!sS%a3Cti!sS$a!sSEb5Cou!|B&b!sUEc4Ci!|a&c!sTEd4Cna!u-%d!sTEe4Cao!s4$3e!sTEf4Cn!sT&f!sTEg4Cna!v3%g!sTEh4Cai!t&%h!sTEi4Cn!sT&i!sTEj3Col!sS$j!sSEk3Ci!sS%k!sS?!yu%l7Rhold64pB213li3m5!s7$!sf$mi3n5Rbit!{q%n!z2Eo5Routp!sU$o!sUEp4!sU$B013p!uOEq3R!#40%q!sSEr3Rp!u|%r!sSEs4Rl!,^A$3s!sTEt4Rpt!sT%t!sTEu3Rn!~y%u!sSEv4Rhv!t%%v!sTEw4Rnx!sT%w!xYEx3G!#@D%xi3y3G!#@D%y!wmEz3G!#@D%z!tcE{2G!#@D${!sRE|3G!#7l%|!u6E}2G!sR%}i3~2G!#>z$~!u4D402G1pB0140!sR'!#7A;413G!#@|$41!u4D422G!va$42!sRE33G!#@|$43!sSE43G!#@|$44!sSE52G!wb$45!vaD464MretpB2146i476Mmap_W!s6$7i48!s6%P!s6$8i49!s6%S!s6$9i4:!s6%Z!s6$:i4;!s6%f!s6$;i4<6Mleftc!s6$<i4=5Mou!s5&=i4>3Mfr!s3$>i4?3Mzs!s3$?i4@4M!~e$214@i4A4Minp!s4$Ai4B4Mwin!s4$Bi4C6M!#BN%214Ci4D5M!#B-$214Di4E5M!#=O$214Ei4F3M!60o$4Fi4G4Mrod!s4$Gi4H3CSb!s3$Hi4I5Csp47!s5$Ii4J3CP!v3%Ji4K3CI!s3%Ki4L3CI!v=%Li4M3CS!s@%Mi4N3CS!s@%Ni4O3CSI!s3$Oi4P3CZ!sM%Pi4Q3CZO!s3$Qi4R3CZ!sM%Ri4S3CZ!w0%Si4T3Cf!sZ%Ti4U3Cf!t%%Ui4V3Cf!sZ%Vi4W3Cf!sZ%Wi4X3Cf!wa%Xi4Y3Co!sg%Yi4Z3Co!sg%Zi4[3Co!sg%[i4\3Co!sg%\i4]3Co!sg%]i4^7Cnofas!w\%^i4_6Chook!vz%_i4`5CTOT!yp$4`i4a6C!#A:%214ai4b3CWB!s3$bi4c3CP!sP%ci4d3CI!s3%di4e2C!tN%ei4f3CZ!tu%fi4g3Cs!xr%gi4h4C!zu'hi4i2CI!{W$ii4j2R!s2%ji4k2HV!s2$ki4l2HF!s2$l!~~Em3HRC!sS$mi4n2HM!s2$ni4o2HL!s2$oi4p1!s=%!6yP$!<oG$@i4q1c!s=$qpB0136o").
Qed.

  (* [comment removed for export] *)
  Definition copy_r1 (r : iregs) (k : Z) : iregs :=
    mkIR (ir_next r + k) (ir_have r - k) (ir_put r + k) (ir_left r) (ir_hold r) (ir_bits r) (ir_in r) (ir_out r) (ir_ret r).

  (* [comment removed for export] *)
  Lemma copy_call : forall s c r R1 M1 k,
    LMEM v (mkW s c r) M1 -> MREG r k R1 -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    0 < k -> k <= ir_have r -> k <= ir_left r ->
    let M2 := wbytes M1 (zw (cv_P0 v + ir_put r)) (cbytes (arr_get (ic_input c)) (ir_next r) (Z.to_nat k)) in
    exists R2,
      msteps s6u_segs (mkst R1 (Z_to_bv 64 A6U_MEMCPY) M1 s6u_rom) (mkst R2 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x72c))) M2 s6u_rom)
      /\ (forall rg, reg_in rg memcpy_clob = false -> getr R2 rg = getr R1 rg)
      /\ LMEM v (mkW s (copy_c c r k) (copy_r1 r k)) M2.
  Proof.
    intros s c r R1 M1 k HM1 HJ RI CI Hk Hkh Hkl. cbv zeta.
    destruct HJ as (G10 & G11 & G12 & G1 & _).
    open_ictx C. open_lmem HM1. open_rinv RI. open_cinv CI. unfold mapped in *.
    assert (HNI : 0 < cv_NI v) by (clear - Hk Hkh Rnx0 Rnh; lia). assert (HNO : 0 < cv_NO v) by (clear - Hk Hkl Rpt0 Rpl; lia).
    assert (Hn : Z.of_nat (Z.to_nat k) = k) by (apply Z2Nat.id; lia).
    pose proof (cells_rdn_bytes s6u_segs M1 (cv_I0 v) (cv_NI v) (arr_get (ic_input c)) (ir_next r) (Z.to_nat k) Minp
                  ltac:(lia) ltac:(rewrite Hn; clear - Hkh Rnh; lia) ltac:(lia) ltac:(lia)) as Hsrc.
    destruct (MEMCPY _ R1 (cv_P0 v + ir_put r) (cv_I0 v + ir_next r) (Z.to_nat k) _ (zw (addr! (AddrU.f_inflate + 0x72c))) Hsrc
               ltac:(clear - CP0 Rpt0; lia) ltac:(rewrite Hn; clear - CP0 Rpt0 Rpl Hkl; lia) ltac:(clear - CI0 Rnx0; lia) ltac:(rewrite Hn; clear - CI0 Rnx0 Rnh Hkh; lia))
      as (R2 & Hms & _ & Hfr).
    - rewrite Hn. unfold sep in CIP. clear - CIP Hkh Hkl Rnx0 Rnh Rpt0 Rpl CI0 CP0 Hk. lia.
    - rewrite Hn. intros x Hx. apply Mmap_P. clear - Hx Hkl Rpt0 Rpl Hk. lia.
    - apply ret_ok_lit; [lia | reflexivity].
    - exact G1.
    - exact G10.
    - exact G11.
    - change (reg_get R1 12) with (getr R1 12). rewrite G12. f_equal. lia.
    - exists R2. split; [change (Z_to_bv 64 A6U_MEMCPY) with (zw A6U_MEMCPY); exact Hms|]. split; [exact Hfr|].
      unfold copy_c. rewrite <- Hn at 1.
      apply (LMEM_blit_out v C s c r (copy_r1 r k) (Z.to_nat k) M1 HM1); rewrite ?Hn; try lia; first [exact Col | exact Cinb | cbn; lia | reflexivity].
  Qed.

  (* [comment removed for export] *)
  Definition post_pins : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (23, EVar 36%nat); (9, EAdd (EVar 37%nat) (EVar 38%nat)); (25, EVar 40%nat); (19, EVar 41%nat);
     (26, EAdd (EVar 43%nat) (EVar 44%nat)); (20, EVar 45%nat); (27, EVar 45%nat)].

  Lemma copy_r_small : forall r k, 0 <= k <= ir_have r -> k <= ir_left r -> ir_have r < 2 ^ 32 -> ir_left r < 2 ^ 32 ->
    copy_r r k = mkIR (ir_next r + k) (ir_have r - k) (ir_put r + k) (ir_left r - k) (ir_hold r) (ir_bits r) (ir_in r) (ir_out r) (ir_ret r).
  Proof.
    intros r k Hk Hkl Hh Hl. unfold copy_r. destruct r; cbn in *. rewrite !wrap32_id by lia. reflexivity.
  Qed.
  Lemma copy_s_small : forall s k, 0 <= k <= is_length s -> is_length s < 2 ^ 32 -> copy_s s k = iset_length s (is_length s - k).
  Proof. intros s k Hk HL. unfold copy_s. rewrite wrap32_id by lia. reflexivity. Qed.

  (* [comment removed for export] *)
  Lemma copy_post : forall s c r R2 M k,
    is_mode s = COPY -> 0 < k -> k <= ir_have r -> k <= ir_left r -> k <= is_length s <= 65535 ->
    LMEM v (mkW s c (copy_r1 r k)) M ->
    RINV (cv_NI v) (cv_NO v) r ->
    getr R2 20 = zw k -> getr R2 27 = zw k ->
    getr R2 2 = zw (cv_sp v - 256) -> getr R2 8 = zw (cv_S v) -> getr R2 18 = zw (cv_ZP v) -> getr R2 23 = zw (ir_have r) -> getr R2 9 = zw (cv_P0 v + ir_put r) ->
    getr R2 25 = zw (ir_hold r) -> getr R2 19 = zw (ir_bits r) -> getr R2 26 = zw (cv_I0 v + ir_next r) ->
    getr R2 3 = getr (cv_R0 v) 3 -> getr R2 4 = getr (cv_R0 v) 4 ->
    let M3 := wbytes (wbytes M (zw (cv_sp v - 256 + 112)) (Z_to_le_bytes 8 (ir_left r - k))) (zw (cv_S v + 108)) (Z_to_le_bytes 4 (is_length s - k)) in
    exists R',
      msteps s6u_segs (mkst R2 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x72c))) M s6u_rom) (mkst R' (Z_to_bv 64 (arm6_pc (is_mode (copy_s s k)))) M3 s6u_rom)
      /\ LFIX v R' /\ LVARS v (mkW s c (copy_r r k)) R' /\ getr R' 27 = zw (-3)
      /\ LMEM v (mkW (copy_s s k) c (copy_r r k)) M3.
  Proof.
    intros s c r R2 M k Hmode Hk Hkh Hkl HkL HM RI G19 G26 G2 G27 G8 G24 G9 G22 G18 G25 G3 G4. cbv zeta.
    open_ictx C. open_lmem HM. open_frame Mfr. open_rinv RI. unfold mapped in *.
    assert (Hh32 : ir_have r < 2 ^ 32) by (clear - Rnh Rnx0 CI0; lia). assert (Hl32 : ir_left r < 2 ^ 32) by (clear - Rpl Rpt0 CP0; lia).
    rewrite (copy_r_small r k) in * by lia. rewrite (copy_s_small s k) by lia.
    cbn [copy_r1 ir_put ir_out ir_left ir_next ir_have ir_hold ir_bits ir_in ir_ret] in *.
    pose proof (is6_length_h _ _ _ _ Msc) as C92. pose proof (is6_mode_h _ _ _ _ Msc) as C8. rewrite Hmode in C8.
    arm_symexP (@nil (Z * expr)) ilS 30%nat [true; true; true; true; true; true]
      [RVal (ELit 16209); RVal (EVar 46%nat); RVal (EVar 39%nat); RVal (EVar 35%nat)]
      post_pins [(45%nat, 65536); (46%nat, 65536)] v r
      [k; is_length s] NoVals F0
      (mkst R2 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x72c))) M s6u_rom) R1 HR1 Hfr1 Hms1.
    all: try arm_side.
    all: match goal with |- ?G => idtac "LEFTQ1" G end.
    rewrite ?le4_szwrap in Hms1. rewrite (szwrap32_small (ir_left r - k)) in Hms1 by (clear - Hkl Hk Rpl Rpt0 CP0; lia).
    set (M2 := wbytes M (zw (cv_sp v - 256 + 112)) (Z_to_le_bytes 8 (ir_left r - k))) in *.
    set (M3 := wbytes M2 (zw (cv_S v + 108)) (Z_to_le_bytes 4 (is_length s - k))) in *.
    assert (Hput : 0 <= ir_put r + k <= cv_NO v) by (clear - Rpt0 Rpl Rlf0 Hkl Hk; lia).
    set (r3 := mkIR (ir_next r + k) (ir_have r - k) (ir_put r + k) (ir_left r - k) (ir_hold r) (ir_bits r) (ir_in r) (ir_out r) (ir_ret r)) in *.
    assert (HM2 : LMEM v (mkW s c r3) M2).
    { subst M2. apply (LMEM_store_leftc v C s c _ r3 M HM); cbn [ir_put ir_left ir_out r3]; [exact Hput | reflexivity | clear - Hkl Hl32 Hk; lia | reflexivity]. }
    assert (HM3 : LMEM v (mkW (iset_length s (is_length s - k)) c r3) M3).
    { apply (LMEM_store_scalar v C s c _ _ M2 108 _ HM2); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6_upd_length_h M2 (cv_S v) _ s _ (lm_sc _ _ _ HM2)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    arm_disp C HM3 Hfr1 R' Hms2 G26' Hfr2. subst r3.
    exists R'. split.
    { eapply msteps_trans; [| exact Hms2]. subst M3 M2. by_run Hms1. }
    split; [| split; [| split; [exact G26' | exact HM3]]].
    - lfix_close2 Hfr2 Hfr1 HR1.
    - unfold LVARS; cbn [w_r ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next].
      symex_reg HR1 (23%bv : reg) as Q24. symex_reg HR1 (9%bv : reg) as Q9. symex_reg HR1 (26%bv : reg) as Q25.
      regs_via2 Hfr2 Hfr1.
      + rewrite Q24. rewrite ?szwrap32_small by (clear - Hkh Hk Rnh Rnx0 CI0 Rhv0; lia). f_equal; lia.
      + rewrite Q9. f_equal; lia.
      + rewrite Q25. f_equal; lia.
  Qed.

  (* [comment removed for export] *)
  Lemma copy_core : forall s c r R M,
    is_mode s = COPY -> 0 <= is_length s <= 65535 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> CREG (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x6e0))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r) M (arm_COPY (mkW s c r)) R' M' pc'.
  Proof.
    intros s c r R M Hmode HL HM HRC HX HJ RI CI.
    rewrite arm_COPY_eq.
    destruct (Z.eq_dec (is_length s) 0) as [L0|L0].
    { rewrite (proj2 (Z.eqb_eq _ _) L0). exact (copy_zero s c r R M Hmode L0 HM HRC HX HJ RI CI). }
    rewrite (proj2 (Z.eqb_neq _ _) L0).
    pose proof HJ as (HF & HV).
    destruct (copy_pre s c r R M ltac:(lia) HM HRC HJ RI CI) as (R1 & H1).
    open_ictx C. pose proof RI as RI'. open_rinv RI'. pose proof CI as CI'. open_cinv CI'. open_lx HX. open_fix HF.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    pose proof (cmin_range s r Rhv0 Rlf0 ltac:(lia)) as (K1 & K2 & K3 & K4).
    destruct (Z.eqb_spec (cmin s r) 0) as [Kz|Kz].
    - (* [comment removed for export] *)
      destruct H1 as (Hms1 & HL1). exists R1, M, pc6_leave. split; [exact Hms1|].
      cbn [arm_post]. split; [reflexivity|]. split; [| apply MFRAME_refl].
      split; [exact HM|]. split; [exact HX|]. split; [apply same_blocks_refl | exact HL1].
    - (* [comment removed for export] *)
      destruct H1 as (Hms1 & HJ1). set (k := cmin s r) in *.
      destruct (copy_call s c r R1 M k HM HJ1 RI CI ltac:(lia) ltac:(lia) ltac:(lia)) as (R2 & Hms2 & Hfr2 & HM2).
      set (M2 := wbytes M (zw (cv_P0 v + ir_put r)) (cbytes (arr_get (ic_input c)) (ir_next r) (Z.to_nat k))) in *.
      assert (Hn : Z.of_nat (Z.to_nat k) = k) by (apply Z2Nat.id; lia).
      destruct HJ1 as (_ & _ & _ & _ & J26 & J19 & J2 & J27 & J8 & J24 & J9 & J22 & J18 & J25 & J3 & J4).
      destruct (copy_post s (copy_c c r k) r R2 M2 k Hmode ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) HM2 RI
                  ltac:(rewrite (Hfr2 (20%bv : reg) eq_refl); exact J19) ltac:(rewrite (Hfr2 (27%bv : reg) eq_refl); exact J26)
                  ltac:(rewrite (Hfr2 (2%bv : reg) eq_refl); exact J2) ltac:(rewrite (Hfr2 (8%bv : reg) eq_refl); exact J27)
                  ltac:(rewrite (Hfr2 (18%bv : reg) eq_refl); exact J8) ltac:(rewrite (Hfr2 (23%bv : reg) eq_refl); exact J24)
                  ltac:(rewrite (Hfr2 (9%bv : reg) eq_refl); exact J9)
                  ltac:(rewrite (Hfr2 (25%bv : reg) eq_refl); exact J22) ltac:(rewrite (Hfr2 (19%bv : reg) eq_refl); exact J18)
                  ltac:(rewrite (Hfr2 (26%bv : reg) eq_refl); exact J25)
                  ltac:(rewrite (Hfr2 (3%bv : reg) eq_refl); exact J3)
                  ltac:(rewrite (Hfr2 (4%bv : reg) eq_refl); exact J4))
        as (R' & Hms3 & HF' & HV' & G26' & HM3).
      set (M3 := wbytes (wbytes M2 (zw (cv_sp v - 256 + 112)) (Z_to_le_bytes 8 (ir_left r - k))) (zw (cv_S v + 108)) (Z_to_le_bytes 4 (is_length s - k))) in *.
      exists R', M3, (arm6_pc (is_mode (copy_s s k))).
      split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
      assert (Ers : copy_r r k = mkIR (ir_next r + k) (ir_have r - k) (ir_put r + k) (ir_left r - k) (ir_hold r) (ir_bits r) (ir_in r) (ir_out r) (ir_ret r))
        by (apply copy_r_small; clear - K1 K2 Rnh Rnx0 CI0 Rpl Rpt0 CP0; lia).
      assert (Ess : copy_s s k = iset_length s (is_length s - k)) by (apply copy_s_small; lia).
      pose proof (icset_outbuf_facts c (arr_blit (ic_outbuf c) (ir_put r) (ic_input c) (ir_next r) k)) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
      cbn [arm_post w_s w_r]. split; [reflexivity|].
      split; [| split].
      + split; [exact HM3|].
        split.
        { subst M3 M2. apply (RETC_other v C); [| clear - CS; lia | clear - CS; cbn; lia | unfold sep in CfS; clear - CfS; cbn; lia].
          apply (RETC_other v C); [| clear - Csp; lia | clear - Csp; cbn; lia | clear; cbn; lia].
          apply (RETC_other v C); [| clear - CP0 Rpt0; lia | rewrite cbytes_length, Hn; clear - CP0 Rpt0 Rpl K2; lia
            | rewrite cbytes_length, Hn; specialize (CfP ltac:(clear - K2 Kz K1 Rpl Rpt0; lia)); unfold sep in CfP; clear - CfP Rpt0 Rpl K1 K2 Kz; lia].
          eapply RETC_regs; [exact HRC | rewrite Ers; reflexivity]. }
        split.
        { rewrite Ess, Ers. unfold copy_c. apply (LX_step0 v s c r _ _ _ HX NH NB); try reflexivity.
          - replace (is_mode (iset_length s _)) with (is_mode s) by (destruct s; reflexivity). exact Xlive.
          - exact Xret.
          - rewrite E11. exact Xmsg.
          - bk_side. }
        split; [exact HF'|]. split; [exact HV'|]. intros _; exact G26'.
      + rewrite Ess. apply same_blocks_length.
      + cbn [w_r]. rewrite Ers. cbn [ir_put]. subst M3 M2.
        apply (MFRAME_store v (ir_put r) (ir_put r + k) (ir_put r + k)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
        apply (MFRAME_store v (ir_put r) (ir_put r + k) (ir_put r + k)); [| lia | clear - Csp; lia | clear - Csp; cbn; lia | left; unfold INF_FRAME, INF_SCRATCH; clear; cbn; lia].
        apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r + k) M M); [apply MFRAME_refl | lia | clear - CP0 Rpt0; lia | rewrite cbytes_length, Hn; clear - CP0 Rpt0 Rpl K2; lia | right; right; right; rewrite cbytes_length, Hn; clear - K1; lia].
  Qed.

End ArmCOPY.

Section ArmCOPY2.
  Hypothesis MEMCPY : memcpy_run6u.

  (* [comment removed for export] *)
  Lemma sinv_copy_length : forall s, sinv s -> (is_mode s = COPY_ \/ is_mode s = COPY) -> 0 <= is_length s <= 65535.
  Proof. intros s HS Hm. destruct HS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _). exact (H Hm). Qed.

  Theorem arm_COPY_sim : arm_stmt COPY.
  Proof.
    intros v w R M C Hmode HE HP. destruct w as [s c r]. cbn [w_s] in Hmode.
    rewrite dispatch_eq. cbn [w_s]. rewrite Hmode. change (arm_for ivar_16 (cv_flush v) COPY) with arm_COPY.
    destruct HE as (HM & HRC & HX & (HF & HV & G26)). open_pinv HP.
    exact (copy_core v C MEMCPY s c r R M Hmode (sinv_copy_length s PS (or_intror Hmode)) HM HRC HX (conj HF HV) RI CI).
  Qed.

  (* [comment removed for export] *)
  Lemma copy__core : forall v s c r R M,
    ictx v -> is_mode s = COPY_ -> 0 <= is_length s <= 65535 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LX v (mkW s c r) -> CREG v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x6d8))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r) M (arm_COPY (mkW (iset_mode s COPY) c r)) R' M' pc'.
  Proof.
    intros v s c r R M C Hmode HL HM HRC HX (HF & HV) RI CI.
    open_ictx C. open_lmem HM. open_retc HRC. open_lx HX. open_fix HF. open_vars HV. open_rinv RI. open_cinv CI.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P27 & P13 & P8 & P11 & P1 & P24 & P9 & P22 & P18 & P25).
    unfold mapped in *.
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    arm_symex ilS 4%nat (@nil bool) (@nil (option expr)) (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals F0
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x6d8))) M s6u_rom) R1 HR1 Hfr1 Hms1.
    all: try arm_side.
    set (M1 := wbytes M (zw (cv_S v + 8)) (Z_to_le_bytes 4 16195)) in *.
    assert (Hput : 0 <= ir_put r <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    assert (HM1 : LMEM v (mkW (iset_mode s COPY) c r) M1).
    { apply (LMEM_store_scalar v C s c r _ M 8 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6_upd_mode_h M (cv_S v) _ s COPY Msc); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    assert (HRC1 : RETC v (mkW (iset_mode s COPY) c r) M1) by (subst M1; retc_tower C HRC).
    assert (HX1 : LX v (mkW (iset_mode s COPY) c r)).
    { apply (LX_step0 v s c r _ c r HX NH NB); try reflexivity; [live_mode_tac | exact Xret | exact Xmsg | bk_side]. }
    assert (HJ1 : CREG v (mkW (iset_mode s COPY) c r) R1).
    { split; [apply (LFIX_frame v R R1 _ HF Hfr1); reflexivity|]. unfold LVARS; cbn [w_r]. regs_via Hfr1. }
    destruct (copy_core v C MEMCPY (iset_mode s COPY) c r R1 M1 ltac:(destruct s; reflexivity)
                ltac:(replace (is_length (iset_mode s COPY)) with (is_length s) by (destruct s; reflexivity); exact HL)
                HM1 HRC1 HX1 HJ1 RI CI) as (R' & M' & pc' & Hms2 & HPOST).
    exists R', M', pc'. split; [eapply msteps_trans; [| exact Hms2]; subst M1; by_run Hms1|].
    apply (arm_post_chain v (mkW s c r) (mkW (iset_mode s COPY) c r) M M1); [apply same_blocks_mode | | exact HPOST].
    cbn [w_r]. subst M1.
    apply (MFRAME_store v (ir_put r) (ir_put r) (ir_put r) M M); [apply MFRAME_refl | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
  Qed.

  (* [comment removed for export] *)
  Theorem arm_COPY__sim : arm_stmt COPY_.
  Proof.
    intros v w R M C Hmode HE HP. destruct w as [s c r]. cbn [w_s] in Hmode.
    rewrite dispatch_eq. cbn [w_s]. rewrite Hmode. change (arm_for ivar_16 (cv_flush v) COPY_) with arm_COPY_.
    unfold arm_COPY_. rewrite abind_run, set_mode_eq.
    destruct HE as (HM & HRC & HX & (HF & HV & G26)). open_pinv HP.
    exact (copy__core v s c r R M C Hmode (sinv_copy_length s PS (or_introl Hmode)) HM HRC HX (conj HF HV) RI CI).
  Qed.
End ArmCOPY2.
End FXG.
End InflA_Copy.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
     InflateInv InflateInvKit InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u Callee6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import IS6 InflRod6 InflCtx6 InflArmLib6 InflArmLib6b InflNeed6. Import InflA_Copy.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition r_bb (r : iregs) : iregs :=
  irset_bits (irset_hold r (Z.shiftr (ir_hold r) (Z.land (ir_bits r) 7))) (wrap32 (ir_bits r - Z.land (ir_bits r) 7)).

(* [comment removed for export] *)
Definition stored_B (flush : Z) (w1 : iw) : ares unit :=   (* E8c (      ): + flush, the Z_TREES leave *)
  let s := w_s w1 in let c := w_c w1 in let r := w_r w1 in
  let hold := ir_hold r in
  if negb (Z.land hold 65535 =? Z.lxor (Z.shiftr hold 16) 65535)
  then ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_invalid_stored_block_lengths) r)
  else if flush =? Z_TREES
  then ALeave (mkW (iset_mode (iset_length s (Z.land (wrap32 hold) 65535)) COPY_) c (irset_bits (irset_hold r 0) 0))
  else arm_COPY (mkW (iset_mode (iset_mode (iset_length s (Z.land (wrap32 hold) 65535)) COPY_) COPY) c
                      (irset_bits (irset_hold r 0) 0)).

Lemma arm_STORED_run : forall flush s c r s1 c1 r1,
  NEEDBITS 32 (mkW s c (r_bb r)) = ARun tt (mkW s1 c1 r1) ->
  arm_STORED ivar_16 flush (mkW s c r) = stored_B flush (mkW s1 c1 r1).
Proof.
  intros flush s c r s1 c1 r1 HN.
  unfold arm_STORED. mstep1 BYTEBITS_eq. change (irset_bits _ _) with (r_bb r). rewrite abind_run, HN.
  mstep1 HOLD_eq. unfold stored_B. cbn [w_s w_c w_r].
  destruct (negb (Z.land (ir_hold r1) 65535 =? Z.lxor (Z.shiftr (ir_hold r1) 16) 65535)); [rewrite go_bad_eq; reflexivity|].
  mstep1 us_eq. mstep1 INITBITS_eq. mstep1 set_mode_eq. cbn [iv_flush_exits ivar_16 andb].
  destruct (flush =? Z_TREES); [cbv beta iota; rewrite aleave_eq; reflexivity|].
  unfold arm_COPY_. mstep1 set_mode_eq. reflexivity.
Qed.

Lemma arm_STORED_leave : forall flush s c r w1,
  NEEDBITS 32 (mkW s c (r_bb r)) = ALeave w1 -> arm_STORED ivar_16 flush (mkW s c r) = ALeave w1.
Proof.
  intros flush s c r w1 HN. unfold arm_STORED. mstep1 BYTEBITS_eq. change (irset_bits _ _) with (r_bb r). rewrite abind_run, HN. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma r_bb_small : forall r, 0 <= ir_bits r < 64 -> 0 <= ir_hold r < 2 ^ ir_bits r ->
  r_bb r = mkIR (ir_next r) (ir_have r) (ir_put r) (ir_left r) (ir_hold r / 2 ^ (ir_bits r mod 8)) (ir_bits r - ir_bits r mod 8)
                (ir_in r) (ir_out r) (ir_ret r)
  /\ 0 <= ir_hold r / 2 ^ (ir_bits r mod 8) < 2 ^ (ir_bits r - ir_bits r mod 8)
  /\ 0 <= ir_bits r mod 8 < 8 /\ ir_bits r mod 8 <= ir_bits r.
Proof.
  intros r Hb Hh. pose proof (land7_mod (ir_bits r)) as E7.
  assert (Hm8 : 0 <= ir_bits r mod 8 < 8) by (apply Z.mod_pos_bound; lia).
  assert (Hml : ir_bits r mod 8 <= ir_bits r) by (apply Z.mod_le; lia).
  pose proof (hold_drop (ir_hold r) (ir_bits r) (ir_bits r mod 8) ltac:(lia) Hh) as HD.
  split; [| split; [exact HD | split; [exact Hm8 | exact Hml]]].
  unfold r_bb. destruct r; cbn in *. rewrite E7. rewrite shiftr_div by lia. rewrite wrap32_id by lia. reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition ilN : cfg := ilSx [(addr! (AddrU.f_inflate + 0x390)); (addr! (AddrU.f_inflate + 0x694))] [AV (EAdd (EVar 43%nat) (EVar 44%nat)) 0 1 0 (EVar 44%nat)].

Section ArmSTORED.
  Variable v : icv.
  Hypothesis C : ictx v.
  Hypothesis MEMCPY : memcpy_run6u.

  (* [comment removed for export] *)
  Definition JS (h0 n0 b0 : Z) (c : icall) (r : iregs) (R : bvmap 5 word) : Prop :=
    LFIX v R /\ getr R 9 = zw (cv_P0 v + ir_put r) /\ getr R 25 = zw (ir_hold r)
    /\ getr R 12 = zw (ir_have r) /\ getr R 6 = zw (cv_I0 v + ir_next r) /\ getr R 16 = zw (cv_I0 v + ir_next r)
    /\ getr R 5 = zw (ir_bits r) /\ getr R 19 = zw (ir_bits r)
    /\ getr R 23 = zw h0 /\ getr R 26 = zw (cv_I0 v + n0) /\ getr R 15 = zw b0
    /\ ir_have r + ir_next r = h0 + n0 /\ ir_bits r = b0 + 8 * (ir_next r - n0) /\ 0 <= h0 < 2 ^ 31 /\ 0 <= b0 /\ 0 <= n0.
  Definition JE (c : icall) (r : iregs) (R : bvmap 5 word) : Prop :=
    LFIX v R /\ getr R 9 = zw (cv_P0 v + ir_put r) /\ getr R 25 = zw (ir_hold r)
    /\ getr R 14 = zw (cv_I0 v + ir_next r) /\ getr R 12 = zw (ir_have r) /\ getr R 19 = zw (ir_bits r).

  Ltac open_js HJ :=
    let X := fresh in pose proof HJ as X; unfold JS in X;
    destruct X as (HF & G9 & G22 & G12 & G6 & G16 & G5 & G18 & G24 & G25 & G15 & E1 & E2 & Hh0 & Hb0 & Hn00); open_fix HF.

  (* [comment removed for export] *)
  Definition js_pins : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (13, EVar 34%nat); (18, EVar 34%nat); (11, EVar 35%nat); (1, ELit 16209);
     (9, EAdd (EVar 37%nat) (EVar 38%nat)); (25, EVar 40%nat);
     (12, EVar 36%nat); (6, EAdd (EVar 43%nat) (EVar 44%nat)); (16, EAdd (EVar 43%nat) (EVar 44%nat)); (5, EVar 41%nat); (19, EVar 41%nat);
     (23, EVar 45%nat); (26, EAdd (EVar 43%nat) (EVar 46%nat)); (15, EVar 47%nat)].

  (* [comment removed for export] *)
  Ltac js_close HR Hfr HF c r Hby Rbits Rhold Hb Hh Rnh Rnx0 CI0 E1 E2 Hh0 Hb0 Hn00 :=
    let Q12 := fresh in let Q22 := fresh in let Q5 := fresh in let Q18 := fresh in let Q6 := fresh in let Q16 := fresh in let Q14 := fresh in
    symex_reg HR (12%bv : reg) as Q12; symex_reg HR (25%bv : reg) as Q22; symex_reg HR (5%bv : reg) as Q5; symex_reg HR (19%bv : reg) as Q18;
    symex_reg HR (6%bv : reg) as Q6; symex_reg HR (16%bv : reg) as Q16; symex_reg HR (14%bv : reg) as Q14;
    cbn [famA] in Q22; rewrite bmod_get in Q22 by exact Hby;
    rewrite (zalu_sll_small (arr_get (ic_input c) (ir_next r)) (ir_bits r)) in Q22;
      [| clear - Hby; lia | clear - Rbits Hb; lia
       | clear - Hby Rbits Hb; pose proof (pull_hold_lt 0 _ _ (conj (Z.le_refl 0) (Z.pow_pos_nonneg 2 (ir_bits r) ltac:(lia) ltac:(lia))) ltac:(lia) Hby);
         assert (2 ^ (ir_bits r + 8) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia];
    unfold JS, JE, pull1; cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret];
    repeat match goal with |- _ /\ _ => split end;
    first [ lazymatch goal with |- LFIX _ _ => lfix_close Hfr HR end
          | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
          | rewrite Q12; rewrite ?szwrap32_small by (clear - Hh Rnh Rnx0 CI0; lia); f_equal; lia
          | rewrite Q22; f_equal; lia
          | rewrite Q5; f_equal; lia
          | rewrite Q18; rewrite ?szwrap32_small by (clear - Rbits Hb; lia); f_equal; lia
          | rewrite Q6; f_equal; lia
          | rewrite Q16; f_equal; lia
          | rewrite Q14; f_equal; lia
          | clear - E1 E2 Hh0 Hb0 Hn00; lia
          | match goal with |- ?G => idtac "JS LEFT" G end ].

  (* [comment removed for export] *)
  Lemma stored_step_H : forall h0 n0 b0 s c r R M,
    LMEM v (mkW s c r) M -> JS h0 n0 b0 c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r + 8 < 32 -> 0 < ir_have r ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x390))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x390))) M s6u_rom)
               /\ JS h0 n0 b0 c (pull1 c r) R1.
  Proof.
    intros h0 n0 b0 s c r R M HM HJ RI CI Hb Hh. open_js HJ.
    open_ictx C. open_lmem HM. open_frame Mfr. open_rinv RI. open_cinv CI. unfold mapped in *.
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r) < 256) by (apply Cinb; clear - Hh Rnx0 Rhv0 Rnh; lia).
    pose proof (cells_bmod _ _ _ _ Minp Cinb) as Hin0.
    pose proof (fun j (_ : 0 <= j < cv_NI v) => bmod_range (arr_get (ic_input c)) j) as Hinr.
    assert (Hn0 : 0 <= cv_I0 v + n0 < 2 ^ 63) by (clear - E1 Hh0 Hn00 Rnx0 Rhv0 Rnh CI0 Hh; lia).
    arm_symexP js_pins ilN 20%nat [true; true; true] [RVal (EVar 35%nat)] (@nil (Z * expr))
      [(45%nat, 2 ^ 31); (46%nat, 2 ^ 63); (47%nat, 2 ^ 64)] v r [h0; n0; b0] NoVals
      (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x390))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: try match goal with |- ?G => idtac "LEFTH" G end.
    exists R1. split; [by_run Hms|].
    js_close HR1 Hfr HF c r Hby Rbits Rhold Hb Hh Rnh Rnx0 CI0 E1 E2 Hh0 Hb0 Hn00.
  Qed.

  (* [comment removed for export] *)
  Lemma stored_step_E : forall h0 n0 b0 s c r R M,
    LMEM v (mkW s c r) M -> JS h0 n0 b0 c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r < 32 -> 32 <= ir_bits r + 8 -> 0 < ir_have r ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x390))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x694))) M s6u_rom)
               /\ JE c (pull1 c r) R1.
  Proof.
    intros h0 n0 b0 s c r R M HM HJ RI CI Hb Hb8 Hh. open_js HJ.
    open_ictx C. open_lmem HM. open_frame Mfr. open_rinv RI. open_cinv CI. unfold mapped in *.
    assert (Hby : 0 <= arr_get (ic_input c) (ir_next r) < 256) by (apply Cinb; clear - Hh Rnx0 Rhv0 Rnh; lia).
    pose proof (cells_bmod _ _ _ _ Minp Cinb) as Hin0.
    pose proof (fun j (_ : 0 <= j < cv_NI v) => bmod_range (arr_get (ic_input c)) j) as Hinr.
    assert (Hn0 : 0 <= cv_I0 v + n0 < 2 ^ 63) by (clear - E1 Hh0 Hn00 Rnx0 Rhv0 Rnh CI0 Hh; lia).
    arm_symexP js_pins ilN 20%nat [true; true; false] [RVal (EVar 35%nat)] (@nil (Z * expr))
      [(45%nat, 2 ^ 31); (46%nat, 2 ^ 63); (47%nat, 2 ^ 64)] v r [h0; n0; b0] NoVals
      (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x390))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: try match goal with |- ?G => idtac "LEFTE" G end.
    exists R1. split; [by_run Hms|].
    assert (Hb' : ir_bits r + 8 < 64) by (clear - Hb; lia).
    js_close HR1 Hfr HF c r Hby Rbits Rhold Hb' Hh Rnh Rnx0 CI0 E1 E2 Hh0 Hb0 Hn00.
  Qed.

  (* [comment removed for export] *)
  Lemma stored_dry : forall h0 n0 b0 s c r R M,
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> JS h0 n0 b0 c r R -> RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    ir_bits r < 32 -> ir_have r = 0 ->
    exists R1, msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x390))) M s6u_rom) (mkst R1 (Z_to_bv 64 pc6_leave) M s6u_rom)
               /\ LREG_leave v (mkW s c r) R1.
  Proof.
    intros h0 n0 b0 s c r R M HM HRC HJ RI CI Hb Hh. open_js HJ.
    open_ictx C. open_lmem HM. open_frame Mfr. open_retc HRC. open_rinv RI. open_cinv CI. unfold mapped in *.
    assert (Hn0 : 0 <= cv_I0 v + n0 < 2 ^ 63) by (clear - E1 Hh0 Hn00 Rnx0 Rhv0 Rnh CI0 Hh; lia).
    arm_symexP js_pins ilN 12%nat [false] [RVal (EVar 48%nat)] (@nil (Z * expr))
      [(45%nat, 2 ^ 31); (46%nat, 2 ^ 63); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64)] v r
      [h0; n0; b0; ir_ret r mod 2 ^ 64] NoVals (famA c s)
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x390))) M s6u_rom) R1 HR1 Hfr Hms.
    all: try arm_side.
    all: try match goal with |- ?G => idtac "LEFTD" G end.
    exists R1. split; [by_run Hms|].
    symex_reg HR1 (27%bv : reg) as Q26. symex_reg HR1 (19%bv : reg) as Q18. symex_reg HR1 (26%bv : reg) as Q25. symex_reg HR1 (23%bv : reg) as Q24.
    unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r]. repeat match goal with |- _ /\ _ => split end;
      first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr n eq_refl); assumption end
            | rewrite Q26; apply zw_neg_mod
            | rewrite Q24; f_equal; clear - Hh; lia
            | rewrite Q18; rewrite ?Z.mod_small by (clear - Hh0; lia); f_equal; clear - E1 E2 Hh Hh0; lia
            | rewrite Q25; rewrite ?Z.mod_small by (clear - Hh0; lia); f_equal; clear - E1 E2 Hh Hh0; lia
            | match goal with |- ?G => idtac "DRY LEFT" G end ].
  Qed.

  Ltac open_je HJ :=
    let X := fresh in pose proof HJ as X; unfold JE in X;
    destruct X as (HF & G9 & G22 & G14 & G12 & G18); open_fix HF.
  (* [comment removed for export] *)
  Definition je_pins : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (13, EVar 34%nat); (18, EVar 34%nat); (11, EVar 35%nat); (1, ELit 16209);
     (9, EAdd (EVar 37%nat) (EVar 38%nat)); (25, EVar 40%nat); (19, EVar 41%nat);
     (14, EAdd (EVar 43%nat) (EVar 44%nat)); (12, EVar 36%nat)].

  (* [comment removed for export] *)
  Lemma stored_chk : forall h, 0 <= h ->
    (Z.land h 65535 =? Z.lxor (Z.shiftr h 16) 65535) = (Z.lxor (h / 2 ^ 16) (h mod 2 ^ 16) =? 65535).
  Proof.
    intros h Hh.
    change 65535 with (Z.ones 16) at 1. rewrite Z.land_ones by lia. change (Z.ones 16) with 65535.
    rewrite Z.shiftr_div_pow2 by lia.
    set (hi := h / 2 ^ 16). set (lo := h mod 2 ^ 16).
    destruct (Z.eqb_spec lo (Z.lxor hi 65535)) as [E|N]; destruct (Z.eqb_spec (Z.lxor hi lo) 65535) as [E'|N']; try reflexivity; exfalso.
    - apply N'. rewrite E. rewrite <- Z.lxor_assoc. rewrite Z.lxor_nilpotent. rewrite Z.lxor_0_l. reflexivity.
    - apply N. rewrite <- E'. rewrite <- Z.lxor_assoc. rewrite Z.lxor_nilpotent. rewrite Z.lxor_0_l. reflexivity.
  Qed.
  Lemma stored_len : forall h, 0 <= h -> Z.land (wrap32 h) 65535 = h mod 2 ^ 16.
  Proof.
    intros h Hh. rewrite wrap32_mod. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia.
    apply mod_pow2_le. lia.
  Qed.

  (* [comment removed for export] *)
  Lemma stored_B_sim : forall s c r1 R M,
    is_mode s = STORED ->
    LMEM v (mkW s c r1) M -> RETC v (mkW s c r1) M -> LX v (mkW s c r1) -> JE c r1 R ->
    RINV (cv_NI v) (cv_NO v) r1 -> CINV (cv_NI v) (cv_NO v) c -> 32 <= ir_bits r1 ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x694))) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v (mkW s c r1) M (stored_B (cv_flush v) (mkW s c r1)) R' M' pc'.
  Proof.
    intros s c r1 R M Hmode HM HRC HX HJ RI CI Hb32. open_je HJ.
    open_ictx C. open_lmem HM. open_frame Mfr. open_retc HRC. open_lx HX. open_rinv RI. open_cinv CI. unfold mapped in *.
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    assert (Hput : 0 <= ir_put r1 <= cv_NO v) by (clear - Rpt0 Rpl Rlf0; lia).
    unfold stored_B. cbn [w_s w_c w_r]. rewrite stored_chk by (clear - Rhold; lia). rewrite stored_len by (clear - Rhold; lia).
    assert (Hlo : 0 <= ir_hold r1 mod 2 ^ 16 < 65536) by (apply Z.mod_pos_bound; lia).
    destruct (Z.eqb_spec (Z.lxor (ir_hold r1 / 2 ^ 16) (ir_hold r1 mod 2 ^ 16)) 65535) as [EQ|NE]; cbn [negb].
    - (* [comment removed for export] *)
      destruct (Z.eqb_spec (cv_flush v) Z_TREES) as [F6|F6].
      { (* E8c (      ): Z_TREES: length stored, mode COPY_, bits dropped, then the leave (+ 0x2804) *)
        arm_symexP je_pins ilS 30%nat [false; false] [RVal (EVar 45%nat)] (@nil (Z * expr)) [(45%nat, 2 ^ 64)] v r1 [ir_ret r1 mod 2 ^ 64] NoVals (famA c s)
          (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x694))) M s6u_rom) R1 HR1 Hfr1 Hms1.
        all: try arm_side.
        all: match goal with |- exists _ _ _, _ => idtac | |- ?G => idtac "STORED TREES LEFT" G end.
        set (L := ir_hold r1 mod 2 ^ 16) in *.
        set (M1 := wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 L)) in *.
        set (M2 := wbytes M1 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16194)) in *.
        set (s2 := iset_mode (iset_length s L) COPY_) in *.
        set (r2 := irset_bits (irset_hold r1 0) 0) in *.
        assert (HM1 : LMEM v (mkW (iset_length s L) c r1) M1).
        { apply (LMEM_store_scalar v C s c r1 _ M 108 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
          apply (is6_upd_length_h M (cv_S v) _ s L Msc); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
        assert (HM2' : LMEM v (mkW s2 c r1) M2).
        { apply (LMEM_store_scalar v C _ c r1 _ M1 8 _ HM1); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
          apply (is6_upd_mode_h M1 (cv_S v) _ _ COPY_ (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
        assert (HM2 : LMEM v (mkW s2 c r2) M2) by (apply (LMEM_regs v s2 c r1 c r2 M2 HM2'); subst r2; reflexivity).
        exists R1, M2, pc6_leave. split; [subst M2 M1; by_run Hms1|].
        cbn [arm_post]. split; [reflexivity|]. split.
        2:{ cbn [w_r]. subst r2. cbn [ir_put irset_bits irset_hold]. subst M2 M1.
            apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
            apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1) M M); [apply MFRAME_refl | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia]. }
        split; [exact HM2|]. split.
        { apply (LX_step0 v s c r1 _ c r2 HX NH NB); subst s2 r2; try reflexivity; [live_mode_tac | exact Xret | exact Xmsg | bk_side]. }
        split; [subst s2; split; [reflexivity | split; reflexivity]|].
        symex_reg HR1 (25%bv : reg) as Q22. symex_reg HR1 (19%bv : reg) as Q18. symex_reg HR1 (23%bv : reg) as Q24.
        symex_reg HR1 (26%bv : reg) as Q25. symex_reg HR1 (27%bv : reg) as Q26.
        unfold LREG_leave, LVARS, INF_FRAME; cbn [w_r]. subst r2. cbn [ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next ir_ret irset_bits irset_hold].
        repeat match goal with |- _ /\ _ => split end;
          first [ lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr1 n eq_refl); assumption end
                | exact Q22 | exact Q18 | exact Q24 | exact Q25
                | rewrite Q26; apply zw_neg_mod
                | match goal with |- ?G => idtac "STORED TREES REG LEFT" G end ]. }
      arm_symexP je_pins ilS 20%nat [false; true] (@nil (option expr)) (@nil (Z * expr)) (@nil (nat * Z)) v r1 (@nil Z) NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x694))) M s6u_rom) R1 HR1 Hfr1 Hms1.
      all: try arm_side.
      set (L := ir_hold r1 mod 2 ^ 16) in *.
      set (M1 := wbytes M (zw (cv_S v + 108)) (Z_to_le_bytes 4 L)) in *.
      set (M2 := wbytes M1 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16194)) in *.
      set (s2 := iset_mode (iset_length s L) COPY_) in *.
      set (r2 := irset_bits (irset_hold r1 0) 0) in *.
      assert (HM1 : LMEM v (mkW (iset_length s L) c r1) M1).
      { apply (LMEM_store_scalar v C s c r1 _ M 108 _ HM); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6_upd_length_h M (cv_S v) _ s L Msc); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      assert (HM2' : LMEM v (mkW s2 c r1) M2).
      { apply (LMEM_store_scalar v C _ c r1 _ M1 8 _ HM1); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6_upd_mode_h M1 (cv_S v) _ _ COPY_ (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      assert (HM2 : LMEM v (mkW s2 c r2) M2) by (apply (LMEM_regs v s2 c r1 c r2 M2 HM2'); subst r2; reflexivity).
      assert (HRC2 : RETC v (mkW s2 c r2) M2) by (subst M2 M1; retc_tower C HRC).
      assert (HX2 : LX v (mkW s2 c r2)).
      { apply (LX_step0 v s c r1 _ c r2 HX NH NB); subst s2 r2; try reflexivity; [live_mode_tac | exact Xret | exact Xmsg | bk_side]. }
      assert (HJ2 : CREG v (mkW s2 c r2) R1).
      { split; [lfix_close Hfr1 HR1|].
        symex_reg HR1 (25%bv : reg) as Q22. symex_reg HR1 (19%bv : reg) as Q18. symex_reg HR1 (23%bv : reg) as Q24. symex_reg HR1 (26%bv : reg) as Q25.
        unfold LVARS; cbn [w_r]. subst r2. cbn [ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next irset_bits irset_hold].
        regs_via Hfr1; first [exact Q22 | exact Q18 | exact Q24 | exact Q25 | match goal with |- ?G => idtac "CREG LEFT" G end]. }
      assert (RI2 : RINV (cv_NI v) (cv_NO v) r2).
      { subst r2. unfold RINV in *. cbn. clear - RI. change (2 ^ 0) with 1. lia. }
      destruct (copy__core MEMCPY v s2 c r2 R1 M2 C ltac:(subst s2; destruct s; reflexivity)
                  ltac:(subst s2; replace (is_length _) with L by (destruct s; reflexivity); clear - Hlo; lia)
                  HM2 HRC2 HX2 HJ2 RI2 CI) as (R' & M' & pc' & Hms2 & HPOST).
      exists R', M', pc'. split; [eapply msteps_trans; [| exact Hms2]; subst M2 M1; by_run Hms1|].
      apply (arm_post_chain v (mkW s c r1) (mkW s2 c r2) M M2); [subst s2; split; [reflexivity | split; reflexivity] | | exact HPOST].
      cbn [w_r]. subst r2. cbn [ir_put irset_bits irset_hold]. subst M2 M1.
      apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
      apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1) M M); [apply MFRAME_refl | lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
    - (* [comment removed for export] *)
      arm_symexP je_pins ilS 20%nat [true] (@nil (option expr)) (@nil (Z * expr)) (@nil (nat * Z)) v r1 (@nil Z) NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x694))) M s6u_rom) R' HR' Hfr Hms.
      all: try arm_side.
      set (M1 := wbytes M (zw (cv_ZP v + 48)) (Z_to_le_bytes 8 AddrU.a_inflate_5)) in *.
      set (M2 := wbytes M1 (zw (cv_S v + 8)) (Z_to_le_bytes 4 16209)) in *.
      set (c' := icset_msg c MSG_invalid_stored_block_lengths).
      assert (HM1 : LMEM v (mkW s c' r1) M1) by (exact (LMEM_store_msg v C s c r1 M MSG_invalid_stored_block_lengths HM Hput)).
      assert (HM2 : LMEM v (mkW (iset_mode s BAD) c' r1) M2).
      { apply (LMEM_store_scalar v C s c' r1 _ M1 8 _ HM1); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
        apply (is6_upd_mode_h M1 (cv_S v) _ s BAD (lm_sc _ _ _ HM1)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
      pose proof (icset_msg_facts c MSG_invalid_stored_block_lengths) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11).
      arm_disp C HM2 Hfr R2 Hms2 G26' Hfr2.
      exists R2, M2, (arm6_pc (is_mode (iset_mode s BAD))). split; [eapply msteps_trans; [| exact Hms2]; subst M2 M1; by_run Hms|].
      cbn [arm_post]. split; [reflexivity|]. split; [| split; [apply same_blocks_mode |]].
      + split; [exact HM2|]. split; [subst M2 M1; retc_tower C HRC|]. split.
        * apply (LX_step0 v s c r1 _ c' r1 HX NH NB); subst c'; try reflexivity; [live_mode_tac | exact Xret | rewrite F11; unfold MSG_invalid_stored_block_lengths; lia | bk_side].
        * symex_reg HR' (23%bv : reg) as Q24. symex_reg HR' (26%bv : reg) as Q25.
          unfold LREG_arm, LVARS; cbn [w_r].
          split; [lfix_close2 Hfr2 Hfr HR'|]. split; [| intros _; exact G26'].
          regs_via2 Hfr2 Hfr; first [exact Q24 | exact Q25 | match goal with |- ?G => idtac "BADREG LEFT" G end].
      + subst M2 M1.
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1)); [| lia | clear - CS; lia | clear - CS; cbn; lia | right; left; clear; cbn; lia].
        apply (MFRAME_store v (ir_put r1) (ir_put r1) (ir_put r1) M M); [apply MFRAME_refl | lia | clear - CZP; lia | clear - CZP; cbn; lia | right; right; left; clear; cbn; lia].
  Qed.

  (* [comment removed for export] *)
  Lemma land24 : forall b, 0 <= b < 32 -> Z.land b 24 = b - b mod 8.
  Proof.
    intros b Hb.
    assert (H: forall k, 0 <= k < 32 -> Z.land k 24 = k - k mod 8).
    { intros k Hk. assert (k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7 \/ k = 8 \/ k = 9 \/ k = 10 \/ k = 11 \/ k = 12 \/ k = 13 \/ k = 14 \/ k = 15
       \/ k = 16 \/ k = 17 \/ k = 18 \/ k = 19 \/ k = 20 \/ k = 21 \/ k = 22 \/ k = 23 \/ k = 24 \/ k = 25 \/ k = 26 \/ k = 27 \/ k = 28 \/ k = 29 \/ k = 30 \/ k = 31) by lia.
      repeat match goal with H : _ \/ _ |- _ => destruct H as [H|H] end; subst k; reflexivity. }
    apply H. exact Hb.
  Qed.

  (* [comment removed for export] *)
  Lemma stored_A : forall s c r R M,
    LFIX v R -> LVARS v (mkW s c r) R -> RINV (cv_NI v) (cv_NO v) r ->
    let rb := mkIR (ir_next r) (ir_have r) (ir_put r) (ir_left r) (ir_hold r / 2 ^ (ir_bits r mod 8)) (ir_bits r - ir_bits r mod 8)
                   (ir_in r) (ir_out r) (ir_ret r) in
    exists R1,
      if 32 <=? ir_bits r
      then msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x368))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x694))) M s6u_rom) /\ JE c rb R1
      else msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x368))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x390))) M s6u_rom) /\ JS (ir_have r) (ir_next r) (ir_bits rb) c rb R1.
  Proof.
    intros s c r R M HF HV RI. cbv zeta.
    open_ictx C. open_fix HF. open_vars HV. open_rinv RI.
    pose proof (pins_of_regs _ _ _ _ _ HF HV) as (P2 & P27 & P13 & P8 & P11 & P1 & P24 & P9 & P22 & P18 & P25).
    pose proof (land7_mod (ir_bits r)) as E7.
    assert (Hm8 : 0 <= ir_bits r mod 8 < 8) by (apply Z.mod_pos_bound; lia).
    assert (Hml : ir_bits r mod 8 <= ir_bits r) by (apply Z.mod_le; clear - Rbits; lia).
    destruct (Z.leb_spec 32 (ir_bits r)) as [GE|LT].
    - arm_symex ilN 12%nat [true] (@nil (option expr)) (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x368))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      exists R1. split; [by_run Hms|].
      symex_reg HR1 (25%bv : reg) as G22'. symex_reg HR1 (19%bv : reg) as G18'. symex_reg HR1 (14%bv : reg) as G14'. symex_reg HR1 (12%bv : reg) as G12'.
      unfold JE; cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret].
      split; [lfix_close Hfr HR1|]. regs_via Hfr.
      + rewrite G22'. change (2 ^ 3) with 8. rewrite zalu_srl_small by (clear - Rhold64 Hm8; lia). reflexivity.
      + exact G14'.
      + exact G12'.
      + rewrite G18'. match goal with |- ?G => idtac "G18" G end. rewrite land_m8 by (clear - Rbits; lia). rewrite E7. reflexivity.
    - arm_symex ilN 14%nat [false] (@nil (option expr)) (@nil (Z * expr)) (@nil (nat * Z)) v r (@nil Z) NoVals (famA c s)
        (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x368))) M s6u_rom) R1 HR1 Hfr Hms.
      all: try arm_side.
      exists R1. split; [by_run Hms|].
      symex_reg HR1 (25%bv : reg) as G22'. symex_reg HR1 (19%bv : reg) as G18'. symex_reg HR1 (12%bv : reg) as G12'. symex_reg HR1 (6%bv : reg) as G6'.
      symex_reg HR1 (16%bv : reg) as G16'. symex_reg HR1 (5%bv : reg) as G5'. symex_reg HR1 (15%bv : reg) as G15'.
      unfold JS; cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret].
      split; [lfix_close Hfr HR1|]. regs_via Hfr.
      + rewrite G22'. change (2 ^ 3) with 8. rewrite zalu_srl_small by (clear - Rhold64 Hm8; lia). reflexivity.
      + exact G12'.
      + exact G6'.
      + exact G16'.
      + rewrite G5'. rewrite land24 by (clear - Rbits LT; lia). reflexivity.
      + rewrite G18'. rewrite land24 by (clear - Rbits LT; lia). reflexivity.
      + rewrite G15'. rewrite land24 by (clear - Rbits LT; lia). reflexivity.
      + clear; lia.
      + clear; lia.
      + clear - Rhv0; lia.
      + clear - Rhv0 Rnh Rnx0 CI0; lia.
      + clear - Rbits Hml; lia.
      + clear - Rnx0; lia.
  Qed.

  Theorem arm_STORED_sim0 : forall w R M,
    is_mode (w_s w) = STORED -> ENTRY v w R M -> pinvc (cv_NI v) (cv_NO v) (cv_WN v) (cv_TOT0 v) w ->
    exists R' M' pc',
      msteps s6u_segs (mkst R (Z_to_bv 64 (arm6_pc STORED)) M s6u_rom) (mkst R' (Z_to_bv 64 pc') M' s6u_rom)
      /\ arm_post v w M (dispatch ivar_16 (cv_flush v) w) R' M' pc'.
  Proof.
    intros w R M Hmode HE HP. destruct w as [s c r]. cbn [w_s] in Hmode.
    rewrite dispatch_eq. cbn [w_s]. rewrite Hmode. change (arm_for ivar_16 (cv_flush v) STORED) with (arm_STORED ivar_16 (cv_flush v)).
    destruct HE as (HM & HRC & HX & (HF & HV & G26)).
    arm_begin C HM HRC HX HF HV HP.
    assert (NH : is_mode s <> HEAD) by (rewrite Hmode; cbv; discriminate).
    assert (NB : is_mode s <> BAD) by (rewrite Hmode; cbv; discriminate).
    destruct (r_bb_small r Rbits Rhold) as (Ebb & Hhb & Hm8 & Hml).
    set (rb := mkIR (ir_next r) (ir_have r) (ir_put r) (ir_left r) (ir_hold r / 2 ^ (ir_bits r mod 8)) (ir_bits r - ir_bits r mod 8)
                    (ir_in r) (ir_out r) (ir_ret r)) in *.
    assert (RIb : RINV (cv_NI v) (cv_NO v) rb) by (subst rb; unfold RINV in *; cbn; clear - RI Hhb Hm8 Hml; lia).
    assert (HMb : LMEM v (mkW s c rb) M) by (apply (LMEM_regs v s c r c rb M HM); reflexivity).
    assert (HRCb : RETC v (mkW s c rb) M) by (eapply RETC_regs; [exact HRC | reflexivity]).
    assert (HXb : LX v (mkW s c rb)) by (apply (LX_step0 v s c r s c rb HX NH NB); try reflexivity; [exact Xlive | exact Xret | exact Xmsg | bk_side]).
    destruct (stored_A s c r R M HF HV RI) as (R1 & HA).
    change (arm6_pc STORED) with (addr! (AddrU.f_inflate + 0x368)).
    destruct (Z.leb_spec 32 (ir_bits r)) as [GE|LT].
    - (* [comment removed for export] *)
      destruct HA as (Hms1 & HJE).
      assert (Hb32 : 32 <= ir_bits r - ir_bits r mod 8).
      { pose proof (Z.div_mod (ir_bits r) 8 ltac:(lia)) as E. clear - GE Hm8 E. lia. }
      assert (HN : NEEDBITS 32 (mkW s c (r_bb r)) = ARun tt (mkW s c rb)).
      { rewrite Ebb. unfold NEEDBITS. apply NEEDBITS_k_done. cbn. exact Hb32. }
      rewrite (arm_STORED_run (cv_flush v) s c r s c rb HN).
      destruct (stored_B_sim s c rb R1 M Hmode HMb HRCb HXb HJE RIb CI ltac:(subst rb; cbn; exact Hb32)) as (R' & M' & pc' & Hms2 & HPOST).
      exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
      apply (arm_post_rebase v s c r c rb); [reflexivity | exact HPOST].
    - (* [comment removed for export] *)
      destruct HA as (Hms1 & HJS).
      pose proof (need_loop v 32 (addr! (AddrU.f_inflate + 0x390)) (addr! (AddrU.f_inflate + 0x694)) (JS (ir_have r) (ir_next r) (ir_bits rb)) JE C ltac:(lia)
                    (stored_step_H _ _ _) (stored_step_E _ _ _) (stored_dry _ _ _)
                    8%nat s c rb R1 M HMb HRCb HJS RIb CI ltac:(subst rb; cbn; clear - LT Hm8; lia) ltac:(subst rb; cbn; clear - LT Hm8 Hml; lia)) as NL.
      change (NEEDBITS_k 8 32) with (NEEDBITS 32) in NL.
      destruct (NEEDBITS 32 (mkW s c rb)) as [[] w1 | w1 | rc w1] eqn:HN; [| | destruct NL].
      + destruct NL as (r1 & R2 & -> & Hms2 & HJE & RI1 & S5 & Hb1 & HM1 & HRC1).
        destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5). subst rb. cbn in Q1, Q2, Q3, Q4, Q5.
        rewrite <- Ebb in HN. rewrite (arm_STORED_run (cv_flush v) s c r s c r1 HN).
        assert (HX1 : LX v (mkW s c r1)) by (apply (LX_step0 v s c r s c r1 HX NH NB); try reflexivity; [exact Xlive | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side]).
        destruct (stored_B_sim s c r1 R2 M Hmode HM1 HRC1 HX1 HJE RI1 CI ltac:(clear - Hb1; lia)) as (R' & M' & pc' & Hms3 & HPOST).
        exists R', M', pc'. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
        apply (arm_post_rebase v s c r c r1); [symmetry; exact Q1 | exact HPOST].
      + destruct NL as (r1 & R2 & -> & Hms2 & HL1 & RI1 & S5 & Hz & Hb1 & HM1 & HRC1).
        destruct S5 as (Q1 & Q2 & Q3 & Q4 & Q5). subst rb. cbn in Q1, Q2, Q3, Q4, Q5.
        rewrite <- Ebb in HN. rewrite (arm_STORED_leave (cv_flush v) s c r _ HN).
        exists R2, M, pc6_leave. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
        cbn [arm_post w_r]. split; [reflexivity|]. rewrite Q1. split; [| apply MFRAME_refl].
        split; [exact HM1|]. split; [| split; [apply same_blocks_refl | exact HL1]].
        apply (LX_step0 v s c r s c r1 HX NH NB); try reflexivity; [exact Xlive | exact Q3 | rewrite Q5; exact Xret | exact Xmsg | bk_side].
  Qed.
End ArmSTORED.

Section ArmSTORED2.
  Hypothesis MEMCPY : memcpy_run6u.
  Theorem arm_STORED_sim : arm_stmt STORED.
  Proof. intros v w R M C Hmode HE HP. exact (arm_STORED_sim0 v C MEMCPY w R M Hmode HE HP). Qed.
End ArmSTORED2.
End FXG.
