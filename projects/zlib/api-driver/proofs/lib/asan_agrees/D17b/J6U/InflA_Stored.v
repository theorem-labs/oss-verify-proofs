(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState InflateFast InflateArms Inflate InflateInv InflateInvKit InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Segs6u Callee6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require IS6 InflRod6 InflCtx6 InflArmLib6 InflArmLib6b InflNeed6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_InflA_Stored () := KReplay.lz_vm "#%K-I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00!t-s5icall!s~wregs00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option!sH45Logic3and00C56Stdlib6ZArith6BinInt1Z2lt!v#>Z01C!wqr9is_length!tb>e!tb@2!yUV4D17b3J6U8InflCtx64LMEM00K!uVr2iw!vSX!to6RETCC=!sp]!tf$A_Stored:!s3%Copy3FXG7ArmCOPY4CREG!t}iLFIX!sph5LVARS!z7f:!w_&Inv4RINV!tlicv_NI!sqmO!u_rCINV!~h82ex!#3L=4bool!#3/=3eqbC<!zKy4cminI8!t'T6CatSim6msteps00!w[\D6U6Segs6u8s6u_segsC!t]U8PropExec4mkstC!#7y?7Z_to_bv!u%f7s6u_rom!zQh9pc6_leave!suh:LREG!sv&!#4x~OPY4M!#4xj6ic_ret!xpV5Hoare6ret_ok!yX`getr!#3jkR0K!#?FC!#@[,!#3:,4True01!{2A4BvWf!t{iic_sp!#42<add!t6h8IMG6_TOP!|BiINF_FRAME!suh;INF_SCRATCH!xql!vt?pow!#9#9q!#9#-!#Bh5!#8}<6modulo!y+lZP!v%l!sqj4ic_S!spicv!spj5ic_I0!vHl!sqkic_P!tdmP!tdmWB!tdl!sqoN!}E9or0!uqi8ic_flush!sticv!stn7ic_TOT!u_i7cv!ssm8ic_hooks!xWlfa!sqm!#<oh6cv_opq!srh9ic_nofastI!#?A<!wai6ic_o_Z!srioffimg!tfnS!srnI!srnP!srnW!~[ld_fZC9!ssT2E16SymAux3se!#@{=sub!tyoS!ssoI!ssoP!sso!xMoZ!vRoZ!vRoZO!sso!vRoS!u]oS!y1oS!u]oI!thoI!thoP!ssmsp47!ssh9ic_Sbelow!suh6lm_ro!#SgdRod6:rod6_clea!#Wlilm_sc!sq_3IS6;is6_scalarsK!#9YT3J6S8ISLayout7is_ptrs!#p0wet_head!t$s3w_!#F;lh!#Z%h7lm_lens!#>1YMemRel5cellsK!#iR:3nat!#w/-!sE7!x5g6ZIface7arr_get!x,s7!#v9$s!w>lwork!tsw!s~Z!ts58lm_codes!tts8is!t#\!#688winC!#|n7not!#3$u_wind!#8Gi5lm_in!w%uc_input!#4tuc!w}lo!tnu6ir_!umyr!y_uc_outbuf!y_lz!|ai4izs6!tclf!#?lh7iframe!tfi7!z<%c!#;?_4cell!{#w!{~Y!#7h8leftc!tss7ir!t#$!ttlmap_f!wS`6mapped!t`pZ!stpS!stpP!stpW!wBY:SymEx2Expr2zw!y|wh!$%CX!s~Eold!s~wbits!s~wnex!#:ss5ir_in!#`<;=pow_lt_mono_r!#I7;4list01I4!sm&9micromega:ZM!s1';!t&%!u'$!$4v>!sr$0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_soundK!$$r:1K!$:s@1!t:A=!t:0C!y1<4find!v>I3!{x<>pow_pos_nonneg!sN<:pow!sJ&!|EB2K!|EM2!u5D5Psatz06!sOK!tLO1!}K@3!sD@2!}KF8!{FE!#VC<!$M\&2!skE7!tZF5!#6he!#W5-le!#OGs:ic_next!#PJu;ic_avail!t&z!u,$!#Oau<!u-+!t'v;ic_tota!v3w<!t&+!u/v8ic_adler!#w<<opp!uIwdata_type!#7<'5Lists4List2In!#<&<prod00K!sFA!$TVh;saved_slots!$A_@;bv_unsigned!$X0?3!tg_;InflArmLib6<pins_of_reg!#U/_4IS6h<is6!$Z[%_h!$Osz:cmin_range!#_w75proj1!#`:8iff!y@+!zb&:!s,%_dec;Z_lt_le_dec!yP26Specif7sum!$RfA8ltb_sp!sh4!yr,8BoolSpec!$ST>ltb!#?P59SatDivModCZ_mod!#>@%!#>G'!#9mC9!#@-H1!sqF6!sJF3!wM88eq_ind_r!sD86eq_sym!#C:A2!vY<7eqb_neq!tmF7!$4#75False00!tl<i!#EB-!#3w$7ListDef6Forall02I!$-`[Ex28sidecond00C!snac_denot!slY9!sl%Tac3mkEC!wW;3app!t/c6NoVals!smc2F0!uadF0'K!x'i5K!#X@b4e!#Ek$!t^i1K!$oe?5Instr;branch_!sX&!u8i!tHU5!sXT2!#`j_<cell_read_at!#7=<mul!$R1<of_n!sc>9mod_small!#8$5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_!#;D-!sL95mkrel!#7[8!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#<X;3nat00!$_N^3rdn!#c>ded!#PeC1!$z9:?!s<26BvBase=bytes_le_to_Z!#QJD3!#:PB1!#9`_9scs!#9ah=!t^%!#Ej$v!#Zr73a!#4Im3!u#c7!#Gi$kI!t^i0!x:E4!#YsJ4!sr>3Po!xc\!{B/vv!v_c8vb_go!#><e8f!soj7rg!so$!#CK_6region00K!slg!}Ua7flat_ok!#CJ<snd!t0`6sok!t/@fs!~yd8!w]&!xNd;symex!#g\$!#SPj3ilS!tfc4RVal!yE`9sym!%6[%1!z|asentry00I!t]j!#L8`3run!xdd!uH$!t]%!zf<6!%3B%!||`regs_ok!|_b!#Z2$!ukb6reg_i!vZd7changed!sndsr_pi!$CT[!sn%5sr_i!#4]ainv!whc4s_pc!sh`9mem!#Al^!v-+_log!$w/=N00!#bW@5bv_eq!#v?9x01!#Ze;tra!x;b6s!$G2$!#Ml;eq_de!$2}s6ir_ret!#8Lj8mod64_!$zo`!sw6hi!v{]Aux:zw_neg_mod!#c~Ae_gt!w-$!wN;2gt!#TAS6!#bLH6".

Module InflA_Copy.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CatExec OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CatSim OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.SeqExec OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.StoreOk OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Hoare OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.StepTac.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2Expr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymEx2Tac OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.SymAux OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.RomRead.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Prog OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateState OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateFast OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateArms OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Inflate OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInv OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvKit.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.Segs6u OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U.Callee6u.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S.ISLayout OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.IS6 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflRod6 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflCtx6 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflArmLib6 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U.InflArmLib6b.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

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
    ltac2:(KReplay.run1z (kr_t_InflA_Stored ()) [] "#Duwp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np'2p'3p'4g0000g001Pg002hg004@g004lS10g005JS11g005oS12g006TS13O1O1S14O1S15g0079S16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g007\S1?Q!sv&8!sd%@O1pB1!tv%8>S1Ag008YS1Bg0095S1Cg009SS1Df4O1O2g00:mS1EQ!s7%g00;IS1FQ11!s%O!u0&GO1S1HO1S1IO1S1JO1!s$7S1KO2!tH$;gp,1vg00=3S1Lf5f4f3O3f1O3g00>HS1Mp,1vQ1Lf6f5f4O3f2!sA$?RQ1Lf7f6f5O3f4O2Q!u]$A7S1Np,1vf5!t,$BAS1O!sh'8f7f6O3f5!sh$CLS!x3$D_S1Qp,1v!uq$EjS1R!s4%f7!sN$G5S1SQ!sI'Q!sD+9!sD$HHS1TQ1>Q1>g00HbS1Up-0g00IBS1Vg00I_S1Wf<f:O2S1XQ1C!ty'K<S1Yg00L?S1Zg00MKS1[p,2fxf9g00NLS1\Q1<Q1F!y3'1!s+'1!s8:1!xq$S1]O1S1^!w3,_!wH7`O2S1af8g00O2S1bO5S1cQ!tQ'0Q!tL$g00P!z,$df8Q1bO!vY%QLS1e!vt'<f;f:O3f0O3!uQ$Q1YQ1ZQ!sr5!u@1!s%22!u@4!s8+!yp&fO1S1gO1S1h!s7%i!uL5!uR'jO2S1k!u%/R\S1lf:Q1X!tw%n010!s#$20101i202R1pB0120O2!|K%!s+%f0Q!yg&7O2Q!yb,;f:f9O3f8O3Q1P!y56:O3Q!yN8<!t^$TAp,1vp,1C!zf$UMg00VMS1mg00WNS1n!zP+XYS1oQ15!v]$3!s9$Y<S1pg00YXS1q!sA-O2dO3S1rO2!sM$Z;!t2,!w_$Eg00[FS1sQ1sg00[cg00]1S1t!tR$^@S1u!s0$_QS!s^$vO1!s`&BQ!s7'g00`\S1w!x<'!wd&x!s6$JO1S1yO2S1z!so$a9S1{g00aSS1|g00b1S1}!sq+!sY$9O1S1~O2S20Q1CO3S21O2S2!~|%bQ!u82BQ1Cg00c\S23!to'S24!sB'sQ!s='!z'-!s%%GO1S25!t{$26O1S27O1S28O2Q1zO2Q1{Q1|Q1}!sg18O1S29O2S2:!tk&;O2S2<!tk$dg!tk9f1S2=!tk,>!tk-=!tk7!{R'27!tl%?!{0-2@O2S2A!tr3!sn+!vW$B!tj&CO2S2D!tj$g;!tj9hFS2E!tj,F!tj-!s=&!zp+!v8&S2G!yR%!u'$!vS$H!sJ-S2I!sg$!{M+wQ!xz&IO1S2JO2S2KO2S2LO2O2S2M!tm$i!xF:j\S2N!t%,O!tm-!s=&!|V+!tm+P!tm'C!sB-S2Q!s_$!s7&Q!tR%RO2S2SO2S2T!tU$k!x03E!tU%m2S2U!sq,V!tU-!s=&g00n=S2W!tZ0g00oHS2X!sU$!wr$!sG'!wg&Y!s='U!s=-!tI&!u{&Q!sz/E!sg-!vv+!#5z$4O1S2ZO1S2[O1S2\O2S2]O2!vm-!t4+!yP0!tH+!yP$^!tP&!s$%S2_!u;%b!v58110S2`!v5,a!to$!s7&!ti$fO1S2bO2S2cO2g012>!so93KS2d!tk,BQ!s4'!u]-;O1S2eO2S2f!#>i$14X!st2!sw,5fS2g!sw0!s4&Q!sd%!sU271S2h!sU0h!sU5!sR&8<S2i!sR0i!sR0!tk&9H!tk,g01:WS2jg01;3!s=0<?S2k!#3i+28!s<$=K!uO-2k!~=,2@!sF$>W!uo/!xJ$!}7/l!sZ$!}u5!#D2&1?c!sf5!|8-m!sf$!|n5!sf+@o!tn2!y['!zj,g01B;!ua0CHS2ng01DIS2oQ2o!#8D,tO2S2pQ1uO2S2qQ1sQ1t!s4&r!v;04g01Df!tK/nQ2qQ2r!vA04g01F!w--Q2l!sO-!v644!uN+G@!s[/m!s[-!v'4!s[,HM!t^8!v144g01IZ!sR2!uR,!u84Jg!sR>!u;5g01L4!sX>!u85g01MA!sX>!u88NNp!vv4!u/,!v|@O[p!v|4!sa/!w&>Ph!tv2!s^/!tv8R5!sX2!tg3!v0:SBp!uV4!sa5!tA5!ty+TOp!u\4!t83!sg@U\!sg-1E!|5-!#8@,2[!#>L$sO2S2t!|n$Vi!s^12AQ2q!s@$X8p!#E{%_f^f]O3f[fY!ud$YDf[O1g01ZT!sI'`f_f^O3S2uf\fZ!sL$[_f\!w9+g01\!#4`-!#;],vg01^5g01_OS2wQ2u!sT$`cS2x!sK'!sv$an!t;'af`f_O3S2yf]f[!sC$c;S2zQ1Zf]!#AWB4O1S2{O1S2|!v'%}O1!tW%~Q1xg01d>S30Q30g01d]S3!#Aw$32!#D832Q!sm$33O1S34O1S35O1S36O1!u7$e<S37Q1|g01fNQ2wQ2y!t7%O7g01gf!uC'bfaf`O3S38f^f\O4Q!u>%^!u>=!#Kw+2S39Q1xQ!tl811!#BF$3:O1S3;O1S3<O1S3=!sc%Q!tl'i3Q2wQ38!tl-jK!tl'cfbfaO3S3>f_f]!tl+_!w+C1Q!v}%!s$-2S3?Q2HQ!v{$Q32O1S3@O1S3A!sg-!#QI02ZO1S3B!so1!u/+kY!u/$>!u/-m2!u/'dfcfbO3f`f^!y7$n>S3CQ2YO1S3D!u<&a!#@V,!#Lh$!th$1!|p-!t;+nWQ2wQ1LfefdfcO3S3E!tF'!}:'201!tL$3Efaf_!vJ+a!~i-!t42!~y+!t4&21<S3Fg022US3GQ!t1,g023i!uQ'ffefdO3S3Hfbf`!t6+b!#38,!t61g0255S3Ig026LS3JQ3H!vg/27`S3KQ3G!s>&!t?&9:!t?'gfffeO3S3LfcfaO4g02:!uI$fc!s\$LO1O3g02;!#R5'hfgffO3fdfb!sU$<ZS3M!sX$dO2g02=g!sP'ifhfgO3S3Nfefc!sS$?4S3OQ1Zfe!y|$p!y5,!xy+2!y\'!s%%AO1S3PO1S3QO1S3RO1S3Sg02@6S3TQ3JQ3N!s]$5g02A!#[P'jfifhO3S3UfffdO4Q!tD%f!tD&28O2Q!sm$B[S3V!sm$U!sm+D3!sm'kfjfiO3fgfe!u5$EAS3Wfg!#=h$!v6$FE!sR'lfkfjO3fhffO4Q3Wfh!#@7/3g02GS!sS'mflfkO3fifg!sS%i!#>+/3g02Ha!sS'nfmflO3fjfh!sS%j!#:I53g02Io!sY'ofnfmO3fkfiO4Q3DQ3Wfl!#9[53!#Wi%iQ!#_++pfofnO3!tA$f!#X%&n!#Fq%{Q1=Q1mfoQ!#Vp%xQ1pO3S3X!xk$K=S3Y!#CQ0!~^+;O1S3!~T$[O1S3\O2S3]O1S3^O3!t&829!t&&_O2Q3Y!v@+O1S3`!sZ:!#Lm%fO1S3aO1S3b!sj&c!sj&3!sj,d!sj=!#6R$e!sb&fO2Q!sT?!#4z$g!sT&h!t8&`!t8,i!t|>3O1!s_&j!s_%!u9&!#6t312!#Y4$3kO!#63/O1S3lO1S3m!v2A3!~w$!t9%!x=$mQ!#\2&Q3nO2S3oO3!wL6H!sZ&p!sZ3pO2S3q!#P'+!#M-$!#cq%Q1Up-0Q1VQ1WftfrO2S3r!#cb&!#a7&!#a4%qQ1afpQ1bO5S3s!#aK-d!s=&O3Q!#b,+tfsfr!#b,4!s`1k!s`-lfrQ3r!#`d6!#`^&f0!uo,qQ3XO2Q!zU4rQ!zG%`!s>5c!y77rQ!yO9rQ!y9%i!s>5!xp$m!s>5nO2Q!wd1r!wE$Q!wE5!s_-s!u#:s!u#:s!u#:s!u#:s!u#:s!u#7s!u#7!yD9xfvO2S3t!yD:uQ1aft!yD&u!yD1t!yD5xfwfv!yD6!s`0k!s`-lfvQ3t!yDKu!w':v!w':v!w':v!w':v!w':v!w'7v!w'9!s]-w!te:w!te:w!te:w!te:w!te7w!te5!xh9|fzO2S3v!xh:yQ1afx!xh&w!xh1x!xh5|f{fz!xh6!s`0k!s`-lfzQ3v!xhKy!vi:z!vi:z!vi:z!vi:z!vi7z!vi7!s[-{!tK:{!tK:{!tK:{!tK7{!tK3!x48p+01Af~O2S3x!x7:}Q1af|!x7&y!x71|!x74!sw$p+01@f~!x=6!sf0k!sf-lf~Q3x!x=K}!vX:~!vX:~!vX:~!vX7~!vX5!sY,!uQ$!t49!sA&!t77!sA&!t:4!s>&!t=/!wm<Ep+01CO2S3z!wp9p+01BQ1a!wI$!wv&{!wv0!s@,!wy3!t'$D!t0%!w|5!sl0k!sl1l!s[$Q3z!x&J!tt%!v_<C!v_=C!v_:C!v_3!s]1D!sx=D!sx:D!sx/!wW<Ip+01GO2S3|!wW=F!wW&E!wW&}!wW4E!wW8!t'$H!t0%!wW5}!wW4E!wW1GQ3|!wWNF!vB=G!vB:G!vB1!s[1H!s[:H!s[,!vu<Mp+01KO2S3~!vu=J!vu&I!vu%40!vu4I!vu8!t'$!s0$K!vu5!sl1k!sl1!vu$KQ3~!vuNJ!u}:K!u},p!{#$!$#o'p+01Op+01N!t|$!sF%L!w\5M!#Ig&\!#Ig$41O2Q3Yg02LAS42!sh$O1O1!s`=1FQ3:O1S43!sh&4!sh$!#wC/3I!so'2!sqB1hO1S45!sq&6!t['MYS47!t[I11!t^&8O1S4!#P\%4:!sp'O1S4;!sp0!sm:2Q3aO1S4<O1S4=!sm&>!uR,!#[J%g02PIS4?!uW0!#;oARp+01PO2S4@!zX=O!zX&N!zX&A!zX4N!zX8!t'$Q!t0%!zX5A!zX4N!zX1PQ4@!zXNOQ!yH&Q!yC%P!wf9PQ!y,=Q!y,;PQ!xo&Q!xj%Q!t&<!xL%Q!xG%Q!xG6PQ!x%6Q!w|%Q!w|3!t,1Q!u1>R!u1;Q!u12R!u19Q!u12R!u16Q!u1>R!u1/!z,<Vp+01TO2S4B!z,=S!z,&R!z,&C!z,4R!z,8!t'$U!t0%!z,5C!z,4R!z,1TQ4B!z,NS!wS>T!wS;T!wS2U!wS9T!wS2U!wS6T!wS>U!wS1!t'1U!tR2V!tR9U!tR2V!tR6U!tR>V!tR,!x}<Zp+01XO2S4D!x}=W!x}&V!x}&E!x}4V!x}8!t'$Y!t0%!x}5E!x}4V!x}1XQ4D!x}NW!vt2X!vt9X!vt2Y!vt6X!vt>Y!vt/!t%1Y!t%2Z!t%6Y!t%>Z!zs,!wu:^p+01\O2S4F!wu=[!wu&Z!wu&G!wu4Z!wu8!t'$]!t0%!wu5G!wu4Z!wu1\Q4F!wuN[!vK2\!vK6\!vK>]!vK'p!#4_$!$AV5!uK$!xp&EQ1C!s`&_O!$?X&!s;%2!s;1!$4u$s!sS,!sH1!$$S&!s}-!#3y$!s}23V!s}9!sS+!sH1R!s}0{!#qr$QaS4H!sU'!tH2!t6$!si+Q3T!ss-E!s5,!$0z,!tl+2o!sF-!tT/!u?3!vA+;!s>-B!s5,Q2e!s}-1C!}0&!sO,!s5'!$$7%!sn-!s$9!{_<cp+01aO2S4I!{_=`!{_&_!{_&J!{_4_!{_8!t'$b!t0%!{_5J!{_4_!{_1aQ4I!{_C!z=-a!z=7b!z=:b!z=+b!z=Bb!z=7b!z=:b!xg+b!z=;Q!z8%b!z8@b!z8+b!z81b!z8B!tO3!u:3!z81b!z81b!z8<b!z81b!z82b!z8?!wW1c!wW:c!wW+c!wWBc!wW7c!wW:c!v-+c!wWBc!wW@c!wW+c!wW1c!wWB!tO3!u:3!wW1c!wW1c!wW<c!wW1c!wW2c!wW;!~g<gp+01eO2S4K!~g=d!~g&c!~g&L!~g4c!~g8!t'$f!t0%!~g5L!~g4c!~g1eQ4K!~gI!yW$e!yy:f!yy+f!yyBf!yy7f!yy:f!xP+f!yyBf!yy@f!yy+f!yy1f!yyB!tO3!u:3!yy1f!yy1f!yy<f!yy1f!yy2f!yy=!w@4g!w@+g!w@Bg!w@7g!w@:g!uo+g!w@Bg!w@@g!w@+g!w@1g!w@B!tO3!u:3!w@1g!w@1g!w@<g!w@1g!w@2g!w@9!~9<!|a$iO2S4M!~9=h!~9&g!~9&N!~94g!~98!t'$j!t0%!~95N!~94g!~91iQ4M!#F[E!yb-i!yb+i!ybBj!yb7j!yb:j!x9+j!ybBj!yb@j!yb+j!yb1j!ybB!tO3!u:3!yb1j!yb1j!yb<j!yb1j!yb2j!yb;!vi1k!vi7k!vi:k!u@+k!viBk!vi@k!vi+k!vi1k!viB!tO3!u:3!vi1k!vi1k!vi<k!vi1k!vi2k!vi7!}K<op+01mO2S4O!}K=l!}K&k!}K&P!}K4k!}K8!t'$n!t0%!}K5P!}K4k!}K1mQ4O!#<^G!vw%m!y37n!y3:n!wb+n!y3Bn!y3@n!y3+n!y31n!y3B!tO3!te+!y38n!y31n!y3<n!y31n!y32n!y39!vR1o!vR:o!u%+o!vRBo!vR@o!vR+o!vR1o!vRB!tO3!te+!vR8o!vR1o!vR<o!vR1o!vR2o!vR5!|];23p+021O2S4Q!|]<20!|]&o!|]&R!|]4o!|]7!t'%2!t0%!|]5R!|]4o!|]021Q4Q!|]IV!t2%!xt822!wK'22!xtA!sP$!xt<!sn%T!sn-E!s5,!xt?!tO4!te+!xt7!s>'B!s5,!xt9!sO-!s5'!xt/!sE%O!|F5!v;13!tj+3!v;B3!v;@3!v;+3!v;13!v;B!tO3!te+!v;83!v;13!v;<3!v;13!v;23!v;3!|/<!se$5O2S4S!|/=4!|/%23!|/&T!|/3!s@&!|/3!t'$6!t0%!|/5T!|/3!sl-!|/$5Q4S!#D3J!vv%5!w4+5!x]B6!x]@6!x]+6!x]16!x]B6!tO+6!x]-6!x]:6!x]16!x]<6!x]16!x]26!x]5!ud17!ud@7!ud+7!ud17!udB7!ud+7!ud-7!ud:7!ud17!ud<7!ud17!ud27!ud1!{A<!sS$9O2S4U!{A=8!{A&7!{A&V!{A47!{A8!t'$:!t0%!{A5V!{A47!{A19Q4U!{AH!x-%9!x-@:!x-+:!x-1:!x-B:!x-+:!x--:!x-::!x-1:!x-<:!x-1:!x-2:!x-3!uD1;!uD+;!uD1;!uDB;!uD+;!uD-;!uD:;!uD1;!uD<;!uD1;!uD2;!uD/!zJ<?p+02=O2S4W!zJ=<!zJ&;!zJ&X!zJ4;!zJ8!t'$>!t0%!zJ5X!zJ4;!zJ1=Q4W!zJC!wf-=!wf+=!wf1=!wfB>!wf+>!wf->!wf:>!wf1>!wf<>!wf1>!wf2>!wf1!ta1?!ta+?!ta-?!ta:?!ta1?!ta<?!ta1?!ta2?!ta,!yG<Cp+02AO2S4Y!yG=@!yG&?!yG&Z!yG4?!yG8!t'$B!t0%!yG5Z!yG4?!yG1AQ4Y!#F7D!w'+A!w'+A!w'-A!w':B!w'1B!w'<B!w'1B!w'2B!w'/!t44C!t41C!t4<C!t41C!t42C!t4'!x7<Gp+02EO2S4[!x7=D!x7&C!x7&\!x74C!x78!t'$F!t0%!x75\!x74C!x71EQ4[!~XH!vV+E!vV1E!vV<F!vV1F!vV2F!vV'g02S7!s>,G!sw$g02S^S4]g02T>S4^O1g02TjS4_Q!s3&UJS4`Q1|!s3%hS4a!s3'VFS4bg02VjS4c!s;'WUS4dg02X4S4eQ4eg02XTS4fg02Y4S4g!#~=$Y_S4hQ1|!$fd&!tl$ZBS4iQ!s>&xO2S4jO4g02ZiS4kO7g02[IQ!t8&Q4fO2S4lg02[kf0f2g02\]S4mQ1Ug02]7S4nO2S4oQ1{!s9&Wf0f2O2Q4nO3dg02^C!t7$Cf1O3O4S4pi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q1B!$hs+xO2f0i247__arith!sI$4Q4]!ve$Q!vm&Q!vh&Q!vc&Q4b!uG,dQ!vO$Q4fQ!vE$!v$'CO2S4qg02^bS4r!s<&2eO2S4sO4Q4kO7Q4lQ4!tt%1!tz%!tq'!y>$!sS%tf0!td%O5!ym,!xt%!yV%!yL/H!yk$2f!%46+2_IS4u!sH3!%4~%!wt$v!z~0I!sF/!t$-J!zN%!%I\-!s^&!sl%wQ2jg02`1S4x!s\,KO1f1O3pB0000i252Ha!|I$5Q!sW$!sh'w!sX0!t60!sR$!u6$!v,%yQ4vQ4t!tp&!u`,!s+%S4z!t$&!tT%2e!tM,!tG%S4{!tJ02!zO$|!t>/S4}!x0$|!{[%`US4~Q4^g02a5S50g02aaS51!sD%bJS52Q1|Q3PO2S53Q!s?$Q!s:&@O2!s1'1O2S54O3O3g02c3S55O2!z#'O3Q!}p,c_S56!t'%d=S57Q1|f2O2S58f1Q!s5%3O2S59O4Q!~4,d[S5:!zT8!s=:!{&?g02e?S5;!uz$!%Ku%2S5<Q4iQ!z|+S5=g02ebS5>Q4e!{|C!ss&1!ss+?Q4ig02fDS5@!|E$jQ1<O3S5A!t-&O8Q!t$'!u99g02fgS5B!uUTQ4qQ4r!ta'!vk$C!uK+D!u>BCQ4iQ5?!sV+EO7!tvBQ!tq^<!t6+FQ5=!t9/!sz9!u5J!w&'S5GO7S5HO8O8O8!#4>:i264__x!#;<$6i274__x2!s4$7i284__x3!s4$8!|F+Q1Bf!#4Q$S5IQ1Bf3!|x%5J!#3B&!#;T%f!x{$K!sV$f3!#;o/!{M%L!sd&!#<3'5LQ5J!~U1!}t-6!s+$7!s+$8f0!#3b/MO1O2!s2,!#<h%MO1f5f6f7O6!#6g$i296__sat!#6w$9i2:!s6%!v3%:i2;!s6%!v=%;i2<!s6%3!s6$<i2=1H!s1$=!#>32G!#>30GO!%G7&p!#LL$!%XI5!#7;$!#Z=+g02gKS5MQ1|Q3F!#7A'!#R\2{!x\$!sL%K!sL-!#[60EQ1Cg02h]S5N!sK-!s@,j8S5O!s@1!#\?&!sX+Q!sH0Q!t/7kTS5P!t/8m0S5Q!t/:!sX'Q!sH0!u81|!yE,0O2S5RQ1Bf0!tU,2O2S5S!wN,37!vW,L!#:<$S5T!w[%5TQ3\!#9t+i2>1i!y_$>!t9,!t/+!#O-,S5U!t/4K!t/0V!t/&V!t/0!t&-!v/,nMS5W!ue-BQ!s5+!%NV72oiS5X!sW1X!sW?31FS5Y!sW1Y!sW6Eg032_S5ZQ2KO1S5[g033<S5\!sa1!s5'Q2KO2!s$=!#Iu;Mp+02KO2S5]!#Iu<!$cO%2!$cO%5^!#Iu3!$cO7!t'%!s0$!$cO5!sl1k!sl1l!s[$Q5]!#\sG!}E/L!}EHM!}E;!|f&M!|70!|q&M!};:M!};+M!};;!|\&!s}3Q!s}:!sS'!sH1!}13!|g;O!{^'_!y;&_!{^;|Q!|J;!sj+`!sj&`!|JB!|6&M!|E1M!{l8!|1&M!|@1!sR;Y!sR1Y!sR6EQ5[!{r&M!|%1M!|%F!y77N!y7BN!y77N!y7:N!y7+N!y7BN!y77N!y7:N!y7+N!y7QP!xK'a!vI&a!y7U!sj+b!sj&b!y7IN!y71N!y7?N!y71N!y7?N!y71N!y7<N!y71N!y7B!#68;!w?$OO2S5c!#68<N!#68%M!#68%d!#683M!#687!t'$!xS$O!#685d!#683M!#680OQ5c!#68N!x@'O!{Y?Q!{Y7Q!{Y:Q!{Y+Q!{YBQ!{Y7Q!{Y:Q!{Y+Q!{YQS!zm'!#Te%5e!{YU!sj+f!sj&f!{YIQ!{Y1Q!{Y?Q!{Y1Q!{Y?Q!{Y1Q!{Y<Q!{Y1Q!{YD!xg1R!xg7R!xg:R!xg+R!xgBR!xg7R!xg:R!xg+R!xgQT!w{'g!uy&g!xgU!sj+h!sj&h!xgIR!xg1R!xg?R!xg1R!xg?R!xg1R!xg<R!xg1R!xg@!#5@;Up!{c$2S5i!#5@<R!#5@%Q!#5@%j!#5@3Q!#5@7!t'$T!t0%!#5@4j!#5@3Q!#5@0SQ5i!$3kG!z\%T!{17U!{1:U!{1+U!{1BU!{17U!{1:U!{1+U!{1QW!zE'k!xC&k!{1U!sj+l!sj&l!{1IU!{11U!{1?U!{11U!{1?U!{11U!{1<U!{11U!{1B!xP1V!xP:V!xP+V!xPBV!xP7V!xP:V!xP+V!xPQX!wd'm!ub&m!xPU!sj+n!sj&n!xPIV!xP1V!xP?V!xP1V!xP?V!xP1V!xP<V!xP1V!xP>!#4Y;!t1$WO2S5o!#4Y<V!#4Y%U!#4Y%p!#4Y3U!#4Y7!t'$!ug$W!#4Y5p!#4Y3U!#4Y0WQ5o!#4YH!zP$X!zr:Y!zr+Y!zrBY!zr7Y!zr:Y!zr+Y!zrQ[!z-'q!x+&q!zrU!sj+r!sj&r!zrIY!zr1Y!zr?Y!zr1Y!zr?Y!zr1Y!zr<Y!zr1Y!zr@!x94Z!x9+Z!x9BZ!x97Z!x9:Z!x9+Z!x9Q\!wM's!uK&s!x9U!sj+t!sj&t!x9IZ!x91Z!x9?Z!x91Z!x9?Z!x91Z!x9<Z!x91Z!x9<!#4';]p!{1$2S5u!#4'<Z!#4'%Y!#4'%v!#4'3Y!#4'7!t'$!th$[!#4'5v!#4'3Y!#4'0[Q5u!#OxG!z[+\!z[+\!z[B]!z[7]!z[:]!z[+]!z[Q_!yo'w!wm&w!z[U!sj+x!sj&x!z[I]!z[1]!z[?]!z[1]!z[?]!z[1]!z[<]!z[1]!z[>!wb1^!wb7^!wb:^!wb+^!wbQ`!vv'y!tt&y!wbU!sj+z!sj&z!wbI^!wb1^!wb?^!wb1^!wb?^!wb1^!wb<^!wb1^!wb:!#3=;!~m$_O2S5{!#3=<^!#3=%]!#3=%|!#3=3]!#3=7!s[$`!t0%!#3=4|!#3=3]!#3=0_Q5{!#@BH!yW$`!z+7a!z+:a!z++a!z+Qc!y@'}!w>&}!z+U!sj+~!sj&~!z+Ia!z+1a!z+?a!z+1a!z+?a!z+1a!z+<a!z+1a!z+<!wK1b!wK:b!wK+b!wKQd!v_&60!t]%60!wKU!sj+!uI&61!wKIb!wK1b!wK?b!wK1b!wK?b!wK1b!wK<b!wK1b!wK8!~O<ep!z?$2S62!~O=b!~O&a!~O%63!~O4a!~O8!t'$!sF$c!~O5!sl1k!sl1!~O$cQ62!~OI!yK$d!ym:e!ym+e!ymQg!y%'4!y%&4!ymU!sj+5!sj&5!ymIe!ym1e!ym?e!ym1e!ym?e!ym1e!ym<e!ym1e!ym:!w44f!w4+f!w4Qh!vH'6!vH&6!w4U!sj+7!sj&7!w4If!w41f!w4?f!w41f!w4?f!w41f!w4<f!w41f!w46!}y<ip!y~$2S68!}y=f!}y&e!}y&9!}y4e!}y8!t'$h!t0%!}y59!}y4e!}y1gQ68!#IaK!yV$h!yV+h!yVQk!xj':!xj&:!yVU!sj+;!sj&;!yVIi!yV1i!yV?i!yV1i!yV?i!yV1i!yV<i!yV1i!yV8!v]@l!uq'<!uq&<!v]U!sj+=!sj&=!v]Ij!v]1j!v]?j!v]1j!v]?j!v]1j!v]<j!v]1j!v]4!}3<mp!yM$2S6>!}3=j!}3&i!}3&?!}34i!}38!t'$!|V$k!}36?!}34i!}31kQ6>!}3C!y#=n!x;'@!x;&@!y#Uo!sj'A!sj&A!y#Im!y#1m!y#?m!y#1m!y#?m!y#1m!y#<m!y#1m!y#6!uo?30!uo'B!uo&B!uoIn!uo1n!uo?n!uo1n!uo?n!uo1n!uo<n!uo1n!uo2!{n;31p!x]$2S6C!{n=n!{n&m!{n&D!{n4m!{n7!t'$30!t0%!{n5D!{n4m!{n1oQ6C!{nF!x9:2!x9'E!x9&E!x9H31!x90!&R{$!x9:!sR-X!sR?Y!sR1Y!sR6!x9,!sO-!s5'!x92!u%42!u%12!u%?2!u%12!u%?2!u%12!u%<2!u%12!u%0!z:<5p+033O2S6!%fx<32!z:%31!z:&!%fx3!s@&!z:3!t'$4!t0%!z:5!%fx3!sl-l!s[$Q6!%fxC!wK14!wK14!wK?5!wK15!wK?5!wK15!wK<5!wK15!wK2!tS46!tS16!tS?6!tS16!tS<6!tS16!tS-!xv<9p+037O2S6H!xv=6!xv&5!xv&I!xv45!xv8!t'$8!t0%!xv5I!xv45!xv17Q6H!xvL!vf$8!vu18!vu?9!vu19!vu<9!vu19!vu0!s}4:!s}1:!s}<:!s}1:!s}+!wr<=p+03;O2S6J!wr=:!wr&9!wr&K!wr49!wr8!t'$<!t0%!wr5K!wr49!wr1;Q6J!wrL!v8$<!vG1<!vG<=!vG1=!vG+p+02FQ!&`z$!v9&!sb$!$g`$34Yg0350S6L!s9%O2g035PS6M!s6%f1f0O4g0360O3S6N!&_y$p+03?Q1sQ3]f1O2S6OQ3Sg037AS6PQ1<!&Vp/1\Q15f!~E&S6QO5!#;#$i2?1opB112?i2@1r!s1$@Q1A!t2,<!t2%!&\},!':[%S6RO2S6SQ3S!&ZQ+5!sb;3ZO!tt$T!sU$~!sO=!&Z]+!&eN$!t8$UO2S6VQ3SQ5ZQ!&k+21Q!&nm&O1S6W!t%C4<!sz%X!t_%Y!vU&kS6Z!&\#3!s/$!&[}56[!u7GgO1S6\O1S6]!tn%S6^Q3S!sK-1!&]G0!s;-!z5$!t=+!'>c1S6`!w0>5!t9%aQ3SQ3l!sO>!zo$S6b!wY$o!$b2+2HO2S6c!s`=!%;/$S6d!uD$!&o[=!s%13aO1S6e!uB1O!v8&f!t==!v]$2S6g!tw&!'/>/4!sB%h!u^>!sI&i!t|6!#:&$S6j!x>>:O1S6kO2S6l!vq$9!tx>\!su%m!sO$?!sO;~O2S6n!t]3!|^%oO5!sX529O2S6p!w5=1Q1]!vl/qO5O2!s$;!#7_;Bp+03@O2S6r!#7_<?!#7_%>!#7_%s!#7_3>!#7_7!t'$A!t0%!#7_4s!#7_3>!#7_0@Q6!&bgC|Q1|Q!#5w-AQ6OQ3SQ!#5H+!#5C$!#5>5?Q!#4y??Q!#4i9?Q!#4G$!#4#3?Q6Y!s?$[!s?5!~e$!}{4?Q!}k:?Q!}[%!}J4?Q!}:%!|L4?Q!|<%!{~4?Q!{n%!{X4?Q!{E:?Q!{5:?Q!{&%!zq1?Q!zf%!zAC!so-@!wAA@!wA;@!wA;@!wA;@!wA;@!wA;@!wA;@!wA;@!wA;@!wA;@!wA;@!wA;@!wA8@!wAF!~Z<Fp+03DO2S6t!~Z=C!~Z&B!~Z&u!~Z4B!~Z8!t'$E!t0%!~Z5u!~Z4B!~Z1DQ6!&g}B!u{+B!ycAC!yc;C!yc;C!yc;C!yc;C!yc;C!yc;C!yc;C!yc;C!yc;C!yc;C!yc;C!yc8C!ycH!sm-D!vx;D!vx;D!vx;D!vx;D!vx;D!vx;D!vx;D!vx;D!vx;D!vx;D!vx;D!vx8D!vxD!}[<Jp+03HO2S6v!}[=G!}[&F!}[&w!}[4F!}[8!t'$I!t0%!}[5w!}[4F!}[1HQ6v!}[KF!yB;G!yB;G!yB;G!yB;G!yB;G!yB;G!yB;G!yB;G!yB;G!yB;G!yB;G!yB8G!yBF!sk-H!v];H!v];H!v];H!v];H!v];H!v];H!v];H!v];H!v];H!v];H!v]8H!v]B!|w<Np+03LO2S6x!|w=K!|w&J!|w&y!|w4J!|w8!t'$M!t0%!|w5y!|w4J!|w1LQ6x!|wKJ!y#;K!y#;K!y#;K!y#;K!y#;K!y#;K!y#;K!y#;K!y#;K!y#;K!y#8K!y#D!si-L!vB;L!vB;L!vB;L!vB;L!vB;L!vB;L!vB;L!vB;L!vB;L!vB8L!vB@!|A<Rp+03PO2S6!&ui<3!&eg%3!&eg%6!&ui33!&eg7!t'%Q!t0%!|A5!&ui33!&eg03PQ6z!|AKN!xd;O!xd;O!xd;O!xd;O!xd;O!xd;O!xd;O!xd;O!xd;O!xd8O!xdB!sg-P!v#;P!v#;P!v#;P!v#;P!v#;P!v#;P!v#;P!v#;P!v#8P!v#>!{c<Vp+03TO2S6!&yu<3!&gE%3!&gE%6!&yu33!&gE7!t'%U!t0%!{c5!&yu33!&gE03TQ6|!{cKR!xI;S!xI;S!xI;S!xI;S!xI;S!xI;S!xI;S!xI;S!xI8S!xI@!se-T!ud;T!ud;T!ud;T!ud;T!ud;T!ud;T!ud;T!ud8T!ud<!{,<!s^$XO2S6!&~,<3!&iM%3!&iM%7!&~,33!&iM7!t'%Y!t0%!{,47!&~,33!&iM03XQ6~!{,KV!x-;W!x-;W!x-;W!x-;W!x-;W!x-;W!x-;W!x-8W!x->!sc-X!uI;X!uI;X!uI;X!uI;X!uI;X!uI;X!uI8X!uI:!zO<^p+03\O2S71!zO=!&l#%3!&l#%72!zO4!&l#7!t'%]!t0%!zO52!zO4!&l#03\Q71!zOKZ!wk;[!wk;[!wk;[!wk;[!wk;[!wk;[!wk8[!wk<!sa-\!u-;\!u-;\!u-;\!u-;\!u-;\!u-8\!u-8!yq<bp+03`O2S73!yq=_!yq&^!yq&4!yq4^!yq8!t'$!s`$`!yq64!yq4^!yq1`Q73!yqK^!wP;_!wP;_!wP;_!wP;_!wP;_!wP8_!wP:!s_-`!tk;`!tk;`!tk;`!tk;`!tk8`!tk6!y;<fp+03dO2S75!y;=c!y;&b!y;&6!y;4b!y;8!t'$e!t0%!y;56!y;4b!y;1dQ75!y;Kb!w5;c!w5;c!w5;c!w5;c!w58c!w58!s]-d!tP;d!tP;d!tP;d!tP8d!tP4!x]<jp+03hO2S77!x]=g!x]&f!x]&8!x]4f!x]8!t'$i!t0%!x]58!x]4f!x]1hQ77!x]Kf!vr;g!vr;g!vr;g!vr8g!vr6!s[-h!t5;h!t5;h!t58h!t52!x#<np+03lO2S79!x#=k!x#&j!x#&:!x#4j!x#8!t'$m!t0%!x#5:!x#4j!x#1lQ79!x#Kj!vW;k!vW;k!vW8k!vW4!sY-l!sr;l!sr8l!sr0!wI;42p+040O2S7;!wI=o!wI&n!wI&<!wI4n!wI7!t'%1!t0%!wI5<!wI4n!wI040Q7;!wIKn!v<;o!v<8o!v<2!sW,40!sW740!sW-!vk<6p+044O2S7=!vk<43!vk%42!vk&>!vk3!s@&!vk3!t'$5!t0%!vk5>!vk3!sl-!vk$4Q7=!vkJ42!uy83!uy-g038Ip!$@h$48p+047!tr0!}/'7!tq$!'4S+45!'u_-Q!+MB%xO2d!uF$!'m[2!sX/29!sX,29!sX+`!sX=3b!sX,3b!sX+d!sX>e!sX-e!sXHg!sX-g!+OU$7?O!'YP745Q1rO!'U:7!u\,\!u\-\!tP+!'JC%46O1!$jW'!sd643!sd,43!sd-!'Cz3!sp$2!sr@5!sr-5!tX/7!tXG!wt-49!sd/;!sd0!sa7=!sa-=!u;2!':u/!u;,!#F-+O!#F8/!t-/6!'tW8!sA&_!yc:6!'i,8!sA&f!sA=!'_E946!'[/;46!'Oy047!w&96!'IA<!sY$2!s[:!'Cw-!t&>!'?O-!sM,!sJ1!'?O:!tN,!wV7!#659!t7$9O2S7!'U'<4!&V%%4!&V%%7!'U'34!&V%7!t'%:!t0%!#654!'U'34!&V%049Q7!'U'M48!yz=9!yz=9!yz=9!yz=9!yz=9!yz=9!yz2:!xv99!yz>:!yz;9!yz2!t&=!yz0:!yz69!yz>:!yz?!t91:!w;=:!w;=:!w;=:!w;=:!w;=:!w;2;!v79:!w;>;!w;;:!w;2!t&=!w;0;!w;6:!w;>;!w;;!~5<!s]$=O2S7!'Y3<4!&Yl%4!&Yl%7!'Y334!&Yl7!t'%>!t0%!~55!'Y334!&Yl04=Q7!'Y3M4<!y]==!y]==!y]==!y]==!y]==!y]2>!xY9=!y]>>!y];=!y]2!t&=!y]0>!y]6=!y]>>!y]=!t71>!vv=>!vv=>!vv=>!vv=>!vv2?!ur9>!vv>?!vv;>!vv2!t&=!vv0?!vv6>!vv>?!vv9!}S<Cp+04AO2S7!']a<4!&]x%4!&]x%7!']a34!&]x7!t'%B!t0%!}S5!']a34!&]x04AQ7!']aM4@!y@=A!y@=A!y@=A!y@=A!y@2B!x<9A!y@>B!y@;A!y@2!t&=!y@0B!y@6A!y@>B!y@;!t51B!vY=!'~z<4B!vY=B!vY2C!uU9B!vY>C!vY;B!vY2!t&=!vY0C!vY6B!vY>C!vY7!|q<Gp+04EO2S7!$zc<4!&bZ%4!&bZ%7!$zc34!&bZ7!t'%F!t0%!|q5!$zc34!&bZ04EQ7!'b]M4D!x{=E!x{=E!x{=E!x{2F!ww9E!x{>F!x{;E!x{2!t&=!x{0F!x{6E!x{>F!x{9!t31F!v<=!+'w<4F!v<2G!u89F!v<>G!v<;F!v<2!t&=!v<0G!v<6F!v<>G!v<5!|7<Kp+04IO2S7!$}|<4H!|7&G!|7&!$}|3!s@&!|73!t'$J!t0%!|75!$}|3!sl-!|7$IQ7H!|7NH!x^=I!x^=I!x^2J!wZ9I!x^>J!x^;I!x^2!t&=!x^0J!x^6I!x^>J!x^7!t11J!uw=J!uw2K!ts9J!uw>K!uw;J!uw2!t&=!uw0K!uw6J!uw>K!uw3!{U<Op+04MO2S7!%%_<4L!{U&K!{U&!%%_3!s@&!{U3!t'$N!t0%!{U5!%%_3!sl-!{U$MQ7J!{UNL!xA=M!xA2!+3E84M!xA>!+4d:4M!xA2!t&=!xA0!+3~54M!xA>N!xA5!t/1N!uZ2O!tV9N!uZ>O!uZ;N!uZ2!t&=!uZ0O!uZ6N!uZ>O!uZ1!zs<Sp+04QO2S7L!zs=P!zs&O!zs&M!zs4O!zs8!t'$R!t0%!zs5M!zs4O!zs1QQ7L!zsNP!w|2!+5384!+4+=4!+4+:4!+4+14R!t&<!w|0!+4+54!+4+=4R!w|3!t,1R!u1>S!u1;R!u12S!u19R!u12S!u16R!u1>S!u1/!z,<!s'$UO2S7N!z,=T!z,&S!z,&O!z,4S!z,8!t'$V!t0%!z,5O!z,4S!z,1UQ7N!z,NT!wS>U!wS;!+4c14!+4c84!+4c14!+4c54!+4c=4V!wS1!t'1V!tR2W!tR9V!tR2W!tR6V!tR>W!tR,!x}<[p+04YO2S7P!x}=X!x}&W!x}&Q!x}4W!x}8!t'$Z!t0%!x}5Q!x}4W!x}1YQ7P!x}NX!vt2Y!vt9!+5414!+5454!+54=4Z!vt/!t%1Z!t%2[!t%6Z!t%>[!zs,!wu:_p+04]O2S7R!wu=\!wu&[!wu&S!wu4[!wu8!t'$^!t0%!wu5S!wu4[!wu1]Q7R!wuN\!vK2]!vK6]!vK>^!vK'g039!u+%!+yq,vp+04aQ!,0m&p+040O6!$&Q+!,0Q9!%;T&S7TO2S7UQ3AQ1D!sr$!+|B$3:!ub$bp+04`p+02kp+02_g03<OQ!'0N%!sV$!+,_'!s5+Q1KO2!v|&!$/q$1!%FX&!xK%!s{%O2S7V!sa%7V!#<7%`!ub$!wT%!s=$3V!s=+!s;,!tG-g03<jS7W!vl$|!sC$CO3Q2X!s7&!s}+!s>%!s;%!s{+Q!,Fh-!t0&!ty1c!v1%2S7X!ty&X!sz&a!ty1X!s|&!+34-7X!ty&!+&t$!tt,X!tt8a!tt7a!tt2!|@<e!t7%2S7!'D_<4!%|c%4!%|c%7Z!|@4!%|c7!t'%!sF$!%|c5!sl1k!sl1!y\$cQ7!'D_C!w>'7Y!w/&!#B;&c!w/0!uc%f!t^$O2S7[!vF&d!w>/[!w>&f!w>2[!w>8d!w>7d!w>4!tM-g!v2$O2S7\!sU&e!tM/\!tM&g!tM2\!tM8e!tM7e!tM0!xc<i!t5%2S7!&z<<4!%wM%4!%wM%7!&z<34!%wM7!t'%h!t0%!xc5!&z<34!%wM04gQ7!&z<CEQ7]!uh&!+'h/!uS$j!tN$O2S7_!vo&j!vo2_!vo8h!vo7h!vo2!t6-!u3$iO2S7`!t6&k!t62`!t68i!t67i!t6-!w}<m!t3%2S7a!w}=!%r?%4!%r?%7b!w}4!%r?7!t'%!wH$!%r?5!sl1k!sl1!s[%Q7a!w}Fa!vI&m!vI1!uV%n!tQ$O2!vU8l!vU7l!vU-g03=CS7c!t0&oO!+'_%!t:%g03=jS7dQ1B!sG9Q1E!s5,!sI,!wW$!s]-50!s]+n!s]1n!s]'50!s?%!x4952!sI%2S7e!x4=!$F7%4!$F7&f!x44!$F77!t'%1!t0%!x45f!x44!$F7050Q7e!x4C!v#'1!v#+!'vw$!w@'5!'r7'!v#&!v\/!sB3!'[e&!vu$!sI+!w;4!'ou'51!s]11!s]+3!w;@5!sI%2S7g!w;<5!%k^%5!%k^%7h!w;35!%k^7!t'%4!t0%!w;5h!w;35!%k^053Q7g!w;?S7i!w>/4!v&+2!{?&>JS7j!wR%!vH$!sN%5!sD'lS7kQ1B!sG9Q!#Ba&55!x>'!vi%g03?PS7l!s]9O3Q!sA+4!sA+!%jH%UQ!t?/5!sE+7!t?17!t?+!tX&!~i%UQ1|Q7l!uZ&7O1!s9%f!sS'7!sv+9O1!vP-000S7mO2!s_-7m!sF1!s^,O3f1!tq,6!sy+8O1O2S7ng03?mS7o!,cl17pQ2V!#?X%!s7%q!s4&2^!%w+,!tY$rQ7!,@m-!sT$s!sb'!s=&O2Q!sh,!,s51S7t!'OJ%1yO2S7uQ!'QK'1!&Ov%1CQ1z!s\3v!'OR/1yf!'OR27w!'Pv0!sh/!sF$x!'Pj&sO2S7y!tF,2s!tF+2t!tF3!'Pr1s!tF5!'Pr1t!tF3|Q!'TB,5!%`}$7}Q!'T:05!'f7'!'S&05!'dM%!tc1~!tc0!sO%@!%|4$!tj080!'T&:5@!tV$81!t|282!vD'\O2S83!vD-\!vD,]!t_284!vD1\!tX5!'U\0!sh0!sF$6!tF'JO2S87!tF-J!tF,K!tF38!tF1J!tF59!tF1K!tF3:Q4yQ4zQ4{Q4}Q7o!#P,,~O2S8;!s`'!,HL&2S8<!{E-B!ta3=!sk$!,Li'9O2S8>!sT'!,w9+8?!s:'9!#3D%CQ2:!ss3@p-0p-!%_;&!s%%!']G256Q1|!s+6!']_%f4!s<'7Q1|f4O2S8Af3!sE'O4S8BO4f4!s7,f1!sh;8!sM/O4S8C!s`1S8D!'^v'!'W1U!'TT%3BO2S8EQ4i!'Rr,8F!'T$B!t$A<Q4iQ8E!su+G!'VoC3@^S8H!u;\!w/$Ig03ABS8JQ4q!tI+Kg03AiS8L!t&U8EQ!sr1M!tZG6!~&$N!sa2OO7S8P!'Wx~8I!t;&g03BMS8Q!sX7f6O6S8RO7S8S!xQ`!tB&N!uW+T!sug!yH,U!su+!u?:7O6S8V!'YU$O8O8S8W!'Y^<pB0126!s+$7!s+$8i2A4__x4!s4$Ai2B4__p!#Ae$Bi2C4__p!'Y~$C!~s61Bf1f0O2S8X!s2%2!#KO,f5Q1CO3S8Y!#KE'f3!s9&Z!s6&4!s6&[O2O2S8\!#W&'f6O2S8]f7O2S8^Q8]Q8]f;!#4U-!s+>!'ZB1!s+$A!s+$B!s+$Cf0!#AW8HO!#AO&!'i;$!s<6!#A;7J!#b+$!#R+%5J!sR%2S8_!su/S8`Q8_!s{7!sm,fAfHfKfTp+03Gp+03SO<!'[z&D:!'[j$6225!s:$Di2E!s:,!'\J$Ei2F!s:,7!s:$Fi2G!s:,8!s:$Gi2H!s:,9!s:$Hi2I!s:+3!']2$Ii2J!s:,!yc%Ji2K!s:,!yq%Ki2L!s:,!']>$Li2M!s:,4!s:$Mi2N!s:,!u>%Ni2O!s:,!u>%Oi2P!s:,!u>%Pi2Q!s:,!u>%Qi2R!s:,!u>%Ri2S!s:+4!u>%S!{'$=f0O1!wo$!#Ex&!#F4+O2S8aQ7j!#GS-!#Fa'2!#HU%!sB9!sw+9!#Jn'!#Hn$!#HI0!sX,!#Ii$!sA%8!sA+!&0=%U!t:09!sE+;!t:1!+0:'!tS'!{8,f!s@';!sc+=!zy:=!#I6+!sY%:!sY+<!v2%bQ7pQ7rQ7sQ7tQ7uQ7vQ7wQ7xQ7yQ7zQ7{Q!#ED1A!s_%c!#ED2!'~m'!#DD1C!sV%d!#?n2e!#EG5D!#EG6f!#EG;DO!#FG0!sU$gQ83Q84Q85Q86Q87Q88Q89Q!#Bt18;Q8=Q8>Q8@!#ACN!#@M&2!#@]:9!#@]0O4S8h!#A3;!sd4!s+$8A!#A60i!sy5jO4S8k!#AN`C!#AC1l!#ACe!'on'!srC!#A;\11Q4!#Q2$8m!#?d1nQ!#A69!#@aCC!sp2oO7O7S8p!#@V}m!t;+qQ!#@9$r!t<DD!vuD!#?7+!ugF!xk-sO8S8t!#?N+!#?IL!#?A$!#?9$!#?$50f!wq$uQ1Bf2!s2%vQ7WQ!#>v$8[!#>i%!#cP$S8wO2O2Q8^!#>f%4O2S8x!s3&7O2S8y!sW&6f7!,py&!#>p^!#eC$!#=o$Np+05LO2S8z!#9-%L!y~%{Q!s8/!#6>%N!#7G'LO1fAfIfOfXp+0!&PN$WO;!vO$!#;]$D!s+$E!s+$F!s+$G!s+$!'rD$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$Si2T2H!#6%$T!#;E0<!to+:!u=%|!#89G8cQ8eQ8fQ!#6GTQ!#6DD!#5H&!s6'8C!#5c;8B!#P$2}!s,%~!#5NB!#3c9!~~=!#3}E2|O2S90!#3-09!+$CG2[O2S92!sa23O7O7S94!}gP!+#M'95!}ZUS96!wh07WQ8Z!#I4+!#m6$S97Q!}<%S98!s@'f1O3S99!|_AS9:f0Q8z!{|,!|B7fOO!#DE$!|$~!|$%!{z,i2U1bn200212U!#A[%11000!s'$i2V2b!#Du$V!s+$U!#D{+!s[<!sU/!#ts&g!u\&5O!vM$;eQ9;g03C1S9<!w9$!sD$6O1!s3$!#kE2!wF%2S9=!#k875!#k8%4!#k8$9!%2q3!s@&!#k828p+057!tG%!#k8%S9?!t1,9!%2t3!so+S9@!#k>%6f!%Rn?i2W1z!s3$Wg03COS9AQ1UQ1V!ui/!uR$Bg03CkS9C!zD'!$4e$U!uv$f0O2Q9CO3Q3C!#8e&f1O3O1S9D!z:%!s@,!t_%1!se,2f1!se&!#E7%9EQ9D!sF,3f2!sF0g03DK!tC%f0n20!uP'12!s-%0i2X1y!uL$Xi2Y1x!s1$YS9F!u2&9E!{^$X!s+$YS9Gf!#HD&7!uf$!#H#S;O1O2S9H!#H#2<!#H#9=O!#fE49I!#G|5>!#G|59J!#G|;>!#G|59K!#G|r!#7mD!#5r,!#B]q!#F#,S9L!#B]$9M!t<'g03DlS9N!#9;8oO6S9O!#AZ\S9P!v9398!{o$B!+4=&9Qf5O2S9RQ8wg03EPS9S!xN'T!#@jLS9U!#@m%!zT$HO!$8G$!#@|%Hp+05FO2S9!$7k%5F!#7X'F!#7X'HO1fIp+05CO!#TT$!#7]~B212SS9WO!#V_$=O4!}u&9CQ9BO3g03EmS9X!s9&1U!#6D1f1!#697!&a3%5!&a3%9Y!#693!&a3759p!#6>'!#zK4!sl1k!sl1l!s[$!#Ui+!#6;>!s-$Ug03FIS9Zg03FjS9[g03H2S9\!$>c$53g03I8S9]p+054g03J<S9^!{5$~Q1|Q3]!s/&!#n$'!s5&3!s51`!s50!#yl+!sE&N!sE03I!sE1!y<%!s6,47!s62;!sV2T!t,2E!tL1?!sE1!#6:+4]!#C{$3!s$=g03JYS9_!s0$K`S9`g03LcS9aO4S9bO3S9cg03MgS9dg03NoS9e!-@T0!s%bSO1S9fO1S9gO1S9hO1S9iO1S9jO1S9kO1S9lO1S9mO1S9nO1S9oO1S9pO1S9qO1S9rO1S9sO1S9tO1S9uO1S9vO1S9wO1S9xO1S9yO1S9zO1S9{O1S9|O1S9}O1S9~O1S:0Q7TQ3AQ!uOJ!s[%1O1S:2O1S:3O1S:4O1S:5O1S:6O1S:7O1S:8O1S:9O1S::O1S:;O1S:<O1S:=O4S:>Q4~Q!z^$P7S:?Q9Cg03Q?Q:=g03R1S:@Q1CO1O4S:A!sQ%Q:?Q4ng03S9S:BQ:=Q9eQ!tM%CO4S:D!sM&9dQ9eQ!uW$:EQ28Q3S!sP$!th$FO4S:G!sw/Q!sr%!s@%H!t93kS:I!sE$!t],JQ4]Q9[O1O3S:KO3S:LO3S:MO3S:NO3S:Og03T]S:P!}''Q!$HE,!#`r,7O1fEQ!#CZ-7!#CZ%{!s9,8!~T%!#AL$!#>IG9HQ9IQ9JQ!#<ZTQ96Q9:f0Q!#7rD!#HL~!#HL-Q1}!v;/wQ1xg03UgS:QQ29g03VDS:R!-Jk$:SO2S:TO2S:UO2g03VdS:V!se-:Ug03WGS:W!#mY'!sD,O2S:X!$1k+!sV%O2S:Y!#7V$!sC3!#@y$!tU$!&cW$:ZO2S:[O2S:\!tM$X2S:]Q:XQ:Y!s+$\g03X[S:^!s4$XQ4mp-0Q:XO2O3g03YAS:_Q!#=d%BQ1|f!#BC$Y!s4%!&l:$YfQ8XO!#8D$X!#Dy%:`!yr7Q4m!yp0O2Q:UQ:[g03ZDS:aQ!#>y-!s%&w!tD0!s19w!sS&!t,$g03ZjS:b!tn+[MS:cQ1w!#G8$O4O2i2Z1m!sc$Zi2[1n!s1$[S:dQ1!#E2$!tu%xO2S:eQ:TQ:ZQ!tl8:Q!tlE!sJ$!tl+Q!tg'Q:cQ:Q!tb,!t]%!tX'f!x1$9!sZ&29O2S:gQ:SQ2Hg03\1S:hg03\VS:i!t\-RQ:R!tT;i!tN'Rf0O1!t>&YS:jQ3AQ2H!t8'HO2O<OBOBS:kO<O6!#IaM!z'%l!#IZ+:Z!#IS':[!#ID1:m!#ID/:Z!#I=3:n!#I=/!sh0!sF$oQ7}Q7~Q80Q82!#Zoo!#I7}9L!#i2D!+cY&1KO2S:p!#IE&:q!+WKk!+[]'0Q1:O1O3!t2&O7!#ItVS:r!vm0!#Ik$9QQ1Ef!#Hg$S:sO!$Lg'Cf2O2S:tQ1Bf2!#4b%6k!$M3$!#IyFS:uf0!#z/DKp+05E!+Vx&!s+$!#c3~2\!#w`+!vT%\i2]!s:,!vb%]O4O3O6O8Q1TQ4_Q1@O1S:vQ:v!#V/&?Q:vO1S:wg03]5S:x!#=I%4!$`0$g03^5S:yQ!#GW$5Q!#GRj6O!#GR?!sE,!w<%!s6,!#GR$!s6-;!sV2T!t,2!#GR6!sE,!#?J'!#GRFQ9_O3Q9`Q9aO4S:zQ:0O2Q7TO2O1Q3AO4g03_9Q:vf0O2S:{!$O`&g03_[S:|f0O1Q:yQ:zQ:=O2O3O2i2^2bs!{?$^O2eQ!#Ko+Q9bQ:>O4eQ9ZQ9[Q9cQ:AQ:NQ9W!#Z['Q:y!sM$=O2S:}!s4'!#C0%2O3O1eS:~!s{3A!s{1DQ:Mf5Q1BQ!si,CO2!t\6D!s_1GQ:LQ!#Ck,!&vG%8O2S;0Q3S!#LV,!s0+p+04<!#Cy%!sE,1!#Cy&!x\+!#Cy~!#Cy1!#7>;!#zM63!s6:58!$<d-O4!$<W5!sa<!s+%9!sg/!ss3S;1O4S;2!#kwC!#vg+!#iOPS;3!v#,7WQ8wQ2XQ97!#a[%!/9S%;4O2O2Q!#i7<S;5!#Gc$!#GY+!#Gm'fIO!#5n$!#GY~!#GY'!ys-!#E},:R!#Q#$;6O2S;7O2S;8O2Q:V!sV-;8Q!#GE-!s?+O2S;9!$+/+!sQ%O2S;:!#9c$!sC3!#GE/9O2S;;O2S;<O2S;=O2Q:]Q;9Q;:!s+$=Q:^!s/$9!#G;%;9O2O3Q!#G6<:`!|n7!#B7%!u'-Q;8Q;<Q!#Fm^!#F$':eQ;7Q;;!#Eu_!#ED':gQ;6!s/$hQ!#E/KjQ3S!sc%!#Dg%;>!#DgK!#3+X!#EE$!x'%?!#EE+;;!#EE';<!#EE1;@!#EE/;;!#EE3;A!#EE/!sh0!sF$B!#f{'!s%;!x>7!s%-4~Q4^Q50!+zf/9fO2S;C!+zz0RO2S;D!s:1AO2Q54O3S;EO3S;FO3S;GQ55O2S;H!t&&;H!+{=+S;I!+{B+!#5/0!#5K/:!$Kp%!so$JO4f:!sM@!|E$KO4S;L!sP,!s@$!}r$Mf:!$1V,;NO4S;O!#6y,!#6o3!sa$!~Z$PO4S;Q!$3E<!t9-:O2S;Rf8!#7E,:!#|>/;S!s,%T!#7EM!#I>P8q!$En:<O6S;UO7S;V!$02|!#|m$4<O2!#J<&;W!t_;=O6S;XO7S;Y!$4v^g03`XS;ZQ1|Q92Q5CO3Q8J!$4%&gO2S;[!t[+\!$1gd!u|F9!ut,]!$2^M!wTz3a!wT-^!wT;>O6S;_O7S;`!z9[!t#9?O6S;a!s[R@O6S;b!s[RAO6S;c!v7A;[!#Pw3I!#4E$d!vB+eO7O7O7S;f!#ud}!z]%G!wa-g!uN;BO6S;hO7S;i!t_~!t_%4!t_-j!t_;CO6S;!sI$l!t_w!~&%!s+%!,>{+2!s%?!/T{-!s$/S;mO2!sk&3\O2S;nO3!s{06X!sN%oO2O3S;p!|F$!,1b';!#6M;DO6S;rO7S;s!uz,H!$<}+!s$1S;t!#WdRi2_4__x5!s4$_i2`4__x!sN%`i2a4__x!sV%ai2b4__x!s^%bi2c4__x9!s4$ci2d5__x1!#?5$d!s+$B!s+$Ci2e4__p!tO%ei2f4__p!$Vv$fi2g4__p!tK%gi2h4__p!tK%hi2i4__p!tK%ii2j4__p!tK%ji2k4__p!tK%k!#?z\!$WZ'9!#Jn%u!$5L+6!s9&vQ!#K+%!#Z^':O2S;wf;O2S;xQ1AQ;wf=O2S;!$?i%Q1sf:f3O2f7O3Q!$@4'<O2S;zQ;z!sY$zfCO2S;{Q1AfEQ1AfFQ1AfGQ1Bf<Q2KO2S;|!#[[$S;}!$#++!sk$~fIO2S<0!so$~fKO2S<1!tn'sQ1sQ;!+YT$Q;oO2S<2!s]$<3fMO2S<4!tN%!t8&f!#\f5!s+_!$$E<_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$!$ZG%!s+$e!s+$f!s+$g!s+$h!s+$!,/`$j!s+$kf0Q22Q2<Q2DQ2QQ2PQ2OQ2_Q!,Eg&5HO!,Eg%!$Y|$!s;,!#Zw$!#^}0!$tX+!+#M%!%=E,!#\3&!$t='!#_f'!$ZW&3p+03C!$Za'Kp+03Sp+!$z{%6p!$#[&9p+05:O!#P=$!$;4~!$;4%212\!s+$!#_e/!#_]-:wQ!#_P2!#[^&EO2Q28!#\@$SO4Q!#\4+Q!#\/0F!#\/$!}I$!#\%6G!#ZK0HQ:Kf2!#[+0F!#[+7H!s_1!#x<'Q!#\84JO4eg03a;S<5!sV%O2O6!s$,g03a\S<6!s[/!#yV%>Q:OO3O4S<7eQ<7g03bcS<8!sl$!t3'4Q:zO3!sX'J!s/'!#zB'!#ze'!#{@&!#{p+>!#zB+O3S<9!s,%:!s,%;f0O4Q!te+4Q:zQ<;O4S<<eQ<<g03d1S<=!w=$!%EN%5!&?w$S<>!&8~65!&?z$S<?Q3`O3S<@!sG6cO2S<AQ3dO3S<B!sG6fO2S<C!sG&D!sG6hO2S<EQ3iO3S<F!sG6jO2S<GQ3mO3S<H!sG541O2S<IQ!%Z,&5!&>p%S<J!sS64O2S<KQ!%SS65!&>y'S<L!sa66O2S<M!%N7'!t6,N!sS6:O2S<O!%Im'!sS,P!sS6>O2S<Q!%Iv7!tc/RQ2!v'$SO2S<TO2S<UO2S<VO2S<WO2S<!x;$YO2S<ZO2S<[O2fmQ<=Q<@Q<[fi!s1$BQ<Zfe!s1$DQ<Yfa!s1$FQ<Xf]!s1$HQ<WfY!s1$JQ<VfU!s1$LQ<UfQ!s1$NQ<TfM!s1$PQ<SfI!s1$RQ2jfHQ1p!#`k$!s$3!ul,<>Q3YQ!#kE'6!#kEk7O!#kE?!sE,!#6s$!s6,!x=+Q!#kE-!sV-T!t,2!#kE6!sE,!#kE$9O!#kEU<\Q:E!%Zo2<?!vO&<\Q:0!sD4A!sD,9eQ:1O1S<]O2O1S<!~30<CQ!s72E!s`1!sY$_!t-4G!tL-@Q3lO1S<`!sL4I!sL-C!sD4K!sD+g03dLS<a!t@$4O1!s-$!#bg$<b!s^4M!tp17O1S<c!sL4O!sL18O1S<d!sL4Q!sL,!tM&:!tM&!$GA$<e!sY&2jO2!s$7S<feQ<feg03eTS<gQ<\!}v&~Q6L!#U5$f\S<hO2S<iQ!'pV$<hQ1xQ:EO4Q4~Q!s=/29Q:0!s=53bQ<]!s=6e!s=9gQ<_!s=5!,a9&<`!tF6!wh$!s=443Q<b!s=65Q<c!s=69Q<d!s=6=Q<eO4Q4]Q<i!{_;S<jO3S<keQ<kQ<!,PT,3]O2S<lQ1B!'o:3!s%~!s%c3[!#O03<m!s93!sG3n!sGA!s$ES<oO1S<pO2S<qO2S<r!vf$AQ8<Q1B!#6=+!sH%sO2S<t!sH'?!sH$3!sH0uO2S<!#CQ$AQ2a!sH$!'oV-GO1S<wO2S<xO2S<y!sP&!$PX%2p!%<b'<zQ!%<~'8!sc%<nO1S<{O2S<|O2S<}!sc0!#7S&O2S<~!tF$N!th/=0O2S=1!sY0!#7w$!t>%=2!yF$!s8'Q!t6$=3O2S=4!s[1V!s[-5!#o=+!s[,6O2S=7!uP17!s[-8Q!,X&&!uP'12Q<o!wU$=9O2S=:O2S=;!sh1;!sh-<!#Jr+8!#Jr%S==O2S=!+7U0!#9h$!s[&!wu$!s8+!tz&@O2S=A!vg1E!vg+=B!vg$E!vg0CO2S=D!tk1?!t6-E!tk$?!t61FO2S=G!s[0!#:~$!$fu$=HQ!$;E':!x\&mO1S=IO2S=JO2S=K!#@D$=LO2S=MO2S=NO2S=OO2S=PO2S=QO2S=RO2S=SO2S=TO2S=UO2S=VO2S=WO2Q<=Q<lQ<q!$XCS>!ts%X!$XC2!,}8'1CQ!%>P/000S=Y!$X45A!$X45=Z!$X4;!$ze$=!$6/2=\!$X7~!$X7~!$X72!#\l%!$w8'8RO7S=!#gi+!#fqDg03gdQ!$5g$;nO3S=^!ss&!$XM]=_!$XM9EQ<2f1O2f5O2S=`!|A'of2!#_S$=a!$5PH!#V`$S=b!#V3$!$X<$Kp+05!{X$c!#3[%IO!#Ui&I!#UE,fLp+05;!$X;~!$X;-!|=H=XQ=YQ=ZQ!zZX!z]~!z]C8R!zwX!$<m5JO1O3S=!#jt&Q8VO7O7S=e!{4I=^Q!,~a'!#6h$f!{/d!s+$CS=g!w&6!{8$f!%ph$Bf1Q1zO2f6O2O2S=hQ1BQ=a!tV$!{5M!s+$CS=if0Q21!|;%!%R:,S=jQ!{@J!%5o$!{@~!{@%O4Q<=Q<tQ=WQ<=Q8<Q<s!{T~!{T'!{Q~!{Q%!$gM+Q5D!#5]^k!yK69RQ:t!#5:Nlf0Q2D!xi;!#E9&!xi%9!#5'~!#5'~!#5'~!#5'~!#5'/!#t/$5C!-0W&@O2O3Q4iQ!#5'4m!#5'H!#5}$!#4x'S=n!#4{do!#4{BQ1sf!0@1$!#5'/p!$Km$!#6Z$q!#5,Trf0Q2CQ2>!{1K!#4t~!#4t4vQ=VQ<=Q8?Q<u!{E~!{E$Q=kQ!~7%<!v+<3!v+/:!~7~!~7~!~7~!~7~!~7D8O2S=sO3S=t!~=7!tk+!}egu!}eJ8!}e0Q!}XWvf0Q2;Q24!zRK!}X~!}X6yQ=UQ<=Q2aQ<x!#?N~!#?N~!#?N-!zI:5DQ8R!$]x-DO8S=w!#?m\x!#NL85Kf5O2!#?tQyf0Q2c!y7<`!y7/5!#4c~!#4c~!#4c5Q!#4`~!#4`@!#>`C!-I0'b!$6J'!yU-!#?GE!#ML%w!se,!#Fs]z!#4\;Ef1!tr%2!#?1%w!#UDP{f0Q2a!z:~!z:W!#4K%}Q=T!s/$zQ<|p+03C!#<8~!#<8+!$5EY1!$ND93SO2S=|!s:&!$N9+3!$N1$=}O3O3Q!-J6$!sf0g03hGS=~!s1%i!tN$6Z!-Gp&>0!$OL&kO2S>1O3S>2!$Oe0iO2S>3!tU'!0GM$O2S>4O3S>5!tC+!$O<&!$O99!$MC&2!s<86Q;RO4f;!$M9-!$NP9!%tl08O2S>6f7!s_0!$^t25!$N_5;O2f9!$N\,!tI-S>7O4S>8O4O4S>9!%ZG_!%X5$!%TZ+>:!#3uB!%LnS8oQ!%KV%>;!#4zZqQ;XO7S><!sgZ;WQ;_O7S>=!sgC!$LuD!#CwE90!$OC12{O2S>>!w++?!t3`!$Ny%0!su+@!v5[^Q;aO7S>A!sg[!$Lg;;c!s@<h!uTA>>Q4iQ!$LS+>B!$LS%>C!tt[gQ;!sp$D!sg[jQ;rO7S>E!sg[!$Hk;EO6O7S>F!t#Z!$MEF!~;,G!tT;FO6!#>7W{!$NB+>!$Jp'S>I!s/'J!$Jx-!#>VW_!s+$`!s+$!-_E$b!s+$c!s+$di2l5__x1!%/b$l!#?1$!s+$C!s+$e!s+$f!s+$g!s+$h!s+$i!s+$j!s+$ki2m5__p!$K@%m!#;fb1{Q1|f:f1O3S>K!$J?+;!$J+$>L!$nE%;u!#@`$AQ;zf=O2S>M!s3&?O2S>NQ;z!s`%Q1sf<f5O2!1+q$EQ1C!sV%OQ1AQ>OfDO2S>P!$Ix-AfHQ1Bf=!,&F,S>Q!#O^&!se&RfJO2S>S!sl$RfLO2S>T!#p}+!sJ$UfNO2S>V!sJ&P!#Ba$=!#yU$>W!#Bd1!s+>S>X!sSJ!$Iu`l!#C{$!s+$!$I{M!s+$m!%LA-KO!%&X%>Y!$J>,IQ2GQ2F!$J>/I!#~J&>ZQ1EQ=c!#E3+O2S>[!s8$!sP+!#EY,?!sd+!$JS'!+ud'!$JS<!tm,!t5+fEfLfUp!,2v&Hp+03Pp+03Xp!$JU5p+05!t]$FO!#Eb$!#Fj~!#Fj,=1Q=SQ<=Q<~Q=0!#^i~!#^i0T!#Ip;N!#Ip-7!#^i~!#^i~!#^i8!#IQe!#H92gO2S>\!s:&=|Q=}O3S>]!#IQ'S>^!#J<33Q;E!sE+_!sE&>_!$pu,>`O3S>a!$pzG;Q;PO4S>bf;!sF;!#Hw$!s=%>6!#I&0S>c!$pY>!s6$;M!#I^1!#J1&;Jf4Q>7!$FO$S>d!#Tid!#FND!#F/D!#EeE8EQ92!#Ee/ZO2S>e!#=Q'f!#G<d!$m3D!#E|[!#G2E!$pF+>g!#FQ%h!#FQs!#fhH>e!#qq1S>i!uP^!wl+Q;c!#G-$!wrD!$kAC!$j&D!$gP,!#hY$O8S>jO!$gS4>k!#C\v!s+$!#CST!#5M[!#C%'!1Br%>lQ2XQ;v!s<&8!s<&mO!$fB/;O2S>nf<O2S>oQ1AQ>nf>O2S>p!#C=+:f;!$fB%!$f5$!$f8'DO2S>q!#C9&!#kT%8f<!#kS%!sL&G!#CA$Q<0Q<1Q<4!$eG$!$+L5!s+_!#BN~!#BN5!$eE/R!$eB%>ZQ!#A^<!$Cd$!#=Q1!$e=N!#=~+!#A[,D!#A`'Lp+0!%AZ%p+!%u#%!#A`,!$e<~!$e<-!#A[%4Q=R!s/$2Q=3p+03;!#aG~!#aGu=~Q1|Q!#`H+lO2S>rO3S>sQ!#_w'S>t!#?T3!/,6&;C!#?@%u!#ai0>t!#`U-!#>n9>bf2Q!#=}=4Q;MO4f3Q!#_#&v!#=^B!#^RD!#S7@<Q4i!%&G+!#<7C!#_FSM!#_F'w!#?W~!#?WM5C!#?W'!#=0,x!#?L~!#?L'!#]a~!#]a5!%&a'>y!tG+!#XN&O8S>z!s1,{O!#XSy!s+$!#XJY!s+$!#XAc>K!&<1$9!&T3-<!#;}%|Q2XQ;uQ>l!#W,$}!#W\%>O2S>~!s3&@O2S?!,vy+f5f=!#X>/>O2S?1Q?1Q1AQ?1fEO2S?2!#X<-AfIQ1Bf>!#XA-?3!#XA+!sh$4fKO2S?5!sl$4fMO2S?6!#XA+!sJ$7fOO2S?8!sJ&Q!#XA$>Q<{!#<eNS?9!sGC:!#<w~!#<wD!s+$!#XG+!#X5/!${M,!#=1?!#=#Y!#Wi+!#=r'fEfF!#=69!#=1<p+05FO!$z>$!#=6~!#=6-7Q=Q!s/$5Q=6p+037!#=6~!#=6u;CQ>]!#<u&?;!sE&?;!#uz7!#;ef!%CiD!#:6f!%A$,!#6t+!#6o~!#6o~!#6oE7WQ!#gq$>mQ97O2O2Q>MQ>N!#gZ-4O2f9O3Q>OQ!#eU~!#eUm!#44NI!#44lVp!#dw7D!#J=Ep!#dw~!#dw9;Q=P!s/$8Q=:!$43~!$43F!#`<4!#H@259!&vo14Q8CO4f1Q8jO4S?<!&MK]PO7S?!~{,!$:M]?>Q=y!'0q$!$lT$IO!/\e/5IO!'4A$!#gt9!s[+f!yH$3!$9{~!$9{~!$9{R!x,E?=!#HcY8RQ5G!#z8V=9!$9If??!$9I;Bf!,p_+Bf2!t?$!#6GKBS?@f!0P,'!yM'!ypL2!$9Y~!$9Y4=>Q=O!s/$<Q==!#qm~>Q8@Q!}='>Z!v,<;!v,04!|w~!|w~!|w~!|wX!|jG!/]u'?A!}L-?A!|r_B!|r;5I!|k'2e!|kQC!|k,;!|kE!yd~!yd?!|k&AQ=N!s/$?Q=@!#xh~!#xh]!#xeAhO2S?DQ>4!#xW+?E!s[4r!s/'1!sd1jO2S?F!#yK+!/g-$!$Cu2?E!#a2E!#?d6:Q>6O4S?G!%ho-f2Q!%j3=4!#y[$?H!$BHA;R!sz0!%k>-?I!%@F%!#b:~!#b:&!'1y'!srC!~}E!%jPD!%i9D!#uCV8N!%#6/S?JQ;_!#d[E!'4aC!#ah~gQ;b!'8][;jQ;c!sd]qQ;h!sd\>GQ;k!$[/1!s$;!#SF{!#x$~!#x$%!%_>$f1O3!#b}$8O2S?!#S@0!$<3$S?L!#SC&AQ1E!$;t%AO2Q>OQ!$;m'EO2S?M!$:h%GO2S?N!s3&IO2S?!sM%U!#b@$P!s@&M!sj$!#T%I!s+M!#TS`!#wTP!#TA/_Q!06p&!#M5$!-]b&2!#a^S!#TGH!t8'!#aU3<!#aU5!#TD3!#w`~!#w`,!#a7~!#a7c!#wD2|Q;EO3S?Q!#=@%R!#<P&!s//!#<Y+S?S!#<\??Gf:Q!&$E%!#<B/!&#07!#;^&S?T!#FJd!#:K};_!#G6D!$3=,!#:H~!#:HN!#t3,!sH;!$QzC!$Q[D!$P|,!$Nt&S?U!#9/2S?V!#92~!#92KB!#eLi7WQ!%qR$!$26'7!#u7$?W!#99$XQ;xQ;yQ1Af?Q1Ef3f!#el%nQ>nQ!$2>$CO2S?YQ!%q#4;!-QH2B!$3%&?Z!#9U$[Q1AQ?ZfK!$3J'<2!sG%\fM!#M@$;!$Mm$?]!#9Z~!#9Zt!s+$!#g%+!%p[8E!$2/-T!#O<+!#tMv!#9l+!#9hB!$2J~!$2JEDQ=M!s/$BQ=C!$M#~!$M#0M!$M#;!%PA%!$M#$8!$M#~!$M#~!$M#i!$Kr'!$KcI:Q;P!&=U,;L!&;Z0!#Qd1;Jf3Q;N!#R'$!&;t$?^!$Jrd!#<Cf!$1?D!$IC[>g!#P#G!#=m:a!$Hk`!&8u%:O2S?_!%;i2!$HsW!$|-$HO2Q4rQ?_!$H{'b!$H{H!#QQ=c!#QQ_h!#QQ_!#Pk-!$Iw&!#>\2`!#Ph~!#Ph~1|Q!#>&';wQ;wQ!&0N$AO2Q1AfC!#=U&sf6f:!$H^,1EQ2Hf:O2fD!#=~2!yg$afF!s:%?afH!#={-:O2f!'r3$f:!$I3f!#PK~!#PK2!#=c+L!$c}%!#=GS!$cYE!#9n+!$cL2!#=A+!$cG2O!#9W$!#=A~!#=A-GQ=L!s/$EQ=Fp+03G!#PD~!#PDA!{EB!#fq5!#f3&!#f$+!$Ht&?DO3S?bQ;FO3S?c!#g&,d!$Hp5;F!sE+e!#P~&d!#fY9!%$&D!$H%h!${O'?!$]_C!$_z~!$_z+!%#'g5CQ90!$Gk$!$~x+?g!#=0d!#Q=E!$|X+!#O~4O!$6S~!$6SZ!|9_>KQ?KQ>}Q>~Q?0Q>O!$6@+6f=O2f;O3S?hQ?1Q?2Q?3Q?5Q?6Q?8Q!$uVN!#8&~!#8&'!$6|Y!#86/!$u8,!#89v!$tl,!$uU&fEfI!$tn9!#8M=!#7K$!#8M~!#8M-KQ2j!s/$HQ=J!#Nh~!#Nh/>Y!#Nh:!ve+!#Ni$FO7S?i!u$$!%Fs~!%Fs~!%Fs~!%FsM!''j/!$3vLI!$3vgj!$&&:!''D$Bf2!t8$!#3:KBS?k!+Dc%C!yI,!$&&<!yl5!u-$!|s~!|s+!&>8:O!&>>+!$k?%g03iQS?l!&>@%7!&>@k8O!&>@?!sE,!vY%!s6,!&+C+!&>@-!sV-T!t,2!&>@6!sE,!&&-+!&>@S?mQ9}O2S?!0,u%?nQ<p!#Kr'!&'I&?lQ?mQ9~O2S?o!sO&o!sO=:1O2S?p!sO&p!sO>2O2S?!0$8%?q!%O?$!sO83O2S?!0#u%?r!%8W$!sO84O2S?!+EF%?s!tI>5O2S?!/{\%?t!sx>6O2S?u!sO&u!sO>7O2S?v!sO&v!$?9$!sO88O2S?!/v6%?w!0zq-!sO29O2S?!/us%?x!tI>:O2S?!+IT%?y!ul>;O2S?!/r1%?z!sx><O2S?{!sO&{!#4^$2!&@:;!s$%S?|eQ?|eg03jUS?}Q?mQ!&@;$:iQ1|O2S?~Q6M!&zG%9}Q<pO4S@0Q4~Q!s@0~!s@&1!s@3:1!s@&2!s@42Q<wO4S@3!s@43Q<{O4S@4!s@44!st&5!s@45!sZ&6!s@46!s@&7!s@47Q=9O4S@8!s@48Q2eO4S@9!s@49!st&:!s@4:!tj&;!s@4;!sZ&<!s@4<Q=IO4S@=Q4]Q?~O1S@>!~j?S@?O2S@@eQ@@Q1pQ2jeQ2jeS@Ag03k^S@B!#62%8!#62k9!#62@9!#6219!#6219!#6219!#6219!#62@9!#621;!#62V@CQ@>O2S@DeQ@DQ<=g03lgS@E!&XZ%8!vS&9!vSl:!vSA:!vS2:!vS2:!vS2:!vS2:!vSA:!vS2<!vSXFQ6Mg03moS@GQ1Ug03o5S@HQ!'[A$28O3S@IQ9CO4S@JO4S@KQ1AQ!vs-!sh$Q!sc$Q@HQ!'YM$6UO3S@L!s^&MO4S@NQ2j!&=[$!#5#$7UO2S@O!s4$!+z;,28!1'c%S@P!#ExG!&>#-!+U3$@Q!&>#2AO!'oD8B!sV%R!&>91@S!&>95C!&>95@T!&>9/!+96/!sF$U!#G[~!#G[Z!&,u,!%6RF!%tj07TO2!'Kl+!#GJ\@V!#GJ59R!vh&1sf!'Dl%!#GKN@W!&-i$!&<}$Mp+05KO2S@!+},%!%GR,K!#R;,fNp!&<}~!&<}W@QQ@SQ@TQ!yX2!yL0!yd-!#bM3!y[~!y[%!&,XJ=tQ4r!1&k+O!%znb@Y!uW698Q=p!#3P$f2!#3I+!yQM!s+$CS@Z!&,:'!yKJ!%z`~!%z`0!#D8'!&p_$@FQ:0O2S@[!|6&!#6G%@[!uv,O2eg040;S@\Q@FQ@IO2e!'tt$g041@S@]!#7^&JO3S@^g041]S@_!#8&,g042aS@`!sO0aO4Q!sy&a!'sy2eQ@KeQ<=Q@N!#Ya%!u+%;!t{$bQ1EQ6V!#8/%c!{r`!#6L~!#6LM!&L\O!#6L%=^Q=s!#6Dgd!{q7`!y@,=a!&vq$!#6EOe!#b#$!{i:!&Cs'!{i$=!#66~!#66~!#66~!#66>!&JmI!y?+!#<e$6U!&=b$!#6Iof!#6I9h!#3R%=a!tF$!#6JYg!&Je$=j!y_K!#6J~!#6JCEO2S@h!|;&!#6J&h!uv,O2e!#5J&L!#6E'Q!#6@+MO3S@iQ!#6;/Q!#66+!sE$j!#66+j!#665Ne!#^|%g043>S@k!sq/!#T_$!st$O2S@lQ@JQ4~Q@lQ@MQ4]Q@lO1S@mO3O3S@nO4S@oeQ@og044GS@pp,2fxQ1Zg045SS@qQ9qQ4~!+-c%!s/%4n!s/7]Q1UO1O3S@rO3S@s!t/%t!sH$?Q<hO1g046_S@uQ:=O1S@v!sA-Q@uQ:FO1S@w!sp$!s<%O1S@x!sn%yQ<jQ@?Q@np+05:!#Lm&!#NR];O!#NR?!sE,!zP%!s6,!#NR$!s6-;!sV2T!t,2!#NR6!sE,!#NR$=O!#NRGS@zQ9_!#NS$Q!2R0&59Q1bg047dS@{Q:@Q1jO1S@|Q4~Q<hQ9e!3JP$!s4%:@!&p8<1Q1!3wN6@}O1S@~!sg'E!s~-@O1SA0!s7-AO1SA1!s7-PO1SA2!s7-QO1SA3!s7-RO1SA4!t+'!ss'<b!s/4e!sJ'=!s8']!sm,9kO1SA5!s7-lO1SA6!s7-mO1SA7!s7-nO1SA8!ss3<d!t639eQ9rO1SA9!s7-sO1SA:!sQ'C!s@-uO1SA;!st'c!u5<9eQ9yO!vK-9z!s40{!s40|!y8%!{~$!x|'A<!yC?!s$?SA=Q4]g048mSA>O1Q30Q:<O1SA?Q!#]+$!#`e'!#`T'!#`C'!#`2'!#_y'!#_h'!#_W'!#_F'!#_5'!#^|'!#^k'!#^Z'!#^I'@=Q!#^R131Q=9O!#a13!&1-%!sB92!s=9@!s=9A!s=9P!s=9Q!s=9R!s=9S!s=89f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=%!#fU@!s$GSA@!sEAAQ4~Q@GQ@I!s/'LQ4]Q@G!$`u%ABQ4]!#>i%@GO2O1SAC!sH'Q!#?+$!s%%<hQ1|O2SADQ:iO2SAEQ<hO2SAFQ6MQ!s4$!s/$DQ:iQ6M!sV%!#`n$O4!'B`%F!v&%!sYB0Q7TO4Q3AO4Q:=O4Q4]QAF!u#'GO9SAHQ<;Q4mQ6Lg04:3SAIQ4_!'@4$2SAJ!s|$!s9+Q!sU$O4SAKO2Q1{QAJg04;<SALQ1ZQ!#@l%nQ@tQ@yg04<=SAMQ1`!#?S$g04=ISANQ1|Q@zO2Q@nO5Q!'AJ&8QAKO3dQ4oQ4mQ1=Q3YQ1`O1SAOO2SAPf4f3f2f1f0OL!+IQ,Ag04=iSAQ!#h3%;!#h3k<!sE,!#@_6!sE,!#@_$!s6,!#@_$!s6-;!sV2T!t,2!#@_6!sE,!#@_$>O!#h3UARg04>nSASQAHO1SATf0!'6S%6Q15O1SA!+]7$Ug04@2SAVf0g04A9SAWg04BAQ<jg04CIO2SAXQA!#X>$9CO3SA!4%0$=Q1m!+l%%AZ!'AH%=f1O2!+kF,!/pB$g04DLSA[!#H&%:QARQAHO4!+NQ4;!#Be%:Q1bO5!+M`,!'8O$!uK$EPSA\!uK&]O2O1g04FRSA^QAR!sb$g04GYSA_!sJ&`O!29T&!#wA$i2n1RpB012nO!,Ku-AQ!y`+<!y`l=!y`A=!y`2=!y`2=!y`2=!y`2=!y`A=!y`2?!y`XaQ!yS,AUQ!xm+!xd+>!xd8Q!x_+;QAa!x_:!-Tr%5;!x_:aQ!xR%QA^QA!sP&!x@4!x;%!x90!t74=!t7&<!+UC$A!,YE3!s@&O!+TU&>!vR&@!+TU&!t4$!,T0%!yE1>!yEl?!yEA?!yE2?!yE2?!yE2?!yE2?!yEA?!yE2A!yEXc!yEC@!yE%SAd!yH<=QAc!yH:>!x7&=!x7&e!yK5c!yK/c!sv&!yK3!x00?!x0l@!x0A@!x02@!x02@!x02@!x02@!x0A@!x02B!x0XfQAT!%+$$!x011mf3!#8>$g!x9&A!s5%h!~[>>QAf!x9:!0+G%5!0+G%Ai!x9+1!x9'f!x9/f!sv&!x91!~VAA!t2&@!t2&!1G^3!s@&!~V+!';Z&D!~V6!yF+A!yFlB!yFAB!yF2B!yF2B!yF2B!yF2B!yFAB!yF2D!yFXkQATf3!yF86!y7%l!yF&D!s5%m!yF>A!w%&B!w%lC!w%AC!w%2C!w%2C!w%2C!w%2C!w%AC!w%2E!w%Xn!|Q:!3[8%5!3[8%Ao!{E+4!|Q'n!|Q/n!sS%!|Q4!x#47!wp%p!x#&E!#=yA!$54&C!w|lD!w|AD!w|2D!w|2D!w|2D!w|2D!w|AD!w|2F!w|Xq!w|:!0/<%5!0/<%Ar!w|+5!w|'q!w|/q!sS%!w|0!#5M@E!t0&D!t0&!0;43!s@&!#5M'F!u_&H!#5M6!y119!y1%t!y1&G!s5%u!y4>E!y4&F!y4lG!y4AG!y42G!y42G!y42G!y42G!y4AG!y42I!y4Xv!y4:!3ak%5!3ak%A!0&#+8!y4'v!y4/v!sS%!y42!wE-F!wE&G!wElH!wEAH!wE2H!wE2H!wE2H!wE2H!wEAH!wE2J!wEXx!wE:!0/4%5!0/4%A!/|M+9!wE'x!wE/!wz&!wE-!}QAI!t-&H!t-&z!}Q4H!}Q1J!u]&L!}Q7!xR'H!xR&I!xRlJ!xRAJ!xR2J!xR2J!xR2J!xR2J!xRAJ!xR2L!xRX{!xR:!2'>%5!2'>%A!1>,+<!xR&!vl%J!vllK!vlAK!vl2K!vl2K!vl2K!vl2K!vlAK!vl2M!vlX}!{]/}!v^%!{]0!w,3!0-n%5!0-n%A~!w,+!#`r$jO1SB0!sH,O3SB1!+M>+!su$!s[3!wb+K!wblL!wbAL!wb2L!wb2L!wb2L!wb2L!wbAL!wb2N!wbWB2Q@|!wb'B!}v%Q4]QA>O1!wg>!-aa%5!-aa%B!1;L+>Q!w_%!-`s&!#=r$ef0O1QB1g04H\SB4Q16!,J;$6f1O!'fh${Q16f2O1!,<8$!$r-%6P!,;n%!s/$!#UU$B!0S#%!sI,!,<Y$!s/$0O2!sc&6f3O1!,=G$!sV%SB6QB5!sB&4O1!t$$!,<k'4I:!#gQ%3!,<m:o2b!#6A$oi2p2b!&n>$p!s+$[SB7Q!uM4B!$0F$!0c>$p!s+$[SB8f0Q1<Q1o!s+$j!3n&$B9QB0!+uY&jO!,_F&!0dO$B9!uU$!s1$!uW$d!+\1%=SB:!#B>&!su,Q1q!s2%O2dO3QB0O3SB;Q9<Q1=QB0!sT$!x?3!2&5%5!2&5%B!/RG+@f0!s?,!+bl%Uf1QB9f0O6!sp5M!sp&L!sp&=!sp+?QB9!s@,O3g04I^SB>!#;:=!01<%5!01<%B!1,D35!00N05P!{s&R!#;:0f@Q<!ul'!uR/!sk&!2's05O!sk&QO1f@O3QB7Q!w|2`!w|&@QAO!w|'`!w|3@!w|+AO!w|2A!w|1`!w|-`!w|%AOO3SBBQ9X!w|$@!w|8P!wb%!-bz$!uL+B!}9&O!wy0QB:QB;!sv'9!sv8QQB@!vd&!w5$!/:2+C!t8%P!sy2AQBB!yo&AO!sy8R!s_%!1zc%B!1%]+D!x|&Q!yo13QB@!yo-!tQ/!sW&!tR'f0i2q3Hms!vs$q!vy%QB0f0!+t,%=QAO!s3,g04J8SBE!#KS%@!3xK+2{O1SBF!/O$+BF!wJ&UeSBGO2SBH!#98/N!#98kO!#98@O!#981O!#981O!#981O!#981O!#98@O!#981Q!#98WIg04JVSBJQA=QB!&]U$1Q!+6,7!-lh%SBKf<QBGO1SBL!#wa%BKO2O6!{}&BHQBKO3Q!wt+AQ7?!wU%MO2SBN!wU0O!wUlP!wUAP!wU2P!wU2P!wU2P!wU2P!wUAP!wU2R!wUVQ!wM&M!wM1!t=+!t7'!wM%Of!sQ$1SBP!wM'O!wM/NQBO!wM/B!4%h,gO1SBQ!|C-Q!|C-RO2SBS!wl0P!wllQ!wlAQ!wl2Q!wl2Q!wl2Q!wl2Q!wlAQ!wl2S!wl^R!wl-!ss'O1SBTf>QBRO1SBU!w^'T!w^/SQBT!w^/CQ1r!w?%VO2SBW!w?0Q!w?lR!w?AR!w?2R!w?2R!w?2R!w?2R!w?AR!w?2T!w?VSBX!wB'V!wB,@}O1SBYf?QBVO1SBZ!w;'YO2SB[!w>,WQBYO3SB\!wA,D!{y,6eO1SB]!{y-]!{y-^O2SB_!w`0R!w`lS!w`AS!w`2S!w`2S!w`2S!w`2S!w`AS!w`2U!w`X`!w`'^!{|3U!{|%af@QB^O1SBb!wg'a!{|/_QBa!{|/E!wa,33O1SBc!wa-c!wa-dO2SBe!wa0S!walT!waAT!wa2T!wa2T!wa2T!wa2T!waAT!wa2V!waXf!wa'd!wa3V!wa%gfAQBdO1SBh!wa'g!wa/eQBgO3Q!+P[,fF!wd&BF!#Gr%iO2SBj!#>w8!-zS%SBkO!+C#,!sl$3hO2SBl!#;08!s^+mO3SBn!sa2!tO&Q!tO&oO2SBp!uR,W!uR%qO3SBr!tD3jO2SBs!~n&t!t#9]!t#&uO2SBvQ!sp%w!sR9c!sR&xO2SBy!sR&z!tD3XO2SB{Q3^O3SB|!sD3_O2SB}!+T&$B~!sD3fO2SC0!+S^$C1!sD241O2SC!-s{$2!}&+O3SC!w6344O2SC4QBkO3SC5!sD36O2SC6Q!+RQ'!sn+7!sP3:O2SC8Q!+RN'!sP+9!sP3>O2SC:Q!x3$C;!uN3nO2SC<Q3oO3SC!yw03pO2SC>Q3qO3SC?O2SC@O2SCAO2SCBO2SCCO2SCDO2SCEO2SCFO2SCGO2SCHO2SCIO2SCJO2SCKO2SCLO2!#SK&k!t2${Q1=!$+l$!zp5!/$u'!#LF$SCM!|#'kO2QBjf5O6Q<=QBnQCL!s}'m!s}6!{71!s}4N!s}'mO2QBlf4!s}&rQCK!s}'q!s}3!{E$!45U%!so'O!so'qO2SCPQBpf3!sr&tQCJ!sr'Y!sr/BY!#Oq+[QBsf2O6SCQ!s[$wQCI!tO,COQCPQBvf1!sz&zQCH!sE4yf0!sE&|QCG!sE&!#s4$T!/nd$!u?/^!u3,Rp+01LQB{f>Q3X!u@$UQAV!s2$~QAUQ3j!s/&Bi!s8'h!s8'o!s/'x!s/'uQ4]QAU!#5z$SCS!#5m&SCT!$1{$SCU!tw&~QCF!tw3_!tw2`!tw,Vp+01HQB}f>Q3_!tw-_Q!t&,W!t&%C1QCE!t&3f!t&2d!t&,Xp+01@QC0f>Q3f!t&-f!t&-Y!t&&3QCD!t&241!t&2!~j'!#83$CZ!#TS'sQC2f>Q41!t3,41!t3-[!t3&5QCC!t334O2QCMfoQC4f>Q44!si-4!si-\!si&7QCB!si36!tv57!tv+!ts+kQC6f>Q46!t0-6!t0-]!t0&9QCA!t03:!t05;!t05gQC8f>Q4:!t0-:!t0-^!t0&;QC@!t03>O2QCNffQC:f>Q4>!si->!si-_!si&=QC?!xy3n!ts2o!xy,`p+04:QC<f>Q3n!xy-n!t&-aO6!sy3p!sy2q!sy,bp+049QC>f>Q3p!sy-p!sy-cO6!%II>O4!#_H%U!#<Q+fFO3ei2r2H!#^\$ri2s2H!,q$$si2t2H!$oN$ti2u2H!$o`$u!s+$T!#Zw$O4!#_>%!#[I%i2v4__rc!s4$v!u5$qi2w4Hin!s4%!,\B%n211100001012!#fl%!sF$=i2x3Hfr!s3$x!sSEy3HR'!s3$y!sSEz2!sR&z!sR'0!sR-12Y000i2{1e!u5${i2|4Hsok!s4$|i2}3Hfb!s3$}i2~3Hv!s3%~i305HpinspB2130i314Hsc0!s4$1i323Hs!v/$32!-%=+7O!-%=$!#^o,!%/t$6p+054!s?%i332EK!sa$3i342A1pB0134!-7B&!#F4$2!%PW'!5fK%4KZSCd!sD&3!t7&SCeQ7d!yt$|!sA13SCfQ3CQCfO1O2SCg!sN34!sN+h!sN$hO1SCi!-rS;8!u=$O2SCj!tH$Q!-,9$!-+o+QCj!,u[>SCkf0!tO05!tO+lQ!-q%'!-mT2CmQ7kQ7nQ8a!-p3+!sK2O3SCn!sD,!,eA+9!si%oQ!-pT1!-N01SC!%-|$!s8'!sL,O2SCq!u'&!-V%1:O!-pZ2!-MO/!-pZ1Cr!-VL':O1QCr!sF3s!v%&t!-pY-!-Oa1SCu!%'y~!%'y%!$}]C!-eCC!-dcD8O!sH+8W!$|xb!u&68XQ8Z!&Kt$3!'/s$;v!-D{%8Y!#6V$vQ1AQ8yf8O2SCwQ8yQ8yf<!$}>1!s+A!$}\Cf!-\U9!$}_/!y/+!s<0!y63x!y6$Q1EQ@X!sb/SCy!$~_;!yP$MO1fAfEfKfNfWp!17Q&VO=!w#$!$~m~B2!-Yl9;!tu+!}W&z!-Yl+!-V|2C{Q7kQ8bQ8!}23!sK,O3SC!sD-!-XB/O2SC}Q!-YI1<!sH+!+]2$C~!tk,!3]x'!tO&D!x20!-YO'>!si+@!ws4D!#5-%D2!-YN-=!sX+?!t#%3!%H/SD!s_%4!%H/2!3U$'!%H/1F!sV%5!%H/1D6!%H/5G!%H/5D7!+_B;!/lH$!%H>0D8!%8p_!#3o2!,\CEo!#3oC!,LFt5O6O7SD9!t#D!-T9N8o!%xc&SD:!#5eS!&lk0;4!-I-+8w!'-T%SD;Q1AQ8xf5O2SD<Q5L!xD%!s6%=Q8Y!#5FW!-R}/Qp+05OO2SD>!~?&O!z@%?Q!s8/!{w&OO1fIfRf[p!1:v&ZO!-f>$!#4D~B212SSD@!vW$Tf0O1SDA!~],!3gt'!#3C%DB!}\HD4QD6QD7Q!{jX!%|^P!&,k>!&mS,DC!sP=D!+2-$DD!sS+!&m//!&BDE3Q;JO4SDF!+0z99!&mG$DG!-TP0!&mB99!&Bl&P!+0=-SDHO4!sB+!sR3!sX&K!+1M-!sd1!&Xt&DJ!#3OB!&WLE!,Sj+DK!%U9C3!sHC!%uiE!&0_'!t<D4!#5:s;O6SDLO7SDM!t&Z;WQ;UO7SDN!sgC!&Fe~gQ;X!&Ba[!%JnC!,Q{'f!+&_+DO!&H$^!tAM7O2SDP!y8';a!tAy!+sg%!+-:&!&q`^9LQ;cO7SDQ!#;;5!s$/SDRO!&55z!&5%H!#77R1Ef0f6O2SDSQ?W!#K=$7O2Q!&ou'!'hD%{Q!,Ne$E!$U'$;~fG!s0%<3fIO2Q<!-WR$|f=Q1!-W''!s+YSDT!#=YK!&5/F!&4{G!+'>-QO!+'>%DU!&o^0B!$5o,2eO2SDVQ!#>^%;!#>^3!#>r,!&oXLQ!-k3'!#?B%:!#?G+p+05<p+05?p+05@p+05Ap+05LO!#>v$!#L~~!#L~+T!-aoK!sU$!-bFS!#ZA$3SDWeQDWQ9!-E^$!-_8$!#Z}0!-b%9!0^e%5!0^e%D!4-D35!0^e7!&s7$:p+05!0^e5D!4-D35!0^e059!-a{@!s-$WSDY!,Ok&!,NM&5!$#I%!,E]~!,E]~!,E]G!s6%}g04L:SDZ!sN'2fO2SD[!$#iF!$#k2D\O3SD]Q!-Np&!,Q\,!,Qn'!-Mg,9C!-Mg-D^!s@1IQ:F!-Mb,D_Q!-Nr':EQ2e!-Nj%A?O1SD`O4SDaQ!-N++DbO3SDcO3SDdO3SDeO3SDfO3SDg!-1?+5!-N+/9!#`u-fG!{L'!sB,!-N+0:!-11S!-AL^!-N+&!-<LD!-N+~!-N+89!-Lm%Q!-MW'!s8%Q!-MR4!#Z>$DhQ!,8n'!sc'SDi!~:%!sC4[O2SDj!-+u$DhQDi!s+$jQ:^!s/$h!-+u%Dh!-+uD!xW6Q4m!xU0!-Li&Q!-H5M:lQ:mQ:nQ:o!#YU/!,9G$!#YR1@!#YR,=!-HL1!#Y=5B!#Y=4!#Y:/!%{4/125!ypT:rQ:uf0!#Sx%L!y^%2SDk!z#&J!z#+J!vV+LO1fMp+05G!-CM~!-CM-!s+$!,bJM6Q!,bJ'!#7q$!&?6~!&?6~!&?6G!#7q%Q!#7l$8!#7l%!#7iWl!-C13!,eo8Dl!-Bx'!zT$!,eo05QD\!-Br$SDm!#<L%D]Q:AQDf!#6&~!#6&$PQ!-nE0J!#Dj%!-KbK!%oj~!%oj-!-Et-D\!-Et$Dn!s4'!-Et&SDoO3O1!v}4A!v}$p!v}-DQDef7Q1BQ!sl,CO2SDq!wd6!-Ez,D]Q:GQDd!#;a-!-Eo-7!#Gj'7!-Eo$>!#;d%!sE,1!-Eo0!-bj/SDr!xc~!xc%;3Q;5!#;g$!xG,!x[+fK!-B0~!-B0-SDs!-B3+7!-A0&Dt!-Ap+7!-Ap:!-b7$DuQ!/IM/!sf%vO2SDwQ1AQ!sF4<O2SDxO2SDyQ:]QDuQDv!s+$xQ:^!s/$u!#;i&uO!-A`I!x_0!#;i%!ts-!-A`%!-?7$SDz!xL~;?Q;@Q;AQ!-=~,!u5'!#lQ~!#lQ>!#krq!-&T-!#kobD;Q!#kR$D=!yC$=Q1Bf5!,|{J!#kW=Dk!#>D+O2SD{!s80!#>j+fDfMfVp!214&U!#kH~!#kH-!s+$!#>_XDl!%x~$D|!,z-DDl!,z-3SD}!#6Z3GO4SD~eSE0!#6`+D^QDcf4Q1E!#7A&FO2SE1QDn!#7D4D^!#7D/D_QDbf!#Zm%QE1QDoO3!sZ4_!sZ1!#L~'!#7}-!-Vy%eO2SE2Q3SQ!#O`+D[p+048!#G8&}!sA-;8O2O2!vpID!4I&$!veCD`!#>|@DaO4eQ!,|\$D]O2O6SE3O6SE4!,|d+!,zx+!sY$!,{X'DgO3O4SE5eQE5Q!,|Z16QDlO3SE6!sV&Da!s/'!#Pq&D^Q<:O3SE7O3O3SE8!,|406QDlQE8O4SE9eQE9Q!,|/1!16+$SE:!,|/78!$O'$E;!$O'$E<!sG6cO2SE=!$O-$E>!sG6fO2SE?!sG&@!sG6hO2SEA!,|/$EB!sG6jO2SEC!,|/$E!,|q38!$P<$EE!$DP+9!$Nz%EF!sS64O2SEG!$M=8!/\N$!sa$H!sa66O2SEI!$Ch+!t6+J!sS6:O2SEK!$C3+!sS+L!sS6>O2SEM!$M{8!tc-!&KP$SEOO2SEPO2SEQO2SERO2SESO2SETO2SEUO2SEVO2SEWO2foQ<=QE<QEWfk!s1$>QEVfg!s1$@QEUfc!s1$BQETf_!s1$DQESf[!s1$FQERfW!s1$HQEQfS!s1$JQEPfO!s1$LQEOfK!s1$NQ2jfJ!,|/EE:Q!$]s-!&Ua~!&Ua~!&UaG!#L]09!#L]]EX!,|I5E;!vi&EX!,|I5E=!sD,!,|A%EY!sG0?Q!s72A!sX-!,|93EC!sD-!,|13EE!tZ-!,|13EG!sb-!,{o3EI!sD-!,{g3EK!sD-!,{_3EM!sD-!,{JCEZeQEZeQ<gQEX!z=%<jO3SE[eSE\QE!{^$!,t;$!,sw$!,s[$!,s77!$A8$E]!$?\+:!,n6&E^O2SE_Q1AQ!,rZ7!sa&`Q!,rZ'!sa,aO2SEb!s[1V!s[-cQ!/h?/!s[%dO2SEe!ts17!s[-fQ!+,+':!&$u$2SEgO2SEh!s[1;!s[-i!#nr+:!#nr&EjO2SEk!tm1T!s[-!,{F$T!tm1mO2SEn!v,$!,qx6!sa&oQ!,qx'!sa,pO2SEq!s[0!|o%!$9[$Er!#_k+<O1Q=IO2SEsO2SEt!s[1!}<':!#ga&EuO2SEvQ1BQEu!v1&wO2SEx!#6f%yO2SEzO2SE!tX$|O2SE}O2SE~O2SF0O2SF1O2SF2O2SF3O2SF4O2SF5O2SF6O2SF7Q!,rYO7o!tq&@!tq'F8!u4&!s>+O2Q4|!uI3B!sV+!++41SF:!/\b;!&E1EQ=_Q!,mA&!/Vz:!&AB&Op+05>!#W76SF!/`=$!#Gnw!vwHF8Q!v#cgQ!,h,&=j!v&K!&DF5SF!/z2$!v&xO4SF=!z1$tQF6Q!,h$O!vAf!'TL&D!v>;!#=j&!v>%<!yB9>!s/$!yB~!yB~!yB&oQ!,`B,!v&J!yB8?!s/$!yB|@!yB$vQF5Q!,`NO!yBn<!v><3!v>/!&T[7SFA!s/$!yB~!yB~!yB&uQ!,\+,!v&J!yB8B!s/$!yB|C!yB$yQF4Q!,\8O!vAfxQ!,Y3&!v>;`!v>/!'a+7SF!s/%!yB~!yB~!yB&zQ!,Tx&!v#_!#]k}O4SFFQ<=QE_QF3!s/$]QE^p+03E!vC~!vC-!$9x7!$9~E!$J:3!-|'2QO2Q;EO!$JB'FG!$Im+SFH!$In7!'e-+!s<75Q;K!-ym2!,1QD6!sU0!'eP'FI!&`pC!$H$C!,QUD!'er~!'er,!,P+C!$FUD!-uq[!'ex<!+po?!,Nc&!tfD!,-[p!'{E'F!,K0%SFK!$D>,FL!+5V~!+5VMB!'RC`?WQ7WQ!,-T$97Q!,-G%>oQ>pQ>nQ1!$4[$sf;f5!+ag%!$Dc$;}!,,P2{O2SFM!#muC000SFN!sGCO!#nM?!'zI}!'RN:!#T]'L!#T]&FPQ!000%!s>+!#9/,?!sR+!'R`N!#9f'fF!00e&7p!-ks-3[p+!'RJ%!tD$<p+05=p+05>OOSF!#9/$!#pv~!#pv,!,HH'F!-Gn$!,HHK!#FcmT!#=F;N!#=F-!-$97SF!uE%!v;xSFS!#=,~!#=,D!~VB!#=,4>2Q;G!,jg8!'g8,FO3SFT!sP/!$`05!,F?E!#;yC!'ee~!'ee+!,Ev~!,EvN!,E&u>i!,C^%!#:q+!,BE6FU!'f2~!'f2S!{4\>m!+I3+?W!+I3&FV!+uP2;f<O2f8O3SFW!+I9%>OQ?M!,+^&Q!'x-$9f=O!7ZS%FXfH!#;\$SQ>TQ>VQ!,]=$!'wT7SFY!#;IF!s+>!#;7`!,Aj`S!+6Q%!#:z?!#jt$!#6m1!,AjW!#;'0!/#}+Op+03W!#;0':!#;02!#6t$!#;,~!#;,/SFZQ<=QEbQF1!s/$`QEap+03=!#N8~!#N8G!#87VFTQ!,A52!#8S+s!sB/!#8%6v!#8%d!0mG,!,:X~!,:X~!,:XGmQ?KQ!,71~!,71U!$FN'N!$FN%SF[!+B58!#F^@!~XY!tI,!#3K'fFfL!~e:!~`=p+05I!,7C~!,7C-!s+$!#Fl%EeQF0!s/$cQEdp+039!~b~!~b1!~/-!$@@~!$@@]!#A@,!,wZ+!$?th8xQ1Bf4Q!,A`2SF\!|nFBf0Q!0Wu2!{3+!#9}+W!'8~~!'8~-!s+$\O4SF]!yc$hQE~!s/$fQEg!#MZ~!#MZ,!,-R3LO!,-R0LO1O2O!#z=;!s[+fOp+036!#My8^!s/$!#gB~!#gB~!vF$?Q!,&q3!5EB$!v7I!-=L7SF_!s/$!yn|`!ye$kQE}!s/$iQEj!yn~!yn7FP!v?<;!v?0!,us7SFa!s/$!yP~!yP~!yP&BQ!,#V3!yPA!v7H!%Ty$!yP|!$?\$nQE|!s/$lQEm!#Fe~!#FeA!#B?>!#WK:>3O3SFd!#n,,4O3SFe!#Fr9?bQ!sB-!%9#G!%7c2;M!%7M0!%7v'DGf9QDH!#n?/!%9U,!sh'4!%8M29!%8M9Ff!%8M%Fg!#>1CO!#=EB!+jeD!%6$D!%5aD!#WE9?J!%4uG!+j;f!#np\g!%43^;j!+~C_q!+TV1!+|w7SFh!%3Z~!%3Zq;v!+R}+1AQ1Ef:f4O2f?!+j%'?YQ!+iA$EO2SFi!s3&GO2SFj!s3$\fI!sS$!#Y[a!#NI`!%3?J!+{b7L!#MB,O2SFk!#N$S!#Mw=!t1+!#YR1?!#Mk5!#YH-!#8~$!#Fv~!#Fv,!#Y+~!#Y+i?S!#8L'!+z,D!#6h,?V!#xe~!#xeSB!#Wnc!#xn-?W!#xn%SFl!#xq%1Af@Q1Ef4f!']{$!%>S$!-#d+!,ja&!/fl&Q!%>a$J!s0+L!%>k'NO2Q!#y6H!s+ASFm!~?d!+tV~!~?&T!#D<+!#Y`v!~gO!#e64SFn!zr$!#Rg~!#Rg1oQ!+td$E{Q!+tdO!#yCmM!#yC;!$\D%!#yC$!'}m7SF!~P%!#yCyq!#yC~!#yCc>a!#6++^!#gFM?`!#6+~!#6+M!#5r[!#5_'!,'P-BO2SFrQ1AfD!#sW+7f;O!+l_2;O2fE!#5o%FjQ!,'N%\!,'N$Bf;!+l@cSFs!#5b~!#5b8f!+lI6!#5:S!+lIN!$/S5!#54+!$/N3MSF!6?:$!#54~!#541uQ<=QEqQEz!s/$oQEpp+03I!#sG~!#sG{!%eI'!-pc'!6<-'>4!#Ss%vO3O3SFw!$Bs'x!sl&Fx!#s^89!#s^d!+kj~!+kjp!+k2,!-bg0SFy!#ue~!#ue~!#ueH!+j&-?hQ!--HB!#4u&z!#4ui!#v=b!#v'/!$=u,!#55v!#v'+!$>L'!#v'3!$=o+!#5G<p!#v'$SF{!y]$!#v-~!#v-4tQEy!s/$rQE!$cu~!$cu6F[Q!1B5D!v<%!#CX7|!s/$!#hP~!#hP~Q8@Q?jQ!+e|3N!#Vu$}!v:a~!s/$!yP~Ex!+=B%EvQEwg04MQ!$s++O1g04Nb!s7/!+ff'SG0!%$t6O!%$z+!$s~&!+ff'!+T,~!+T,~!+T,G!s6$Eu!%$hVG1!+fq$G2!%V+$G2!+af9G1!+fq$G3!sO&3!sO=:1O2SG4!sO&4!sO>2O2SG!5CQ%G5!+fq9G1!+fq$G6!sO&6!+c19G1!+fq$G!5@=%G7!tI>5O2SG8!sO&8!sx>6O2SG9!sO&9!sO>7O2SG:!sO&:Q!+fq8G1!+fq$G!0]D%G;!+fq9G1!+fq$G!597%G<!tI>:O2SG!58t%G=!ul>;O2SG>!sO&>!sx><O2SG?!sO&?!+fq&!sO5A?O2SG!55&%G@!ul'!+gB@O2SGAeQGAeQ?}QG!{%$!+,<~!+,<PA?Q=9O4SGB!'}1CSGCO2SGDeQGDQ@AQ!+dR':!#3vk!+9Q~!+9QY!s6%!%%6&;O!%5o[!+di$GEeSGFQGEQ<=!+`r+:!vh&!'{Z~!'{Z~!'{ZG!vh1<!vh]SGGQ@JO4SGHQ!+dX-:QGGQ!+dX2e!+dX$G!+e8%G!s^$K!+dX'@OQ!+d4I!%/Z'!%/&'G!&<M%!s>,!%/Z7D!sV+M!$7S1GN!%iR/!%]0$GO!%iU2DO!&D%8EO!&B~0!sy$P!%ig5F!&C~5GQ!%ij/!&Do/!sF$R!#B}S@VQ!+aV0Pp+05NO2SG!%^4&NO!#Bz&N!#JL,fQp!%1I;G!&]F$!#F5~!#F5@GLQGNQGOQGPQGQQ!v6WYQ!+^5,!v&J!$<ieSGU!s/$!#E}J!#;4'!%Tr$GG!+^>$GV!+^>0GV!+^>/Q@\QGG!+^9-Q@^!+Nd+!}K$!+]f&!s1%!+NV3GHeQ<=QGK!+]f/E2O2Q!+]XI!wkd!#UJ2!+]^~!+]^Q4!+]^f!uV3!+][5eO!+][O!#dF$!{4:!%9W'!{4$@O7SGW!tu$!#}&~!#}&R!~8ffQ!+Y{,!v&J!~8hX!s/$!~8^EO2SGY!#H^'!~8%Y!+Z+3GGQGI!+Z+5GJO3!~C3`!sB-SGZ!~Q+GZ!~Q6K!+Z%&Q!+Y|'!sl$!+Yh%!+Yq&GJQ!+Yi%G[O4SG\eSG]QG\Q!+Yg+Q!+Yb@!s8+9CQ4!+Yb'G^O3SG_!t$%`!sH$!+YG&!+YU0w!s40uQD`O1Q!+YS$O3SGaQ<jQGCQG[p+05<!#A[&!#C@]!+9:~!+9:Y!#C@0=!#C@OSGb!+Yo5;Q1bQ!+Yj%!5:L71Q!5:32O1SGcO1SG!+Vd&!+Z=0<`!s/&!+Y]'!+YU'!+YM'!+YE'!+Y='!+Y5=:F!s8'_!t?,9iO1SG!+W7&!+XH'!+Y5'!+Y,'!+X}'!+Xu>!t0'!+Xm'!+Xe4!+X]=D`Q!+Wm2SGfO3!s$KSGgQ!'bR%Q30!&7\$GhQ!#QU~!#QUJGBQ!+Nd@O3SGiQ!+Nf1GIQ!+Nf-GjQ!+NV0!+N5De!+N5&D`O4QAGO3SGkO9SGlQE8Q4mQ!+M>3G!%i,%GmO!+M>%Q!+M91G`QGaQ!+M4'GCQ!+M/$GbO2QG[O5SGnQ!+M2+Gm!+M2%!+Lw<!+4G+=!#P>k>!#3|@>!#3|1>!#3|1>!#3|1>!#3|1>!#3|@>!#3|1@!#3|4>!#P>^oQASQGlO1SGp!+@;,1{!'&l$f0QAWQAXQG!#\:$9CO3SG!&xc$!+@X,?!'j%%Gr!#AV,!+%q0<QGoQGl!'ts'!+EO/!%a4$GoQA\!t[&sO!'lr%Go!sd%A_!s@&tO!+Fs6O2SGu!xy9!+El~!+El~!+ElG!xy1?!xy_vQ!xq0GqQ!+Eo?Gv!x=0!+EU4GvQ!x5-v!s\&!x,9!+#P5!+A<,!&N5&!5F]75Bp!&Q~&!5F]'!s{$0O2SGwf!+Kl3@!x~lA!x~AA!x~2A!x~2A!x~2A!x~2A!x~AA!x~2C!x~5A!x~_x!x~4!~T2B!~T'y!y=<?QGx!y=/!&Sl,!3uo%5!3uo%Gz!yW5x!yW/x!sv&!yW3!xJ0!+Ef~!+Ef~!+EfG!s6$F9!x;X{QGp!+L9,!x;,!+L0&!20$$G|O3SG}!x><@QG{!~U0!+Je+!+Kq&G{!w|/{!s\&!w|1!~M7r!~M4!5FP75Fp+05E!v3%!~M4~!+Kc-!+Bb~!+Bb~!+BbG!s6$GM!x{WH0QGp!+Kn,!x{,!+Ke&F!~8&H1!xx<C!w'&D!w'lE!w'AE!w'2E!w'2E!w'2E!w'2E!w'AE!w'2!+@i,!#6L&E!#6L]H2!#5]9!3z[%5!3z[%H!+-8+!+L#&H2!|_-H!vI$C!|_5!x82pQAuO3SH4!x/<D!x/&E!x/lF!x/AF!x/2F!x/2F!x/2F!x/2F!x/AF!x/2H!x/5F!x/_5!#5N/!+Jf+!+Kp&H5!wm/5!w%%!wm0!#5L6!5@H35!5JA7!2o{$!ve$H!#5L3H6!+Kb$!xl,!+KY&I!}~'7!xu<G!xu&H!xulI!xuAI!xu2I!xu2I!xu2I!xu2I!xuAI!xu2K!xu5I!xu_8!}~:!3|J%5!3|J%H!6Bc+!+Ks&H8!y7/8!sS%!y72A!+FG~!+FG~!+FGY!w_1J!w__:!}V0!#D|+!+Ks&H:!wE/:!w%%!wE-!}T7~!}T4!5Jv7!2c`$M!uL%!}T4;!+Ke-J!xD&!+C;~!+C;~!+C;G!xD1L!xD_<!xD/!+Bu,!+Ke0L!vllM!vlAM!vl2M!vl2M!vl2M!vl2M!vlAM!vl2O!vl5M!vl_=!{i/=p!zF$!{i0!w,%!+@q+=Q3YQGcO1SH>!w/%!sP%SH?!+Ke1!s[3!wb+M!wblN!wbAN!wb2N!wb2N!wb2N!wb2N!wbAN!wb2P!wb5N!wb_@QGd!wb+@!w3%!+L#9!+Cx,>Q!w_%!+FM+1!+Ke&SHAQH?!+Cs4G!'x%%HBQH!'fe$|QGcO!+Cs0HB!+Cs'H>!+Cs0H!&g-$=!su/!+Cs%G!+$T%H>O3SH!'l>&H>!sT$!#;x2!4$x%!+C]%SH!4KZ+@f!+Cv5f1QHBf0O6SHF!u~'!+Ge+?QHB!wI$!z_+GQ!+HX?Q!tL&!+DI%HH!#893P!#897!yA$Sp+05RO3SHI!#8<-SHJ!+Hg-!uH/!sz&!uI'SHK!s}1!sx%!tg$O3f@O3SHL!+Ee&!+GX3!+EL,B!xn&!+EL0QHCQHD!s`&HB!wE8S!+GB%!5M&%H!4+Q+!+GB%R!sy1!+GBET!s_%!3~&$!su+D!wa&S!x=1!+G?1!tN/!sW&!tO'f!'1\$!+G8&H>!+G89SHN!+0;+@QB^O2SHO!#4;/!+=K~!+=K~!+=KG!#4;0Q!$;c&HP!#4>WQQBJQGg!+4m/HPO1SHRf<!+4f$HS!'}:%HRO2SHT!+0-'HOQH!|,$UQ!+01-A!&\Z$HV!++_$H!&mk$!sD-_O2SHX!&\Z$HY!sD3cO2SHZ!&\6$H[!sD3!ua$\!sD&]!sD3hO2SH^!&\Q$H_!sD3nO2SH`!+'9$Ha!sD3pO2SHb!+'<$HcQ!$L+%!sG,41O2SHdQ!&\l'!43Q%SHe!sP34O2SHfQ!&\i7!43W%SHgO3SHh!sa36O2SHiQ!&\i'!t3+j!sP3:O2SHkQ!&\f'!sP+l!sM0>O2SHmQ!&\`7!453'SH!v:$oO2SH!u~$qO2SHr!so/BuO2SHsQ3Y!z8&!t>+tO2SH!sD$vO2SHwO2SHxO2SHyO2SHz!+-='!#Qc$Q!+&0$!+%r$IQHVf9!+%r8BiQCSO3SH{!#g$$!'z1$HYQHz!sw3_O2Q!+$r$EQHXf9!+$r2!si2[QHy!si3cO2Q!+$Y$AQHZf9Q3c!si-c!si3]QHx!si3f!si$f|QH\f9!+%A2!sf2_QHw!sf3hO!'{L0i!#6C'xQH^f9Q3h!sy-h!sy3aQHv!sy3nO2Q!'}+$7QH`f9!'}+2!si2cQHu!si3pO2Q!'|t$6QHbf9!'|t2!si2rQHt!s/$eQHq!sr2!+'p;!4:x%!ud&pQHdf9!+'m2!t62hQHp!t,34!t,4!}55!4;['!t;&lQHff9!++?2!t;2jQHo!t;3!++<:!uB1hQHif9!++<2!t,2lQHn!t,3!++9:!t,1dQHkf9!++92!t,-!s|2>!v@8!~s1!v@&SH|!t5+cQHmf9!++]2!t5,!$d}'!t=%3Y!#:>+!7\B'1!tG2!sE%!uE0g04P3!#3d-QHsf0!+'b4Q1AQ!#9L$!#94$!#8t$!#8\$!#8D$!#8+$!#7l1!#7b&Q3JQHIO1SH!6K]$!&bA,!#7[6Q!sM$!&bj1!#7I&Q!sj6!#7:%!sA-!s>%!#7'5!t&-!vj&2!sT'!#6h%!sl+!sF'!s$'e!#E0&HIfAO3eSH!$kJ$!+,o3!s+$!+,g%!s+$!+,_C!s+$x!sLHy!sLH!+,K=SI!#C}$!$t;$!$pq$}!s+$!uE$!3S#$!3Rq$3!3v+7!6ii<57!#Is%6!#Fz$I1!#Is36!#Is7!'N[$p+058!'N`4!sl1k!sl1l!s[$Q1!6ii?SI2e!$U7%!t3$7O2SI3!#F_&33i352Z!v]$35f0O1Q3CQClO1SI4QCmQCnQ!+'4'CpQ!+&Z'Cs!#E[%:O1O3SI5f1Q!+%C~!+%CK!%X>B4Q8i!3hu3!s2,4Q8hO4!'hl_92Q!8=D-!%+ECN!t1U5<!3??0I6O6SI!t9D!szA?!0<>gK!0<>:93QI6!/DAG!3f=C5F!%/+M!3dx-O!+-WuvQ97Q!31b'I8Q1Bf!:u>$!+-c+YQ8ZO2O2QCwQD!$Y$%f8O2SI9!+-`{Cx!}X&KO1O3Q!+,l$!#A8$!+,b/!sL,!+,l~!+,lMCzQC{QC|Q!++U'C~Q!+'{'D1!$@c+O3SI:f1Q!+'?I!'xa]!'AT'!'{|9R!'AT~!'AT/I;!vI$!'{n$I<Q!'{U~!'{U'Q!#6p>!3]&e!8K;-I!%:AC!#5?b<!/e&0I>!#5BZ!0JZ>!#5B$SI!&VsC!3[IE!#5E+!3ZM-!$b;j1E!3ZO%I@Q9T!/N`$2O2SIA!#4p0[O2SIB!#4s$8]QI9!}H%f7f8O3SIC!#4vjf0Q!+,u;!#4e%!'mg&L!+-'1!3pg%!s+$!#4[~B!'mI~!'mI+!um%6!#5?$DeQID!'PD3DYQ!3N7'!s<,1CO2SIEQ9CQ9FQ9Gf0!sC&8O!3KlK!-zHj!&1fT9!%r[C!'K$q9OO8SIF!|cX!&1i3!#>I+G!'Jk+8[!s>+!{{RBf0!/,C&!$/0'!$-c'fC!/+N&H!-Ct~!-Ct/!3Hv'SIH!zi$UQ9CQIEO3SIIQ!3HwS9!#MM%!;1x$SI!9h=3!s@&!#MM2<p!'u4'!3X2'IK!#MP,!9h@3!so+SIL!#MS%:!#L3+!'u=CUSIM!'u=26Q?mO3SIN!'qhG!'qW-4n!'qW3IOQ!'q5+IPO3SIQO3SIRO3SISO3SIT!'KN+6!'q0/:!#5p':O1f!+gZ$|!sB/!'q00;!'q0S!/1'^!'q0&!/&:D!'q0~!'q08:!'q03:!'q0-!2&f2:UO2SIU!#TP$!sC4[O2SIV!'pv$=HQIU!s+$VQ:^Q=HQ=H!'\3%=H!'pvJ!xE0!'Pd&!s6'!'pvb!#T5]!'oY'!+Q^CNp+05H!'oJ~!'oJ^7Q!'Wi'@C!'k}I@C!'k}>6Q?m!'k}%IW!#34%INQ:AQI!/8-~!|w&PQ9UQ!/:M~!/:M/!'kB-?m!'kB$IX!s4'!'kB'IY!'kB1!vB%A!vB$Z!vB-DQIRf8Q1BQ!sl,CO2SI[!w%6!'kB,INQ:GQIQ!#5s-!'kB-8!#;x'8!'kB$?!#A|/8O!'kB39!'kB/I\!x$~!x$%!#Pl&!#=|9L!#Pl~!#Pl0]Q!'kB'8!'jZ&I^!'kB+8!'kB-!2=F2!sT%_O2SI`!sF8<O2SIaO2SIbQ:]Q=5QI_!s+$aQ:^Q=5Q=5!#5{&5!'k0J!xM0!#5{%!s6+!'k02Ic!x:~!'k06!%bKP!&=32FQFv!&]C:3!sB,SI!/V%,SIe!1YBIDG!+Ne+M!&<X-O!&=H-!0=E7!&<y'If!#US_!1X6%!#T:+!/T6C!#J;D!#V?D!#J]E!&>:f!'o%O!sj:!&;f9^!1Yo$I!&pH[!/mE$SI!2x^Z;j!17v$Ij!sg[qQ;bO7SIk!sg[c!#[,F!3P3'O7SI!'/%,!2vf5SIm!#YO_!+Ko~!+Ko;{Q1|f8f0O3SInQI8Q1E!+p1$SIo!&rr+;u!#hO%SIp!&rr%8]!0<o+CO2SIq!s3$RfEO2SIrQ!0<r%UfIO2SIsQ1AfKQ1Ef=Q!;``$!sa%!&rl$!%98$SIt!#[IO!s++SIu!#RsQ!+LOo!%h,,M!#@@$v!+LO8KO!'-|%Iw!#jm&!s>+!#F{+!+LEL!#kC0DfEfH!#kC&6!#kH+p+!+}A%!t:$!%p%+H!+LO~!+LO0!#G|_!2slG@C!'xd4Ix!#C|3GO4SIy!#D#,D^QIPf5Q!'xa$?m!'xa$IzQIX!#Dc4!'xa-INQ!#Sv+f2!#FK+IzQ!#F08IO!'vM+INO2SI{O6SI|!'vK66!/II%!'vK$ITO3O4SI}eQI}!'vK27Q@CO3SI~!sV&IOQE7O3SJ0!'v207Q@CQJ0O4SJ1eQJ1Q!'v219!$@V$J!6,;75!6,;$SJ3!$@V$J4!sG6cO2SJ5!$@;$J6!sG6fO2SJ7!sG&8!sG6hO2SJ9!$@_$J:!sG6jO2SJ;!'v2$J!'w^3!6,Y$SJ=!$6j+!%p+$3SJ>!sS64O2SJ?!$688:!$>k'J@!sa66O2SJA!$5^+!t6+B!sS6:O2SJC!$5++!sS+D!sS6>O2SJE!$4[8!tc-F!'fJ$JGO2SJHO2SJIO2SJJO2SJKO2SJLO2SJMO2SJNO2SJOO2fpQ<=QJ4QJOfl!s1$6QJNfh!s1$8QJMfd!s1$:QJLf`!s1$<QJKf\!s1$>QJJfX!s1$@QJIfT!s1$BQJHfP!s1$DQJGfL!s1$FQ2jfK!'v2EJ2Q3YQ@h!$3Z0J3!s<$[!s<2!$nS&@F!'rU&JP!sG07Q!s729!sX-!'rU3J;!sD-!'rU3J=!sD,!'rU4J?!sb-!'rU3JA!sD-!'rU3JC!sD-!'rU3JE!sD-!'rUCJQeQJQeQ<gQ@F!yW%<jO3SJReSJSQJRQ!'rUL!,2o$JTQ!'rU';!'nk&JUO2SJVQ!'rU:!sa&WQ!'rU'!sa,XO2SJY!s[1V!s[-Z!#OI+!s[,[O2SJ\!ts17!s[-!'tJ$!s8'!'oJ$J^O2SJ_!s[1;!s[-`!#<x+;!#<x&JaO2SJ!'tD1T!s[-!'tD$T!tm1dO2SJeQ!'rU:!sa&!'tJ$?!sa1gO2SJ!'tJ0!#=c$!+yS$JiQ!#aJ'=!'rU&J!~H$k!~P&lO2SJmO2SJnO2SJoO2SJpO2SJqO2SJrO2SJsO2SJtO2SJuO2SJvO2SJwO2SJxQ!'qoO!&&\:!#Q}:!'owx!tyy!'nnwO4SJy!w&$tQJwQ!'nhO!u8T!'mhw!tyy!'l_wO4SJz!w3$vQJvQ!'lYO!u8T!'kYw!tyy!'jPwO4SJ{!w3$yQJuQ!'jJO!u8TD!u8w!tyy!#{jx4SJ|Q<=QJVQJt!s/$TQJUp+03F!u=x!&L]H!#VG?|Q!'gT,!'f5E!$EL893O6SJ}!#Y^'!'`x~!'`x~!'`x5!$'^'J~Q!'_I~!'_I@Q!']=~!']=-!']7'JsQ!']7O!}9TR!u5wSK0!|x~!|x@!yaB!#lU4>1!'\'<>3!'[uc!#kGE!,:i+K1!#eeB!~</UO8!'XO~!'XO~!'XO01{!28&$8O3Q;u!~J+Q7WQ!1^f$>m!1^f%!&Tp%1!'Xa&<f=!'lJ%!1^E$!1^H'!0Q'$f!+N0$B!1s{$>O!2_z%!&>r$!0@?'!1]^$!1sEp!#drf!'Xe~!'XeyE!'Xg[!#6W~!#6W/SK2Q<=QJYQJr!s/$WQJ!u#$>!#>[~!#>[`!#z84?QO3SK!'8d9D!sE$!#z;$K4!#4g7!3yyD!#4:O!sH:!1q2D!'~{f!1pR~!1pR+!'71D!3s6,!'|h&O8SK5!s1,6!#7X~!#Bp~!#Bp2!#7X$9f7O3Q>m!#B|+K7!,BD+!#7K'5f<!1_X,OQ>PQ>Q!'ha+!0P>HSK8!sGC9!#6vo!'|n`!'\|~!#7X-!#6p=!'&D?K:!z3$!#6n~!#6n';Q<=QJ\QJq!s/$ZQJ!,D5$!#6n~!#6n;!{<?!#6F$Id!#6O5FvO3SK<!#D81SK=!#6R,!$0\D!$0/~!$0/~!$0/6!#60D!$/FD!$/#D!$-`D!$-AD!$,P,!'`j+O8SK>!s/'?O!$,Q~!$,Qv!$,E$IoQ!$,%'!2;K'B!$+M$;~fD!s0+FO2SK@Q!':M$!0q=$fJQ1Ef<!$,#&!':^TSKA!sG>!$+g~if0QF}!$+U/!#6c5!#6Y5!$+CCN!#7C-fEfF!5={+7p!'EY:p+05I!0q/~!0q/4J_QJ!#z/$]QJ^!#Upx!'d-w!tyy!'bpwO4SKB!w&$bQJo!s/$`QJa!u8y!'aiw!tyy!'`SwO4SKC!w&$eQJn!s/$cQJd!#>a~!#>a]!$I>/eO3SKD!#\-8\!'`-A!'^JD!#\-E!1^$K!557:OO6SK!1F_+FhO!$A|~!$A|z6O3QJ~!'@f+1AQ1E!+I4%@!'OG-!#;O$;~!1,f&<3fJ!sF$!#;HR!#;T0F!#;H~!#;H5!#;E/!'Z%yE!'Z'Q!#;K~!#;K,!#ZH~!#ZHA!#nlE!'YwN!},-!'Yw~!'Yw~!'Yw;J~Q!'Ww~!'WwFQ!'Ud~!'Ud-O4SKGQ!'U^$JmQ!'U^O!#<pS!'T^wSKH!#qj~!#qj]!'TRO!#bs,!'TR~!'TR~!'TR%J~Q!'Rb~!'Rb:Q!'Pq~!'Pq-O4SKIQ<=QJhQJ!$G9$fQJgp+03J!#8/~!#8/c!#D5'!'P$'!#Cw+rQ!'PG'Q!'P;X!#x0-!'Mh~!'Mh~!'MhCK7Q!'M/~!'M/LQ!'Jy~!'Jy-!#Tf%k!&{}%JiQJj!#8lx!'Irw!tyy!'HYw!'Gu%SKJ!$R_8O!'Gs;!':{&@z!%th0KK!'D{$KLO2Q1BQKL!'?p9KK!'D{$K!1hI$QKM!sO=:1O2SKN!sO&N!sO>2O2SKO!sO&O!'D{9KK!'D{$K!38[$QKP!'A;9KK!'D{$K!2_i$QKQ!tI>5O2SKR!sO&R!sx>6O2SKS!sO&S!sO>7O2SK!:d+%KT!'D{9KK!'D{$KU!sO&U!'D{9KK!'D{$K!:cu%KV!tI>:O2SKW!sO&W!ul>;O2SKX!sO&X!sx><O2SKY!sO&Y!1+nIKZeQKZeQ?}QKKQ@?O2SK[eQK[!'BG%AR!'>}$K\eSK]QK\Q!'>}-;QAa!';X$K^Q!';X-!s?%MO4SK_!';9U!'&9:!}r;!'7Rx!tyI!'5AG!'&%4Aa!'5;$K`!'5;0K`!'5;3Aa!'5;;!w-%!'5;%!s1%!'%h3K^eQ<=Q!wO$!wM$b!'53K!wMR!%,^-@dQ@eQ!'13~!'13-!uEI!'-zG!wq9EO2SKa!0az0Ka!'-t3Aa!0az0i!wq3j!wq,!0a^5K_!'-[4!s^%nO4SKbeSKcQKb!'-BO@rO3SKdO3O3SKeQ!0_~1=Q4!&2Jc!&xQ~!&xQY!&2/DSKf!',55<!',5%!0_q9!0_94!'+Za!0^i5!'+l'!'+R~!'+RC:FQ!0]A]K!'+O+A?QAAQAB!'&1-AGO9SKhQJ0Q!'%Q6!s@$O4SKiO!'%Q9!{-%!0O_,!'%Q%Kf!0OZ%SKj!%L0'8QKi!'%QGAcQASQKhO1SKk!&~+>Kk!~d$9CO3SKlQ!0?GBKh!&xV>AcQA\!tD&mO!&F`%!0?5'_!s@&nO!&}m9Ko!u=4fQ!u50K!&5-&AZQAhO3SKp!t~<>!sd$!t~-i!t~5fQ!tv-!0;r%!tn:!&V35G!/zf4!7jz&SKq!%Rk%A!#31%A!0G;>Ak!u^=G|O3SK!'&M<@!sd$h!&q_6!u^+k!u^/!0=Y%!u^4!tZ'nQKk!&sG,!tZ,gQAmO3SKs!tZ<A!sd$!tZ-!06[+!0@-'n!tZ/!06[%!tZ2!w26H!:-+3!&jf%O3SKt!w2&!+;T&E!0?o>!&o,~!&o,~!&o,G!#8{D!#N@1uQKk!&s#,!x[,l!&mm$Kv!x[<!&mm~!&mm~!&mmO!voTw!{f0!&mS+!&rB&Kw!{f-Kw!vg%!{f4!wS2!0?:&H!&lT%Kx!w\<EQAv!tQ0!05b+!0;p'v!}9/!05b%!tQ0!}77!:,B3!&iw%O3SKy!}7&I!w`&I!0;Y8!uG,!&nu&J!uG'z!uG<HQA{!uG0!#6t+!08''{!uG/{!s\%!uG2!sx-IQA}!sx0!0/2+!04^'}!sx/!0+#%!sx-!v?6B!#4P4!0#0&SK{!v?&M!v?&M!04G>K!&cr~!&cr~!&crN!|gT|!wy/!&bb,!&gF0!&bb~!&bb~!&bbG!vRT!{+/K!{+$L!{+1!vk%!&bC+=!/|o%!&bC&SK~!&f|2!sS/!w@%BI!00X-!yh%Q!&cW:!&`W+!00>&!&`W&!~`%!&cW$L0QK~!/~6&<Q1!0++0!&`Q,@!/}t6!0'j'SL1!sY'!&`0+!0'S&!&`0'L2!&aw@!:z,%!&_`%!~D4!&_w&SL!&><&!%^b&S!0'Q<!u9/!sn&!u:'SL!/K2&R!sn&R!0'T&!&a\9!tz-S!&``-!t1+!0&6&!&`w2!0&6DT!&ar%!7a+%L!sz,C!&a9-!&arNU!s_%T!tq1!0&3&T!x81!&ar1!tN/!sW&!tO'!&ar1!0&+;SL6!&ar%!0%R'!/pi$Kg!/~B+HgQ!/}v'HgO2SL7!/}y-HgO3SL8!sn'!/}k&!/lw$Kg!/zc+H|Q!/z?'H|O2SL9!/zB-H|O3SL:!sn'!/ym&!/i+$Kg!/ve/!xy%TO1O1SL;Q!/v^'L;!/v^0L;!/m`'!/vM1T!#5rkU!#5r@U!#5r1U!#5r1U!#5r1U!#5r1U!#5r@U!#5r1W!#5rVL<!w&'!/vM&BYQBZQB[O6Q!/u}'!/uM1U!v`lV!v`AV!v`2V!v`2V!v`2V!v`2V!v`AV!v`2X!v`X=!v`'^!zd3!/_]$L>Q!/uF'L>!/uF0L>!zd,!/tn0V!w&lW!w&AW!w&2W!w&2W!w&2W!w&2W!w&AW!w&2Y!w&X?!w&'d!w&3!/rB$L@Q!/tg'L@!/tg0L@!/tg-!/tO:X!%MU$SLAO3SL!%Nh,!/tH:!sW+CO3SL!%Nl,!/t0$!tl%!5Yt$LEO3SLFQ1AQ!/sp-BvQ!s@%G!s:-y!s:&H!sT$|!s+$~Q1AQ!/rP-!/rF-!t1&IO3SL!-G{,C4Q!uA%K!s:-!/r5,!/mS%SL!-H&,!/r'-!sF+M!sF-:Q!ud%NQC@O2SLOO2SLPO2SLQO2SLRO2SLSO2SLTO2SLUO2SLVO2SLWO2SLXO2SLYO2SLZ!&j#'LAQ1!&c,A!<||'!#;Q$SL[!xV'A!/q>'SL\Q<=QLDQLZ!t$'C!t$6!x01!t$4]!t$'C!/qA'SL^!t$$FQLY!t$'E!t$2!xY%Y!&`N-SL_!sr'EO2SL`!/qD0LXQ!/ps$LGQLW!s~,L_QL`!/ps,LHQLV!sE4!/ps-LU!&c_/W!&mi-OQB{Q!/oN,LT!sR3!&mD+KQB}Q!/nv,LS!sR3f!&m,'CQC0Q!/nF&LJQLR!sR2!&iT;!vB2afvQC2Q!/n+&LKQLQ!sq34O2QL[frQC4Q!/mj&LLQLP!sO3!&hT:!tB0fnQC6Q!/mP&LMQLO!sn3!&h=:!sn1jQC8Q!/m6&!{v$!sn3>O2QL]fiQC:Q!/lt<W!&nX-=QC<Q!/lD3W!&n8-<QC>Q!/kl8SLb!$,Z0lp+05X!#48+fFO3!/hd$r!s+$!0G^$!$<=$!/kW?!s+$!&df~!&df`L!/m@$!&dfI!&#S-1CO2SLd!#GI,!&b\-p!&bV'i361sn200113601021112{1112[i372s!t1%7i382A2!s]$8!s]%91l!s]239!s'$!sW':1A!sV$:f!/]J%!|7$4o!$fq'1O!/kU$Q;!u-&0O!$S6&!7_I+E!sB9g04QbSLe!sD9!sb2!7`b'!7_N%!s]+!s?3!7]%$!/mO-!sD%2!sD$CeQ!/lk$ChQCiQCkf0QCl!&f+8Ct!&eo%!/_u-!ss%!-LL$Lf!/_//!sE2!vM+!s?$!sI+!7:f-!sX2O3SLg!/`I0!sD%!%Z4$LhQ!/`I5!sH%!-MP$Li!tC,<!tC+!sB&jQ1!%#:$!/`I3!sW%>!/`I3Lk!/<$$Ll!/`I2!sX%!%[>$LmQ!/V?-!tP,=!tP+!sO&n!$%lG!/V<oQ!$Az:!$bi4!$bS'!/V6$SLo!$E_1!&,/?8!s<:;MO4!6,j-!,CVN>6!-2z-!sl1O!3CPE!/TJf!4]w^!/SV9:!4TH/!s|Q;WQDL!-1JE!%3yC5!4Y/[^Q;U!u6]!/T3_;j!2tX_q!,El0!/Q$8!$MKq!$M9B!$LmMEf0f5O2SLpQ;v!3/b+8wQ!3/U$!2pN+8]Q!,&p$AO2SLqQ!,D<$CO2SLrQ!,DL%\fGO2SLsQ>L!$h^4!s+V!$NET!$N3A!$hs1!/P$?!$hfF!#7;$O!&a5%!/OtHO!$;'$!&&F~!&&F%!&aLY!&oX;D2f1QDAQ!/i%~!/i%h?FQ!/hI'!sB6!#:>+!/iE+!$Xk7!/fWD!#8^O!/\g$!$tv~!$tvo!/\\$!,6U1Fr!~Y&!%1B%?Z!2{V'\!$tn&?ZfJO2Q>|!~dh!~j[!$tkP!/\51!/[{{!/[yN!$tk~!$tk,!y5$!&mV|!/[k2!/YU'!/Up8!/U^-CO4SLtQ!&c?1!6|P%4R>SLuQ:C!/V-$LvQDcO3SLwO3SLxO3SLyO3SLzQ!/EH1LyQ!/A[-LtQLxf7Q1EQDq!/127LtO4eSL{!/AS/LwQ!/2'-!tL$!/2'$E1Q!/B>6LvO4eQ!/-lFLzO3O4SL|eQL|!&7G%!/-\=Lv!v?3LtQ!6'~%L}O3SL~!s2$M0!/-u5M0O4SM1eQM1Q!-x$-F7Q!-jC-!-d3-!-]{-!-Wn~!-WnZ!#5%>K=!&QAL!#J~6!&Q47!/xV'M2!,<#d!%G4D!#J]D!%G4f!#Ie,!%E,&O8O8SM3!#:`~!#:`q;vQ1E!7rT+!,Y1$8w!-Ry3LqQ!#FD$LsQ!4DP$Ef;!%Dw&!3M~`SM4!#:b~!#:b/!%DqD!#:b$!%DqT!#;8$!,;<:!%Do9KSM!7S-~!7S-/2!-Q{1!-=}~!-=}`!zn?!#FH4FT!%d%+!sB4d!sB/!%dBW!#4>,K6!%|J~!%|J~!%|J3!%;x+!%`@&4f;!-JH$Q;zQ!-]I&SM6!}xD!%2C~!%2C5!%_Y~!%_Y<!%_WU!}A%!~7~!~75!-=F$!-6d-!-0$-!-%b-!,cG-!,UE~!,UE`!{-B!%'X%GQFH!%H--!-o$e!3Ut~!3UtN!,T$,!-kV/M7!#48~!#48~!#48<!-kF-5!5HE$O3Q!-j[CM8!#48~!#48K!,Sd~O!,SZ0!,SXROOSM!/\A~!/\A3O4Q!,LD?!,Af&!,?R%!,;v$!+y,H!$qr-G^!$5,$SM:Q!+x73!+u,<GlQM!$jp8G!#OS&;!$jp:!t8%!+m#/M;!$jT8GuQ!'bZOI2e!#|W9Q!'`#:!'_j&LfQLgQ!#wO'LiQ!#vu'Lk!#vp+O3f1QLmQ!'P_-Q!#uu~!#uu'!#7Y,!'`K88f1Q;1O4SM!4BxC!'P<f!'Ogvo!'Og&M!-9^D!'F%D!5KMD!#sP+8s!#pX_!'FN0!'Oy$IAQ8\Q!8BS&Q!'OQe!'OK+!#a[5!'OA7!8&9~!8&9,!{r,!#lsjI:f1Q!'ZG~!'ZG-!#<aP!#lW4K<!#MQ0DC!#M>+SM>!%{1P!'Zg~!'Zg+!8M0+M!5Z]`8E!'[^/!u3D!t<D!',[g!0q0D!%|t~!%|to!0P7-!#4S1!#4a_!%|r~!%|rA!'^p+8O2Q1Ef9!0tM&!&EM%l!0tM%!&EM%I9!&E7+!#rn&4!#rn'4!#rn'7!#rn$T!#=N$f>f?O!0PL_!#7EQ!#s-~!#s-4!#r|P!#9#+!#s-0L!0P,Q!#8W$!#s2~!#s2~!#s2&!'aM<IHQ!'Z--!'Wc'!'WS7!#s:4LvQIPO3SM@O3SMAO3SMBO3SMCQ!'LG1MBQ!'I=-LtQMAf8Q1EQI[!''M7!#r|$MD!'I5/M@!'I5]I\QI]Q!'E}8I`QIbQ!'C~~!'C~t!4[O'>\!&9,$ME!&V]:sQ!sB-!#cX5!&9H~!&9H+!&8~D!%zcB!'ra/M!#;;+!'=&~!'=&y!&6W$!#pL'>m!8AR&MG!%z,$4O2SMHQ!';<~!';<C!';&1!':p{NfO!':p~!':pmIxeQ!'9R/Lv!'9R'IzQ!'W+6!$$0$!'8QFMCO3O4SMIeQMI!$$0%!'8A-L~O3SMJ!'8A5MJO4SMKeQMKQ!',%-JxQ!&{1-!&w0-!&s/-!&o-~!&o-T!|E@e!#4c'!#~UD!%jA,!#|N~!#|Nv!&RH'MLQ!#{1~!#{1-Q!#yN~!#yN-!&n4-!&^d-!&O$~!&O$v!#yE-!s/%;C!#<y%M!#<y:2Q!sB-!#<y~!#<ya!#<L,!&K}~!&K}~QMGQMHQ!&J]~!&J]~!&J]OOfP!&J]~!&J]_!&F\-!&B[-!&//-!%}x~!%}xZ!yw?!~b+!4<7'!$+n-!4<V'!#^V-N!#yfO!#:Z-!#w_~!#w_~!#w_1J~Q!#vw~!#vw@Q!#t}~!#t}-O4Q!%yH?!%r5&!%r&%!%qp$!%gbH9CQ!3IA%MO!%gT4!%dd<KhQMJ!%`^:!#Di$P!#tl;!t8$!%`B/MP!#tl8KoQ!$r`O!$rNE!$rI8p!$qj%;2B!1^B$;!#tE$!$p7&!$oq3d!s5&!1^=&!1]j+!s>03SMQQ3CQMQ!$r/'!sK-!1^7'MR!sK$RO1Q!1]3,!sK%!1]3'MS!$py@!#v~7Ll!#vl$!#v\~!#v\B!+<$D!+H7C!9?a,!#?oCM!#Uj_5Cg04S0SMT!tA6D:!#@DW!#u208uQ8wQLe!'jN%MUQ!8yY-!'jN%MVQ8^QD=Q8yQ?!4E,P!#uN@!#c{+!#cW'!#uN8SM!-&&~!-&&/!#~E~!#~ET!$OV&!s63!83cC2!$sv,!83c1O4SMX!{lC!/OVD!$OxE!#}kC!$r=O!$oM-!{[`;4Q98!/Oz%8x!1U:^!#}U<!1Tq~!1Tq=!z~,!$kFp3!$~0~!$~0Q!#}K7Lo!#Ej3!#Q'M!97&D!#|FD!#8:D!+&Q~!+&Qp!#{t~!#{t7!$za:!#TC~!#TC;!zIP8u!+#U$7O2Q>mQ!+#B1IqQ!+#-$Is!$nX~!$nXk!$zJD!$nEY!#=x/E!$zVL!#5X$!#>6~!#>62!$3j~!$3j_DE!#`#;>3Q?D!$yL'SMY!$yOY!+h3E!1_gL!'@HC!+xPBMT!4j^,MZ!su+!1XY~!1XYw!%-g$Lef8f7O2SM[Q!1W/~!1W/=!$yf~!$yf&E!#I7-!1Vc~!1Vc~!1VcU!$yhP!$yW79CQ!$yR,M\!s@0:I!s@$!+^%'M]QDbO3SM^O3SM_O3SM`O3SMaO3SMb!$yv2Ma!$yv2M`Q!$yT1M_!1<%]DrQDsQ!18q8DwQDyQ!16`~!16`7!s%;!}a?1|Q;I!$iBM!#C|,;t!#cO~!#cO~!#cO0!%<B$!/Np'!1{p%Mc!$iU2;f4!04w%MdQD=!'Ju8!+@^Z!s+5SMe!#5~c!$j?q!+&j'JO!85\%!19H%!s;+!$ie$!1Q40!$jNPV!s]&!1:1+5p!<Ny&Ip!<:U&U!}#$p!$,'&!4t5$p+05<!04Z~!04Z4!s+$!$+~+D}eQD~!17u,M\QM^!~e~!#YND!$X]D!$MFBMT!$LOL!$W`~!$W`8l!#MQ[BSMf!vY0Le!%]d$!#X|/1Bf5f6O!1BeYSMgf0Q!9qh;fE!9q\1!#Y,~!#Y,,Q1BQDqQE1!%5X4M\!1?v/M]!1@R-Dq!1@R7M]O4eQE3!$5&+!%66<Mb!$5+$heQMh!%66;M]!s/'\QL}O3SMi!#p8$j!%5u6jO4SMkeQMk!%5u~!%5u|!}t>!#c?~!#c?X!03ol98Q!03SQ!$%\'!$&F+!$o4+K!03S~!03S6Q!0Z+4!0W'~!0W'n!6wd+^!#SA7!0VOE!#RM+>k!#D7}!'x_~!'x_1;vQ!0Qu'!0Qb9FXQ!+^=$HO!&VT$!0Q4ZSMl!{Z@!'$W}!#Cd/R!0Q7~!0Q7mSMm!yg$!%/3~!%/34!%:8~!%:8~!%:8'!$Ul'?FQ>3!#^p,n!#_B3dQK3!%:F`!#~<a!#^@$!#~74!'tn~!'tn~!'tn4;vQM[Q!'s8~!'s8~!'s8`!'cZ2!'s8H!xR$!%:_~!%:_9<!0Q#~!0Q#;!~Ri=|!$?X8o!~%p!#x'D!%:>g!6a?+!+$`,Mp!~n~!~n~!~n7!#\U&MdQ!%Fh<SMq!#34~!#34j!#>eb!$L3+!#>f5!#>aBOSM!&5V$!#35~!#354!%Fb?<!0IF~!0IFjMY!#3H2?bQKD!#>J>!0G3E!#>J`8N!#>J8FhO8SMs!#ub~!#ubq8YQLef7f6O2Q!'f'~!'f'~!'f'?!#=o2?p!'f'~!'f'K!s+$!0A0~!0A0~!0A0<!|e,!'f7~!'f7~!'f7;;v!'f7~!'f7~!'f7T!s+$!#\1&!0<r0!09q~!09q~!09q7!#[k+!'dE~!'dE~!'dE%;v!'dE~!'dE~!'dEH!s+$!#@b&!%_n~!%_n~MnQ!$e-Q!$6sD!$6F,M7!#W/~!#W/~!#W/8!2h$-!$$t'6f<!7<[%!+L%CMt!#Wo~!#WoQ!%^<~!%^<1I!%^>T!#Wo~!#Wo6!%^;}!/Wy%Mu!%^0N@{Q!/S\~!/S\@!/STkCQ!/R\OMvQ!'M3&GhQGiQ!/P>0GkO9SMwQMj!$kS7!s@$O4SMx!$kS;u!%aA4x!'LoG!/Ku$MwO1SMy!'Lo>MyO!'Lo'MzQ!/K^BMw!'9,+!/K^:!tD%{!'/x&!/K^,!s@%|!'K#7O!4ph3GvQ!u20Mz!/H6C!tm/!/H67!te-!/H6%!t]:Q!/G70Gx!tZ4!/CSB!tZ-!/C98!tZ-!/C9%!tZ4!tL'{QMy!'KZ,MzQ!/?aB!v$/!/?a7!tL-!/?a%!tL2Q!/>b&H0QMy!'GK,MzQ!/;5?H2!tL/!/7N8!tL,!/7N&!tL3!t:,!/7@>H5!u`0!/3s7!t:-!/3s%!t:0Q!/2t&MzQ!/2]?H8!uN0!/-v7!t:-!/-v%!t:1!sx/HQH:!u40!/'Q7!sx-!/'Q%!sx-Q!/&R2H<!sx/!/#,5H=!sx/!-{`%!sx0AQH?!-pe%HFQ!-sd'!-rP&HKQHLQ!-n?'!-n5'!-je$Mv!'&,+HRQHSQHTO6QHUQ!-TJ~!-TJ|!tl$!%pkc3CQMSO1!-QqA!#@G$:!%pS%!%q&C!sU%!%q&,!$qS~!$qSB!$?'D!$gxD!%f7bCQMT!%OV-!+reC!%q7SI6Q!:w7%M~!t'C!2\<f!-BB-sO8SN0O!$g/\!${-39TQMUQ!$zj-!%q:&SN1!#J8@!#J/?BQ!$z;~!$z;~!$z;?!{c>!$<rC!$<P,!:,mP!tC,!:,j';4!7UX&!:,]<!-Oz$!$w,6!-Oz~!-Oz/!wb,!$vwj!$E8%1!#5P1!$w1~!$w1e!7;Q/!&c/,!%uN/!%$:/!s+$;P!-aD/!&R1,5Q;MO!:5vF9!,|?'!z]C5E!#6x`?!3CE0!#86c!#7aD!#6~E!$y0~!$y0'5!8NJ{!9{,&25!3Il'!3K+~!3K++8!t>-!&vQ\DO!3JL~4rQ!3K\,!1=i-!%xR>!$|$~!$|$f1B!@7H%IAQ8Z!,>n+Le!-f:+>|QIB!%xH'8y!+-]$f9!#Jz$!s3%?!6i+$!s7$B!s7&SN2!%x`&N2!6i$0?!6i$&{Q1|f=f>!%xdu!#{Ny!$}4D!$}&P!%<-8!$qwN!&l\~!&l\8!-eC~!-eCI!&;h,!#9y04Q!;5A$!#9wB!&;w~!&;w]I6!80<%!t$D!-d]C!$Xn,!#I<_!#4C$!-d]3!&;Y'CvQ!3y]$!#I9_!}Q%!%=#?!${#1O!-c{~!-c{~!-c{H!um%!-c{$N3eQN3!$x>%!s?%!-c{2!s<,1CO2SN4!-c{-!sC%!-c{~!-c{I!#K~D!%g@D!$arq!-cv&!#R<aIG!%Eg1!-coF!{u=!-cu+!{o%!-[r/!-cu,p+03T!$ki~!$ki-O!;,r5N4O3!-ct@!-bl$!-bJ,!#\d'!-bJD!&1bP!%'4-!-b7%!%'4-N!5ed+3SN6O3SN7O3SN8O3SN9O3SN:!&232N9!&232N8Q!&1i1N7!&1i~!&1i~!&1iJ!#DvE!%'9Q!,&^:MO6SN!~>,!%'U~!%'U~!%'U2MLQ!%%p~!%%pX!&/R5!$MD$!&/\9!$MDLKO1fE!-CI/Fp!&/\&Np!&/a/!$$i2!%%a~!%%aC!&/a3M\QN6!#;w~>Q8@QMfQMg!#8>?F!#8>~!#8><Q1BQI[QIz!&2Q4!$}%-INQ!#6Y+!-Dr/[!-Dr9N5O4eQI{!$}38!&390N:O3O4SN<eQN<!&392N5QMiO3SN=!&395N=O4SN>eQN>!&39~!&39~!&39H!&'r=!#a6-!-^O/!&3bD!&'LOM3O!&&\~!&&\x!-Uq-8Z!9%#&!&&l~!&&le!$9,+!'0XZE!'0ZN!#V[~!#V[,O!,}=6!,{B~!,{Bh>^Q>`!%$2P!-,G91O6SN!%c#+!%$N~!%$N~!%$N2MLQ!%#<~!%#<@Q!$}7~!$}7-!&2j%!,u_~!,u_xK4Q!$}4=!%\~,!$|mY!,N2F!&i-'N!2]xC!#J9,!,r`~!,r`~!,r`<6O3SNAQJ~!$||~!$||GQ!,o:~!,o:0Q!&G5~!&G5Q!wtH!$zQO!zn-!$xn~!$xn~!$xn2MLQ!$xG~!$xG@Q!$vM~!$vM-!&CcF<!,_@~!,_@n!%6--\!#7x,!$v_1D!sM,Fe!#8G@!$vjD!#7rOMs!#J[~!#J[s!#7W$8f5O3!{u$!$]L,1AQ1Ef<f6!87E/?MQ?NQ?OQ?P!86k~!86kR!$wX~!$wXRE!$wZS!}~%!#XR~!#XR$!#:$~!#:$@!#73D!$wNO!}#-!$wN~!$wN~!$wN;ML!,^_~!,^_~!,^_VQ!,^\4!,\a~!,\a~!,\a0!#R_,!$wB~!$wB~!$wB%ML!,\a~!,\a~!,\aJQ!&]d~!&]d~!&]d2>1Q?c!#@|?I!#REe!&0BK!{j-!$x'~!$x'~!$x'4!#R6$!$wC~!$wC~!$wC`E!'V[V!#u]~!#u],!&`Y~CQ!,I/%NB!&`YN!,F?~!,F?D!,E4&!$w=d!sJ&!,F?XC!,F?^NCQ!,F?CNDQN=!$x27!s@$O4SNE!$x2:!x>%!&d_/NE!,E{MNDO1SNF!$x2>NF!$x2+NG!,E{CND!$vC>!,E{$!tD%H!$m_&!,E{,!s@%I!$x2IAfQ!u20NGQ!,EjB!tm/!,Ej7!te-!,Ej%!t]:!t[0!,EH,!#4S$!,EHB!u-4!,E:A!u-/!,E:7!u--!,E:%!u-4!tL'nQNF!$x^,NGQ!,E+B!tL/!,E+7!tL-!,E+%!tL2!vL1!,Db+!vL%!,Db9KuQNF!$y2,NGQ!,AI?Kw!tx0!,>>7!tx,!,>>&!tx4!t:+!,>#A!t:/!,>#7!v4-!,>#%!t:0!v21!,=]+!$,C+!,=]5NGQ!,=FB!tf/!,=F7!tf-!,=F%!tf2!,=F2!sx/!,=F7!sx-!,=F%!sx-!u^1!,<|+!u^%!,<|AK|!tL/!,9q5K!tL/!,6f&!tL/!,4}-L1Q!,3w1!,3>,!t^%!,3>7!,2t,!sL%!,2t&!,/6:NC!,/62L7O6Q!,-u:NC!,-u2L9O6Q!,-\:NC!,-\/!ta%!,-\$NJ!,-\+NJ!,-\0NJ!,-\4!,'Q$NC!,'QI!,$F$NC!$}?+CZ!,$7+CZ!,$70CZ!,$74!+}+$NC!+}+/!u8%!+}+$NK!+}++N!61U/eQNK!+}+$!+|Y$!+|-1LIO3SNLQ!+{w5!s@$!+z2,By!s:&NQLVO2SNOO2SNPO2SNQO2SNRO2Q!+xl'NRQ!+wv$NLQN!+sq&LIQLa!+wT&IO2SNS!+wT0NP!+wT%NMQNO!s\0NS!+wT,!tQ$!sE4!+wT$!+qR9!vL%!+qR~!+qR~!+qRD!tl$!+qOK!v+%!+qO&!&}|a<2B!+qA$<f0O1i3=1g!+qA7=!sW'>1B!sV$>!t&6!+ql1?2K4!sR$?i3@2K!tb%@!u}+0!vK9i3A2K!tb%A!sREB2K!'$4$B!sR?2!sR$C3C92!tk$C!$OQ1Q1V!=hq%!$fh$YQ!,?+/4!?2T%4!?2T%N!BA^34!?2T7!=jo$!s`$!?2T5N!BA^34!?2T04`Q7V!$Pw>ei3D3P25!uw$Di3E3P18!s3$E!vXEF3P2!w,%F!zX7!sS1G2P9!sR$G!sREH3P2!xf%H!sSEI2P!x-%I!|SCi3J3P!:?4$3J!t#EK2P!v%%K!sREL3P1!z\%L!sSEM3P!#XC$3M!sSEN2P!w&%N!sR?!z]%O6Fdistb!sV$Oi3P5Flen!s5%P!v<EQ6Fcodes!sV$Q!sVER5Fwork!sU$R!sUES5Fnext!sU$S!sUET4Ffl!zW%T!sTEU5Fsane!sU$U!sUEV3Fin!sS$V!sSEW4Fbad!sT$W!sTEX5Fjta!w;%X!sUEY7Fm162!{V&Y!sWEZ6Fnlen!wl%Z!sVE[!xs$!sU%[!sUE\6Fflush!sV$\!sVE]3Fsv!sS$]!sS?!z_%^3Cd!xo%^i3_3C!vt&_!{A+!#3r;`3Cto!sS$`!{n?!sS%a3Cti!sS$a!sSEb5Cou!|B&b!sUEc4Ci!|a&c!sTEd4Cna!u-%d!sTEe4Cao!s4$3e!sTEf4Cn!sT&f!sTEg4Cna!v3%g!sTEh4Cai!t&%h!sTEi4Cn!sT&i!sTEj3Col!sS$j!sSEk3Ci!sS%k!sS?!yu%l7Rhold64pB213li3m5!s7$!sf$mi3n5Rbit!{q%n!z2Eo5Routp!sU$o!sUEp4!sU$B013p!uOEq3R!#40%q!sSEr3Rp!u|%r!sSEs4Rl!,^D$3s!sTEt4Rpt!sT%t!sTEu3Rn!~y%u!sSEv4Rhv!t%%v!sTEw4Rnx!sT%w!xYEx3G!#@D%xi3y3G!#@D%y!wmEz3G!#@D%z!tcE{2G!#@D${!sRE|3G!#7l%|!u6E}2G!sR%}i3~2G!#>z$~!u4D402G1pB0140!sR'!#7A;413G!#@|$41!u4D422G!va$42!sRE33G!#@|$43!sSE43G!#@|$44!sSE52G!wb$45!vaD464MretpB2146i476Mmap_W!s6$7i48!s6%P!s6$8i49!s6%S!s6$9i4:!s6%Z!s6$:i4;!s6%f!s6$;i4<6Mleftc!s6$<i4=5Mou!s5&=i4>3Mfr!s3$>i4?3Mzs!s3$?i4@4M!~e$214@i4A4Minp!s4$Ai4B4Mwin!s4$Bi4C6M!#BN%214Ci4D5M!#B-$214Di4E5M!#=O$214Ei4F3M!6,0$4Fi4G4Mrod!s4$Gi4H3CSb!s3$Hi4I5Csp47!s5$Ii4J3CP!v3%Ji4K3CI!s3%Ki4L3CI!v=%Li4M3CS!s@%Mi4N3CS!s@%Ni4O3CSI!s3$Oi4P3CZ!sM%Pi4Q3CZO!s3$Qi4R3CZ!sM%Ri4S3CZ!w0%Si4T3Cf!sZ%Ti4U3Cf!t%%Ui4V3Cf!sZ%Vi4W3Cf!sZ%Wi4X3Cf!wa%Xi4Y3Co!sg%Yi4Z3Co!sg%Zi4[3Co!sg%[i4\3Co!sg%\i4]3Co!sg%]i4^7Cnofas!w\%^i4_6Chook!vz%_i4`5CTOT!yp$4`i4a6C!#A:%214ai4b3CWB!s3$bi4c3CP!sP%ci4d3C!+H`$4di4e2C!tN%ei4f3CZ!tu%fi4g3Cs!xr%gi4h4C!zu'hi4i2CI!{W$ii4j2R!s2%ji4k2HV!s2$ki4l2HF!s2$l!~~Em3HRC!sS$mi4n2HM!s2$ni4o2HL!s2$oi4p1!s=%!6ui$!<kf$@i4q1c!s=$qpB0136o").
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
     InflateInv InflateInvKit InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Segs6u Callee6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import IS6 InflRod6 InflCtx6 InflArmLib6 InflArmLib6b InflNeed6. Import InflA_Copy.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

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
