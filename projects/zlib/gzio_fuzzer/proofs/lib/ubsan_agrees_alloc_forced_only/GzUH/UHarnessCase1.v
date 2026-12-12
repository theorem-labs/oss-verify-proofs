(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Bytes ITree Nodes SysStep FP ZBridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzWrite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUH Require Import UHarnessDefs UHarnessKit.
Import ITree.Exc.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_UHarnessCase1 () := KReplay.lz_vm "#$aLC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only2Gz;GzContracts<zrd_keep_law!t1j3GzU6UImage5usegs!u1|i!u1s!t12;gzputs_stmt!v;n5GzPcU9!s_$pc_uI47Corelib4Init9Datatypes3nat00I45stdpp9bitvector;definitions2bv00K!sh+7Numbers7BinNums1N02!sD=8positive!sKI3!tx<6option00I!tX=Z!sD/!sf24list00I!x5l6GzDefs4gzst00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!v#G1!u?25Peano2le!wQ/!x;72!sEA!s~4Logic2eq00C56Stdlib6ZArith6BinInt1Z6modulo!xq>Z02!z|j4GzUH<UHarnessDefs6hworldK!xGA!tNk3Lib2FP4frm0!uI|5croom!wP83and!xQ>!uc%1!{L=prod00!#4[x5ownedC!#33?7Z_to_bv!yc<3ad!siB;bv_unsigned!z2@3!u]y3gzf!t$y7mode_ok!t+y6api!t'm!}?7cells!|wn3Mem8bytes_at!v3m5GzRel8gz_!t&$!|;,5Lists7ListDef6Forall!#5O=2le!z?@1!s`>!uFn!#9`&zlen!|f=po!#@2j4Spec5Monad5implM!#3u<bool!#3uk3GzM9M!z0&P8run_op_p!uLu1MC!#;k;fstI!uElH:GzioDecode3gop!vIo!t&/;dec_op_body!~^|7at_joi!zA>sub!vw=snd!#3Am6MState2MS!s{n5Frame3mkR!#>9|TABLE!#BI<of_n!#5bk!tM52jt!#?B;!#H0&!#B%j6Common8PropExec7seg_rom!#5ol9GzEnvLaws8env_laws!t'w;law_mem_inv!t-w7law_stk!t&w=!t&%ack_sep!wAxlaw_perm!u5|own_write!u5}ush!xH|po!w>x?law_frame_local!t2w>!t2,refl!u=~ame_trans!u=~ame_mono!u=~ame_above!u=|client!~'{@!t1-!}%o3Lib7SysStep=stk_lo_nonnegK!u<l!#Qa/gz_fn0B!u5j!#Dj,9implM_evt!v9n4Exec3!szq8StepFast;sf_evt_st!yJo5GzOps5gbi!#C^lGzH;Gzio!#@?%:h_vla_openK!t0y8vla_ini!#\-m!#Hg0!t/$pee!#=rm7GzWrite6!#ga$!u-zupto_nul!#Oa<unit!#L>o!w_/;!xi%close!zrs4gre!#G+<!#_$$!#U0<3ltbK!#jNC1!#]y@D!#^d%_obligation_1K!#gi?5Instr5instr05!sRG;branch_cond0!t+B!#ho&4tree02!sSO1!#JoC1!#j;H6bv_eqbK!#ho:!sm<?!s<2>!s}$!sE+:fetch_wor!#gk=bool02!t0Z8is_ecallI!x1M!#mHB!}>%C:d!s-$_any!#8jv8sf_cong!y5<!upB>machine_result01I!snY=!sn'state!v;C3Sem2w0!|rA6bv_add!z:I4sex!#<kw<sf_!}>&pc!z=B1C!{a78eq_ind_r!tmj!#TE26!vE$i!vkA9bv_!#kX$!#A+nStepD!#lY&_!#5j&!w{D3Sem5alu64!#61Galuop01!v]z8alu!v_$!#7eM8!~%~gT!#Enr8evt_doneC:!t#h4GzUH=!#]+&Case14Case7c1_tailC4!#<i%9micromega;ZifyClasses7rew_iff!sMB5mkrel!#=]24Znat5Nat2Z6inj_le!sH>9is!#Kk%!t:69SatDivModCZ_mod!sP&!sW'!#>}:>pow_po!t#'!#xR74True!#nU=:pow!sf9!#3X+:comparison!sp>7!sL%eI!uV5:ZM!vu,!s\$!x`$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'0C!su;5eKind!t<<4ki!#AI$!t\D4K!t\L!su77EnvRing5PExpr!sI8!st13Op203K!#HC@1!un<8B!t\&C!x?@CZ!sT$Checker_sound!sXA=!sX0C!xS<4fi!sq8!}P/;!}w&_rev!#;88!sC%f!~hC6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#3VDapp!{c@2!xpE4!sIE3!sIE2!y^I1!#qC;6length!wD89False_!x6$!sE66!#?u$!#4g75!sa$!$-=3!#5+-!zz,!#|{$4List:!#|x$_inv!sE7?!sE,!#8o$!#;#l3Arr9u8ro_rea!#@jn3Mem2wa!uE79nth_error!#re<to_nat!#KUY=ov!uE$!$%5$!#;#=8inj_succ!#5`E8!t{<4land!#S6<eqb!vvn!#xF%A!#Dd'lit_wrap!vj=eqb_eq!tRj4GzUH;!#@K&Kit:zlen_cons!#V2<9mod_smallK!#6d?!#<W/!~CE5Psatz06!sOK!#4'>3Pol!#:>E!sp&2!u>N1!#62?3!#4yH5!#5kD7!{'F3!#5%73not!#AY<eqb_n!yVl3Lib7ZBridgeBinr64_!{1/!t4v6zr!t$$!#RfHzext!#Oq@:bv_extract!$53=N!#ZML6BvBase@le!#4_$_to_wor!#74r3zxb!syrAzext!v''!u3$!#Psy9b_add!#WJ~load_goal!#Q}M6!sRHmsize!#T,k!u/0?sf_install!u7$I!#V5C4core00K!sOJ!#c@I9bvmap_se!wex7s!#G4&!#[d9!#{~n!#[d6n!#X'I!#Y_$:!#Y_~!tZL!z`%3!wV{btgt!#?8z8sz_fac!#r9k!t/5zxb!#4\n!$8u49case_stmt".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** The bytes after a cell string's NUL, to the cell's end, reach the aligned word holding the NUL (musl's strlen
    reads it whole): the cell is 16 bytes, 16-aligned (GzH/HarnessCase's text at [usegs]). *)
Lemma cell_str_slack : forall m A (cb : list byte) (str suf : list Z) (k : nat),
  bytes_at usegs m A cb -> length cb = 16%nat -> A mod 16 = 0 -> firstn k cb = gz_bytes (str ++ 0 :: suf) ->
  exists sl, bytes_at usegs m (A + zlen str + 1) sl /\ (- (A + zlen str + 1)) mod 8 <= Z.of_nat (length sl).
Proof.
  intros m A cb str suf k H L AL E.
  assert (LS : (S (length str) <= 16)%nat).
  { pose proof (f_equal (@length byte) E) as LE. unfold gz_bytes in LE.
    rewrite length_map, length_app, length_firstn in LE. cbn [length] in LE. lia. }
  rewrite <- (firstn_skipn (S (length str)) cb) in H. apply bytes_at_app in H as [_ H].
  rewrite length_firstn in H.
  exists (skipn (S (length str)) cb). split.
  - replace (A + zlen str + 1) with (A + Z.of_nat (Nat.min (S (length str)) (length cb))) by (unfold zlen; lia).
    exact H.
  - rewrite length_skipn. unfold zlen. Z.div_mod_to_equations. lia.
Qed.

Section Case.
Context {St ptr DS IS Cl : Type}.
Variable gops : gz_ops (M St) ptr DS IS.
Variable hops : h_ops (M St).
Variable gfuel : nat.
Variable addr : ptr -> Z.
Variable stack_of : gz_fn -> Z.
Variable GZ_STACK : Z.
Hypothesis STK : forall f, 0 <= stack_of f <= GZ_STACK.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Hypothesis LAWS : env_laws usegs addr env frame client.
Hypothesis L_fclient : forall c s s' m m' sp X a n,
  frame c s s' m m' sp X -> client c s sp a n -> (forall x, a <= x < a + n -> outside X x) ->
  agree_on m m' a n /\ client c s' sp a n.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis GBIND : forall A B (m : M St A) (f : A -> M St B), gbind gops m f = mbind m f.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
Hypothesis VLA_OPEN : forall B i (k : list Z -> M St B) s Q ms A bs,
  bytes_at usegs (ms_mem ms) A (gz_bytes bs) -> vla_ok i bs -> implM usegs (k bs) s Q ms ->
  implM usegs (gbind gops (h_vla_open hops i) k) s Q ms.
Hypothesis VLA_CLOSE : forall B (k : unit -> M St B) s Q ms,
  implM usegs (k tt) s Q ms -> implM usegs (gbind gops (h_vla_close hops) k) s Q ms.
Local Notation G := (gzst ptr DS IS).
Local Notation gzf := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned := (owned dblocks iblocks).
Local Notation hworld := (hworld addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client).
Local Notation at_join := (at_join addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client).

(** The kit, at this section's variables. *)
Let igb := @UHarnessKit.igb St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let gz_room_mono := @UHarnessKit.gz_room_mono St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let frame_carry0 := @UHarnessKit.frame_carry0 St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let join_gen := @UHarnessKit.join_gen St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let join_stop := @UHarnessKit.join_stop St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let gzf_after := @UHarnessKit.gzf_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let gzf_local := @UHarnessKit.gzf_local St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let mode_after := @UHarnessKit.mode_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hroom_after := @UHarnessKit.hroom_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.

(** The temp file's fd facts, read off any env (GzH/HarnessCase's text). *)
Variable wr_ok : St -> Z -> Prop.
Hypothesis L_wr_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> wr_ok s fd.

Lemma env_wr_okf : forall c s m O sp tp lo (f : option G), env c s m O sp tp lo -> wr_okf wr_ok s f.
Proof. intros c s m O sp tp lo f E g _ _. exact (L_wr_env _ _ _ _ _ _ _ _ E). Qed.

(** musl's memset at U. *)
Hypothesis MEMSET : memset_z_stmt.

(** Case 1 from 0x16fa0 (sz in s4, the input's rest at s2, its length in s9): the cell of [sz] bytes (16 on the
    stack), zeroed (harness patch 03), the copy of the input at [S], the overflow check, the NUL, gzputs, the
    cell's end; a negative result ends the call. *)
Lemma c1_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre d1 : list Z) dp'
    (sz S : Z) (ra t0 t1 t2 a0v a1 a2 a3 a4 a5 a6 a7 s3v s5v s6v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  zrd_keep_law usegs addr zrd dblocks -> zri_keep_law usegs addr zri iblocks ->
  gzputs_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ d1) -> frm0 fc ->
  croom k r -> (k <= 1)%nat ->
  1 <= sz <= 16 -> Z.land (sz + 15) 48 = 16 -> S = dp + zlen pre -> dp' = dp + zlen pre ->
  implM usegs
    (gbind gops (h_vla_open hops (VZero (vla_peek sz d1)))
       (fun s => gbind gops (gzputs gops gfuel r (upto_nul s))
                   (fun x => let (f, r) := x in gbind gops (h_vla_close hops) (fun _ => gret gops (f, r <? 0)))))
    s (at_join k c s0st m00 lo sp0 gp tp rsav dp' d1)
    (MS (mkR ra (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 (wz file) a0v a1 a2 a3 a4 a5 a6 a7 (wz S)
             s3v (wz sz) s5v s6v (wz TABLE) (wz (Z.of_nat k)) (wz (zlen d1)) s10v s11v t3 t4 t5 t6)
        F (wz 0x170a8) fc None m (seg_rom usegs)).
Proof.
  intros until fc. intros ZRDK ZRIK GZPUTS HW FRM ROOM HK SZ A16 HS HD.
  pose proof HW as (ENV0 & FACC & ENV & GZF & MOK & API & CELLS & DATA & DRNG & CLI & DPOS & DLO & DLEN & LO & AL
                    & SPB).
  pose proof LAWS as (L_mi & L_stk & L_sep & L_perm & L_own & L_push & L_pop & L_fl & L_frefl & L_ftr & L_fmono
                      & L_above & L_csep & L_cw).
  pose proof (L_stk _ _ _ _ _ _ _ ENV) as ST. pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  pose proof (stk_lo_nonneg _ _ _ _ ST) as LO0.
  pose proof (STK FGzputs) as STK0.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
  rewrite unsigned_lit in ST by lia.
  pose proof (munch_refl [(lo, bv_unsigned sp0 + -192)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  assert (ZP : 0 <= zlen pre) by (unfold zlen; lia).
  assert (ZR : 0 <= zlen d1) by (unfold zlen; lia).
  assert (ZA : zlen (pre ++ d1) = zlen pre + zlen d1) by (unfold zlen; rewrite length_app; lia).
  pose proof DATA as SRC0. rewrite gz_bytes_app in SRC0. apply bytes_at_app in SRC0 as [_ SRC0].
  unfold gz_bytes at 1 in SRC0. rewrite length_map in SRC0. change (Z.of_nat (length pre)) with (zlen pre) in SRC0.
  rewrite <- HS in SRC0.
  assert (LD1 : Z.of_nat (length (gz_bytes d1)) = zlen d1) by (unfold gz_bytes, zlen; rewrite length_map; reflexivity).
  assert (SB : 0 < S /\ S + zlen d1 <= lo) by lia.
  clear DATA.
  eapply implM_evt; [| intros ms' HP; exact HP].
  carve_frame 4096%nat ST.
  do 6 step.
  rewrite (unsigned_lit (sz + 15)) by lia. rewrite A16.
  repeat match goal with |- context [bv_unsigned (Z_to_bv 64 (bv_unsigned ?x + ?k))] =>
    rewrite (unsigned_lit (bv_unsigned x + k)) by lia end.
  rewrite (unsigned_lit 16) by lia.
  replace (bv_unsigned sp0 + -192 - 4096) with (bv_unsigned sp0 + -4288) by lia.
  replace (bv_unsigned sp0 + -192 - 16) with (bv_unsigned sp0 + -208) by lia.
  lstep.
  step. if_cases K2; zify_cond K2.
  { exfalso. rewrite !zb_signed, !unsigned_lit in K2 by lia.
    rewrite !(proj2 (Z.ltb_lt _ _)) in K2 by lia. lia. }
  (* the copy length: min(dataLen, sz - 1) *)
  set (nz := if zlen d1 <? sz then zlen d1 else sz - 1).
  assert (NZ : 0 <= nz <= zlen d1 /\ nz <= sz - 1).
  { subst nz. destruct (Z.ltb_spec (zlen d1) sz); lia. }
  set (nn := Z.to_nat nz).
  assert (NN : Z.of_nat nn = nz) by (subst nn; lia).
  (* the probe piece, the cell's [sz] bytes (zeroed by memset: harness patch 03) and the rest of the 16 *)
  set (szn := Z.to_nat sz).
  assert (SZN : (nn <= szn - 1 /\ 1 <= szn <= 16)%nat) by (subst szn; lia).
  lazymatch type of FR with rw_cells _ ?mm ?A [C8 ?z; CB 4088 ?j] =>
    pose proof (rw_cells_split_CB usegs mm A [C8 z] 4088 j [] [4072%nat; szn; (16 - szn)%nat] FR
                  ltac:(cbn [sum_nat]; lia)) as FRS
  end.
  clear FR. cbn [app mk_CB_cells] in FRS.
  lazymatch type of FRS with rw_cells _ ?mm _ (?c0 :: ?c1 :: ?c2 :: ?c3 :: []) =>
    pose proof (rw_cells_app_elim mm _ [c0; c1] [c2; c3] FRS) as [FRP FRC];
    pose proof (rw_cells_app_elim mm _ [c2] [c3] FRC) as [MZ R2];
    clear FRS FRC
  end.
  cbn [cells_size csize Nat.add] in MZ, R2. nat_lits MZ. nat_lits R2.
  replace (bv_unsigned sp0 + -4288 + 4080) with (bv_unsigned sp0 + -208) in MZ, R2 by lia.
  pose proof (bytes_at_firstn _ _ _ nn SRC0) as SRC.
  assert (LSRC : length (gz_bytes (firstn nn d1)) = nn).
  { unfold gz_bytes. rewrite length_map, length_firstn. unfold zlen in NZ. lia. }
  do 5 step.
  lazymatch type of MZ with rw_cells _ _ _ [CB _ ?j0] => call (MEMSET (bv_unsigned sp0 + -208) szn j0) end.
  all: try exact MZ.
  all: try (rewrite unsigned_lit by lia; reflexivity).
  all: try reflexivity.
  all: try (rewrite unsigned_lit by lia; subst szn; lia).
  all: try assumption.
  lazymatch goal with H : rw_cells _ _ _ [CB _ (repeat _ _)] |- _ => rename H into MZ0 end.
  lazymatch type of MZ0 with rw_cells _ ?mm ?A [CB _ ?zs] =>
    pose proof (rw_cells_split_CB usegs mm A [] szn zs [] [nn; (szn - nn)%nat] MZ0 ltac:(cbn [sum_nat]; lia))
      as MZS
  end.
  clear MZ0. cbn [app mk_CB_cells] in MZS.
  lazymatch type of MZS with rw_cells _ ?mm _ (?c0 :: ?c1 :: []) =>
    pose proof (rw_cells_app_elim mm _ [c0] [c1] MZS) as [DST Z1]; clear MZS
  end.
  cbn [cells_size csize Nat.add] in DST, Z1. nat_lits DST. nat_lits Z1.
  step. step. step. if_cases K3; zify_cond K3; [| step].
  all: do 3 step.
  all: lazymatch type of DST with rw_cells _ _ _ [CB _ ?jk] =>
         call (memcpy_z (bv_unsigned sp0 + -208) S nn (gz_bytes (firstn nn d1)) jk) end.
  all: try exact DST.
  all: try exact SRC.
  all: try exact LSRC.
  all: try (rewrite unsigned_lit by lia; reflexivity).
  all: try (left; unfold zlen in *; lia).
  all: try assumption.
  all: try (rewrite ?Z.mod_small in K3 by lia; rewrite NN; rewrite unsigned_lit by lia; subst nz;
            destruct (Z.ltb_spec (zlen d1) sz); lia).
  (* the cell as one byte array, then the harness's NUL at [sz - 1] *)
  all: lazymatch goal with H : rw_cells _ _ _ [CB _ (gz_bytes (firstn _ _))] |- _ => rename H into CPY end.
  (* the zeroed rest of the cell and the 16 bytes' tail, as one cell *)
  all: lazymatch type of Z1 with rw_cells _ ?mm ?A1 [?z1c] => lazymatch type of R2 with rw_cells _ _ ?A2 [?r2c] =>
         replace A2 with (A1 + Z.of_nat (cells_size [z1c])) in R2 by (cbn [cells_size csize Nat.add]; lia);
         pose proof (rw_cells_merge usegs mm A1 [] [z1c; r2c] []
                       (rw_cells_app_intro usegs mm A1 [z1c] [r2c] Z1 R2)) as REST
       end end.
  all: cbn [cells_bytes cbytes app cells_size csize Nat.add] in REST.
  all: clear Z1 R2.
  all: lazymatch type of REST with rw_cells _ _ _ [CB ?kk _] => replace kk with (16 - nn)%nat in REST by lia end.
  all: pose proof (rw_cells_CB_len _ _ _ _ REST) as LREST.
  all: lazymatch type of CPY with rw_cells _ ?mm ?A [?c1] => lazymatch type of REST with rw_cells _ _ _ [?c2] =>
         pose proof (u8arr_of_rw_cells usegs mm A _ _
                       (rw_cells_merge usegs mm A [] [c1; c2] [] (rw_cells_app_intro usegs mm A [c1] [c2] CPY REST)))
           as U
       end end.
  all: cbn [cells_bytes cbytes app] in U. all: rewrite app_nil_r in U.
  all: clear CPY REST.
  (* the UBSan check: the cell's address plus [sz - 1] does not wrap *)
  all: step. all: step. all: if_cases K4; zify_cond K4.
  all: [> exfalso; rewrite ?zb_lxor_ones in K4 by lia; rewrite ?unsigned_lit in K4 by lia; lia | idtac
       | exfalso; rewrite ?zb_lxor_ones in K4 by lia; rewrite ?unsigned_lit in K4 by lia; lia | idtac ].
  all: step.
  all: lazymatch type of U with u8arr _ ?mm ?A ?bs =>
         pose proof (u8arr_store_ok usegs mm A bs (sz + -1) _ U
                       ltac:(rewrite length_app, LSRC, LREST; lia) eq_refl) as SOK end.
  all: step.
  all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mm (Z_to_bv 64 ?E) (le1 ?v)) _) =>
         change (write_to_mem mm (Z_to_bv 64 E) (le1 v)) with (write_to_mem mm (wa E) [Z_to_bv 8 (bv_unsigned v)]);
         lazymatch type of U with u8arr _ _ ?A ?bs =>
           pose proof (u8arr_write usegs mm A bs (sz + -1) (Z_to_bv 8 (bv_unsigned v)) U
                         ltac:(rewrite length_app, LSRC, LREST; lia)) as U'
         end
       end.
  all: clear U.
  all: store_done.
  all: do 3 step.
  all: apply evt_done.
  (* the model learns the cell, then gzputs(file, cell) *)
  all: lazymatch goal with U' : u8arr _ ?mm ?A (upd (gz_bytes (firstn _ _) ++ ?jr) _ ?x) |- _ =>
         replace x with (Z_to_bv 8 0) in U' by (f_equal; apply unsigned_lit; lia);
         replace (Z.to_nat (sz + -1)) with (Z.to_nat (sz - 1)) in U' by lia;
         destruct (cell_vla_bytes d1 sz nn jr ltac:(lia) ltac:(rewrite NN; reflexivity) LREST) as [VB1 VB2];
         destruct U' as [UB UW];
         pose proof (bytes_at_firstn_b _ _ _ (Z.to_nat sz) UB) as UB2;
         rewrite VB1 in UB2;
         set (J := map bv_unsigned (firstn (Z.to_nat (sz - 1) - nn) jr)) in *
       end.
  all: assert (D1R : Forall (fun x => 0 <= x < 256) (firstn nn d1))
         by (apply Forall_app in DRNG as [_ D1]; rewrite <- (firstn_skipn nn d1) in D1;
             apply Forall_app in D1 as [F1 _]; exact F1).
  all: eapply (VLA_OPEN _ _ _ _ _ _ (bv_unsigned sp0 + -208));
         [ exact UB2
         | split; [cbv beta iota; subst J; rewrite zero_junk by (subst szn; lia); apply vla_bytes_zeros|];
           rewrite VB2;
           apply Forall_app; split;
           [ exact D1R | apply Forall_app; split; [subst J; apply unsigned_bytes_range | repeat constructor; lia] ]
         | ].
  all: cbv beta.
  all: set (bs := vla_bytes (vla_peek sz d1) J) in *.
  all: assert (BV : exists suf, bs = upto_nul bs ++ 0 :: suf)
         by (apply upto_nul_prefix; rewrite VB2; apply in_or_app; right; apply in_or_app; right; left; reflexivity).
  all: destruct BV as [suf BV].
  all: assert (BSR : Forall (fun c => 0 <= c < 256) bs)
         by (rewrite VB2; apply Forall_app; split;
             [ exact D1R | apply Forall_app; split; [subst J; apply unsigned_bytes_range | repeat constructor; lia] ]).
  all: lazymatch type of UB2 with bytes_at _ ?mm ?A _ =>
         assert (CSTR : bytes_at usegs mm A (gz_bytes (upto_nul bs ++ [0])));
         [ rewrite BV in UB2; change (upto_nul bs ++ 0 :: suf) with (upto_nul bs ++ [0] ++ suf) in UB2;
           rewrite app_assoc, gz_bytes_app in UB2; apply bytes_at_app in UB2 as [UB3 _]; exact UB3 | ]
       end.
  all: assert (LBS : (length bs <= 16)%nat) by (rewrite VB2, !length_app, length_firstn; cbn [length]; subst J;
                                                rewrite length_map, length_firstn; lia).
  all: assert (LUB : 0 <= zlen (upto_nul bs) <= 16) by (unfold zlen; pose proof (upto_nul_length bs); lia).
  (* the string's slack to the aligned word, in the cell *)
  all: pose proof (cell_str_slack _ _ _ (upto_nul bs) suf (Z.to_nat sz) UB
                     ltac:(rewrite upd_length, length_app, LSRC, LREST; lia) ltac:(Z.div_mod_to_equations; lia)
                     (eq_trans VB1 (f_equal gz_bytes BV))) as SLK.
  (* the handle is untouched by the cell's writes *)
  all: lazymatch goal with |- implM _ _ _ _ (MS _ _ _ _ _ ?mc _) =>
         pose proof (gzf_local c s m mc file r sp0 tp lo ZRDK ZRIK ENV GZF API MU WM ltac:(lia)) as GZF1 end.
  all: assert (ROOMS : gz_room r (zlen (upto_nul bs))).
  all: [> eapply gz_room_mono; [| exact (proj1 ROOM)];
          assert (0 <= Z.of_nat k * 2 ^ 61) by (apply Z.mul_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia]);
          assert (2 ^ 32 = 4294967296) by reflexivity; lia | idtac
       | eapply gz_room_mono; [| exact (proj1 ROOM)];
          assert (0 <= Z.of_nat k * 2 ^ 61) by (apply Z.mul_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia]);
          assert (2 ^ 32 = 4294967296) by reflexivity; lia | idtac ].
  all: eapply igb; [eapply (GZPUTS r file (bv_unsigned sp0 + -208) (upto_nul bs) ltac:(lia) ROOMS API) | ].
  all: try solve [eapply L_push; [exact ENV | rewrite !unsigned_lit by lia; lia
                  | rewrite unsigned_lit by lia; apply (munch_weaken [(lo, bv_unsigned sp0 + -192)]);
                    [intros ? [Hx _]; split; [exact Hx | exact I] | assumption]
                  | assumption | assumption]].
  all: try solve [split; [split; [exact GZF1 | reflexivity] |];
                  split; [split; [exact CSTR | apply upto_nul_range; exact BSR] |];
                  split; [reflexivity |];
                  split; [rewrite unsigned_lit by lia; lia | split; [exact (env_wr_okf _ _ _ _ _ _ _ _ ENV) |]];
                  split; [exact SLK | split; lia]].
  all: try solve [rewrite unsigned_lit by lia; lia].
  all: try solve [rewrite unsigned_lit by lia; Z.div_mod_to_equations; lia].
  all: try solve [assumption].
  (* gzputs's return: the handle after it, the cell intact, the frame and env since the case's start *)
  all: intros [r' rr] s' ms' POST.
  all: destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F'
                         & fc' & m' & E & FRM' & ENV' & FRAME' & KEEP' & (RES' & RNG' & STEP' & API')).
  all: subst ms'. all: cbn [fst snd] in ENV', RES', RNG', STEP', API'.
  all: pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF1 RES' STEP') as GZF'. all: cbn [fst] in GZF'.
  all: destruct RES' as [A0 _]. all: subst a0'.
  all: pose proof (mode_after _ _ _ _ _ _ _ _ GZF1 GZF' STEP' MOK) as MOK'.
  all: pose proof (hroom_after _ _ _ _ _ _ _ _ _ GZF1 GZF' STEP'
                     ltac:(split; [lia | assert (2 ^ 32 = 4294967296) by reflexivity; lia]) ROOM) as HR'.
  all: pose proof (gzw_sign rr RNG') as SG.
  all: pose proof (rw_cells_of_u8arr usegs _ _ _ (conj UB UW)) as CELL.
  all: rewrite upd_length, length_app, LSRC, LREST in CELL.
  all: replace (nn + (16 - nn))%nat with 16%nat in CELL by lia.
  all: apply (frame_carry0 _ _ _ _ _ _ _ _ FRAME') in CELL; [| rewrite unsigned_lit by lia; lia].
  all: lazymatch type of FRAME' with frame _ _ _ ?mc _ _ _ =>
         pose proof (L_fl c s m mc (wz (bv_unsigned sp0 + -192)) [] lo ltac:(rewrite unsigned_lit by lia; exact MU)
                       WM ltac:(do 3 eexists; split; [eassumption| lia]))
           as FA end.
  all: pose proof (L_ftr _ _ _ _ _ _ _ _ _ FA (L_fmono _ _ _ _ _ (wz (bv_unsigned sp0 + -192)) _ _ _ FRAME'
                     ltac:(rewrite !unsigned_lit by lia; lia) ltac:(intros ? Hxx; exact Hxx))) as FRAMEC.
  all: assert (ENV2 : env c s' m' (owned r') (wz (bv_unsigned sp0 + -192)) tp lo).
  all: [> eapply L_pop; [exact ENV' | exact ENV | rewrite !unsigned_lit by lia; lia |];
          rewrite !unsigned_lit by lia; pose proof (stk_of_rw_cells _ _ _ _ CELL) as K1;
          cbn [cells_size csize Nat.add] in K1; nat_lits K1;
          replace (bv_unsigned sp0 + -208 + 16) with (bv_unsigned sp0 + -192) in K1 by lia; exact K1 | idtac
       | eapply L_pop; [exact ENV' | exact ENV | rewrite !unsigned_lit by lia; lia |];
          rewrite !unsigned_lit by lia; pose proof (stk_of_rw_cells _ _ _ _ CELL) as K1;
          cbn [cells_size csize Nat.add] in K1; nat_lits K1;
          replace (bv_unsigned sp0 + -208 + 16) with (bv_unsigned sp0 + -192) in K1 by lia; exact K1 | idtac ].
  (* the cell's end, then the join or (r < 0) the exit *)
  all: replace (ret_pc (wz 94484)) with (wz 94484) by (apply bv_eq; vm_compute; reflexivity).
  all: cbv beta iota. all: apply VLA_CLOSE. all: cbv beta. all: rewrite GRET. all: apply implM_ret.
  all: subst S dp'.
  all: step. all: step. all: if_cases K; zify_cond K; cbn [snd] in K.
  all: first
         [ replace (rr <? 0) with true by (symmetry; apply Z.ltb_lt; apply (proj2 SG); exact K);
           step; apply evt_done;
           eapply join_stop; [exact HW | exact FRAMEC | exact ENV2 | exact GZF' | exact MOK' | exact API' | exact FRM'
                             | exact HR']
         | replace (rr <? 0) with false by (symmetry; apply Z.ltb_ge; apply (proj1 SG); exact K);
           step; apply evt_done;
           eapply join_gen; [exact HW | exact FRAMEC | exact ENV2 | exact GZF' | exact MOK' | exact API' | exact FRM'
                            | exact HR'] ].
Qed.

(** Case 1, gzputs(file, input): a 16-byte cell with a copied prefix of the input and a NUL at [sz - 1]. *)
Lemma case1 :
  zrd_keep_law usegs addr zrd dblocks -> zri_keep_law usegs addr zri iblocks ->
  gzputs_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 1.
Proof.
  ltac2:(KReplay.run1z (kr_t_UHarnessCase1 ()) [] "#/x/p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000g001SS10p,3ptrp,2DSp,4addrp,3zrdp,7dblocksO6g002kQ!sR-I!sR0ip,7i!sR-4N!sR$2St!t'0!s\$2Clp,4gopsp,5gfuelg0060p,8stack_of!tT2!t-%5d_tinp,6d_toutp,5i!s7&i!s7&!t|'!tZ,p,3envp,5framep,5wr_okOFg007KS11!t[&2Stg007jS12g008MS13g008kS14Q!s%1g009PS15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g00:5S1=Q12Q13Q!sP%>O1S1?O1S1@pB1000S1A!tP$Q1Ag00:WS1BQ1<!s%%g00;5S1CQ1<O1Q1=g00;U!vp3O3O1S1DQ1B!s%'CQ1BO1!sl+!s%Vg00<mQ!u}$=YS1E!ut$!ul&FO1S1GQ1<O2!uP'!up$HO1S1Ig00>>S1JfUg00>XS1Kg00?7S1LO1O2g00?VS1MQ1Bg00@0S1NfHg00@PS1O!t3$E!s+'!t<&PO1S1Q!s2%RO2Q1O!sA%3g00@nS1S!y|@!y]%8GZ_STACK!yhu6clientfVfUfTfQfPfNfMfSfRfLfKfJg00BNS1TQ1BfIfHO3OOg00Bnf3O1g00DA!u/3fYfNO5f2Q!uO~!uOPYfXfWfTfS!uS$VfUfOfNfMQ!uJ%LfKO3S1U!uM$E`S1V!sn%fZfYfXg00F;S1Wg00F[S1X!uC%Q1BO2O1S1YfTfRfUO7Q1V!tG'!s_$WfXfVfTQ1WQ1X!{;%!sX%Z!sR&!t1&WfVg00G;S1[!vF5!uY5fPO6g00HWS1\Q1;g00I=S1]g00IZS1^Q1;fTO2S1_g00JDS1`!~[2Q!zK%a!zK%b!s,%cO1S1dO2O2S1e!uE+g00JbS1f!#5\<!#58ifWfVfOfPOB!tD%L<S1g!yk4PO4!sE%MZS1h!sE=O7S1ifVfTfQO3!s9%PWS1jQ10fVfNg00QoS1k!xk&MfLO3S1lO1!sf'SHS1m!#44&!s7$iS1ng00TES1of0O2S1pg00TcS1qf0Q!~R&4Q1:!vl%rO1S1s!vl%ti201xpB0120S1uQ1l!tb$!zY,ZfWQ1e!te$U?S1v!tD$lO2S1wO5Q1VQ1qQ1ofNO2!s3$nQ1]fNQ1wO2fU!s:&qQ1wg00VUS1x!t\'!#4#%y!s6$E!s%-!s?&zO1S1{O1S1|O1S1}O2S1~!t2-Q1]fU!}R-!#4c%4!s%=rO1!t%$20!s/%!s5'!s'$2O2Q1_!t-&M!uZ$NQ1_!sz$8O1S23O2Q1oO3!tL$_Q1xQ!u23FO1S24O1S25O1S26O1S27O2S28O2!s$?g00W2S29!#:>%0!}D$Dg00XJS2:O2S2;g00XjS2<g00ZHS2=!sQ$O1!{V6!#>/$4h!#>6,fQg00[\S2>g00\9S2?!#:Z&g00]US2@!#8=&fMO2S2AO3O9fXg00_7S2B!#5w~!#5wL\f[fZfY!#8P%SfRg00`XS2CQ1]fOQ!zU&!|?$NfMO3S2DO2S2EO2!sB%g00a5S2FQ!ut,Q2AO3S2GO2O2Q2GOMg00aRS2Hg00bgS2IfLQ1\Q1;!z+$^Q1;!{7%dO2O2!tS$KfJfIfU!sL%fPO2fHfGfFfEfDfCfBfA!sf+fO!#<A'!z$$!sW$OO2f@f?!sK&!tz%!#61%d<O2S2J!s6+e[S2Kf\O1!sJ'!uL%!ww%LO2f>f=f<f;f:f9OOf8!s_+f;!tG+1O2S2Mf7g00gWS2NQ1<O1S2OfWg00h9S2PQ10O1O7O7f0!#8L%!w=$Q1YfVfTfW!#9:0]f\fZf[fYfWQ!#9&0]fZfYQ!#8}ISO6!w,3WO2S2Q!w0&S2RfUfX!t-$Q!#8:~!#8:&ZfYfRfSOB!t?$!#854SO4!s@$h!s@<ifYfWfTO3!s4$jQ10fYfQQ!#7y'PfOO3S2S!#7y%Q!#7t%uQ2S!#6{1]fZQ2RfQ!{G&2SO2S2T!#6v-Q!#6v-QQ2TO2fX!#6v'2TQ!#643X!#6402!{e$Q!#5Q12QQ!#5I/2QQ!#4vB!y2/^f]f[!y6$X!y22^!yh%!y2IT!y25XO2S2U!y2+VfVfY!y2~!y22[fZfSfT!y2<T!y2<!s@'ifZfXfU!y2/ZfR!y2,QfPO3S2W!y25W!y22^f[Q2VfR!y2'!|D$X!y2/R!y2/RQ2XO2fY!y2,X!y25Y!y27U!y23U!y22U!y2BQ!#:{,2;Q2<Q!#:aRUQ2>!#7a/!#:R+QO2S2YO3O9f\Q!#:M~!#:MN`f_!{j$Z!#IP%VQ!#:H$S!#:H/RfQO3O2S2Z!#:E&Q!#:@1YO3S2[!vb%[OMQ2HQ2IfP!{{3Y!#:6+XfW!#JZ$fY!#9]%TO2!#M=$fI!#:>&!#:6+S!#:65SO2fDfC!#:6&ZO2Q!#:%&Q2Kf`!#9|3Q!tH$BfAf@f?f>f=OOf<Q2Mf;Q2Of[Q!#9P1!#3&%`f_f]f^f\fZ!#3&1af^f]!#3&JW!#3&4[O2S2\!#3&']fYf\!#3&~!#3&0^f]fVfW!#3&;W!#3&;!s@'if]f[fX!#3&-]fU!#3&+TfSO3S2^!#3&4^!#3&1af^Q2!sb$!yt%^O2S2_!#3&-U!#3&-UQ2_O2f\!#3&+_!#3&4\!#3&6\!#3&2\!#3&1\!#3&B!xl+bf_f^!xlKX!xl5\O2S2`!xl+afZf]!xl~!xl2_f^fWfX!xl<X!xl<!s@'i!{z$Y!xl/^fV!xl,UfTO3S2b!xl5b!xl2bf_Q2afV!xl'bO2S2c!xl/V!xl/VQ2cO2f]!xl,c!xl5]!xl7`!xl3`!xl2`!xl@!#8ndY!#8n<UO2S2dO3O9f`!#8n~!#8nOdfcfb!#5>$!#H2%!#8n$W!#8n/VfU!#8n$e!#8n:dO3S2f!vb%f!#8n'T!{y3]!#8n+\f[fSfRfQf]!#8=%XO2fP!#9&%!#8v%!#8n+W!#8n5W!#LW$!#8`&e!#8n1d!#8n3U!tH$!#M-,OOf@Q2Mf?Q2Of_Q!#K@6dfaf`!~dKZ!~d5^!ui/_!~^~!~^2bfafZf[!~^<[!~^<!s@'ifaf_f\!~^/afY!~^,XfWO3S2g!~^5g!~^2efb!v53_O2S2h!v8'Y!yl'gO2S2i!~x/Y!~x/YQ2iO2f`!~x,i!~x5`!~x7h!~x3h!~x2h!~xA!w|~!w|/cfbf[f\!w|<\!w|<!s@'ifbf`f]!w|/bfZ!w|,YfXO3S2j!w|5j!w|2ffc!w|3`O2S2k!w|'Z!w|'jO2S2l!w|/Z!w|/ZQ2lO2fa!w|,l!w|5a!w|7k!w|3k!w|2k!w|>!#7td]!#7t<YO2S2mO3O9fd!#7t~!#7tOhfgfffe!~Z$`f_f^!#7t%[!#7t/ZfY!#7t$n!#7t:mO3S2o!vb%o!#7t'X!x|3a!#51+`f_fWfVfUfa!#7C%\!#]2%RfQ!#7|&!#7t+[!#7t5[!#J=$!#7f&n!#7t1h!#7t3Y!tH$!#Jl,OOfDQ2MfCQ2Ofc!#7t0!}t~!}t,efdf]f^!}t<_!}t<!s@'ifefcf`!}t/ef]!}t,\f[O3S2p!}t5p!}t2iff!wv3cO2S2q!wy']!xj'pO2S2r!}t/]!}t/]Q2rO2fd!}t,r!}t5d!}t7q!}t3q!}t2q!}t?!va9`!va<!s@'ifffdfa!va/ff^!va,]f\O3S2s!va5s!va2jfg!va3dO2S2t!va'^!va'sO2S2u!va/^!va/^Q2uO2fe!va,u!va5e!va7t!va3t!va2t!va<!#5Uda!#5U<]O2S2vO3O9fh!#5U~!#5UOlfkfjfiff!}?$cfb!#5U%_!#5U/^f]!#5U$w!#5U:vO3S2x!vb%x!#5U'\!xz3e!#5U+dfc!#m-%e!#4|%`!#XQ%!#m>'fQ!#5U+_!#5U5_!#F|$!#5G&w!#5U1l!#5U3]!tH$!#GS,OOfHQ2MfGQ2Ofg!#5U2!|Y5b!|Y<c!|Y+ifgfd!|Y/ifa!|Y,`f_O3S2y!|Y5y!|Y2mfj!v]3gO2S2z!v`'a!wQ'yO2S2{!|Y/a!|Y/aQ2{O2fh!|Y,{!|Y5h!|Y7z!|Y3z!|Y2z!|Y=!vE9d!vE+jfhfe!vE/jfb!vE,af`O3S2|!vE5|!vE2nfk!vE3hO2S2}!vE'b!vE'|O2S2~!vE/b!vE/bQ2~O2fi!vE,~!vE5i!vE7}!vE3}!vE2}!vE:!#3vde!#3v<aO2S30O3O9fl!#3v~!#3vOpfofnfmfjfi!#BY$!#3v%c!#3v/bfaO3O2S31!#3v930O3S3!vb%32!#3v'`!xx3i!#3v+hfg!#fW%i!#3E%d!#SY%!#fg'!#x]&!t_&!#3v3c!#B~$!sK&!tk$!#3v-p!#3v3a!tH$!#CU,OOfLQ2MfKQ2Ofk!#3v2!|=5f!|=+mfkfh!|=/mfe!|=,dfcO3S33!|=433!|=2qfn!vC3kO2S34!vF'e!w7&3!wG$5!|=/e!|=/eQ35O2fl!|=+35!|=5l!|=634!|=234!|=134!|=;!v%%nflfi!v%/nff!v%,efdO3S36!v%56!v%2rfo!v%3lO2S37!v%'f!v%'6O2S38!v%/f!v%/fQ38O2fm!v%,8!v%5m!v%77!v%37!v%27!v%8!#3>di!#3><eO2S39O3O9fp!#3>~!#3>Otfsfrfqfnfm!#@B$!#3>%g!#3>/ffe!#3>$:!#3>:9O3S3;!vb$3;!#3>'d!xv3m!#3>+lfk!#a#%m!~e&h!#N{%!#a7'!#qe&!t_&!#3>3g!#@g$!#3>&:!#3>1t!#3>3e!tH$!#A>,OOfPQ2MfOQ2Ofo!#3>2ifpfnfk!{y/qfi!{y,hfgO3S3<!{y5<!{y2ufr!v%3oO2S3=!v+'i!{y'<O2S3>!{y/i!{y/iQ3>O2fp!{y,>!{y5p!{y7=!{y3=!{y2=!{y9!uq+rfj!uq,ifhO3S3?!uq5?!uq2vfs!uq3pO2S3@!uq'j!uq'?O2S3A!uq/j!uq/jQ3AO2fq!uq,A!uq5q!uq7@!uq3@!uq2@!uq6!~jem!~j=iO2S3B!~j$t!~j~!~jQxfwfvfu!~n$pfofn!~j&k!~j0jfi!~j%C!~j;BO3S3D!vb$3D!~j+h!xt3q!~j,pfo!#[u%q!~9&l!#L8%!#\,'!#ka&!t_&!~j4k!#?[$!~j'C!~j2x!~j4i!tH$!#@2,OOfTQ2MfSQ2Ofs!~j3!{i$tfl!{i,kfjO!#>W4!sB%lfkO3S3E!{r2yfv!u|3sO2S3F!v#'m!{r'EO2S3G!{r/m!{r/mQ3GO2ft!{r,G!{r5t!{r7F!{r3F!{r2F!{r7!uX5mflO3S3H!uX2zfw!uX3tO2S3I!uX'n!uX'HO2S3J!uX/n!uX/nQ3JO2fu!uX,J!uX5u!uX7I!uX3I!uX2I!uX4!~Jeq!~J=mO2S3K!~J$x!~J~!~JQ|f{fzfy!~N$tfsfr!~J&o!~J0nfm!~J%L!~J;KO3S3M!vb$3M!~J+l!xr3u!~J,tfs!#Xj%u!}q&p!#Jd%!#Xz'!#f7&!t_&!~J4o!#>g$!~J'L!~J2|!~J4m!tH$!#?>,OOfXQ2MfWQ2Ofw!~J3!{P1ofnO!#Id2}fz!uY3wO2S3N!u\'q!vf0pfo!vf%O!{V/q!{V/qQ3OO2fx!{V,O!{V5x!{V7N!{V3N!{V2N!{V5!uB/~f{!uB3xO2S3P!uB'r!uB0qfp!uB%Q!uB/r!uB/rQ3QO2fy!uB,Q!uB5y!uB7P!uB3P!uB2P!uB2!}peu!}p=qO2S3R!}p$|!}p~!}pPp+01Ap+01@f~f}!}z$xfwfv!}v&s!wr0rfq!wr%S!}v;RO3S3T!vh$3T!}v+p!y#3y!}v,xfw!#Vj%y!}E&t!#ID%!#Vz'!#bX&!t_&!}v4s!#=s$!}v'S!}v1!uX$!}y4q!tK$!#>M,OOf\Q2Mf[Q2Of{!$%f2!vL/f}!uE3z!uE,t!vO0sfrO3O2!{@/u!{@/u!sT0tfs!v}%UO2f|!{T,U!{T5|!{T6!tZ%{O2S3V!{^3V!{^2V!{^3!tn+v!tn/v!tn0uft!tn%WO2f}!tn,W!tn5}!tn<|O2S3X!tn3X!tn2X!tn0!}Ley!}L=uO2S3YO3O9!xL$!}O~!}OTEp+01Dp+01Cp+01B!}Y$|f{fz!}U&w!wf0vfu!wf%!$F&:3YO3S3!$F&$3!$F&+t!{63}!{6,|f{!#U%%!{\&fx!#H/%!#U9'!#`7&!t_&!}U4w!#<~$!}U'Z!}U5E!}U4u!tK$!#=X,OOf`Q2Mf_Q2Op+01@!#<S2!z{$x!z{/y!v;0xfw!v;%\O2!~q%!z~+\!z~4!#5l$!{%:!tM$O2S3]!{+3]!{+2]!{+1!th+z!th0yfx!th%^!th%B!th,^!th8B!th?AO2S3!$dT23_!th2_!th-!|le}!|l=yO2S3`!|l'E!|l~!|lTIp+01Hp+01Gp+01F!|v,p!#;[,!|x&{!wy0zfy!wy%a!|x;`O3S3b!|x%b!|x+x!|x2!x]+!|{$!tE-wfvfu!sD$!|S&|!#Fi%!#SS'!#]}&!tk&!}+4{!#<4$!}+'a!}+5I!}+4y!}+$!#<f,OOfdQ2Mfc!}+&D!}+3!{5$|!v:0{fzO3!uE'D!{2+!sI/|f{O!zM$!{C6E!{C?DO2S3c!{C3c!{C2c!{C/!tL5}f|!tL<F!tL?EO2S3d!tL3d!tL2d!tL+!|gd!xo%!|j<}O2S3e!|j'I!|j~!|jTMp+01Lp+01!z%$Jp!|t0!#:v,!|m%p+01@!wk0~f}!|p%f!|p;eO3S3g!|p%g!|p+|!|p6F!|p0!tK%!#Qf$!sD$!sX%p!#6:$!#]L'!|{&!su+!tq&!|v3!s=$!#;X$!|y'f!|y5M!|y4}!|y$!#<2,OOfhQ2Mfg!|y&H!#;#5!v>,!tE$f~!{-<I!{-?HO2S3!$C|23!$C|13!$C|+!t'3J!t'?IO2S3i!t'3i!t'2i!t'&!|1hF!|1<p!#6^$S3j!|4'M!|4~!|4TQp+01Pp+01!xa$Np!|>0!#:>,!|4,D!xt3!#:P$!|:%k!|:;jO3S3l!|:%l!|:'p+01A!|=6J!|=0!tT,@f~f}!sG$!{a,E!#DQ%!#PF'!#Y|&!t},!|@7D!#:l$!|@'k!|@5Q!|@3!u]%2O2!#;I-OOflQ2Mfk!|C&L!#:>6!tY&L!zt?K!{N+!zq'!sA+LO2S3m!z~2m!z~'!sY8MO2S3n!sY2n!sY$!{WhJ!{W@FO2S3o!{W'Q!{W~!{WTUp+01Tp+01Sp+01Rp!{a0!#9',!{W,H!{W3!#9=$!{W%p!{W;oO3S3q!{W%q!{W/E!{W6N!{W0!tT,!#N8,!sM$!z~,I!#C3/!#NT'!#Wi&!u1,!{c7H!#9\$!{c'p!{c5U!{c7F!{c$!#:9,OOfpQ2Mfo!{c&P!{c3!zV4OO2!zS1!s@+PO2!z]$p,4LAWSg00iX!$J33!yE-!xP8O8!%4Z$k5!sa83envO5S3r!sL%lU!sL@s!sL%n1!tR@O5!sM%oS!sp:4!sF$110!uDK!%9l%12R!sXCO6!sP%3o!u?>!sI%5K!sI<!tF+!st&6o!sN&!sH$!sB&3!sB%8R!sB=:6!sB=;Y!sB===!v5B!xK'6g01>`!u>D!sW,7O2!s$7S3tO2S3u!#5`gO!#5`?KO2S3v!#5`&V!#5`~!#5`RZp+01Yp+01Xp+01Wp!#5o4!#>\$!#5`+M!#5`2!#6%$!#5`$!$I$:3vO3S3!$I$$3x!#5`-J!#5`5S!#5`/!tT,!#S11S!#4{+N!sQ%!#IM2p!#SM3!#5o-M!#5o8MO2f}!#I8'3w!#5o4Z!#5o6KO2O2!#?j-OOfuQ2Mft!#5o%U!#5o13rQ3uQ1VQ3sQ3t!zFhS!zF@OO2S3y!zF'Z!zF~!zFT^p+0!w[%\p+01[p!zP0Vp!#=K'!zF,Q!zF3!#F@$!zF%z!zF;yO3S3{!zF%{!zF/N!zF6W!zF0!tT,!#Pe1W!yR,R!sQ%!#G_2p!#Q%6!zI/Q!zI9Q!#_q%p!#GJ,!uR$!zO2^!zO7O!u/'!#>Y,OOfyQ2Mfx!zR&Y!zR3sQ3tg01@EQ10p!wU+!v1%!v@6Z!v@+S3|O2f!y~$`p!x;+!$qMIp+01VO6Q3|p!xg'[fjO8O5Q1nQ1o!s7$O2p,3STKg01AfS3}O1!#Ox&o!%\Z,Q3}!v'%n!s;3!#HG/O2g01CD!}%eX!}%@TO2S3~O3O9S4!vn$_!}+~!}+Tcp+01bp+01a!w~2p!};'!#8o$!}+,V!}+3!}M%!}+$4!$MV;~O3S4!#Ts$42OMS43!#5E1!v;'43O6!}J,S!z06\!}J0!tr,!#:J,!sM$!|S,W!sQ%!#IW7p!}c1!}J0V!}J9V!su%!~2%!sW&41!}J5c!}J7TO!#[E/p!#:C5OO!#:E+!%Pu-E!%Pr0!%R#-4Q24O1S44!%P}/45O1S46!s2%7!s=,8O2S49f}!~a&^!~a,!ww%!%]A~!%]ANp!z`5!#8u+!xg,!zt$_p!#@V0!z^,Vf0O3OO!$:I$!sV+X!$:O'!sU$f1!$:R&!$/K/!sP$f2!$/N$n!y,&Z!{h3Yf3!#h8+aO2!#^b5Zf4!#^b'g01D`S4:!{`$!#>2e^!#ep<5O2S4;!#>/&e!#4%~!#4%Rip+01hp+01gp+01fp!#4=9_!#4%+\!vt3[f5!#3~$<!#3~94;O3S4=!#3~$=OM!#3b-Y!#3b5b!#:l+4>!tV1!#?s1b!~n,]O2S4?p!#VU9!#_B2!#3h/\!#3h-S4@!s{,\O2S4!~n$!#4[$!#3n&<!#3n4iO1O2S4B!#3q-f5!zN'!#`V7p+01FO!t_$EQ4!y3$D!~l&d!#>O,3i214DLENpB1121i223DLO!s3$2i234DRNG!s4$3i244DATA!s4$4i252HW!s2$5p+01T!#3X~!#3XR!#;5;!#Ly+_p!#3q&!xd-!#;8,Q1W!yv$!#3^0!s\$W!#3^/V!sP-!#3d8W!sH-!#3j,Y!{Q3X!sN-!xH&`!#3p7Y!sO/!#3v&F4S4C!#3v3g01GTS4D!#3{C!#3a+;g01HjS4E!sZ/4hopsg01JLS4Fg01KnS4G!{@$7O1S4H!t`+2O1O3S4I!}V,!tJGXQ1DQ1BO2S4J!tP%MMS4K!#6%E!#5z,g01NfS4Lf0O1O8Q4J!s~+!sn'Q2;O2f0!tbGg01PES4M!t\%Pe!v'4O2Q4Mg01RH!uVE!sj$S]S4NQ1DQ2:f2g01T=f1Q1oO2O4O7pB0000O9i262x0i271fi281rn2001126000120127128!%j|%4OO9i291s!s6$9!#8N$d!#8N~!#8NR!#8I1ep!#8I5!x$$!#8N+[!#<D3!{R/S4PO2S4!#O|'!z2'S4RO2!s5+MO6!#8N%X!#8N5!%/U+S4S!tV1!#Q>1aQ!#7D$!#8<Ap!#Vd$!#8A,!%/~/S4T!#8A+[O2S4!t'$!#hJ%!#8A%!uM$V!#8D2h!uR%!$`t&4RO2S4Xp!#Q2?OOS4Yp+01D!#8C%C!#8C%!%0X'g01TZS4ZQ!#g[%E!#EM0!s5/E!sD7!sM2cO1S4[!#Ei-\!#Ex-!s$7S4]g01U=S4^Q1HQ4]O2O3S4_g01V0S4`g01V\S4aQ4ZQ1G!ts'aO1S4bO1S4cQ4^!s?&!t;$2O3!sQ'o!sA-[O1S4d!sD+3Q1QO1S4e!#HA,!u<$!s{%f!tj'gO1S4hQ4^Q4eQ4h!tj%iO4S4j!s`$6O1S4kQ2Hg01WNS4lQ1<Q!s+@g01X;!%j>$4mg01XhS4nQ1<!ww%2Q4mO4Q!s8+OO2S4o!s;2UO2S4p!s{'m!s?%Q2J!sd&S4q!sT/`O2S4r!tW1!sZ'4U!t@4SO2S4s!sO2!yx$!t,+tO4!sX/XO2S4u!uf7!sd-M!sd+v!tJ'AO2S4w!ta4X!sP+x!t4/WO2S4y!t-<K!s\+z!s;,QO2S4{!sT6G!sT+|O4!uD$2O!w}=!s_-N!s_+}!s;,aO2S4~!u?4W!sR&!u</_O2S50!t,<L!t,'51!s;,RO2S52!sT6H!sT+3O4S5!t7+Q4SO2!u?>Q4T!xe4TO2S55!t36!yl+56!sV/VO2S57!t,:V!t,4PO2S58!t,6F!t,+9!wP%O4p!#Et$:!|;%YJS5:Q1;Q4!#7g'oO2S5;O3S5<!#S>3E!s/1!#SJ025O1S5=O1S5>!#42/5?!s3/@O2S5A!t%6!#S[,5BO2S5Cn010!s#$20000S5!$2{&!#6d0O7g01Z7S5EQ1=Q1IO1S5F!uz$IQ4!y%$GO2Q1MQ5Fg01ZQS5HQ10Q49O2Q5GO3dS5IQ5EQ2:g01[SS5JO2S5KQ1M!s9%\3S5LQ4_O1Q5J!sU$MQ!t:&Xg01]3S5N!#B0$5OO1S5PQ4nQ5OQ4NQ!s?$Q4jQ4kO4O2S5Q!tX&Pg01]_S5R!s~&Q!s~$Sg01^PS5T!wc%_mS5Ug01a5S5VQ2H!|R=!s+$59Q58!y0%57Q!#4U$~!yZ4w!sH&5Q56!|L1YO2S5W!sW1!}>&Q4?O2Q!#39$uQ5!~3H!#6V$S5X!t0,bO2S5Y!{74B!~%-!#6I'vQ4sQ!#5c-Q4>!}-B@!|#+pQ4zO4Q!#5$9!#OA-!#R],!#J20!sr+{Q!#4u&!|K%Ef0p!#OH92i2:1ypB012:!|q%Q!|l'g01b<S5ZO3g01baS5[!s>$9g01cFS5\Q4e!s7$iO3O3S5]Q!sG'!#?x&kO2S5^O3S5_!{}-101Q5Dg01d1S5`Q5<Q48Q5@Q5BQ4kQ4eQ4i!zj$BQ!}-%a!s4'!zm$bO9O4Q5<Q2:!{g%f0O2S5c!{a%Q5<f0O3S5d!s3$dQ!#Y[6!#L^PQ!#KtQ4J!s[$!#KdPbQ!#K_+OO9!#I&-h!#I&~!#I&R!t{$kp+01jp!#Za&!#I4+dp!#Za'!#I&+_!zs3^!zs,S5eO2S5fO2S5g!#F@$5h!#Hx-S5i!#3KD4t!}-$mO4Q5WQ!#@z0dO2S5j!|a>p!#<r&!zk$l!|O&yQ4v!#3p0\O2S5m!~&:{!#3>%n!t$3`O2S5oO2S5pQ!#@L0[O2S5q!sj&5X!~^'S5rO4O4S5s!#4ZA5!#;l&t!sz,!vk$u!#3@8!#JR$lO1O2S5v!#4l'S5w!sf,cO2S5x!t84!#7G$S5yQ57Q51O4S5z!#58'!#MY4!%GY+S5{O2S5|!vT:!sf0!yA&!#M0&S5}O2S5~!#5%'uQ4}!v^/ZO2S60!sz?!ym$61!sh'!#94'S62!s,%3p!$Et$:Q1<f1Q5AQ!#=U364p!$@D$Op+01g!#^X0;1KpB112;f1!#4+'g01eRS65O3g01f2S66!#;^$fPS67Q5Zg01gnS68Q13!#Kz$69Q4ZQ69Q4HQ4^!s/%O2O3S6:O2S6;O2!uH$MQ1<f0!#6W&HO2S6<O3i2<1bpB012<S6=Q!t;$!wX-oQ6!%3@$6=Q5EQ1<Q6<!#nO+!wy&Q5;O2S6>!sR&g01hVS6?!sd+6g01j;S6@g01jcS6AQ5ZQ5\Q69Q1;Q6:O3O3S6Bg01kOS6CQ5!uD$!s>$6!u-%Q6BQ6<Q1<eO3Q!#\t$5iQ!wE'5A!w%8Q!#Q98!#oi4!s+$!&A]-S6D!#CQ-!s9%EQ!#P\$6E!v{%Fg01loS6GQ6A!#PW,!s|%FO1S6HO1S6IO1S6J!#PD+!t%$!#P_6s!s<$6:O4S6KQ4k!#4d+!~$55wQ!|t5!zx%!wf$!#AE&51O4O4Q5|Q!zp%p!#tN-!#rv0!#F,/6LO2S6M!zx:S6NQ5EQ!#EE'6FO2S6O!#EE&Q!#E@$5AO2Q6OO3dQ!#E,&Q5LQ6F!#E$&!sj$!#De3!ur$O4O2S6P!#De&Q5R!s^%6PO3dg01m[S6Q!zh$<Q5UQ!#DVG6Q55!v7%60!#81$5!#Po1mQ5p!#32/!#34-]O2S6R!sy1t!#7S2a!#Ax$xO4Q5mQ5z!#D`F!#9n$S6S!t:,fO2S6T!xH3!#7+-m!#yG%!#Do%!#:>9f0O2S6U!t/&V!#:32!#6x5f!#6x'!#EL@!#6r-`!#6r,6W!#Dr+5WQ5XO4Q!#:B'!sj9!#=q0_!#Ef9!#:z$!#Ef+IQ!z]%H!z]&h!#Eg0=1tpB012=!#3@$f0O5g01o8S6X!#3C&Ng020QS6Yp!#?|9!#b<6!#@-,p!#si15e!u1'Q5hQ4HQ5}p!$%<5p!$3[:p!#a;0Q5!t]$OQ61p!$#ZDp!#`3&op+01np+01mf8p!#~X/Fg0228S6ZQ!s`%lQ1KQ!&_$$Q1n!#=u+!x=/[g022_S6\Q11!wn$JQ2KQ1ng023DS6!xn$l!sa-!#H6$!#>h,!t2'!s{'!sH&!t1-^O!#Tc%4S6_Q!t@$3fS6!vt$mO1!$0j$!{]/S6ag024KS6!wJ$`Q1RO2S6c!$1\+`!uH%1o!sA&d!s4'!vd$b!s<$O2!&dX$!&d^%6eg025<S6fQ1yQ27O2S6g!$pX$Q1yO2S6h!tX'7!#pB%o!$JD$!sf&i!s/'j!t;'!s\$kg025dS6lg026@S6m!t,%f1O3!#kY$i2>2Ha!zk$>S6nQ6kQ6l!t9'8!tt-!sF$oQ!to%1}O2S6pQ!td+1}!td+1~!td,q!s/'r!t#&!tO%1}!tO,!tI's!tI0!sk,!tI'tf1Q5Eg026dg027J!uZ'O2Q6heS6uO1S6vQ6qf4Q!s3%wQ6iQ1Wg027kS6xO1Q1CQ6xO1g028WS6y!|<$g0295S6z!s3+SS6{g02:7S6|!s;':bS6}Q4MQ4Mg02;AS6~g02;aS70Q!sL&Q!sG'Q!sB$<ES71Q1Bg02=0S72!z4173g02=SS74Q!sA%4HO2S75O4g02>:S76O7Q!t&9Q!s}$Q75Q!sc+23O2O4Q76O7O7g02>Z!s_,~O2S77g02?<f0f2!#Q$$Q65!#:z$2:g02?nf0f!vf$5O3dg02@Z!t|$of1O3O4S78i2?4__ffpB212?i2@8__varmap!s8$@i2A5__wit!s5$A!$:1&!}%&4H!{v%4H!tx%2f0i2B7__arith!sY$Bi2C7__sat11!s7$Ci2D6!s7$9!s6$Di2E!s6%8!s6$E!s<'F!s]&0!s7$F!sc'G!s=&2!s7$Gi2H4cstr!s4$Hi2I3HK!sX%I!#3:&3O2!#TU&gO2g02A9S79!$Th%!#Or,2K!#4f'1S7:O2S7;!s;$L!xH%<Q7;O3!s^,5}!#`l$7=Q5}O3Q6\!v{$B!sH%O1Q1Bf!{k%0!s9-!yP%Ad!s9%f1f0O3S7>O1!#X6$!#uy%7?Q7<Q7=g02BBS7@!t$'!s%-2C!t/0!s18!sJ$!up$E!tF%BhS7A!tT+CKS7BQ2C!tT$2O4O2i2J1m!sc$Ji2K1n!s1$KQ7;Q5}Q!tU81]!tUE!sJ$!tU+Q!tP'Q7BQ1]!tK,!tF%!tA%S7Cp!#u4&_!s^%!s1$O2Q7:!z?'g02CoS7D!#9:&!v6%K!w{$!tW9!#9?+f0O1!tA&0S7E!#9E36^O<OBS7F!xq'Q1oQ!t9N7EQ1LQ1o!#:6&!y@$GO<OB!vl'FO<Q6_Q6[Q!#:2+6aQ6cQ6eQ6gQ6jQ6nQ6oQ6pQ6rQ6sQ6tQ6vQ6qQ!#5X%BQ1WQ!#5V1DTS7H!yp$O2S7IQ!#5V%!#3z?g02E2S7J!s1&US7K!s1%F8S7L!t6$5O2S7MQ73O3S7N!#4M%!uK%OO3g02F[S7PQ7N!#4]%Q77Q7!~0%?!#3Q$!#3H$i2L4__x!{T%!t%%!}>,!&k&%!#6H%Q!t-$Q7QO3pB112L!#a`$iO!#3O$B!~p%!#35$!#3A-!#36-!#3'$!~{%!~t%O4!~X7g02GBS7RQ1BQ5eO2!tP%SQ2KQ!s;%!$+T-2Q7SO3e!sn&5hQ5gO3eOeO4OBi2M3sf!tX%M!u[$;!#T/'Q5J!vI$GbS7T!#a5~!#a5na!#a5<g!#a5~!#a5R!#H26!#H$7!xg,^!#JB2]!$'9/7UO2Q!$&~4!#OvC3!#^?&Q4u!#Ov%x!#Ko=!tX$!#LK,!#Sc+!#LM05yQ5l!#Oi$!#\K+}!#\&+!#Ow:5n!#O+,!#OY6k!#OY1YQ5r!#O0=d!#O0U^!~6,!#N9,!#PC$Q!#p32!sg17U!sX-!#o%&!#Nk&GQ5Cp!$z;$Op+01f!#^D-g02HAS7V!#AM$Q2:Q2:p-0f0Q6lg02H]S7Wn0112<!#_:&i2N1e!{H$Ng02I:Q5Jf0O6Q7WQ7TQ7Wf0O2i2O1!#3Q$O!#95%;!sk&1!#mW$f0!#4O%;i2P2b!#?s$POBQ!$G;l!&=n<!$2x,7X!$GA&!$5q~!$5q~CQ!$5G'!$Fx07XO3S7Y!y/$7Y!}M+!$2\@O7O3!xK%!#9s$!x'%3!s+$4!s+$5!~k$!t2&!$C[~!$C[Q!#U|1!vG,!$P?+!#56+!#Um,!$An/T!#ED'!$C_0!s`$[!$C_/!s_&f2f1!sT$!$Cc8[!sL&3!$PQ$!$Cg-]!#6W2\!sR&4f!sP$O!$Ck%dO!$Ck6]!sS&5f4!sS%!$Co%2IV!tR%f6f5g02J!wv%u!v$$!sZ&6f5O3S7Zf2O5O5!sR$O1g02JY!ue&!z=$`!ue0_!sb&7f6!ue%S7!$:f'Q1\Q1>f7O2S7\g02L2Q6WO1S7]f4Q5EQ1@g02MDQ1?Q7[g02Mb!#5@'!$Ez$!#Xc'm!#Xc6m!#Xc/7^Q!#X^3Q!#XY$m!sW-!#XY-m!#XY7!#XI&GO4Q7^!#E5%n!#XA1n!sa$!#X9$aQ!'9d$!#X6&aO2Q!#X'1c!#X'5!#E|H!#Ey0Q!#TL%!#EoGQ7OQ74Q73!#E+A!tx'!vi'f!#6t$!#DQY!#nO%7]O2O;Q1MQ1=!~u$?O1S7_O1S7`g02NBS7a!yl'Q7]!xN+4Q4nQ7!yl%?Q7\Q1W!sb&b!{a$3Q!#Q4+!#Q%$!#E;%!y}%cO1S7dO1S7eO1S7fQ1]Q2KQ!s>%g!#[D$7h!#Q?'1]Q1]Q7!%{q,S7i!s3/jQ!sT$!#QTF7?Q7fQ7j!#LVQ7e!sZ-!s]+K!s]+Q7Q!#M~&kg02OGS7lQ7dQ7i!s[<7kQ7lQ7cQ7g!#PC&gO2O<O<O<Q7hQ7h!s='hO2O<!|u,n!|u7n!|u1m!|u<!sW/!|u/n!|u@HO4Q7m!|u&o!|u2o!|u%`!xQ&9O2S7!}A/Q7!}?/c!}?2c!}?5e!}?\!#P=3Q!#P-IQ7!x5%NQ73O3Q7P!s7'M!#Oo&!zS$oO3S7p!}aB!#O_21]Q7!$r~,!#Ol%!sv$q!#O_+!#NG'fBO2O1!#OiTi2Q5cstr!~w%Q!~M/!#Ox+!#OS'!#8i&`!#8i%8f7O3O3S7rO2O1!|_$!#Oe&!#:[$7r!u1$!$]6%7O2!#cH$3S7seQ7s!z^,o!z^7o!z^1t!z^<!yk-!z^0o!z^@IO4Q7t!z^%20!z^120!z^1:O2S7u!z^0u!z^-d!z^2d!z^5f!z^xg02OkS7v!zc9!#99EM!zV&S7wQ2NQ4MO1Q7wO8!zfFp!uV%!#YH$x!#i3,!zW0CO2O1f8O2!zYS!zP5!vn'!yc$8O2O2S7yeQ7yQ!$^#5!#V3S!$]u4Q4FQ4GQ1]g02POS7zf!#_I${O1S7{O!'Q=+2f9!$]~$!#Vv~!#Vv$f!#Vv<l!#L>~!#L>Q20p!#us0p!#x9:!#Vv+c!#Fp2b!#3m%:f9O3S7|!#V}$}O!$lf%!w;$2f9!$Z~,`!#TG5!&H-+S7~!tK1!$fr+!tO$i!#Vx+dO2S8!%%B,p!#yF?!#U'/!&Hd/S81!s{,cO2S82p!#ys'!#Ty&}O2S83!$[31!#40$S84!#}N/7|!s|%5p!$\l?!$lU$L!#OZ%K!#OZ%!&IC'Q4_!$Ie$!$<XEvQ4y!$'M%R!$<X1hO2S86!#WL88!#ZX+qQ5nO!$G]0!sX2!$+4$S87!sc'0O2S8!$P92Q85!#Z,,!#[2&6S!$%/&!$+'E57!t8&9!u<,iO2S8:!t:44!t:,!sQ+gO2S8;!s{4!$-e$S8<Q60Q5yO4S8=!#[p'7~!#[V@8!$:M+mQ5t!t=/^O2S8>!s]:3O!$;n0!#[D+L!$IK/85Q5;O3S8?!$;578@!y88O7Q5IQ5MQ5SQ5TQ!$1mL4}!t_$mO4Q8>!yF%!v{,!u9'88!uh0O!$Oi3!wf'!|J,e!#_>-!$-P;f;f:O3S8A!|4%!$Nq08=!y8F!{S&S8C!wN,jO2S8D!tK9!}b%1O!#ab/!{{+87!{e/!u&/!#4O,jO!#apTd!#3k-!xx'6RQ6S!|&/!vMCp+01cQ8A!$1r0!|]-!yg%M!#mx$L!y;&l!$1q-pB!$PU385Q5ZO3Q5]Q!$Ol38@Q5`Q8?!$Og6aQ!$OQ%8?Q2:Q!$OG+!s|%B!{-$f0O3!t<$!sA-!xu5=f<!uJ%!sZ,!#mnf!#>a=Q7zf>Q!#>T1=!#>T~!#>T-j!#>T;20!#>T~!#>TR4p+023p+022!|E$p!#>^/!$7{,!#>T+g!zo3f!xR&>f=O3S8EO3O2S8F!#>T'=O2!wA$!#nTHnQ5q!#6F%~!#:}1lO2S8G!|Y>!tm$!|F-0Q87O!$=u6!sb'5W!#3c%H!sm3h!#55B8E!#5%$I!#;I,!#pM&8C!~Y'!#57E60!tR&J!u`,mO2S8K!tM9!#57$4!#570!s`+kO2S8L!vB4!#8P$S8MQ8>Q8<!#5U?m!#5UUg!#5U64rQ89!#q`$!sg>8F!wx-!#9v&!#5@&PQ!$Oe$O!#5A%!&Wm-3!$O`2!#4&9<f;!#4&,S8NQ65O3Q7G!#Rx&oQ6>O3S8OdS8PQ8OQ66Q1BQ6>!sD$!$3j%PmS8Q!%Gh0!t2-?f>!{]%R!y+%Sf0O2S8T!t9$i2R1z!~a$Rf1Q1of0!$NU$2:Q!sy+!y^$1oO2S8U!tn&V!y}$S!tS+Q8Qf0!sJ&V!sJ$!sz&0Q1NQ8R!'h2,:O1S8WO2S8XO2S8Yg02QJQ8RO1S8Z!tK/8Y!sw&[!tC%1!#]u$V!t@,1!u@%\!sF&MQ!#k7&S8]!$;b%8^Q7>!sX,2f1O2S8_!sX$S8`!#Sa%8`!sd&3f2O3S8a!s>%g02Rn!t4%f1n20!#:=&12!s-%!#`N$!$0<&8b!tq&8^!xl$J!s+$KS8c!u|%!wZ/Af@!#k\$!'lU@!s%~!s%92!$Rx1!s$uS8dO2S8e!$;H%S8f!{Q&!s9$O3S8gQ!$'`i!#<pAB!#<p2A!#<p~!#<p-n!#<p<4!#<p~!#<pR8p+027p+026p+025!#<z/!#Td-!#<p+k!#<p2j!{X&BfAO3S8h!#49$i!#<p'AO2S8j!wD$!#<sG87Q5!#:4$Q5u!#<s02!~l$k!#7w=!#9|%!#7y'xQ8H!#HS0!sb26R!#:;%l!sm3l!#6K$m!#9p9!#<v$hO2S8n!#;S-!#Ox5!#?9$S8oQ4~Q8C!#=/G8>!s[&p!ut,1O2S8q!t^9!#=/$8!#=/9oO2S8!%'x35m!t2&sQ5YQ8MO4S8t!#=2<21!#=2Uk!#=265jQ8JO4Q!$Xt+!sg78i!#=d3!#=2+T!$an%S!#=2$23!#=2-!#:]&n!#:]%1BQ1Nf0Q8d!#;-$!#:Z,]Q8j!#g},8ug02SN!{6+!$cI%BQ1NQ8u!sg,!t0&1N!#iF+BO2S8v!sr/w!sV&!tR&!#<-$!tJ,8wg02U1Q!sN$!#is'29!#is529!#is/8x!#is:29!sW-!#is,29O!#is>SO4Q8x!#is%:!#is1:O!#iQ+m!#iQ1m!#iQ4o!#iQCb!vS,G!#7F-S8y!vP&!su$8y!s1,!s<,!w9/I!sd/!sK$!tE3!#jd2f5Q6uO1!#jh&BQ1TQ6xg02UTS8zg02V@S8{!$Bv$ViS8|!s1%W!#oX$`!tw+}g02X3S8~!s>$!$LB-90O2S91O3Q!sn$Q!sI,!$LP$92!s9'LO2S93O3S94O3g02X\S95O2!#lN&!#:F$!$EG%YHS96Q1BQ!s+%!$ES$2O2S97f2!#~l&O4f!#~x'O4!#tc+!#l~9!#lQ,!#mHV!#le$6O2S98Q7PQ!#u'+!s}_98g02YfS99g02ZMS9:!t;$oQ13Q1|O1O3!t436{!#oU[!$Gn&S9;!sVBNQ99!#wm%!y}$!$V,&O8O8!#p,Bi2S4__x!#Xk$S!z6'p!#FM&Q1]f1!#ws$9<O3Q1qf3!&:h/oQ1]f3!|5-9=O2Q1qQ9=!{Z6!#q0-!s+$Sf0!#=I126Q2DO3O2S9>Q2LfDfEfHO5!#qI,G!#qIFi2T!$U}%3!s7$T!#qT-!#69,8w!#61$!#58':!#586:!#58/9?!#58;:!sW-!#58-:!#58?TO4Q9?!#58%;!#581;!#58,n!#581n!#58320!#wcYp-0!uF$!#wf1!~1%!}n&f!s6'!~G&I!~1/!s2/!~?F!$$;E!}{%E!%EM$9@O2S9A!$$N+O!~0g!|z%9A!|z+B!su'g02[0S9C!sc7f3O6!|iGU4__p!$?R$U!v~'!z4$!$R8$3Q7xf3!|$:Uf0Q7WQ2Lf:fDO4!{f-!$4|S!s+$;!s+%!#z{%!s4%O!s@/!s8'!$Qg,8NQ5JO3Q!#UR9Q8T!sF$!#To9U!sc%!#T\5V!s]/0Q8YQ!#T&-[!s^%1!#Sw1\!$SC&[TS9DQ8]O1!#Sl%9EQ9DQ7>O!#X>&8_!sR$S9F!{f&9FQ9DQ8a!sY'g02[m!#SaC!$_q&9G!t[&9E!wa$:!s+$0S9HQ8f!t#$gO1!%$n%67Q5ZQ68Q!%%q'1!+B41!s%+|!#QO/9IO1S9JO1S9K!%&J%9KO2O3S9LO2S9MO!%&J5!#>3+9N!vo&<S9O!%&J59!&wT$9O!$:y%9NO!%&J,6>!sG'!%&:$!s3$6Q6@Q!%&019LO3O3S9PQ!%&''!s9$!%&'&9PQ9N!%&'/!#SK~fC!#SK2B!#SK~!#SK-o!#SK<5!#SK~!#SKR!t`$!#SP1!#iL0!#SP%!#SK+l!#SK2!'-y&CfBO3S9!+08$9RO2Q8v!w:$MO6S9S!#P@<!s+$89Q4r!#MG$6T!#vm%!$}U38m!#NC/!#w94!#Q%&!#Ri+mO2O2S9!%$b9!uA%9Q!#OH,!#Sw$8tO4O4S9U!#|vB!#hS%9V!#RJ+!t?$W!t?9!#L@,!t>-!#Um&8l!#UM&S9XO4S9Y!#R/;2O!#R/+S9Z!tl9!#R24l!#R2-S9[!tS&S9\Q5uQ8o!#U\7!sm/9R!#R8,!#Ui$S9]!#R;+U!$Yh%T!#R;%4!%5'M!%Q\6!s%29J!#5k-^O!#`O29_!s95`!%5V%9`!#6/$aQ!%5Q16HO1S9b!%5A+!sl$!%^z8!tB$2O3Q9LO4S9c!$,R/!yE/9YQ!w]29\!vh&9NO2S9d!w5+!v^'S9ep!$0T-!#eV1EQ46O1S9fO1S9g!uV,hO2S9i!w;8O7Q!%5F-9aO2S9jO!%5F1CO2Q9j!%5F29a!%5F@!ur$O4O2S9kO!%5F,!s^$9kO3dQ!%5AR8CQ4~!yr%8;!~c%9!$a339T!~c&!zn%O4Q!$$a+!w-%V!~c3!#]|%!{}8!#io,DfCO3S9l!~l2:Q9X!we%m!$&RB!#4p$S9n!~l,3O2S9o!tK9!#It,!t>-!#5M&8p!#5?+S9p!~i<3!~i0q!ti:!~i4m!~i1r!~i+sQ6UQ8s!#bX5!vY<!#3a$9l!$&^1!#`$%9t!~~,VQ!zi%U!zi&5!$&b3=!#>e$f0O5!#>c%9SQ!|$'!{N:Q!%k{G!s55!%^b:EQ!%^R+S9u!#3T-v!#3e0!s$5S9w!#3w&w!#3w$xQ4`Q!%k{/4Q9@!sR%y!#3a,v!#3|/!#4?/u!sA,!%km/!uI'5=O1S9z!tT/{!%ko%9{!tT%|O4S9}!#4^%!vn'!$-m-9[Q9NO3S9!&6?=!%o^0!t?/!uy0:0O2S:1!sn4EQ!#4g,:2O2S:3!$7-1:4!#4xGxO2S:5!#4x19iO2Q:5!#4x3x!#4xA}!#4x&:6!#4x/xO1Q:6!s^$!$8I6!~n/9pQ!}129sQ9d!|V+!{j0!$3M$!{i=!$3M&9~!%\F%9iQ!%\b'9|O3O3!s?-^O3!$3c1:4Q5`Q9~Q9hQ:0Q:2!$3c%9|!#Vu%:0!%-r':2O2O9O4Q9~Q!$3s49r!y&$!$3s=!$Q-%!#3R,!sX,!#v#~!#v#%G!#IZ2F!#IZ~!#IZ,23!#IZ<9!#IZ~!#IZR=p+02<p+02;p+02:p!#v64!$4<$!#IZ'2!#_\21o!#;h%GfFO3S:7O3O2S:8O!#v#&!&c]$F!#u|IJQ5j!#=|%D!#u|15O2S:9!#9l=!tm$!#9Y+86Q8p!#;}$K!#;?85Y!#:u$::!sm31!#>TB:7!#>H1!$5Z&9nQ6T!~9$O!#ueD5x!tO&;!u],6O2S:!#<E9!#>S$=O!#ue724O2S:=!v?4!#Al$S:>Q8;Q8lO!$3n=26O!#ubS20!#>k/:?!wF'9dQ9VO4Q!$5Q5!sj-:8!#>S,!#C=&!#5d&YQ!%\t&:1Q!#8]2p!&P2$Op+028!#u~-i2V2K2pB112V!$488]p!#dA$!#4G1S:@!$0a$!%66%!#Yv:!s%~!s%N!#L^-!s$~!s$$S:A!#;D$1BQ:A!$5v%9NO2S:BO3S:CdS:DQ:C!#`y%:!$mD&!$6M-!yJ/!#j3-:!$=L$:Ff0O2S:G!$6E-1Q:A!$7A6!y|$:AO2S:H!$7A-:F!tG/f0!sJ&I!$7A0:Eg02\N!s-%^4Q:E!#l4+>!#l46>!#l4/:J!#l4;>!sW-!#l4->O!#l4>XO4Q:J!#l4%?!#l41?O!#l4'22!#l4022!#l444!#l4CfQ1yQ8WO2!%N#+!s4$!%N#$8X!sb'S:K!se'!%M|,8W!%M|2!%My/!se,!%My$!#mK8:Kf7!#zP2!s%2TQ6xQ8z!#ye3!s%190O1S:LO1S:MO1S:NO1S:OO1S:P!vU$!sd&|!s+$}!sm&:PO2O3S:Q!t'0:OO2S:R!s:1!{H$S!s:1MO2S:T!s:1LO2S:U!s:&91Q9!%$:$!s$+Q!#{I8Q!#{D43O2S:Vf7!s5&5O2S:WO4f!sR77O2f4!#pV,2!s>&6O2O4S:X!#p[D!#nt+!#{t^E!|$+Y!$r?+9AQ7o!#zv'S:Z!t8C!#{8]!tU%zO2S:[!$sJ'!s^?:[!s^-FO2S:\!#{C'S:]!v3gPO2S:^Q74Q!#~'-26!#~',S:_!t8aK!s+,98Q:\O3!%Tk&2!$~k$4Q:^!t;+`!t;gMQ:Y!t$%98!#vFi99!$pq+!$%6B!$$aH!w8,;!w3+!$$d&!s$'!#w%@!s+$Si2W4__x!#90$Wi2X4__x!%7W$Xi2Y4__x5!s4$Yi2Z4__x6!s4$Zi2[4__x7!s4$[Q!#588nQ1of!#Pc%!$%h&7!$xJ%!$%['f7O2S:aQ1nf7!&Vz$!s1$!'31$1!'YD&6!sM%b!xf$f!sA+f5f6O2f!%`j'!t<%!$&],7!#:t-c!sM%:cQ8XO!$&]:!s+;!$&u'!s+$!&WI$X!s+$Y!s+$Z!s+$[!$';&fTO2S:d!&m_2!#E_+DO2S:!+IM-p+02E!$'x2=Q2b!#K6$fp+02>fKfLfXfcfhfPftO>!x@$!#{B$T!#{&,!#{HFTi2\!$+6%!#|1$\!s+$!$+6&2O2S:g!#@#-:E!#?S%h!#?w$8bQ!$Lp$]p+02!$-g-:iQ:Af1O3S:j!#B2&iQ:AO3S:k!$I{~!$I{,K!#Rz2J!#Rz~!#Rz-7!#Rz<=!#Rz~!#RzRAp+02@p+02?!yr$p!#S+/!#ut,!#Rz+4!z^33!#Rz%KfJO3S:l!zj%m!#Rz'JO2!wA$!#RzHpQ86!#M?$!#OY&1nO2S:n!#S/19O2S:o!#N3=p!#P;&p!#S2'GQ::!#h10!se26!#jy$S:q!sp35O2S:rO2S:s!#P59!#S8$!#jZ2!$Kw3!#UP%S:tQ8DQ9n!#SIG8;!s[&u!uw,:O2S:v!t[9!#G{$A!#SI98!#RU2mQ5!$`6%:wQ8LQ:>O4S:x!#SI=:!#SIU4!#SI0y!#SI,:;O4Q8r!sj?:m!#SI+8:Q9V!#SI-]Q:1p+01\!#S0%<!$J0/!#Le'A!#Le6A!#Le0z!#Le;A!sW-!#Le-A!#Le?[O4Q:z!#Le%B!#Le1B!#Le,5!#Le15!#Le47!$9sa!#KGB!#JK'!#J@+|!s+$}Q:S!$FT'!#J5'!#J&/4!#J$R:Vf1Q:WO4f7Q!#I<F!$:qL4!x;+{!$:n+2!tB$A!$CF'!#CVB!#JSD!#IcD!#H2D!#GBD!#FOg:{!#FO=!$<s99!$<s$!#DzP!#Dr$!#Dj$!#Db$!#DZ$!#DR$!s+$U!zL=!$=S&:AO3Q:a!#Db%3Q1]f8!#Db3!#D/$f8f6!#D_&8!#D_17!sJ$2!%29$!s>$:bf8O2f>!#C|v!s+$!$?=%!#C{5!#Cn5!#CV&:!#CX-O?!#CV,!%kCT!$?f$V!s+$O!s2-!s8+012!$>2&:@!$>I$!#]k::G!$?f0!#]</:H!$?f-!#]%-:I!$?f0:EQ!#Ds,:h!s^%9GQ9HQ:jQ9DQ:kO!$=w,:p!$=w35O1!$=K%!#99+3S:|O2S:}O!$=P'=!&d8$:~Q1=Q7_Q:~Q!%PP&2=f0!#8L'!#:v%g02_NS;0Q1>Q1;g02`9S;1!s1&bS;2Q1>g02a@S;3f0O1O4O3S;4O2S;5Q2Oi2]2bsn101!$@f$21112]00!t'+b@S;!,'u$>fLO2O1S;7O2S;8!$?2';9!$?21!#;n$:}!{9$!sD%7`Q!%RM-!su%KO2S;:Q7bO3S;;O2Q7`Q1MQ!up-f0Q!tt$!tn6;8O3i2^1o!tT$^!tQ&;6Q;:O1S;!,kz$!ss$6UQ!t|,Q5EQ:~!#='%;<O2S;=O2Q!v^'Q!vY$Q!vT$Q;3Q;;!vP%g02cS!t%$O6!wU,<Q:y!wV,fC!,/>3Q:pO2!v$'6?!v7-6!#xI%:p!$Ao+:|O3S;>O3S;?g02e4!y\$9!s>$!z9%:~g02fU!tM+;?!#=I'7_Q;!#RN$]S;@O5S;AQ;=!%KH%:~Q!s5$Q:~!$BT~!$BT,L!#K|2K!#K|~!#K|-8!#K|<>!#K|~!#K|RBp!#L%4!#x/1!#L%$!#K|+5!#K|24Q1!,9j$;B!#Kp'!'MZ$KOMO6S;C!#H_<!s+$9VQ8:!#Ef%r!#Kc$!#H]+!#F@&:!&VZ%8KQ:;O4O4S;D!$792!#IK&!#K3+6O2O2S;E!#Gt9!u?%U!#K01qQ:x!t0%F!#JlB!#Mw$S;G!#J2+;O2S;H!t?9!#F&,!t>,!#N:':q!#Mo&S;IO4S;J!#JT;;!#JT,S;!#zN9!#JW45!#JW-!tP&S;LQ9dQ:t!#M{7!sj/;BO2S;!&s8&!#N3&S;N!#J]+^Q:3!#Je$!#J]$=!$5mD!$2544Q4g!#sR,;O!#se3;P!$5-%;!#kb$;Qg02h6g02hbQ5J!$4e5!sk$!sQ$R!$5S,E!$5S&;S!sQ,4f!sQ%Q:|O5S;T!$B6/!y%/;JQ!wA2;LQ;8!vi+!v7'S;U!v:%!wQ&!$4z09fO1S;V!uT+2S;W!va8O7S;X!$4%/;QO2S;YO!$4%0:3O2Q;Y!$4%2;Q!$4%@!u_$O4O2S;ZO!$4%,!s^$;Z!&<D$iNQ10!t_'!tl%!#99%rQ;>O3!#8X';@Q;7Q!$4W$1Xg02k2S;[Q1AO2Q4NQ!s1$g02k[g02lD!w@$<Q;Rf0!|}=!s+$9nQ8D!z>&k!#32$;!#XX1mQ;E!sH%:n!wR$O4S;\Q9!#X10!}i'!#32+7!|[%]!|O:w!}j/9WQ;I!t$%^!#3&B!#51$S;_!#3&+<O2S;`!t79!#3&$C!#3&/S;a!#5i+:u!#5[&S;bO4S;c!#3,;<!#3,/d!to9!#3,46!#3,5Q9dQ:w!#[85!#6Q7!#8j&5Q1!#]\$;e!sp,!#Xf&;f!#Vx%5p!&;A$!y`%3Q5^O3!|@%2O!sC$2>!&;{'0!$;A%;XO2S;gf0g02m4Q;gO1O;!#?;%;CQ!}%'!|Z:!$OiK!s;5EQ6I!#3:$h!#4F4i!s95j!#4Y&j!#4-$k!$OZ/!$BT-!sd$!$BT+!#4B-!t:$!sA&69Q1y!#I;&!%f9$;lO4S;m!#4XM!xl>5!&KY%S;n!wx'!#5'3S;oO4S;p!#5-8EQ!#4~0q!#4~9!#4{0kO2S;r!#4{1;WO2Q;r!#4{3k!#4{Am!#4{'s!#4{/kO1Q;s!$Ox>!~//;cQ!|D26!$O8&!#KV'M!#KV$tO2S;u!|1+!{B'!{@%!ux%^!ux&>!$K/5!$cH$:r!#HW+;lO3O3S;vQ;ng02nPS;w!tG$!+e:2Q:!vS$!&PU$;nQ6CQ:rQ69!sh$!#Ig%!xB&6!$L7';CQ!x+'!we:!|1C!s//!$L74!#=c,9IO1S;x!{z/y!|55!$I63S;{!|H'!$JU$;|!|H0!'8p-!sd$!$Xt,OQ44!#RG$!sF&y!|M1OQ;xO1S;}!|U&;}!t0%~O4S<0!%_k5!#EB7!#E,;]Q;!%$v$!--3'<!#f%$<!#E=6Q2OQ;o!#Av&!#>b5!vs'4!sr&3O1S<!'[i+2S<5!|oH|O2S<6!|o3qO2Q<6!|o4|!|oA!vD$!|o$<7!|o0|O1Q<7!$YiD!#=$7;]Q6V!#<M-!}A?!wB:!#:_%y!#Fa-<8Q!}R4S<9!}U'!v^%!}UE;M!}U-~!}U$<:Q<2Q!}P%<:!}P3;MO2Q!xj%Q<2Q6CQ;M!z-$~!}P$Q;B!sD%6O5!#V:$g02nnQ;7!#ZV/7{!ze&7!{o%<!&sU$1!$ps27z!tE'tO2S<<!sV$S<=O2S<>!#Vz-!vL+!sX,7O2!t,%2S<?O2Q6@g030LS<@Q;7!ul,<;O3S<AO3S<Bg0318!tz$9!s>$!$pj'<BQ<?!$pj~!$pj0M!#U<2L!#U<~!#U<-9!#U<<?!#U<~!#U<RCp!#UA4!$NJ69!#U<+6Q;!,gh'fLO2S<C!vx$MO6S<D!~$H!#5r;e!{[$S<E!#Gx8<FQ2OQ!}TDQ!$l4PE!#:52!s+&{!#9h,<G!#9{3<H!s95I!#:6%<I!}E%JQ6GQ<@!#Q+5!sd$!$_-8!t:$2O3Q<;O4S<!&zL0<F!#5O><8!vq&<>O2!#5+/S<L!va%M!vY%!#Bw4!#9-0N!#5N9!#9-/<JO2S<!&z92<5O2Q<!&z93<J!#9-A!&z9'<!&z9/!s^$<P!$kqV:>Q8L!#Jx%q!#Oy%`!#8r2;]!sH&r!vO$O4Q!$Qq1!#N]&!vR%p!#}s$O2S<Q!{/<9>!{/&R!{/0oQ;b!wL%S!#P%B!#R$$S<TQ!#P%'=O2S<U!tB9!#P%$D!#P%0<V!#R`+;G!#RR&S<W!$#[==!#O~-<X!tl9!#<E47!#<E2YQ6UQ:!$p'8!se/9>!s[+!#]y'<Z!#GH+`Q!zI%!+d|%2?!#<q8<@Q;tQ<AO3Q<>!$k\,<DQ!{X'!{9:!#33E!~v2!s;-6HO1S<[O1S<!'XE3S<]!s95^!#3#&^!#3#$_!#F7/!'-H-!sd$!#3#9\!#\u+4S<`!#3#;!xi&a!#dc5!xn2<=!#;l+O2S<a!wZ+!#e'&Q;dQ!#3J&b!#3J8!#3M$3!uf/cO2S<d!#3RG_O2S<e!#3R2NO2Q<e!#3R3_!#3RA`!#3R'f!#3R/_O1Q<f!#3R>!}Q5!|U/6V!#\%+Q!|,2<!%%?0!#Ax+!#Ov&N!&dg&{O2S<!%nJ$!|1'<ZO4S<h!{]-d!{]F6AQ<>Q;>O3S<iQ<a!#EE&i!#EE2<>!#A>-O2Q<aQ6CQ<>!#qw&Q6?!xs16!|R0!x`&!x9:!|R4!#<>-!|C2!s%=!'a}-!|H5j!s95k!|['k!|[%lg032X!#OP&!%%F,!sc$!|Z'3Q!}g%mQ4dQ4^Q!s/$!sg%nO2S<o!|]&!uj'!'/0$!z}6S<p!{$1lO2S<q!{$3dO2Q<q!{$4l!{$Bo!{$+r!{$0lO1Q<!#XD$T!z}T!~]<!%qY7!{P0!zZ-!$rx$!zY=:!#`>%<dQ5\Q<m!s2$!,2i$6Mg033DQ<cQ6LQ<mQ<n!$7N%6LO2O5O4Q!'2b$<DQ<p!$%f$fMQ1B!#JG~zfN!#JG1S<s!#Z\$!#JJ~!#JJ&:!#JJ<@!#JJ~!#JJRDp!#JO4>p!#JO5!#JJ+7Q9>O2Q2LO2f!,;'%!ze_7zf0!#6<%t!zoD!#7A=<t!#6z3!#6w+!~N%!{D7!$SL$R!$@:+C!$@:6C!$@:/<u!$@:;C!sW-!$@:-CO!$@:>]O4S<vQ<u!$@=%D!$@=1D!tE%w!$@@%!$?u$S<x!$@C+7!$@C49!'6s6<y!&KxK!$dU4!$?z&92O3Q9!$?UD7!%SB-S<z!$?P_:{!%^/9!$<t?M!$ai+:{!$?s%<1O2!$ZW+!$<MGQ!$;o,f1Q7qO!%{`&1Q1]f!#[<%3!$:Y4!%[N4?!$Nt%WfVO!&g'%vQ1BfVO2fNO!%Zt$!&`mZ!$=_$<CQ<E!$8p'!&OQ$!#6h~fO!}v&!+~G,S<|!#AQ%!#6k~!#6k%;!#6k<!,5g~!,5gR2Ep!#6p4!$UU+!#6p,!#6k+8!yU37!yU&OfN!yU%S<!&Me+NO2!y\$M!#SME:Q8G!#x9%!'_f%!#Q>+!#7Q&<Q!#JO%kQ:q!#SM$!%%Y0!#R%&!#SM+9!#K2$~!#8>7f!%%w+!#TA$<WO4!$T3D!#UE$S=0!#S>+>O2S=1!t38!#62%E!#S>/!#Uz5!#93/|!#Qh,!#V2'!#SV:>O!$T3T8!#SS0!tL1!+W?$:u!#VN$!tv?}!tv-!#O+&!#;,&a!#;,%`!#;,%@!#;,4g034`fN!%ra$V!'@C1<s!#;9$<s!'@C%!#3V%7zQ1]Q<s!#B-+bO1S=2!+l=$3!sq8|!sq&|!sq8|!sq%!si+!#4M~zfP!#4M$=!$dT-=4fO!#4M~!#4M-<!#4M<B!#4M~!#4MRFp!#4R4!$c%1!#4R$!#4M+9!#4M28Q2SO3O2S=5!#4D'OO2S=6O2fO!#4GG;Q8K!#4G%o!#4G$!~G,!{z'<!%N'&q!|D$O4Q:!sl1!#32&!#4G+:!}d/!|d1=6!#4E/!#59&;_!~j,!#4SDG!~6-!vS$!t<;!#4M$F!#4M0!#6z4!to04!~U-!#72'!#4M:?!#4MU9!#4M==!}x%;G!#du4!tv35!sh,!#I-'!#4M&b!#4M%a!#4M%A!#4M-f0!#3H1!}q%Q!#O&2=7!#3_$=7!#3_6!s[%R!s[2!#3s26Yp+02Ip+02Hp+02Gp!{c:!$Fm6!{m/!{\+;!#='%S!';m,3S=8fR!|9,<!|93!s[+fR!#=`%=9!|B+RO2S=:O2!uI&S!#4q%!-|Z+2!s},yO2S=!$kb$p!%dD0!w]';O2p!&Nz8!&8~/!|:+<!'-D$!,c?&=9!s6%!'`<I2Lp+0!{L%JfQp!'4k/cf1f0!#M0%!v61=!#kG$==O2!$Xa%1]Q=:!uU&!%qT&1!'Eu+2=f0!vN+S!xz%!s>%!w03!wp&!/9@%!we&!{T$!$X{%Q!'RT32<Q!'$+%R!wU&O1S=?!$0F&=?O2S=@!sR+2!%2K%=AO2S=B!#J<&Q=@Q=<!'$2L=@Q=@!v<&=@O2Q=BQ=<!'Pm_7!{0$!$?,$!t$%!xO&Q=AQ1y!'%GQ90Q1y!x,'yO2O<OB!'$3,2I!#SC6I!#SC/=C!#SC;I!sW-!#SC-I!#SC?cO4Q=C!#S@%J!#S@1J!sa$!&xS'TO2S=!#Sd-Q=DO!$ly+>!$ly1>!#S\4@!&xS^!&#n4!#Rs-!#R#?JQ!%/L-!#R0+oO3O3Q:{!$k4%!'$3H!#R34!{_%f0Q9<O2f1O2Q!'$3+!#R$'!{u+]O2!$IF$G!$c~%Bi2_!%$^$2!'#n$_i2`!%$o%!tT%`i2a!s7&7!s7$a!s='b!s=&!'^4$b!se'c!sv&!'%G$c!s+$!'$l8!}>1!'$w$=8!#k^$!'$]+!~8-=>O2Q=:O2Q==O3eQ=9fJO6Oei2d3A1!%04$di2e2S!$j^$e!%|A$!%|?'1012!s/$00i2f1!u@%fQ<Rf0O6!s3$OQ<<g036AfMQ!#Zw2<wQ<xQ!#Z#M!'-Y=!%:JPw!#X{C!&6/'1s!&6/,S=E!#Ye'=E!'#@GtQ1VQ7xQ1qf1!ss%!%BW-Lf0fWfPO!'#8X!%/L+6O4OBOBO!sh%M!s2/!s+$!$kUA!'Ke9!sJ%P!sr2!&,1A!'LY:!sr'i2g3ZL!|'%gi2h3ZL!sH%hi2i3RD!s3%ii2j3BR!s3%j!'M/m!-UH<Q7ZO2S=F!'M&&!+9q~!+9q~!+9q=7Z!#B=$GO!+mF8=FO3S=H!#=p$H!+mF0\Q5{!t:1!'#01eQ5op!'yXK~!'y[%!&~,$!#B>&G!+lM$5!$Hz'!ts$7ZO!'J,%!'z%<!&~e$H!&~e%!+4b7!'OAAi2k2d!sD%ki2l2b!s2%l!#5J$i2m1l!$o1$m!{C%2112R12mfzfXfTfHfDO5Q5V!zdhY!,&3?UO2S=I!zf'`!zf~!zfT!+$36!,4J6Z!zf,W!zf3!yM%!#Eo$!ze9IO3S=J!ze%JOMf0O7f0i2n2HP!wz$ni2o3ms'!s3$oO:i2p4ST!'rT%pi2q3LO!s3%qi2r3_H!#C`$ri2s5L_stk!s5$s!#;4'1!#;42!sF$Oi2t2_H!s2$t!sR?2!sR$u3SPB!sS$ui2v3_H!#<N$v!#<B<!t4'w2L!#6[$w!t`C!s+$1!sLH2!uTEx4DPO!%&0$x!sTEy3_H!%H5$y!sS'1!tO?3!tuH4!tGEz3_H!}z%z!sSE{3_H!~U%{!sSE|3_H!#30$|!sSE}3_H!#39$}!sSE~3ENV!s3$~!vKHr!vKH!zDE304ROOMpB0130i313FR!s3%!u0%5i322H!zd$32i332HK!s2$3i342fc!s2$4i351F!s1$5i362t!{-$36i372t!xo$37i382t!wZ$38i392t!w9$39i3:4s11v!s4$:i3;4s10!s4%;i3<3s5!s3%<i3=3s4!s3%=i3>2a7!s2$>i3?2a!t@%?i3@2a!t@%@i3A2a!t@%Ai3B2a!t@%Bi3C2a!x2$3Ci3D2a!u_$3Di3E2a!vZ$3Ei3F2t!sJ%Fi3G2t!sJ%Gi3H2t!sJ%Hi3I2ra!s2$Ii3J2d'!s2$!&pl$<i3K2dp!s8$Ki3L4file!s4$!#K$$8i3M4rsa!uF%Mi3N2t!sT%Ni3O2g!s2%Oi3P3sp!t?%Pi3Q2lo!s2$!'Rz$!t9%9i3R3m!xd%3Ri3S4s0st!s4$Si3T1!wj%Ti3U1k!s1$Ug037b!#8o?!#9{6!#9,~!#9,0!#Rq'Fei3V6GZPUTS!u1$Vi3W4ZRI!zB%Wi3X4ZRD!s4%Xo").
Qed.

End Case.
