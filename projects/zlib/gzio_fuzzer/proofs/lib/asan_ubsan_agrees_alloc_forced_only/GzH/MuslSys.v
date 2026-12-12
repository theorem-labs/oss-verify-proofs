(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: proves that an open's path ends below TASK_SIZE, which the open node now asks. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/P/Drv_sys.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and addresses changed; 376 of its 638 lines of code are new or changed and 44 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/plain_halts_any_exit/GzH/MuslSys.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
(* reloc-zl14g5 7e089ef508ad0dae783caa01c0861fd8 *)
                                                  


From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ITree Nodes SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Import Src_zlib_gzio_fuzzer_repro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioNodes.
Import ITree.Exc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MuslSys () := KReplay.lz_vm "#%CJI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00I!uQ=Z00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib5Frame3stk!t$tImage5psegsC!x@@;bv_unsigned!tTs4Step8rw_cellsC56Stdlib6ZArith6BinInt1Z3add!yj>Z03K!x#;4list02I!v]sCells4cell00K!t'~2!uPB1!wYs3Mem7mem_inv!{u25Logic2eq00!yIA7Z_to_bvC!sf78eq_ind_r!t+83and00!xx<2le!xw@2!s`>t!yv=pow!sC=sub!v#9or!~PvITree4impl!zrtNodes4node!u-v!t'$7at_nodeI:!v4w3Exc3exc00!v9s6Decode4sret!xB{5enodeK!xC~4C!v5y9dec_close!v8{post!t&pGzH7MuslSys:!u0$_!t1tLib6MState2MS!#>7ymkRK!#?yB2!tJo6Common8PropExec7seg_rom!uVy:munch_refl!#BX;4prod!#E%-!sF81!toy5!to$!uszwmono!us$!u3z!t/$!}iy:impl_enode!u3y9stk_carve!xh<3nat!#AV=!sE$1C4!#=m%9micromega;ZifyClasses;rew_iff_rev!#>@;6of_nat!sqB5mkrel!#A%8!t0%flK!#B/:!tvC6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!u@EappI!vw@!#C%<>pow_pos_nonneg!#C5?1!#B774True!t0>:pow!t+&I!u@5:ZM!uK,!s_$!zS$!#Ny-!#Gp70K!sr56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!vz8!st13Op2!wg8!sp24!sIE1K!v=A1!v|<8B!uJ&C!zQ@CZ!sT$Checker_sou!wY?bool!#;B>!sF$1!t@A=!t@0C!zI<4f!y45!#4O&x!#RC~l05!#9:r4Exec3evtI!#[h9?!s<2>Riscv!sE+=machine_state!#OL{resp!#CfC1!tKznret!{wE3!}4I!tst8StepFast;sf_evt_stepK!#bYC1!#W?@D!#W?%_obligation_1K!#a|?5Instr5instr08!sRHaluop0!s~B!#b|&4tree02!sSO1C!{<Y:fetch_word!#3YA2!t0Z8is_ecallI!vrM0!#fDA!#Q:$C:d!s-$_any!z&|8sf_congTK!uuY>!#3=&result!wo=!uQ%3Sem5alu64!#i?H4sext!#OT~8alu_addi!{yN7!sRHmsize04!ymZ<write_to_me!#QAs3Mem2wa!s}w3le8!zk|@sf_install_store!#5Q@6bv_add!wHK6BvBase=Z_to_le_bytesI!{5D4core00K!sOJ1!v<~f!v4%8_direct!#NW+5Lists7ListDef6firstn!sE;5skipn!#@-sStepA!#o^&_cb_split!v+|=sf_addr_zto!#k]=trans!#3g~9b_add!#4ur!vp+D!#tV&_!#=~&!{X$!ud67f_equa!#T]86eq_sym!#Q6;9add_assoc!ww|6!ww$!|,}7sf!#\hxCells;!{7'_ok!t0y8!|A{!y^$7zhandle!t'x5zsize!v5y:!#3V$!t/w!u2$>!#4a'boun!#~Ms3Tac5dfac!~}z!#zu%!#8g$_cbytes!#R6~1K!#]u<1!#9J~ls!uZ&!}6{5c!{'}6!w_%!{#~lls_writ!u7z8cell_up!$/Ux4ztgtC!#V4;length!}PwA!yi%lb_of!~^}!t4&u!t4-!#W$4!#h|-7!#l1%!sMB9and_morph!#k1Beq!su$!#><14Znat5Nat2Z9i!#iS+!#aD:!#d;'6!vCw4zsep!t#w@!|-+frame_s!t3w:zsep!#4O$!v_F5!sJF3!#c>75False!$<Dz6insi!#uUt!xM%in!w@t9StoreFast=!#|e$!#S[$n!xPyin!#9y%!wCy;!#|'$!#7kw!vG,;stk!vE'!#XaM3!t`s!#I,':sf!#Nc$MR!t2|!#^C&!#KC~f_btg!#]a~c6v_addi!#Xb@9bv_!$Eo%!#Y2Dn!sKFnot!#a%D2w1!$I|=N!$ASB5bv_eq!wcs!$49%6ret_pc!#Ru;ind!{oN4!#SI;7add_0_r!vLG!#7fs7SysStep9evt!#h}$!#Hv73an!$2wu!w/&5MSsvc!#pkH5!#q]D7!#ghItget!#e[Y>ms_svc_pending!x$E7reg_!t>]7ms_reg!#;Ns!$A$%areg!xJt!#nj$>dec_plain_Some!$J8<eqb!uTy6efferr!vYzeff!#~Ms!$Gh/1!{4I9bvmap_s!yyM5!}2$9errno_r!s^M3Run<apply!#>M$s!s_O;!s_%zeros!t?Vunmaps!#45y;lit_add_!#_1q!$D63!#<}$w!#:y@8bv_swrap!#v6H32!sNFlow3!$Fa~c7w!uQ%!#;^M;!w1~c7v_sltiu!#3}<b2z!sC=ltb!$@W<modulo!$Z[Abv_!x2$!zpyA!#lR'lit!t7x7ZBridge;!vg&_b2z!$'~M5!xK~c9alu!xM&!t4~5!#Fm$!xu;4la!#D5I!v0%:!{U~c7alu_a!#EmO:!$2CA!$i#,_in_rang!#|KA:bv_!|&$us!#F'z=stk_lo!#\g%!|kz<!|k/!xn=of_NK!$>s?!$G`/!$B`D5Psatz06!sOK2!tLN!#k/t!z5$evt_cu!$\d{;sysret_!$]p~!t2'spec!zu{:!t2&val!t1{<!t1&err!$WUuFrame=disjoint_f!$]cu!#a%$di!#eCwD!#fP'transport!#fTt!#_{%!#b6$!$+ts!t0,<!#c@%eaken!#WK73not!#3LJ!$O6>3Pol!$QcG7!sJF!$b<y7out!#hQv!#iV%sub_fp!yAz!#f>$!yA%!#9^:8eqb_spec!$R?;7reflec!$q&u!#QF%8!#P9$of!t-z<!t-'_lit!#@QM!#s\s!#es'?!$>U,load!#A/Dextract!$`7=N!$K9L!$>v%@!$>q&_to_word!uf~f!u^$!$=~'!t7r4Step@!$9F&lit_self!|dzstk_relea!$vit4Exec8evt_done!$hW9x01!~+A!$9&v!|Y&B!|Y+!#Z}+!#hM;eqb_n!#jdq!#B8,@eintr_mask!#?}x!#A2&;sextw!t2~tep>!#\v$mem_n!xi$!#_RN=SyscallEffect01I!sdP7MemCopy0!#lr{:nret_!#kS$!zVy!#cY$!%2w<6eqb!#r/u!#Wl&Binr64_!#O?/!t9z6zr!#PF?8land_0_r".

Local Definition zidle (P : Prop) : Prop := P.
Local Ltac zidle1 H := let T := type of H in change (zidle T) in H.
Local Ltac zidle_nsp H A sp := lazymatch A with context [bv_unsigned sp] => fail | _ => zidle1 H end.
Local Ltac zidle_begin sp n MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl [(bv_unsigned sp - n, bv_unsigned sp)]%Z m) as MUz; pose proof (wmono_refl segs m) as WMz;
    repeat match goal with
    | H : rw_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : ro_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u32arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u64arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : bytes_at segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8ro segs m ?A _ |- _ => zidle_nsp H A sp
    end
  end.
Local Ltac zidle_end MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch type of MUz with munch _ ?m _ =>
      try unfold zidle in *; transport_after_call segs m mm MUz WMz; clear MUz WMz end end.

Local Ltac zidle_end_m m :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch goal with MU : munch _ m mm, WM : wmono _ m mm |- _ =>
      unfold zidle in *; transport_after_call psegs m mm MU WM end end.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

Module DJ.
  Import Ltac2.
  Ltac2 prune_reld () : unit :=
    let bad := SF2.bad_heads () in
    let gv := SF2.vars_of [] (Control.goal ()) in
    SF2.prune_with (fun ty => if SF2.plain_arith false ty then SF2.clean bad ty else SF2.meets (SF2.vars_of [] ty) gv).
  Ltac2 prune_reld1 () : unit := Control.enter prune_reld.
End DJ.
Local Ltac dj_prune := ltac2:(DJ.prune_reld1 ()).
Local Ltac dj_one := first [ Zify.zify; xlia zchecker | sf_unhide; dj_prune; Zify.zify; xlia zchecker | tlia ].
Local Ltac tslia ::= first [ exact I | repeat lazymatch goal with |- _ /\ _ => split end; first [ exact I | dj_one ] ].
Open Scope Z_scope.
Open Scope bv_scope.
Abbreviation rsegs := psegs.

Definition sysret_entry := 0x247d8%Z.
Definition read_entry := 0x2c4f4%Z.
Definition close_entry := 0x2c494%Z.
Definition open_entry := 0x246f4%Z.

Definition sysret_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r errv : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (sysret_val r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom rsegs)
    /\ munch [(bv_unsigned sp - 16, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m m'
    /\ wmono rsegs m m' /\ mem_inv rsegs m'
    /\ stk rsegs m' lo (bv_unsigned sp)
    /\ rw_cells rsegs m' (errno_addr tp) [C4 (sysret_errno r errv)].

Lemma sysret_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (errv : word) (lo : Z),
  stk rsegs m lo (bv_unsigned sp) ->
  rw_cells rsegs m (errno_addr tp) [C4 errv] ->
  mem_inv rsegs m ->
  (lo <= bv_unsigned sp - 16)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  evt rsegs (sysret_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 errv F fc lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 0x247d8) fc None m (seg_rom rsegs)).
Proof.
  intros until lo. intros ST ERR MI LO SEP TP.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl rsegs m) as WM.
  do 3 step. if_cases Hc; zify_cond Hc.
  -
    step. unfold sysret_post, sysret_val, sysret_errno. rewrite (errno_of_small a0) by lia. finish.
  - carve_frame 16%nat ST.
    do 14 step.
    pose proof (bv_unsigned_in_range 64 a0) as Ra0. unfold bv_modulus in Ra0.
    rewrite negw_errno in ERR by lia.
    unfold sysret_post, sysret_val, sysret_errno. rewrite (errno_of_big a0) by lia.
    release_frame FR ST (bv_unsigned sp).
    finish.
Qed.

Definition read_ret (a : read_ans) : word :=
  match a with RdErr _ => Z_to_bv 64 (-1) | RdData bs => Z_to_bv 64 (Z.of_nat (length bs)) end.

Definition read_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (B : Z) (n : nat) (junk : list byte) (errv : word) (lo : Z) (m : word -> option byte)
    (a : read_ans) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (read_ret a) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom rsegs)
    /\ munch [(bv_unsigned sp - 16, bv_unsigned sp); (B, B + Z.of_nat n); (errno_addr tp, errno_addr tp + 4)]%Z m m'
    /\ wmono rsegs m m' /\ mem_inv rsegs m'
    /\ stk rsegs m' lo (bv_unsigned sp)
    /\ match a with
       | RdErr e => rw_cells rsegs m' B [CB n junk]
                    /\ rw_cells rsegs m' (errno_addr tp) [C4 (Z_to_bv 64 e)] /\ (1 <= e <= 4095)%Z
       | RdData bs => rw_cells rsegs m' B [CB (length bs) bs; CB (n - length bs) (skipn (length bs) junk)]
                      /\ rw_cells rsegs m' (errno_addr tp) [C4 errv] /\ (length bs <= n)%nat
       end.

Lemma read_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (fd count : Z) (junk : list byte) (errv : word) (lo : Z),
  stk rsegs m lo (bv_unsigned sp) ->
  rw_cells rsegs m (bv_unsigned a1) [CB (Z.to_nat count) junk] ->
  rw_cells rsegs m (errno_addr tp) [C4 errv] ->
  mem_inv rsegs m ->
  a0 = Z_to_bv 64 fd -> a2 = Z_to_bv 64 count ->
  (3 <= fd < 2^32)%Z -> (0 < count <= 16777216)%Z ->
  (bv_unsigned a1 + count <= 2^63 - 1)%Z ->
  (lo <= bv_unsigned sp - 16)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (bv_unsigned a1 + count <= bv_unsigned sp - 16 \/ bv_unsigned sp <= bv_unsigned a1)%Z ->
  (bv_unsigned a1 + count <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned a1)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  impl rsegs (at_node rsegs) (enode (NRead fd (bv_unsigned a1) count) (dec_read (bv_unsigned a1) count))
       (epost (read_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (bv_unsigned a1) (Z.to_nat count) junk errv lo m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 0x2c4f4) fc None m (seg_rom rsegs)).
Proof.
  intros until lo. intros ST DST ERR MI -> -> FD CNT TSM LO SEP1 SEP2 SEP3 TP.

  pose proof (rw_cells_below _ _ _ _ MI DST ltac:(cbn; lia)) as TOP47.
  cbn [cells_size csize] in TOP47. unfold UTOP in TOP47. rewrite Nat.add_0_r, Z2Nat.id in TOP47 by lia.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (bv_unsigned a1, bv_unsigned a1 + Z.of_nat (Z.to_nat count));
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl rsegs m) as WM.
  apply impl_enode.
  carve_frame 16%nat ST.
  do 18 step.
  step_ecall.
  split. { at_node_solve. }
  intros rsp ans Hdec. apply dec_read_Some in Hdec; [|lia].
  destruct ans as [e|bs].
  - destruct Hdec as [-> He]. unfold efferr, eff0. sys_nret.
    do 3 step. release_frame FR ST (bv_unsigned sp).
    step. call sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ].
    unfold read_post, sysret_val, sysret_errno in *. rewrite errno_of_errno_ret in * by lia.
    finish; lia.
  - destruct Hdec as [-> Hlen]. sys_nret.
    do 3 step. release_frame FR ST (bv_unsigned sp).
    step. call sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ].
    unfold read_post, sysret_val, sysret_errno in *. rewrite errno_of_lit in * by lia.
    finish; lia.
Qed.

Lemma eintr_mask_errno : forall e, (1 <= e <= 4095)%Z ->
  Z_to_bv 64 (Z.land ((Z.b2z ((bv_unsigned (errno_ret e) + 4) mod 18446744073709551616 <? 1) + -1) mod 18446744073709551616)
                     (bv_unsigned (errno_ret e)))
  = if (e =? 4)%Z then Z_to_bv 64 0 else errno_ret e.
Proof.
  intros e He. rewrite unsigned_errno_ret by lia.
  destruct (Z.eqb_spec e 4) as [->|Hne].
  - replace ((2 ^ 64 - 4 + 4) mod 18446744073709551616)%Z with 0%Z by reflexivity.
    cbn. reflexivity.
  - assert (Hnz : ((2 ^ 64 - e + 4) mod 18446744073709551616 <? 1)%Z = false).
    { apply Z.ltb_ge. destruct (Z.ltb_spec0 e 4).
      - replace (2 ^ 64 - e + 4)%Z with ((4 - e) + 1 * 18446744073709551616)%Z by lia.
        rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. lia.
      - rewrite Z.mod_small by lia. lia. }
    rewrite Hnz. cbn [Z.b2z]. change ((0 + -1) mod 18446744073709551616)%Z with (Z.ones 64).
    rewrite Z.land_comm, Z.land_ones by lia. change (2^64)%Z with 18446744073709551616%Z.
    rewrite Z.mod_small by lia. unfold errno_ret. rewrite <- (Z_to_bv_minus_mod (18446744073709551616 - e)). f_equal. lia.
Qed.

Definition close_ret (a : sret) : word :=
  match a with
  | SVal _ => Z_to_bv 64 0
  | SErr e => if (e =? EINTR)%Z then Z_to_bv 64 0 else Z_to_bv 64 (-1)
  end.
Definition close_errno (a : sret) (errv : word) : word :=
  match a with
  | SVal _ => errv
  | SErr e => if (e =? EINTR)%Z then errv else Z_to_bv 64 e
  end.

Definition close_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (errv : word) (lo : Z) (m : word -> option byte) (a : sret) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (close_ret a) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom rsegs)
    /\ munch [(bv_unsigned sp - 32, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m m'
    /\ wmono rsegs m m' /\ mem_inv rsegs m'
    /\ stk rsegs m' lo (bv_unsigned sp)
    /\ rw_cells rsegs m' (errno_addr tp) [C4 (close_errno a errv)].

Lemma close_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (fd : Z) (errv : word) (lo : Z),
  stk rsegs m lo (bv_unsigned sp) ->
  rw_cells rsegs m (errno_addr tp) [C4 errv] ->
  mem_inv rsegs m ->
  a0 = Z_to_bv 64 fd -> (3 <= fd < 2^32)%Z ->
  (lo <= bv_unsigned sp - 32)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 32 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  impl rsegs (at_node rsegs) (enode (NClose fd) dec_close)
       (epost (close_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 0x2c494) fc None m (seg_rom rsegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_MuslSys ()) [] "#;'Ap%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%|g002;Q!tt$2gS1;!tk$!tc&<O1S1=Q1:O2Q10Q11Q!tg%>O1S1?!sc%3LS1@!sD'5!s^%AO1pB1!u|$Bg003nS1C!t<$Cg004LS1Dg005fS1Ef3f0g007BS1FQ19fSO2O4g007lS1GQ1Ef4g009JS1HQ!sG%RO2S1Ig009gS1J!vk';!s/'!u$$KO1S1L!tY%MO1S1NO1S1OO2g00:ES1Pg00:eS1Qg00<BS1Rf2O1g00=_S1SQ1QO1O3!tT$>?S1TQ1Ef5O2S1Ug00?[S1VQ1:fNg00@5S1WQ19f5O2O3g00@[S1X!u_$!s=$6O2S1Y!vE%A9S1Zg00ATS1[g00B0S1\!u/$!w2&]f7!to$BNS1^f7g00BjS1_Q1\!wX/`!s6$!wK$aO2S1bO2O2Q1[f6g00CGS1c!vF&YO2S1dQ!sL%e!t$$CdS1fQ1[Q1HQ!vn+XO2S1gQ1OO2S1h!t+$!zI$iO2Q!ss+ZO2S1j!ss$!t<$Q1jQ1h!s3+\Q!w$%kQ1d!t8$D>g00EYS1lQ1Eg00G6S1mQ1E!w+$HTg00J4S1n!s5$KRQ1lQ1ng00LnS1of;!s=$NKS1p!wK$O!sD&QHS1qf]f\f[fZfVfUfLfKfJfIfHfGfFfEfDfCf>f=f:f9f<OE!tY$RkS1rg00TES1s!sd+YfXfW!sj$4fSfRfQfPfOfNfM!sz8BfAf@f?OOf>!xH%!w['!z8+;!zG4;!~I-;!zV&tO1!x4%u!s/'vO1S1wO1S1x!s7%y!s@%!s$$2S1zf=g00U_S1{Q1:O1S1|f<g00VAS1}!vo$O7O7!|z%!s+5i202a0pB0120Q1Z!wr$]f6O2Q1^f6Q!yS,5!xY$g!xO+!y<4WO2S1~!y<%20Q!y4%e!xm&dQ20!xz+kQ1g!w?$WeQ!|w$YFS21Q1CQ1CO2S22g00YfS23!s9%!yz,[O2S24!tQ$Q24O4Q1PQ22Q!sO,HQ1d!tP&5Q1HQ25!tV$O4Q1SQ22O1S26O3O3S27f;!tQ$ZFS28Q27f;f;!}V$[bQ1Ef<!sC$]CS29!s5$f<!sC$^_!zG$EQ!zi&Q1nQ1of<O1Q1pQ1qf^!yU&WfV!y?8?f>f;f:f=OEQ1rQ1s!sX+!z/+!~w&<O2fT!z7KOOf?Q1zf>Q1|f=Q!xf+g00`@Q1Ef=f:!vb&]O2S2:g00a`S2;Q!s%Og00b?S2<!zE$2=!s,%>!zJ'S2?!zW-!s9&@f9g00b^S2AQ1[f:Q1cQ!tL$cIS2BQ2@O1S2!xc$D!y}%!sH&!|L$6O1S2EO2S2F!wU$ciS2G!xY'[Q1Cf0i211x!z|$1!s9%!#96$dNS2HQ1[f1f0O2O1i221y!sM$2!sS%S2If:f:g00dlS2JQ1Cf:O2Q2DQ2Fg00eFS2K!t8'!s%/c!tD$!t?'!s19c!sS&!s}$g00elS2L!ti+fOS2MQ1c!ti&4O2i231m!sc$3i241n!s1$4Q2:!s%$J!sq$!tk$CQ2Eg00g3S2Ng00gXS2O!tj,2BQ2B!tb:2O!so'Bf0O1O!u|+PQ2@Q2E!sD'!w3$QO<S2ROBO<g00h7S2SQ1`!#8t$2TQ1^g00h_S2UQ1`O2S2VQ1[Q2U!}L%1^!s1$bO2!#3k-S2W!sK'!sY$Xg00i=S2Yg00iYS2Z!t/%f1O3pB0000i252Ha!ts$5S2[Q2XQ2Y!si'!t'/!sF$\!u{'Sg00j=S2]O1g00jiS2^Q!s3&kIS2_!wH%kgS2`Q1Cf2O2S2af1g00lES2bQ1CO1O4S2cg00lcS2d!s8$g00mAS2eg00meS2f!s;'nPS2gg00noS2hQ2hg00oOS2ig00ooS2jQ!sQ&Q2gQ!sG$Q2ig010SS2k!tX$11>S2l!u0$3O2S2mg011aS2ng012HS2o!wZ$!sG%!#=u%2S2pg012kS2q!s>$!w\$rO3S2sO4g013NS2tO7S2uQ1{Q2hO1Q!tX9Q!tS$Q2mQ2nQ!t9&pQ!s|%!xv%vO3O4Q2tO7O8g013n!sm,iO2S2wg014Pf0f2Q2Jg015BS2xg015bS2yO2S2zQ1VQ!s9$6Bf0f2O2Q2yO3dg016n!t6$Uf1O3O4S2{i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!y9$9i2:4__x!{<%:!x|'[f0!|v$!vC&|O2S2}!~s$Q1cf2!u\&~!yd09!s+$:f0!#6+%`O2S30f=f7O3i2;7__arith!tS$;i2<7__sat12!s7$<i2=!s7&3!s7$=O4O7Q1ZQ1D!#7'&2D!wm$7MS31Q2^Q1AO1S32Q32Q!#FK$>!#;5+^O2S33Q2CO2S34Q1PQ1Qg017gS35Q2@f0O2Q!#Ec'S36O4i2>4junk!v#$>!#<_$!tL'>f;Q34O4Q31Q!t?/?!t?,_O2!t<$Q36O4!sj'g019DS37Q1Eg01:]S38!s{$mQ1EQ1of?O1f0O3g01;dS39Q1nQ1VQ1@Q1nO1Q1pf1O1g01=?S3:Q1nf0O2O3S3;Q!sy$Q1qfdfcfbfaf]f\!#;77EfDfAf@fCf1OFg01=aS3<f3!}v$3=O3!#@X&?1a!x,$?i2@3rsp!s3$@O2i2A3ms!yB%A!#<e%`f_!#<i0!#<e%>O2fVfU!#<iHOOfAQ1zf@Q1|f?!#<e+O3f0!w<&@f=Q1cQ30!vw$!wD5B!wD,b!wD7!sV3!#AD,cO2S3>!sY3!vu&!wk2C!wk%Q!wf%!wC/hfgfffefaf`!#Fm%!uq1IfH!ue$Gf1OFQ!w5,!w0%!w%'!vz0!x>'!w&+!vz&BO2!#G~/!w&@OOfEQ1zfDQ1|fC!vz2!v,+E!v,,e!v]/Q2TQ2WQ2[Q!#8l%SQ2]O!}$$!s-%`Q1Cf1O2S3?Q!#86%!#6#?g01?<S3@!#62&!#6|$J!#@3$3AO2S3BO3S3!sO$_S3D!#6R&mQ2vO3S3E!#6J%Q2wQ2{!#5=$!#51$!#5$$!#4x$!s|$V!s+$Hf0Q!t#%FQ1cf0!#4^$3G!wG$129!#4R'iO2S3HO1!#4C$!#48$!#4,$!sq+!sP&fO2S3I!s|$!zS$I!sz&JO3Q1X!sQ$!vl'gO2S3K!sF&!#@L$!w7$Hf0!#47$Q!#42$3!#42-O4i2B1z!uA$Bf1Q1HQ3K!u;&Mf0O6!sk&GQ3M!sl02!sl1!t[3hO2S3N!t[$!s>$!|h$IfFf0!{\&Bf7!t;$N!t;&Of1O6!sN&HfEQ3OO4g01@FS3P!|+6I!|+<nfmflfk!|2$!#P#4T!zw$KfJfM!|+FS3QQ1sfjfi!}'+!|8$!|+&HO2S3R!#4G4!|;;OOfKQ1zfJQ1|fI!|/'g01AkS3SQ1>Q!#V;%!#P~:2!s%7!s>>!s%5!#Vo$3TO1S3UO1S3VO1S3W!s<%X!#I|'3Y!#J1,3Z!#JD33[!s95\g01BNS3]Q1>Q3\!#9&$^g01CAS3_g01CmS3`Q3SQ1=Q1`Q3]!s/$\Q!ss$2O3!sA7Z!sA-1!uP-!u>&aO1S3bO1S3c!sU$YO1S3dQ3]Q3cQ3d!tR%eO4S3fQ1iQ1rg01DYS3gQ1:Q!s+@g01EF!#TL$3hQ3:Q1:fLO2Q3hO4!s5&\O2S3i!s8/dO2S3j!sm'!s]'T!s]&S3k!sP+!|-$l!tE1!sV'X!sV+m!s8&`O2S3n!sN3P!sN&O4S3o!t$+jO2S3p!uM7!s^'Z!t-+q!s8&bO2S3r!sN3R!sN+s!t++fO2S3t!s~9V!v=1^O2S3u!sK3N!u'-vO4O4Q1|!wP=!s\'[!t%1cO2S3w!sK3S!t%+!s7&gO2S3x!sx9W!sx1_O2S3y!sK3O!sx+O4S3z!s<%!#[s&HQ3H!#4k%{O2S3|O2!u9?Y!vl+}!sn&3R!sX,!sL'Q!sL+~!tj+eO2S40!s|9U!sV'41!s8&]O2S4!s~4M!sN+3!uE%O4S44fK!#^83!|m%yO1S45!~<+2S46!#4d1O7Q2JQ1@Q1?O1S47!t6$?Q3^O2S48O2Q1VQ47g01F3S49Q1EQ1zO2Q48O3dQ2J!#K'$G5S4:O2S4;!#K>'GUS4<Q3^O1Q4:!sR&1@Q21g01HUS4=!#\`$4>O1S4?Q3:Q4>Q23Q!s?$Q!~E$O4O2S4@!tR&?g01IAS4A!s{&@!#L=$J2S4BQ!#jJ%1KTS4CQ38Q1r!zK=!s+$43Q4!yP&40Q41!wl+iO2S4D!sR'!xR&faO2S4EQ3~!zU-kO2S4FQ3zO4S4G!{fC!#3g$S4HQ3jQ!#3H$lQ3oO4S4I!sw&0O2S4J!s`1q!zk/fIO2O2Q!}~%tQ3vO4S4KO4O4fLQ46fKQ1|fJ!#C8,2i2C1tpB012Cg01L\S4LQ3`fig01MDS4MQ3cQ19Q3eO3O3Q3|g01MoS4NfiQ3c!s=%5Q!#=P%QQ!z$$!yY4Q!#;:8!#:q4;!#:n,!s8+5O1S4OO1S4P!#:&2!s$3S4QQ!#:5$4QO2O3S4Rg01OTg01P@S4S!#9o5!s{$!#:2,\Q13O1!sF,!#U1$O3S4TQ3S!v+$\!tb&U!#9u%4U!sG%VO4S4W!#9u$Q!}&8;Q!|z,S4XO2S4Y!vJ$g01PlS4ZfIg01R0S4[Q1HQ3{Q2BQ2!}-$\O2S4]O1g01SGfjO1O3S4^!x8,S4_Q2JQ!}V+4RO2S4`!}V'Q!}Q%46O2Q4`O3dQ!}A'Q4<Q4R!}</!||5!uL$!||%a!||'Q4A!s^&a!|w%T_!~[$!t_%!u?$VIS4b!yT$|Q!y`+4VO3S4cO3S4dQ2?g01VnQ2?!#D}%jO2S4eO2Q4^Q1BQ4C!~o%WkS4fQ1BO2S4g!tf$fQ1Bg01XTS4h!}h'!|q-!|A'!#7j+4eQ3AO2!|-$!{y,!tm$46!sM'!~:$iO3!|7$O5f0O4!#_w&Q!#3>$4_O2S4jg01Y=Q1EfIQ3{!#GV,?g01ZgS4kQ1AQ2?f4O3O2!sF/Q!sA'g01[FS4l!sO-3O2S4m!#H<,3S4!v:$4mQ4dfjg01[dS4o!tF6@f4!#Vp/4pQ!sa%2?f1Q2zQ2JQ2^!sD$Q4nO2S4qO:!#8#&QO!#9J$QQ4m!v>$2JQ2OQ2?O2S4rg01]KS4sQ4d!#;R%1J!{h&tO2S4uQ4]g01_2S4v!wA$d!#<#,{!|+$S4wO2S4x!s?&4uO2Q!sS5!xp$Q3|O2!|a%2Q4xg01_PS4yQ3|!|y$VO3g01a6S4z!t''O6g01b`S4{Q1C!xa+O1S4|Q4w!u%'HQ3A!tZ&}O2S4~g01c=S50!{F$~Q4wg01cYS51!#>+$Q4UO3O4O6!t,$d<S52Q3HQ4tQ3A!vv$J!s_$tO2S53O5O5O<g01e\S54Q4jO1O;Q!wo-!wU4!#;L&g=Q4p!s?%O3Q2yO3eQ4q!sE$!wt+g01h_!sM-O3eO:!#Nm%!t+%nO4g01j>S55!s^+!z27f5!zM<Q!zH+5!zH%!zE/O2!s}+2Qg01k[S56!t8,!#Qz&kO2!|r$f0Q2Bg01m6S57f0O1O1S58Q2EO5g01nWQ1EfL!s],lO2S59!#B@$5:f1f2O5g020;!#uK%2UQ5:O!#tN$HQ5:!#VI$1_Q!#|=%8O1S5;O2S5<!~>$1f0!s`,!t4+mO2S5=!t4&>!su,!#ZD%!sb%S5?eQ5?g021UQ1EfNQ4!#vH0n!uY&S5@Q4\O2O1S5Ag023?S5BfoO1fHg024\S5Cg0258!sk%5@f3Q2?!w9<9!~[&5Dg026_S5EQ!st%O1f4!}\55D!}\-5EQ5DO1O2O:O7Q1TQ1EQ4ZfNQ!tf$8;S5F!ss+O3O2g029XQ1EfO!uL,oO2S5G!uO&Hf4!tz?:!tz'IQ5BfpO1f5!tp6!#?n$4rQ5CO;!zj%Q4ZfO!vn&5H!v\&Q!tl%p!tl%Q5Hg02;<S5J!tS%!sA&3O4Q!{A-5Jf5!sD&q!uK%!z]-Q!zX7q!zX,!zG&Q!wg$<[!sJ,r!sJ&Q2E!~[$S5KeQ5K!#qT'g02>5S5LQ1A!u+&!#~O$!xr$M!#;]$1CQ5M!sd$g02>!z<-tO2S5!#XQ%5OQ2CQ4UQ4Uf6Q2zO6!zj,5O!v7%2S5PeQ5Pg02@;!sm,uO2S5Q!sm&R!sm,7!sm+!zk%5R!sm$Q4U!{A&S5SeQ5SQ!#3#31RfTO1!~K-!vj-!uo$1iO2S5T!vu25QQ1O!vn'1i!}g$AaS5U!$#a,!u''xO2S5V!u'&W!tg$S5X!#73$5Y!tm$!u0-W!u'%!u0-ZQ!#yQ2!#=$%1[Q2IQ5Y!sa,!sC-4UO1S5[O2S5\!st%!#y,8H!#y,EH!sS&!xy&!#y$%Q2MQ1H!#x{+!sT$3!s+$4S5]Q5XQ5\!tD`5]Q5WQ5W!tG&5WO2Q4\Q5[Q2NQ!#yWKP!}v$U!#:Q&!w=$^O<S5_OB!yV%Q5^OBQ5<Q5<!t9'<!{7,<Q5<O3eS5`O<f2O4Q5ZQ!xW%!#6^%!xW'yO2S5a!xW&b!xW&c!xL%!{E&b!#=q%S5d!xDA2U!s%$!w7%!u%$eQ5c!sj&5[!x=b5]!sm$b!ud'b!vw+5_OBO<f4O4Q5d!u]$!#9@3zO2S5f!u]&gO2S5h!#9C&g!#rp$5i!zy&jO2Q1ZQ!sG0E!#9d,kg02BHS5lQ5hQ5j!sO0!x1/EO1S5mO2S5n!sb$g02C1S5o!s]$hQ2Jp-0Q5h!wz$!s1%Q5hO3eO3!|JBiQ5n!vhdg!uN$!vh%!v-$pQ2CQ5mQ2R!ym+5`O<O6f<O4Q!ul$CWS5qQ!#6L-|!#>f$rO2S5sO!tp%UQ2BQ5sO1O2!#mM/!$%-$!#>3$tQ!$$v'5;O!$$v&5<!$$v15u!$$9%!$$a$5;!$$a+!uD$5S5v!$$[/!sh0!sF$w!v9'!#np2c!#nf+e!$#A82D<S5x!#o&8!#~B>!#o<$!#oB2OO2S5yO3S5z!s9'iO2S5{O3S5|Q2nQ2s!#o:'!$#I?pQ2nQ5z!$#3&7S5}!$$''!t~W!tL%!t~&pQ3BO3S5~!tZH!s[%5~Q2vO3!te2O8!#qR@!s+$!$#D'!$:^+f0!vK%6!$:S%2|O2!$#M$60!}8$61!sU01!sU&2!vo%63Q1Hf!#Cx%64!#:F'64!}}%62O2!$$2>p+01BO2S65!s6,@O2S66fWO3!#rs4i2D!$$3%4!s7$Di2E!s7&5!s7$Ei2F4cstr!s4$Fi2G3HB0!s3$Gi2H6Ha_st!s6%Hi2I6Hl!s6+I!$=n5vO2S67!uj&8!vA%5W!#GB+W!u]&8O2O2eg02D`!s;%Q!sT%4S69eQ69g02F9Q1EfYQ5c!~,&z!~,$6:Q4!#69,wO2S6;!t?&<f2Q1if5f4f3f1fTg02G^Q5b!t-$<Q1i!#@k%0Q2zO8O>!#Du+YQ4[Q5cO1Q6:O3Q6!#:5%!#?c,5g!#9u$6=!#;7$6>!#?N2g!#?N26?!#6&@6>!sa,5[O2S6@!#?>d5]Q6=Q6@!#7&h5p!#:d,!#=q45`!#:x%6?!#=W8{O2S6A!{U&B!v`&C!#=W-6B!#=W&6D!#=WF5eQ6C!s_&!#=Lf6BQ6B!#9b%6B!#=L26O4Q6D!#=L8|O2S6E!uR&FO2S6G!~+'F!#=L$6H!xw&I!#=L$!sG0!#=L,6JQ5lQ6GQ6I!sJ05mO2S6K!z#%5o!sH$G!#=2%6G!#=2'!s=$!#=2E6HQ6K!vNdF!u4$!vN%FO2!#=/;>O4Q6JQ!#=&1~!}{%LO2S6M!#=&-6M!#=&35tQ5uQ5vQ5wp-0!tu$!#;n1!$'V,!#9R8g02I=S6N!#9nT!$'X+rO3S6OQ2nQ3C!#9nM3C!$+;$6PQ2nQ2m!#9q'g02IaS6Q!sh7f3O6!$+eBi2J4__p!$4Q$J!v8'f!$NO&cf0!$:c$6RQ3F!#4P'3!z1%S6Sf0O2O2f1O2!#9X,Jf0!sj-HQ65!#6R%T!{W+p+01DO2S6U!{Z&V!#:]+V!$'6%HQ6T!$M\$2O2g02JES6WO2Q6UO2!#:<4!#:1$!#9~$!#9v$!#9o$!#9e$!#9[$g02Jb!$Nz3cQ5f!$Ds$5f!$OA75V!u6&X!tc$X!$OA&!$O9%6Y!#G`%3eg02L?Q!s7,S6ZeQ6Zg02MX!tF66A!tF%6A!tF9a!tF&!v6%[!tF3\f[f[Q6CQ5rQ4Uf7f6f5fOg02O@Q6\Q6B!#V'$!#:D'7O;Q28Q6\f[Q4Zf[Q4[Q6!{V$rO3O3g02P_Q1Ef\f\!#XX%6F!#\6&6]!}'&}!}'%^fOO6Q!$Q[$\Q4Zf\Q6]Q6^!so&RAQ1Ef]fZ!#59+}!#]3&6_!t%$_!#7h%`Q6LQ4Uf9f8f7fDO;!$0M$Q4Zf]!tp$`O1Q6LO3fZQ6_O4Q4Zf^!#^82~!#Xm&!#ZW-!#@_$!#ZZ$1!#7>$:!#y`6!#r''xO1S6aO1S6bO1S6c!#ot'6dO2S6eO2S6fQ1VQ1:!#kc&YQ4iO3S6gQ6eQ1:eS6hO3Q!$2K7`!$2K:p+01Fp+01E!{}$p+01Cf~f}ftfsfrfqfpfo!$2o'ffefbfafd!$;]F!#y;@!#x++w!#x+$6i!#wq%sO2S6j!$$$-{O2S6k!sY,4F!sY&l!sI'!#Dm'm!t,4!sh$o!#~:&6n!s8&wO2S6o!sN-x!sG&pO4S6qO4S6r!t&,BO2S6s!u7:!sv$qO2S6t!sj&u!s;&yO2S6v!u/-D!sG&wO4S6x!sL&}O2S6y!s}9m!u/+!$&Y%fuO2S6{!sz-0!sG&|O4S6}O4S6~!$,%IrO2S7!se&7!$%s&zO2S7!$%s-p!sG&3!wV+~O2S74!sz9n!u#'75!s8&vO2S76!sN-!vD&77O4S78O4S79!sQ%!#oW1p+01A!|j&O2O!$,1?pO2S7:!t#&;!su/f_!sb/hQ3l!sL&<!uF+|O2S7=!t#9l!uF+>!s8&tO2S7?!sN-!zj%S7@!$,'%7AO4fbQ4YfaQ1|f1!#~';;!#}n0;!~u7!$9|42!s;-!sJ/2Q3TO1S7BO1!s$KS7C!s95D!#~g%7DO2O3S7Eg02SgS7F!#~G:!sk$!$9X,;Q1KO1S7GO1S7H!#}{/!u&5!uK32Q3WO1S7IO1S7JO1!s$=S7KQ3]Q7HQ7K!tx%LO2S7M!$#M%!x</!~%'Q6eO2S7NQ!|1'7AO4S7O!$?u&!$1{3!$&[7!s5/4O1S7!$&\AS7QO2S7R!x}2O7S7SQ!$$$-7EO2S7TO!$$$1YO2Q7T!$$$27E!$$$@!v#$O4O2S7UO!$$$,!s^$7UO3dg02TSS7VQ!$1n7!vR,gO2!vO0fb!#9w,MQ7HQ19Q7LO3O3S7W!u\4O2!t/,!w1$!sJ?7SO2Q!$3\&Q!$3WI7@Q7?!#9#$7=Q7>O4S7X!u4%!#3J%S7Y!sR'!~{&fxO2S7ZQ7<O4S7[O4S7\Q4JQ79!#6;C!#:;%S7]Q6kQ6lO4Q6mQ6qO4S7^!#4x265!#4n8!#8r&!#4S%`O2S7_O2S7`Q6wO4Q6yQ6}!#3U$aO4fcQ7WfbQ1|f2!vT/pB012CQ6gQ6ef0O5g02V7S7b!v[<7\Q7N!u[+7aO4S7cfcf0!t';2Q7WQ7Rg02WYS7dQ4XQ7Q!}'$L!#MS%7QO2O5O4O5Q1XQ1:g02Y:S7eQ6eg02Z]S7fQ3c!$2A%2!$29&2!$29$7gO2S7hO2!v%$V!se%[ES7iQ19f0g02[jS7jQ19g02\OO2S7kO3S7lQ6eO3i2K1b!tu$KQ!$yV,!w>$dQ7!$w/%!t#&Q!sz&Q!su$!~O-!$46$2S7mO3S7n!t$$!s{%g02]4S7oQ10f0O1Q10f1O1Q1Z!sx$0f2O1f!#B6$!$Q&%F!$Z?$!s/%!$54$7p!#AZ$!sI,2f1!sI%2!$[]$!ss&3O1!sA$!#B2%S7qQ7p!sB&4O1!t$$!sB&g02]Rf2!tJ%f0n20010!s#$12!s-%0i2L2b!x1%Li2M2b!#M}$M!s+$4S7rQ!uM47qpB112L!s+$M!s+$4S7sf0Q19!x;%^6S7tQ6eO1S7u!#SB&dO!#ov&1F!sP%O2S7v!s4&7uO2O3dO4i2N1!#Ly$N!wV&6eQ7uO3g02_TS7w!s9&!wu'f0!wO-Q6fQ7uf0O6!sh'!xV'7v!xV'4z!xc+6!#4O%6e!$5t+7gO3S7xO3S7yQ4yQ6eQ3c!s<$O6!y7/Q7yQ!yz%zQ!#Gv<a!#Gv>G!#G{5@f~fu!#G{5gfffcfbfe!$SRF7{Q7cfcQ7R!}e2!#?A62!#<M38O1S7|O1S7!#M_$7~!#:E/80!#>8%8!$c4$81g02`0!#>5%!}p%!#>0%}!#>0%4T!vv%82!#<d%!tm$6e!#3T3!#;-/81O2S83O2S84!#;1/7RO2Q83!#;1281!#;1&S85!#;48!tO$O4O2S86!#;4-!sa$86!sa$7!#9OS6|Q6{!#9O$6yQ6zO4S88Q6sQ6xO4Q7NQ7^!#8|C!#:8%S89!#:;&Q7YQ7[O4S8:!#Fv;CO2S8;!#91'S8<!#7m01!#94/a!sJ%=Q73O4Q74Q78O4O4S8>O4fdf0fcQ1|f3!#9057z!#90%!{M&!yx'!x14Q!$YTA!#AT1!s%%!%31$8!${i'S8@O1S8AO!#AX28B!z9'B!z9%CQ3_Q!$X9+\Q1tO1S8D!zB,!sl$!$E50KO1S8E!sI&8E!sp%FQ7gO4S8G!#DF5!vk&XQ!#>]-7`Q7<O4!xO&!#;p,fc!#DT3;Q!#TW+O2S8H!{_B!xE$I!#Cg16eO2Q8I!{\4C!#Cg@!uH$!{Y%J!{Y0CO1Q8J!su$!{VF!{7%!{V&uQ4JQ6w!ut+!{E&!y^%Q8H!y_=4LQ3`Q7_Q7xO3S8KQ7_!$?o%8!$H|'Hf`!$$@$8LO2S8M!sJ8!#9-&_O2!#>c$2Q8MQ4NQ7_!#7W&Q4z!sp&O6Q!$@''4|Q8Lf`g02`\S8Nf`O1O6O6!#?}&Q7eg02a=S8OQ!#?x-!{8&2Q7BO1S8PO1S8QO1S8R!#@8%8R!y_%SO2S8T!#?7,f0!u'&8RO2S8U!#:K&S8V!#?t22UQ8T!uB%V!#[R%8UO2!uk3!s5%!vA%WO2S8X!s]'4z!sj+6!w2&8O!#:{+8SO3O3S8YQ4NQ8O!u,$S!#:x,8YQ8UQ1:e!#:n:b!#:n>H!#:s5A!#:s$v!#:s5hfgfdfcff!#[lX!zO28=!zO2S8Z!zR?Q!$g,J!s8/!s%48Q!#4L-!$f%48\!s95]!#4r&]!yG%^!#4r/!#4G'1\Q!sd$!#4j+!#<I-8!$fH&8SO4S8_!#4d/!up%!s2&:Q!#8c:8!yW$`!#8\1!vM$!#RE76bO1S8a!uB+2S8b!~H4!#4w0^O2S8c!#4w18HO2Q8c!#4w3^!#4wA_!#4w'd!#4w/^O1Q8d!#4wJ!v%07Q76!#Ox%4Q75!#a^-CO2S8e!vR3!#<7$!%=O$73!z-'8:O4S8f!#OwB!#>b$S8g!#>e+h!#>e&S8i!#=|/6V!#=C$j!u#1]Q4J!#PZ/!ww$eQ8bfdQ1|f4!#6r5!~4$f0!#58,Q8OQ!#Md/f0Q8W!#4G+k!#4G5!#Ge%8k!#4G&WO2S8l!sJ,8X!#H1,!sW'!#44,!#8@$m!#4%+!#G{$S8n!#4+&mQ8WQ1:eS8oO3S8p!#428c!#42>I!#475Bp+01Afw!#445ifhfefdfg!#42L!xU/8iQ!wg58`!#UC08q!wj;!#42A3b!#37$r!#3F0s!#3F&s!#3F$t!#A:23!}^$u!#@o&u!sM%v!#3L2!#Sa%8w!#A0%x!#3J0!{44!zj%!s2%!#W='!xt%yQ6wO4S8!{9${Q8jQ!uk+!#AA4!#3H0|!zv4!#3H0tO2S8}!#3H2bO2Q8}!#3H3t!#3HAx!#3H'~!#3H/tO1Q8~!#3HV6pQ6o!#Iq%mQ6n!#3H-DO2S90!y/,!#3H-c!|7$6lO4O4S91Q7NQ8iO4S92!#JFB!#4^$S93!#4a&S94Q!#4W-4JQ73O4S9!sB$6!#JZ;E!#jR,S97!xZ19Q8`!#KL098!x@$fQ8|feQ1|f5!#3q6mQ8Wf0O5Q8nQ!}w;d!}w?J!}|6C!}|$fx!}y6jfifffefh!}wM!w%5!v_28y!v_&9O4S9:Q97Q98O4S9;!uv9!#LbD3aO1S9!%IR$9=!~,09>!~,&9>!}E$9?!~,39<O1S9@!}l&9@!sM%AQ!}o'9B!#Ky5!yi&{!#Hg$!u0&!#=l5!#=o$!tm$CO1S9D!}R-9E!xW4!}R09?O2S9F!}R3|O2Q9F!}R39?!}RA!u<$!}R$9G!}R/!s^$9G!#=tW<Q7Z!#=t%YQ7;!}R/EO2S9H!{T,!}R/d!#=t$>!}R%IQ7NQ96!#fmD!~e%S9J!~h+!~[/8y!~L$S9KO4S9L!}L<F!}L0M!t408gQ8`!#>w$9N!#>w&O4S9OO4fgQ9EffQ1|f6!}O[e!}O?K!}T6!#~F%y!}Q6kfjfgfffi!#ITR!w7&:O4S9P!z{$!uT:!},?8PO1S9Q!|x1R!|x'!#Nh$9S!|x37BO1S9T!|x'T!sM%U!|x,V!|x0!tm%!s2&LQ!ws+!wb%8z!#B{%g!#;J5!|v1W!w~4!|v1SO2S9X!|v29EO2Q9X!|v4S!|vBV!|v+Y!|v0SO1Q9Y!#;JWwQ6v!#;J%sQ6u!|v/FO2S9Z!z~,!|v/e!#;J$!{5$[!#Go$9LO4S9\!#;JB!~4%S9]!~7+!~&/8y!#r;$9^O4S9_!|y<GO2S9`!||-a!zG13Q8`!#<P%bQ8eQ95!x@&hQ9WfgQ1|f7!|y[f!|y?L!|~6!#gI$fz!|{6lfkfhfgfj!#;JM!w%-9_Q!up+!u_&9!#3]$c!ub9!#F5BU!|}%d!}41e!}4'e!|e%f!#F53UO1S9g!}4'g!sM%h!}4,i!#`%;!zL28y!zL19ZQ!yw/Q1|Q!uR&!#RF7!#;P$j!}X/k!x]4!}X1fO2S9l!}X3WO2Q9l!}X4f!}XBi!}X+m!}X0fO1Q9m!#;PW3Q4J!v2%8eQ71!}X/!{l$n!{Z,!}X/f!#;P$!{i$o!v_&_!#;PD!~k%S9p!wH/!sE%8gQ8!#RZ%9qO4S9r!}U<HO2S9s!}U-!%:k09JQ8`!#<V'!#<E$uO4S9vO4fiQ9kfhQ1|f8!}X[g!}X?M!}]6!#^3$f{!}Z6mflfifhfkf1OFS9w!$:r`73!{H+!x<'9nQ!wg/S9x!{K$!v%:!}w=8!}b%!%ol%S9zO1S9{!}p'{!}I%|!}p02!#]G&2!#jh$9}!}h,~!#;v0x!yOB!uL&S:0!}q0qO4Q9tQ9uO4!uF$!#<=5!}c+S:1O2S:2!xk4!}f1|O2S:3!}f3kO2Q:!#s]39|!}fB~!}f':4!}f0|O1Q:4!#<@Wl!xP+90Q7]O4S:5!}i,HO2S:6!{n,!}i/gO2S:7O2S:8!|'$O4S:9!y-$rO4S::!wIB!#3,2!~x/8y!~i%:;O4S:<!}o<IO2S:=!}o,:>!t409]Q8`!#=L'9^O4S:?!xI$jQ:2fiQ1|f9!}l@!$FdA!{1%wO1S:@O1S:AO1S:BO1S:!$9}'S:DO2S:EO2S:FQ!$Fl-:2!$Fl$:GQ:EQ1:eS:H!#j+:h!#3%>N!#3-5!#]&$f|!#3'5nfmfjfifl!#}wF:I!vj&!x>;:0!x0/!ww%JQ:>Q:?O4S:K!w39!~v4!#wT-!#30-2!s;1!s%5!sD22Q3V!#>J+!s$AS:L!s95M!#41%:MO2O3S:NQ!$>f<!sf$!#jT%!$>V5!to8!s%$!%S\,:O!s,%!$<a3S:QQ!$>L$:!%@/$:RO2S:S!#@%5:!#Pd&!y}%T!}8$Q1|Q:KO4S:Ufj!#?e8!ts0v!tC%VO1S:WO1S:X!tZ/YO2S:Z!|A4S:[!#5E/:NO2S:\!#5E1:2O2Q:\!#5E2:N!#5E@!ub$!#5E$]!#5E-!s^$:]O3dQ!$>&:!v0,GO2!v,0fj!}5-!$>&&:RO3O3S:^!~r6!t/,!vg$!sJ?:[!$>&V>!#7$+HQ89O4S:_!#7$+IO2S:`!#5#+!#7$-h!#5K$aQ7;!#6}$bQ!%Ii2!s+%hQ7!$Ik%:c!}e5d!#BF::0!#8c+eQ!#8V-8yQ6nO4S:fO4S:g!#7G;J!#Vb-:h!t+09pQ8`!#<j/O4S:iO4fkQ:^fjQ1|f:!#7D5:GQ:Ef0O5Q!$>U=:bQ:TQ!uQ'!s|%f0!s{;2S:jQ:^Q:ZQ7dQ:1Q:Y!}/$RQ!$8a$:Y!$>P'!#7E$:I!x|&Z!#5/Q2!#5/S!$JR@!}V'k!s95l!#4x&l!#3E$m!#4x+!#x--!sa$!#4s?!s2$!#4O6n!#4O&n!t0%oO2S:p!#4O%!#3}7!uN+2Q:V!sk%q!sx/rO2S:s!|p4!#3j0mO2S:t!#3j2ZO2Q:t!#3j3m!#3jAp!#3j'u!#3j/mO1Q:uO3dQ7bQ:!#3;'Z!#3;,oO3O3Q:s!yJ$YQ:r!v&$o!yJ'r!yJ%!yH3s!yHC!vH/!s//!s2$!$4%+O1S:v!wZ5w!xd'w!wZ%x!#R[24O!#:a/v!#}t&!$3]%:y!#9W8:T!#3_88`!#3_%z!#Gp2S:{O4S:|!#:#+}!#:#::qO1S:!$=S+2S;0!xsBxO2S;1!xs3sO2Q;1!xs4x!xsBy!xs';2!xs0xO1Q;2!#G~D!#3t%<!#3t-Q;!#3u;!$3c&8U!#zI$;3Q8U!$3?%;3!#6E1!$0f$!$3?%!sA+8R!s9'4NQ8U!$3O,!sA+6!#4\/}fjQ!vs4!z:C!}h11uO1S;4!z&+;5!z=4;6!z=&;6!z=$;7!$,I;!sd$!$,I+!$;P'8D!s<$!zK$;8!zK0!yb%!s2&JQ!#Id4:8!#Id/O4S;9O4S;:!#497!z/1;!z/A;7O2S;<!z/2;0O2Q;<!z/3;7!z/A!uN$!z/%=!z//!s^$;=!z/K!s80z!#=o&S;>!#=r';?!#=r-:gQ!#<r44J!#<r1!z{%;!z{C:7!z{&@Q:7!z{'@!z`+fg!$8E$;AO2S;B!sJ8!{G&:7!{G,;BQ4NQ:7!$;`-g!$;`6;AfgQ8Nfg!$;['!{R+!x]$!x>4!#6fE!{R/2Q!$%D1;!$b84;!$b8&;!$b8$;E!{T1!$Cc,;!$b1&8v!{A&F!#bB;:5Q:6Q:fO4Q:TQ:!#vX%!{0%G!#6A8!s%$:WO1S;HO1S;I!{@/J!{@BEO2S;K!{@3;O2Q;K!{@4!$`3A!uM$!{@%L!{@0EO1Q;L!#WIJ:_Q!#Fs-4J!#Fa%Q:TQ!{:F:a!{:$S;M!#:'';NO4S;O!{C%J!#7@CW!{C&PQ8W!zw'P!#6},X!#7832U!#78-W!#78-!sA'6S;Q!zg0GfjQ!we4!#7;E!zm/2Q!#}~1;R!zg5S!zg'S!zg%T!zg1u!zg-R!zg&9A!zg&U!zg&!z:8;Q!z&1V!z&BTO2S;W!z&3JO2Q;W!z&4T!z&BU!z&+X!z&0TO1Q;X!z&Z8y!z&$S;YO4S;Z!z0'S;[!#M;2!#M&14J!#^E%Q:hQ;N!#6G&V!z&=!yt%!y&7V!#DSW!y&/!#z00;!$Cd4;!$Cd&;!$Cd$;!$Cd0!$+5'1\Q;!$Cd&9U!y&&_!y&?!y,%HO1S;`!y2/a!y2B^O2S;b!y23VO2Q;b!y24!$BaA;!$Ba';c!y20^O1Q;c!y2E!xh%!s2&>!#b|/4JQ7!#wG%Q1|Q!#3[&a!xWWa!#BpW!xW/!#uS0;d!xW5!#uf&;!#uf$;!#uf0!$#l'1\Q!sd$!xW$h!xW&g!~[B!xO0h!xOBfO2S;i!xO3aO2Q;i!xO4!#tjA!th$!xO%j!xO0fO1Q;j!xO?!~$/!#95-!#8|$!s2%8g!~-$!$&8%!xO%h!xOWh!#?mV!$cN$S;!#U+4;!#U+&;!#U+$;m!x;1g!x;-!#U/&9}!x;&n!}lB2Q:XO1S;o!t=,pO2S;q!xFBmO2S;r!xF3hO2Q;r!xF4!#T?A!ts$!xF%s!xF0mO1Q;sO!#oJU7>!#n''!#_H%Q:`Q;Y!#?50!}}'q!xTGg02ab!xV0p!xV?!$T'$S;t!x''t!x'%u!vf1uO2S;v!vf3qO2Q;v!vO$z!vf-uO1!&SN&2cDS;w!#yG/g02c_S;x!tl&qQ8U!x338S;yO3S;z!#ml29wQ3<Q;x!vuC5!#c?+nQ93!#~%-KO2S;!%1J&:cQ8y!#Ka%|!w;%!sn/:z!w]3!#bn>ZQ8g!t8/JO2S;}!sG&9pQ8yQ6uO!&0#'!#br5L!%0PC6k!#Wz$;~!sk/fj!$$2$]O4!#Hn&!~x$m!v}&lQ1|f<!v},f2O2!#pj6Q;wQ1!&Ry$:O1S<0Q8`Q8`O3S<!$w0$!&kE&gO2Q1^fg!&kE%S<!y/$1:Q:7Q:7O3S<3!%r9$!si$O2Q;wQ<2Q<3!&LeB!&L[-!%\s7Q!%G~W!%\L$]O2!%G=/!&\gBg02e<S<4g02ecS<5!sq-`O2S<6Q1>!&\q+7S<7!%\d'<!%[3C!sm$!vn'0!vn%0!&o5'!s?'1!s?%1!s?&!%ZC-f0fjfcO!%Fa5Q!#xj$:7O2!zp%ZQ!x-%!wm+!xP$!$~?$fF!s1$tQ;GO3f0Q8Oi2O1vn10112100021012O00!xG$O2O2e!$}'%<0g02g1Q;yO1!y<&8!t4/g02h7g02ha!sI%!#Y_'5CO3S<9O2!sy1!sd4i`Q;yQ!sO2;ze!~t+g02k;Q1Cg02laS<:f0!#U0$<;!w&$O!$}M%4Q1np-0f!%#4&39f3g02m>S<<f0!%C}$!w7%!#vE$!wU%[f0Q1\Q:OO1S<=!{M%>!wb&!sj+n[S<?!};&0O2S<@O1S<A!sx&VQ2xQ<;Q2y!t1+2U!t+-cQ5<!#;-2!$x~$O1O1S<BO1S<CO2S<D!~s%S<EO2i2P1en0112?!we'P1112OQ1n!u`&0!tt,5Q!u[+<>O2S<F!sB0AO3Q<EO2S<G!sy8!#}d-Pp+01O!#}n0!$FF$f~f}!#}h3pfoflfkfn!#}d$!#7^E6u!#7^';}Q9p!#6L-NO2S<H!#5f3!$/T%<IQ8yQ8gO4S<J!#7o7:6Q9J!sw/LO2S<K!sG&;~Q8yQ7]!#Gb+!tl5:0Q:`Q9]!sk/MO2S<L!td37=!td&M!td$9O4S<N!#8F=OO2S<O!#8IA74!s{&P!#8I/!&4Z$93O4Q;{Q;|!#8I%p!#8I%oQ!&a0/8!''m$i2Q4HdecpB112Qf2Q1CQ!y//6Q<<f1!|$61O2S<Q!%hK$!{{'R!y;0Rp+01Q!yE1!$8-+!$o1%!yE3rf!&Wp$pg0306S<Sf2O!yKK!$O~$!yK$<KQ;~!we/PO2S<!#m51hQ6m!vh&UQ8y!y+$S<V!yK8!zD'<HQ<J!y0@;{Q:c!tI/!xB$W!sG&<P!t8$3!#><?Q!#><C7Y!u/&X!xq0o!xq%]O4Q<LQ<N!xq&r!xq&qQ1|fA!xq-7O2S<Y!&g&$!x]$8Q<<f3!x]%XQ39Q<<f4O1Q39!xm25!#4i$5!xj&!xg0Vp+01Up+01Tp+01Sp!#33/!%Qi,p!$gu'!x{1vfu!xw$tQ<Sf6O1OFS<Z!xqH!#~5$!xq%TQ<U!wN/TO2S<[!vh39!%Ma%<\Q8y!yK$S<]!xq8<HQ<I!sw/RO2S<^!sw36s!sw&_!xX$pO4S<`!yH@<WQ<P!t#/SO2S<a!t#38e!t#&bQ8y!yz$S<c!y\>U!y\D9H!sx&d!y\0s!sX$<M!ta/QO2S<!$`d&<X!uQ$]O4S<!#E8&v!yz&uQ1|fE!#I7,<g!#32$h!#E>+012@!yf2!%t;$f4!yf'1X!#MM$g031TS<iQ1=!tH$9g032DS<jf5O1!uL7!s+-9!$C`+!w%'<aQ!vR$!xL6L!uh%<eQ!uJ%!wu=!xv&<^Q<`!wF>T!wF;<\!w50r!sG$;~!zr&V!vo%S<kO5fu!#}j%;q!$<6$<lftQ1|g033<S<mg0345S<ng034mS<ofDQ1SQ21!t'$:O2O1S<pO2Q!s'$!s@+32!s@%qO!%/Y-38!}{&<Zf0!$tk%3!$th2;pQ!%e6$S<r!s?$V!sE-!#Yj-!#TM'O2S<s!sw+!&95$:Q<rO2Q<lg035f!s{+6S<t!sx&<sQ1:eQ<l!%%u$S<uQ!%?R$!s?$!#3t/Wp!#3y4!#9g+!%^d2p!#3y7wfvfsfrfuQ<Sf7!#3w$v!#TcD9!#9g,eQ<X!|?/UO2S<!&`9&<dQ8y!yv$S<x!z=9!z_1!z=?!#5-%<[Q<]!z=>V!~]E!$[?%<y!sk&<j!us$2!{F0!zK%zfwf0fvQ1|Q<mQ<nQ<ofFQ!ys,!yc1!x\+1XQ1BfEQ1B!ys'!vu$<zfwQ<s!sv$f0!s^/i2R1o!sc$R!$|N+:EQ7hO2S<{Q!z2+7lQ:E!$|R'<|!zh3:D!$|-%S<}!s\-n!s\0~Q7rQ!%GS&:EQ7tQ:EO1S=0Q!$/G%D!#X8$!%GN':EO2S=1!s4&=0O!%GN$!%F_$S=!#R\'EQ=0O3S=3!zv&:E!tS+f0!tR/=4Q:FQ=0!%GM6=1!u:'=5Q4z!uJ'S=6!%GS':E!#rc$=7Q4yQ:E!#r1&S=8!%GH1=7!%GH$=9Q:HO3S=:!#a=%<v!wV1F!#[e'81Q!%DR'!sI$:E!sI2O7Q!%D<1<s!%D<&S=;Q85Q!%CHU!#Xq$!|f%^Q<_!|f/VO2S=!%0Q&<y!|f$IO4S==!|f9!|<1O4S=>!|i=!}{&<wQ<xO4S=?!|l<W!$>3-=@!|o:n!|o%=A!|o,8!|o%!~J0O4S=Bfxf0fwQ1|fG!#`e5=9!$>O&!%T]%37IS=C!}i&!%,U3!u#$g038mS=DQ1>!$$W+!tQ'S=E!#xZ%O2S=F!#7F1!ug%!sa5!~}%!s^,GO2Q4M!sL$9g039TS=HQ3`g03:<S=I!sY'1!%;;&>!z[&JO3O3S=Kg03:dS=L!u>+gO2!zv+=KQ=G!%;F/!#8@$Xp!#8E4!#K-+!%O-6!#8E7xfwftfsfvQ<S!v2$FQ=BfxQ:E!wM2!#j,6!#j6-2Q8@O1S=MO!#j$2=N!#d{%=NO2O3S=Og03<H!$305!sc$!$:B+3S=P!$&Z/!zt/=?Q!z02!yw+=F!ys6fx!#=85!$Tl+O2S=Q!z84!#ft/=OO2S=RO2S=S!~L0:EO2Q=R!~L$T!#jb/=O!#jb&S=U!#je8!uY$O4O2S=VO!#je,!sa$=V!sa$W!#3CS!#fH$!#3C$aQ<bO4S=!%b6,WO2S=Y!vV,8y!vN$S=Z!#3F8!~q3[O4S=\!#3I<!#4^%=<Q==O4S=]!#3I;X!#3I/^!uG7hQ:!%,w%=_Q4JQ<UO4S=`!#4|+O4fyQ=QfxQ1|fH!x+,S=a!$+\+!}V&Q!}Q$Q!}L%8!}L$!}>%Q=F!%:-,!sC%!tM$!#BD,Yp!}/5!#U7+!%EB6!}/;yfxfuftfwQ<Sf9O1OFS=bQ=a!#>r/:Q7e!tX'!%In/iQ!%IV$1i!|_%cO2S=d!#5S5!#4e/9O1O!&@R%=eO2S=f!#5F71HQ=E!#F_&=g!#>9%:Q=gQ=gO3e!$0G%!tf&!%I>'=cO3S=hO3S=iQ4N!sF'3c!s@$!#4}+iQ=g!#4}/=b!zF'!yg-=]Q!x{2=_!#95+!u@%!#:q2j!xv9!$8]S!s%,;!&rh$1S=!#x-4=l!s95m!#5?&m!w^%n!$8t;!sd$!$AJ,!#5[-!#x\&=cO4S=o!$94;=XQ!}z/!#5R%f!#5R%!~#%=[!#Gk$!v;&!#5X2!#5[$BO1S=pO!#5`,q!|Z4!#5`0nO2S=!#y>2=QO2Q=rO3dS=s!#5]0n!#5]+t!#5]9o!#5]'!$N]/!sa$=u!sa$v!#5]S!#cN$!#5]$[Q<\O4S=w!#5]+XO2S=xQ=`!#5L8!#4t2y!#KW>!#6d$Q=YQ=Z!#KW=Y!#KWC:!$M~%=z!{W,:!{W%!#7&,O4S={O4fzQ=qfyQ!'&{0!$;&1!|@%Q=hO3Q=f!#Av/=4S=|Q=f!%VV3!$d,%!s4,!{8%}O2S=~!#BE8>XS>0g03?5S>1g03?RS>2!#40/:!#40+>3!#lX2!s%~!s%X<!&#tM!s$cS>4O2!w0-1S>5O2S>6!#M8'>7!#OB/>0Q>!#N>'fO2g03@2!~:'!'V7$>8O2!s/%9Q>7!#O1%!sE+Q!#O6%!xY&>8O3S>:dS>;Q>:Q7w!sC/1!'Ez$!tJ7!#9\4;!tB%<!xU&=O2O!%s3$!tC$!sg->2Q>=Q!uo5>O2S>?!uo&B!ul$C!sS$3!&Nl%!t\6!#tJ$!sj'O2S>@Q!sj-!#:}$>6O2!u,0>3O2S>A!v\%XS>BQ>3O1O6Q>8!#Q?-!t;$>9!u33=e!u34O2S>CO3eQ!|b%!s@+g03BAS>D!s;0O6Q4Lg03CeS>EQ=f!#<9,}O3S>FO3S>Gg03DQS>HQ=!}W$=}!#<:,>GQ>C!#J95Zp!#@:4Sp!#@:&!%QE6!#@:=zfyfvfufxQ<S!}w$F!#4e5=wQ=!#hd&!#=?'>A!#=;%!#:%%!#6=%!#4e:!#=>Q!s5-7GO1S>I!|c5!$e#3S>K!#=9%>!&0G$>LQ3_Q>E!#=95!sd$!$W]51\Q!t:$2O3Q=}O4S>M!#=9<!v686!v6?!#Kk4!#=1/>N!#8<3!#=1/>LO2S>O!#=12qO2Q>OO3dS>P!#=1/>L!#=1'>Q!#=18>!&0]'>R!#=1-!sa$>R!sa$S!#=1S!#x[$!#=1$wQ<dO4S>T!#=1+YO2S>U!vY'zQ4JQ<X!vQ'!sn/:z!#<j2S>V!#=?>!#>F$!w^08y!#Js$>WO4S>X!#=S;Z!#Ks->Y!uR7hQ;}!#=V$>Z!#=V+;O1O2!#?4/O4S>[O4f{Q>NfzQ!'<02!#=V+>EQ>AQ>FO3Q>6!%^p0>6!#=M/<=!#=H%<=!{B%\O2S>]!#J59>>Q1J!#8z'^O2S>_!#9d+`!#b$2>5Q>]O2O2Q>`!#JM2>5!sq,O2S>a!#JR'>aQ>aO3e!#8v2!{i$!sv&4z!t'+!%`$&>6!#5c+>\O3S>bO3S>cQ4NQ>6Q3c!s<$!#5^+cQ>a!#5^5[p!#5c4!#w3+!%U+6!#5c<f{fzfwfvfyQ<S!x>$!#5^6>TQ!zs/!~N&?!#CB%!z{%!z\'!xm;!#KvZ!s>1!%#T$!#5L&!$JJ4>e!s95f!#5r&f!yV%g!#L,;!sd$!#5r9!$Jx&>\O4S>h!#5r;!vJ9_!vJ?!#L,5!#L0$AO1S>iO1S>!%AY->k!|h4!#6&0gO2S>!%AY2>NO2Q>lO3dS>m!#6&0g!#6&+n!#6&9h!#6&'o!#6&/gO1Q>o!sa$p!#6&TI!#6&'=<Q<yO4S>q!#6&+ZO2S>!sj'>ZQ4JQ<_!#6&:!#5U+!#5D$s!#6&>!#7?$!wn08y!wf$S>tO4S>u!#6&;[!#6&/v!uR7hQ;!%n=%>w!#6&+<!#6&$!#7w,O4S>xO4f|Q>kf{Q1|fK!#LZ;>?Q>bO3Q>_!#LV/F7S>yQ>_!#73+!#L/5GYS>zQ!#Kz$!#Cm'!#FZ-!ti$S>{Q1iO2!#D+3!#6N-|!sD%>{!uu%}!#Zv/!#FM$^!#FM8zf0!s]&Q!s]+!&Y;0!tr%>^!t1&!&hN$>~!#F['>_O2S?0Q>BQ>^O1!#5}'!sd+?0!s\&Q>~!#Zo$g03H7S?1!v@-3S?2g03HcS?3!vW/!su+?2Q>~!#6t5\p!#6y4!#z3+!%ZQ6!#6y<f|f{fxfwfzQ<S!wE$!#6t7qQ!{e/!zP/>|O2S?4!#<k%!#3[%sO4S?5Q1|Q!ym;!#7&<!#761!#Eb-!s%+MO1O1S?6!#6`3?7!s958!#6s%?8O2O3S?9g03JGQ?1!#[a5!sf$!#6u8!t<$!#jY$O4S?:!#6u/!uc%!v?&uQ!}D2!}3+>}!}/4!v=$!#Ei4!#6e+S?;O2S?<!}N4!#6h/?9O2S?=!#6h2kO2Q?=O3dS?>!#6h/?9!#6h'??!#6h8!uY$O4O2S?@!#6h-!sa$?@!sa$A!#6hTP!#6h+YQ=AO4S?B!#6h+[O2S?C!vV3!#A?+!#3;6=O!#XC&!#38=!}D$<bO4O4S?D!#7^6!#71+>tO4S?EO4S?F!#7a;!#8v%!|#08y!{l$S?GO4S?H!#7a;\!#7a'S?IO2S?!%8y9<K!#7d$?KQ4J!#9M/!yO$}Q?<f|Q1|fL!#kZ,?L!#7X-?1Q?4!#6Y&3Q>}!#F`,2x!wX$:f!#VJ$Q8W!sO&n!&Ii&20000!t[$!#kk,]p!#434!#uy+!%]^6!#43<f}f|fyfxf{Q<S!x8$FS?MQ?L!#jX8!#e-0>iO1S?N!|8,OO2S?PO2S?Q!#6B%!$$M$?<!$4F$?RQ?P!$1b%?S!#6S%?!%fA&!x[/?HQ!w[2?K!x=&!vT+=!vT/=!vT3O2!ww2S?T!wz9!#5b3;!#5M32!s%7;!sV4!#6-&!%,0+!s$=S?U!s95V!#6&&V!#6&$W!%HA=!sf$2!%:L8!tx8!s8-7IO1!s$?S?XQ!%:o$?X!tX%YO2S?Z!#Fj5?D!w^&!xg%[Q?E!#BO$?TO4S?\f}!yS91!#9P7!to+!&_^B?]O2S?^!}56!'``0?WO2S?!'``2?<O2Q?`O3dS?a!#7?0W!#7?+b!#7?9Z!#7?'!$qG/!sa$?c!sa$!%H^<!vN,RO2S?e!vN0f}!|@-!%<L&?YO3O3S?f!uc4!%Ha-!w0$!sJ??_!%HaU!$La$!#8}$xQ=_O4S?g!#8}+\O2S?h!}X3!#8}@>!#8}L\!}n%i!%IB2:z!#8M-!#8<$j!#I]=!#;0%Q!#:x-8y!#~t$?kO4S?l!#8z;]!#8z,mO2S?n!vK7hQ<L!#8z%o!#4V2>!#4V->!#4V6!#;>,O4S?pO4f~Q?ff}Q1|fM!#J%5?RQ?P!%IoB?iQ?[Q!v7'!s|%f0!s{;2Q?fQ?^Q7dQ?;Q?!~[%Y!#jt%?]O2O5S?qO4O5Q?I!uV$JQ!'pk%?r!#K0'?mO!$D<3!vi+^O2S?!%h'$S?tO2S?uQ!#Kl%!$<#%!su%v!s\0_!wG&S?wO3i2S3sp!$J;$Sg03K3S?x!t,,!$^s'Q?sO2Q1^Q?sg03Kf!'cb$?yO2O2g03LOS?zQ1EfOf{Q?wfPO5!$_S%{!sF$N5S?{!tT0`O2S?|!tW&}!'6'/?|O2S?~!t<$|!'_H$g03OYS@0!tE%@1O2S@2O2S@3!tr%!sT+!'5s%@4Q5lQ?~Q@3Q!sp1!'4K-5;O1S@5O2S@6!'6'$?~Q?~!'6'%?!&5u$!s1%Q?~!'6'2^!'5>/^!s=&2HQ1^!+O|&!xw%!sI%S@7Q?|Q?|!xq'|O2Q@2Q@6!'6\9_!'6\E_!tD'!'QX$!'Ui-_!'Ui8!uy$!#_w$!$je$Q@1Q@5Q2NQ7o!tL,@0Q@0!tD:7!%KN&@0!+OR-Q19Q5;!sA&5;O2O<OBS@8O<O6f1O4Q@4!'7PBCQ1PQ2]g03P7S@9g03PcS@!+f1$3QLS@;!uT$=O2S@<Q!s?$Q!s:&;Q2!#Ss$@=!s9'<O2S@>!'-g$3R5S@?O2!$oW&O3!'MN+!vc$!+N[%f1Q2aO4!$okY!'7F94O6S@@!+M=C<4Q!$oJ$<6Q19O3S@A!$oB'!+N&+e!$q5Z2UO2S@BQ2n!+OY&!+4G%2S@!':B'!t5_@CQ2nQ6O!sr3!$s8V!tv%!'<&JCQ<4Q!vL-O8O8!'NkH!s+$JS@D!zA-Zf!$rk%!#3S$!#4w%!s0%f3!+OA$!+c'&!'Cg+f3!#4{$@E!#6#$@E!sf&!$s:'!s+/!'Nc'!s+$JS@Ff0!sq'!#5y&fO2S@GO2S@Hp+01CQ@Gf5f6f|!#y`%!';];i2T2H!+C4$TO2i2U2H!'N<$U!#8j-!#9G%?wO2S@IO2Q?wO3e!#zb$f1!+B'$!#9@,!y>$JQ?t!|]%aS@KQ1Eg03T>S@LQ?Pf2p+01^p!#Mh&!#ja+!$nq1!#MhA!#>#+@!#>#-@!#>#2S@Mf|p!#yn+{fOOF!#O9%`p+01_p!t^hp!t1,|f{f~Q<Sf@O1OF!#CtE_!#Ct'>rQ>ZO4S@N!#Ct+^O2S@O!#A/3!$aU%@P!#D,G@!#D,HS@QO2Q<yO4O4Q?!$ef0:z!#Ec&Q!#ES-8y!$4o$@RO4S@S!#D>=>UQ=z!$P=-]O2S@!#W9&?o!sq$dO4S@UO4S@V!sO%f!te$W!v\7hQ<W!u|&!#v[&@MO2!#EL'?k!#V1$!wb$Q?!xS$@Q1|fO!#Bf+g03UbS@Y!zY6!#bP6XQ@MQ@QQ8W!s%1Up!yHX!$%W=Of|f{!#fV%?!$/^$DQ1EfPf|!+K6+!#C{%@I!xp$!sF'Q?}!sG&SfPf2!+KK$!}U$!vj$Z!}l%!s`/G!s`$Q1HQ?s!'E<$@[!'q'+}!'q'/!t$'T!t$%f_!ts1[f|Q3G!#>,%!to2[f|Q1cQ?}!&%x$!sJ%S!%,D3!'c<UQ!+bGV!'`N%S@\!#8b&!#8\GS@]!tu&!+`V+!'_M&S@^O!'_K5S@_f!'_N,bO2S@`f~fxO!'_@5!wx&!wn-!v{+!'^T&@!'It$!w/$!%$4$@[!vo+B!#Aw:!v{\!'e?g!w++!sSB~!'d~WS@a!uU&!'dU'63Q@^!#=0$64!'d-;S@b!wa/dO2S@cQ@`fy!wb7!s+$!#</%!wh'!%5Cc!%5+Fk!%5+1S@d!wZ+@d!vBCS@e!sl$[Q1k!%-X%Q1k!'TW%!v/+S@ff0Q?|fvO!%3v5OZQ38Q!#=[$3p!#<$/!#5v+!%,S6!#5^<!#=[+A!#=[-A!#=[2f}p!$%h+|fPf0OGQ3!$pX%!s/~!s/BB!s%$!%&l$8f@Q1rQ1sQ?PfCp+01op+01nf>f=f<p+01jp+01ig03WFS@g!uq,Q!uq/Q!#@N4hO1f;f:!'Rp%6f5p!#@I9!#:N7p+01Wf4f3f2f1O!w`$RQ7tQ?PO1S@ip+01QQ!$lW2Q1ZQ28!'WI5!#9<$CO2S@j!'Z6$@jO4S@k!'WV5!|a+nO2!#9J%lQ1HQ@l!ug$!'W`'f`!'7V$Z!'V>%!s5+!,4>$0O2S@m!s6$D!s6$p+01M!tF$!#:V%0!sy$!#:K%g03XiS@nQ@hp!%3V$!#:[0!#]{$O2O2i2V2m'!|-$VO2i2W2t6!s4$WO2i2X2t5!s4$XO2i2Y2t!#;=$YO2i2Z2t!#S-$ZO2i2[2a7!s4$[O2i2\2a!sl%\O2i2]2a!sl%]O2i2^2a!sl%^O2i2_2a!sl%_O2i2`2a!#7d$`O2i2a2a!#Um$aO2i2b2t!sB%bO2i2c2t!sB%cO2i2d2t!#Sx$d!#nl/cp+01bp+01ap!yE'!y6,!%1t6!}fA!#@2+@f~p+01BQ<SfCO1OFf2!%,z$!}?~!}?QB!}?,Ep+021p+020!}?,lp+01kQ!}:/S!}:/S!}:5o!}:7!v}2!}DB!}:1TQ!}2%S!}2SEO2S@p!}2&pO4S@q!}2>20!}2+r!}2$r!}22b!}21!s5+!}$4O!t<$!}$,r!}$+Q@nQ@op!%7-$!|{;!|u'!|o'!|i'!|c'!|]'!|W'!|Q'!|K'!|E'!|?'!|9'!|3'!|,'!|#'!zJ~!zJPC!zJ,Fp+022!zO$f?!zJ'mp+01l!zJ0T!zJ/T!zJ5s!zJ7!~N7!zO=!zJ1U!zJ&T!zJSFO2S@t!zJ&tO4S@u!zJ?1!zJ+v!zJ$v!zJ2c!zJ1c!zJ<P!t<$!zJ,v!zJ1sp!%5&$!zJ~!zJN!#7=/gp+01fp+01ep+01d!wr1!%<J6!#7Q@!#P]+!#7G+FQ<SfGO1OFf6!#7@~!#7@>!{k1E!{k,Hp+024p+023fA!{k'!#A`$!{k0V!{k/V!{k5w!{k7!vr,!{uG!{k1W!{k&V!{kSHO2S@x!{k&xO4S@y!{k?3!{k+z!{k$z!{k2e!{k1e!{k<R!t<$!{k,z!{k1wp!%?R$!{k~!{kH!z9~!z9GF!z9,Ip+025!z>$fBf>!z9$2!vi$o!z90W!z9/W!z95{!z97f!z>P!z91X!z9&W!z9SIO2S@|!z9&|O4S@}!z9?4!z9+~!z9$~!z9/SA0O3ff!z<1!s5$SA1!z?8S!tB$!z?,~!z?1{p!%A]$!z?~!z?F!#6|/kp!#NE'p+01h!wu1!$b}6!#78@!#GO+!#7-+JQ<SfKO1OFf:!#6|~!#6|5!{`1H!{`,Kp+027p+026fDf@!{`%!#?p$!{`0Y!{`/Y!{`4A2!{`7!vd$!#:v6!{j8!{`1Z!{`&Y!{`SKO2SA3!{`%A3O4SA4!{`?6!{`'A5Q1HQA5!{`16O3fh!{`1!s5$SA7!{`8U!tB$!{`+A5!{`0A2p!%:i$!{`~!{`@!z-~!z->I!z-,Lp+028!z3$fEfAf=p+023!z3$!z-0Z!z-/Z!z-58!z-7i!z3P!z-1[!z-&Z!z-SLO2SA9!z-&9O4SA:!z-?7!z-+;!z-$;!z-1<O3fi!z-1!s5$SA=!z-8V!tB$!z-,;!z-18p!%5Q$!z-~!z->!#6`/!#CP$p!#LG'p!wr0!#]AFp!#6t/!#Fr+!#6j+NQ<SfOO1OFf>!#6`~!#6`+!{O1K!{O,Np+02:p+029fGfCf?!#?I+!{O0\!{O/\!{O5>!{O7!#:L6!{Y=!{O1]!{O&\!{OSNO2SA?!{O&?O4SA@!{O?9!{O+A!{O$A!{O1BO3fk!{O1!s5$SAC!{O8X!tB$!{O,A!{O1>p!$q8$!{O~!{O8!yu~!yu5L!yu,Op+02;!yz$fHfDf@p+026!yz$!yu0]!yu/]!yu5DO1f<!yu3l!yzP!yu1^!yu&]!yuS!yA$E!yu&EO4SAF!yu?:!yu+G!yu$G!yu1HO3fl!yu1!s5$SAI!yu8Y!tB$!yu,G!yu1Dp!$i'$!yu~!yu6!#6>-!#;k%p!#c;'!wo1!#bOPp!#F4/!#6H+RQ<SfSO1OFfB!#6>~!{>2N!{>,Qp+02=p+02<fJfFfBp!#>n'!{>0_!{>/_!{>5JO1f>!{>3!#9t1!{HB!{>1`!{>&_!{>SQO2SA!,Pu$QAKO4SAL!{>?<!{>+M!{>$M!{>1NO3fn!{>1!s5$SAO!{>8[!tB$!{>,M!{>1Jp!$OZ$!{>~!{>0!yd~!yd+O!yd,Rp+02>!yi$fKfGfCp+02!w,$8!yd0`!yd/`!yd5PO1f?f;!yd1o!yiP!yd1a!yd&`!ydN!,Wq$Q1IO4SAQ!yZ?=!yZ+R!yZ$R!yZ1SO3fo!yZ1!s5$SAT!yZ8\!tB$!yZ,R!yZ1Pp!$6n$!yZ~!yZ-!#5j/!#Qo$p!#B8'!#5o'!wb$!#YoPp!#E>/!#5t+VQ<SfWO1OFfF!#5jv!z{1Q!z{,Tp+02@p+02?fMfI!#t_$!#>1$!z{0b!z{/b!z{5UO1fAf=!z{0!#9:,!{,G!z{1c!z{&b!#5aRTO2SA!+Yk%AVO4SAW!{,??!{,+X!{,$!+X]/SAYO3fq!{,1!s5$SAZ!{,8^!tB$!{,,X!{,1Up!$WA$!{,~!{,$!yS~R!yS,Up+02A!yX$fNfJ!#sh$<!yX$!yS0c!yS/c!yS5[O1fBf>f:!yS/2!yXP!yS1d!yS&c!ySSUO2SA\!yS&\O4SA]!yS?@!yS+^!yS$^!yS1_O3fr!yS1!s5$SA`!yS8_!tB$!yS,^!yS1[p!$\@$!yS~12^!#5R/!~h%p!#:o'p!#pL'p!#P'Np!#5f&!#DR+!#5\+ZQ<Sf[O1OFfJ!#5Rm!zt1T!zt,Wp+02Cp+02BfPfL!#rq$!#=V$!zt0e!zt/e!zt5aO1!#cT$!zt/!v;+!z~H!zt1f!zt&e!ztN~!#=F%~O4SAb!zj?B!zj+c!zj$c!zj1dO3ft!zj1!s5$SAe!zj8a!tB$!zj,c!zj1!x\$b!zj}!y8uU!y8,Xp+02D!y=$fQfM!#qp$?!y=$!y80f!y8/f!y85fO1!#b^$f9!y8,!y=Q!y81g!y8&f!y8N!,4t%1gO4SAg!y8?C!y8+h!y8$h!y81iO3fu!y81!s5$SAj!y88b!tB$!y8,h!y81fp+01c!y8{!#4t/!x%%p!#O['p!#OU'p!#NoSp!#C\/!#4~+^Q<Sf_O1OFfN!#4td!zY1W!zY,Zp+02Fp+02EfSfO!#pi$!#<q$!zY0h!zY/h!zY5kO1!#ah$f;!zY,!#Fh6!zc=!zY1i!zY&h!zYN!$Ba%1jO4SAl!zY?E!zY+m!zY$m!zY1nO3fw!zY1!s5$SAo!zY8d!tB$!zY,m!zY1!xq$e!zYu!y#lX!y#,[p+02G!y+$fTf!#ob%B!y+$!y#0i!y#/i!y#5pO1!#`r$f<f8!y#'8!y+P!y#1j!y#&i!y#M2!,7Q%24O4SA!$>V?F!y#+r!y#$!$>V/SAsO3fx!y#1!s5$SAt!y#8e!-L6%!y#'!$>\0App!$hw$!y#q!#4R/C!w~,p!#NQ&!#Gq$p!#G3Sp!#B\/!#4\+bQ<SfcO1OFfR!#4R[!zH1Z!zH,]p+02Ip+02HfVfR!#n[$!#<4$!zH0k!zH/k!zH5uO1!#_|$f>f:!zH'!#EZ1!zRB!zH1l!zH&k!zHJ2FQ2:O4SAv!z@?H!z@+w!z@$w!z@1xO3fz!z@1!s5$SAy!z@8g!tB$!z@,w!z@1up+01h!z@m!xfc[!xf,^p+02J!xk$fWfS!#mL$E!xk$!xf0l!xf/l!xf5zO1!#^~$!#:3%!xH$;!xkP!xf1m!xf&l!#40L3!$'Z%33O4SA{!xn?I!xn+|!xn$|!xn1}O3f{!xn1!s5$SA~!xn8h!tB$!xn,|!xn1z!~7$!xnk!#4$/!#93$!w{,p!#[X'p!#>MNp!#4<&!#Ah+!#42+fQ<SfgO1OFfV!#4$R!z71]!z7,`p+02Lp+02KfYfU!#lE$!uD%!z70n!z7/n!z74B0O1!#^:$!#Hy%!ud$!#DX+!zAG!z71o!z7&n!z7N!-?>$Q30O4SB1!z7?K!z7'B2Q1HQB2!z70B3O3f}!z71!s5$SB4!z78j!tB$!z7+B2!z70B!sJ$k!z7e!x]Z^!x],ap+02M!xb$fZfV!#k>$H!xb$!x]0o!x]/o!x]55O1!#]D$!#9X&p!#J<4!xbB!x]020!x]&o!#\\RaO2SB6!xg%B6O4SB7!xg?L!xg+8!xg$8!xg19O3f~!xg1!s5$SB:!xg8k!tB$!xg,8!xg15p+01l!xgc!#3p/Kp!#8x'p!x&'!#>_$p!#=ySp!#A-/!#3z+jQ<SfkO1OFfZ!#3pI!z01`!z0,cp+02!xQ$Nf\fX!#jK$!u6%!z00q!z0/q!z05;O1!#\X$!#H-&p!#6a/!z:G!z012!z0%21!#3gM>!#3g%>O4SB<!y~?N!y~+=!y~$=!y~1>O3p+01A!z%0!s8+SB?!z+8m!tH$!z+,=!z+1;p!$k/$!z+[!xRQa!xR,dp+02Pp+02Of]fY!#iJ$!zg%!xR0r!xR/r!xR5@O1!#[r$!#9=&p!#IA/!xWGf5!xR/3!xR&2!#3\RdO2SBA!#3\%AO4SBB!x\?O!x\+!s>$BC!x\1D!x\%B!x\4!s8$SBE!x\8n!tH$!x\,C!x\1@p+01o!x\[!#3Z/!}U%p!#8i'p!#8c'p!#7}Sp!#@`/!#3d+nQ<SfoO1OFf^!#3Z@!y}1c!y},fp+02Rp+02Qf_f[!#hS$!u$%!y}0t!y}/t!y}5FO1!#[>$!#GO&p!#PJ9!z/=f7!y}/5!y}&4!y}J3JQ3IO4SBG!yk?Q!yk+H!yk$H!yk1I!yk%D!yk4!s8$SBJ!yk720!tH$!yk,H!yk1Fp!$ez$!ykS!x9Hd!x9,gp+02Sp+02Rf`f\!#gT$!z@%!x90u!x9/u!x95KO1!#ZP$!#8f&p!#;U/!x>Gf8f4!x9,6!x9&5!x9KLQ3KO4SB!$2J?R!x9+M!x9$!$2J0BN!x9%E!x94!s8$SB!$2P721!tH$!x9,!$2P0BKp+022!x9S!~v0!wg%p+02Qp!#80&!#JJ$p!|;Op!#32&!#?f+!#3$'22Q<Sfs!~v$b!~v8!yZ1f!yZ,!wn$Up+02Tfbf^!#fU$!#9|$!yZ0w!yZ/w!yZ5PO1!#Yb$!#FN&p!#O24!ydBf:f6!yZ,8!yZ&7!#?@MH!#?@%HO4SB!$2R?T!yb+R!yb$!$2R0BS!yb%G!yb4!s8$SB!$2X723!tH$!yb,!$2X0B!vt$4!ybM!x0?g!x0,jp+02Vp+02Ufcf_!#e^$!z%%!x00x!x0/x!x05UO1!#Y+$!#7y&p!#TA9!x5=f;f7f3!x0'9!x0&8!x0M4e!x0%4eO4SBV!x0?U!x0+W!x0$W!x01X!x0%H!x04!s8$SBY!x084!tH$!x0,W!x01!|6$5!x0K!~d0Wp!wl+p+02Tp!|u+p!|7Tp!#>p/!~n,6Q<Sfw!~d$f!~d/!yQ1i!yQ,lp+02Xp+02Wfefa!#dg$!#4^$!yQ0z!yQ/z!yQ5ZO1!#XF$!#EM&p!#Mp/!y[G!#X>$!yQ';!yQ&:!yQM5!$\C%59O4SB[!yQ?W!yQ+\!yQ$\!yQ1]!yQ%J!yQ4!s8$SB^!yQ86!tH$!yQ,\!yQ1Zp!$]d$!yQC!ww6j!ww,mp+02Yp+02Xfffb!#cx$!yb$S!ww0{!ww/{!ww5_O1!#W`$!#7V&p!#Rn4!w|B!#j2%2!ww%<!ww&;!wwN!+N<$Q5=O4SB`!ww?X!ww+a!ww$a!ww1b!ww%K!ww4!s8$SBc!ww87!tH$!ww,a!ww1_p+028!wwC!~B0[p+02!xW$!wi%p!wc+p!v}Tp!#></!~L,:Q<Sf{!~B$j!~B%!y@-l!y@,op!t_+fhfd!#c%$!#4-$!y@0}!y@/}!y@5dO1!#Vp$!#DN&p!#@M/!uKG!#wp%4!y@%>!y@&=!y@NG!y@&GO4SBe!y@?Z!y@+f!y@$f!y@1g!y@%M!y@4!s8$SBh!y@89!tH$!y@,f!y@1dp!$YW$!y@;!wf,m!wf,pp+02\p+02[fife!#b2$!#8s$!wf0~!wf/~!wf5iO1!#V+$!#6{&p!#Q7/!wkG!#h;&!wf%?!wf&>Q!,\u1!#UDBpO2SB!$&#%BjO4SB!%Eb>2[!wp+l!wp$!%Eb/SBm!wp%Nf1!wp2!s8+!%Ek$1O2SBn!ww,1p!|3$B!$&4+1!t&$!ww/!#4X$!ww;!~10!~d$^p+02]p!ww'!#;w$p!#UD4!w3F!#=a+!~;,>Q<Sp!,ui%Ffn!'JF'8fo!yF,rp!tW+fkfg!#aH$!#3m$!yF/p+01!%O$-!s6$!yL3O1!#UP$!#Cs&p!#Wd9!uF=!#uq&!yI%A!yI&@Q!,G#1!yICsO2SBo!yI&oO4SBp!yI?^!yI+q!yI$q!yI1r!yI%Qf4!yI2!s8+!yI%4O2SBs!yI,4p+02=!tO$!yI&4!t&$!yI-!v}/B!v}2B!v}3p+02>!yt<!#5;;!/-M%5NO4SBt!u~?_!u~+u!u~$u!u~/!u{%Rf5!u{2!s8+1U!uq,5!tz$!tB$!uq&5!su$!uq:C!uq2C!uq7?!uq9!|e0!z|$bp+02ap+02`p!#5c'p!#S34!zYF!#<++!|o,B!|e&D!|e$r!|e$!w@867!w@%67O4SB!$&I?a!w@+w!w@$!$&I0Bx!wC%Tf7!wC2Uf8!z@/8O2SBy!wM,8p!|T$6;!wM+8!tE0b!tE&!w_<F!w_2F!w_7B!w_:!tw/Vf9!tw/9O2SBz!tw,!t\$BQ5!$Up+!&-`/2c!twCG!tw2G!tw7C!tw7!yV0gp+02fp+02ep+02dp!y['_p!#M}4!#Yw6!yj2!#51+!y`,F!yV&H!yV$v!yV%!vF'Xf;!vF/<O2SB{!vF,<p+02E!-2^%!vF$<!vF0f!vFCJ!vF2J!vF7F!vF8!tc+=O2SB|!tc,=!uL%6!$qp+=!tc0g!{C+}!tf<K!tf2K!tf7G!tf5!x+0kp+02jp+02ip+02hp!x1'!~u$!#Gg1!#S?6!x@2!~p,!x6,J!x+&L!x+$z!#<C$!v5$?O2SB~!v5,@p+02IQ6!#yy+@!v50j!wrCN!v22N!v27J!v26!'Yt&!#=y$p!%sx%2lp+02kfyfuf!{S-!#=|2O!tD2O!#=|5m!#E1$!#sU+!#@S+!#Kr6!w13!#E%&!#=|$O!#=|%NQ!'ce/!'Wy,!xL%op+02np+02mp!uD'!xQ$!u>$!#B&1!tUF!}f,!xV,N!xL&P!xL$0O3i2e3ms!%az$eQ!-t?Ap+028!-tB,5Bp+02n!wf0!-lMD!sZ%2SC!/G|$!-lS,;w!-RT4p+02oO!&<x%C1Q2EO2SC2Q1cQ8;!s4&!t`$[Q8;QC!%~B$C4!ze$!sr$C2!sr0m!}c'C!'gJ$Q1HQC!%<<$SC6!sg+7Q2YO2SC8!&71E!%x8T!-['A3D!&20,!%teA!&6-Cp!&3#/!%t;J!s+$JSC9!u^-VQ1Cf1Q3FO3Q1ff3Q1[f2!-Y~$!wd%:O2O2!&1q;C;f0!xK534O2SC<!sh&!#X%%1cQ9s!xK&>O2Q9sQC<p+01F!'Wr%;!%tt-i2f!-Ym%!uE%fi2g!s7&!uP%gQ;wQ!xA$!%yNt!-a\bpQ5yO3SC?Q5{O3SC@!&8j0!%~HEC?O!&;D3!teW!-Mb$!st+!sSA!tv%!ymTSCA!w1'!%{#&6RO!%~?%!%z~$!~a,C:!x|&Hf!}j'B!}j,!#Jm$SCCQ!z6;SCDf!%{^+3!~6$E!y_%2J!%{a/!-M=-!/d#$gQ5CO4O4Q1ZQC4QC8O2eg03ZNSC!%2N3C3Q8;O4SC!#|?3C5QC6!#J~'SCHQ!#4p$3eg03\2SCIQ!s:,SCJeQCJg03]KSCKQ1E!#HB6U!#HB%UO4SC!#xE6C!-ds%CM!s4$M!#LR4afD!}800O2SC!-{4%COf2Q2Ef<f8!#Ui$0f0O<!#=v%DQCO!-`J$!-z64p+02O!#8X/!#8V+!-z-3CN!tr&P!-z1-3_4SC!#t+4c!tx,3O2SCR!-P2$CRO!%MH>3!%f&'CS!tA$S!#K9/CTO3SCUp!#AK%1dfGp+01gg03`VSC!#pP4cQ9`!wA%9`O4SCWQ!si%XQ!sl$1df!&L_$Zg03b9SCYQ1!-V1%QC<!-V2$CZ!+5V+C!/-{%!yv$!sR+HQCE!u'&[!+6&,HQC!&/T$SC\!s]&2Y!|:$!#:;D!s%%PQ2]Q@9!&J%0>O2SC]!s:'<Q!&Iz$Q@?O2SC^!s[3!sP'g03bRSC!/qy$3c!sq$!&wF+C`Q@<O3Q@=!sr-a!sr&!s/,^!#6i&O3!s$%!&K+2!&K2/2!/a\%4O2O4f!/aj&3!x<%!&KGVg03c\SCb!sYN!#70A!/s$,3!xZ$cQ2r!-p#$2p!#7sHpQ<4QCc!#6P+6!tY;!u/n!#9|$@C!#9|%d!u#T!sg%CdQ5{O!+>a+O6SCe!&OM:6O6!&NidmQ3D!tK'cQ3B!tK+!&MeB!v[oE!vMT!-c1,!xN>eg03d@!sB7O5!&Nv&!#<]Fi2h4__x!&''$hi2i4__x!&'G$i!#Ch&f!#333!+F~'cf3Q1a!-cU$!&ZL$3O2O2Q6W!#<[$!sQ,CB!+CH+CC!sK0f!#Sd%!#Dl%1Hf4!&c^$3!se,2~!/i5$^f3f2!t1:!s_$!#5r$g!sT+Q1HQCg!#8$$!s]0!#5v$!&P[?h!s+$i!#Et&hf0Q2Y!#96+:O2SCi!s6,8O2SCjf6!s8+1NO2SCk!%<T$LO7!#?6,!#?0/i2j!#Ed%8!s7$j!/$U,1!#6D$ddSC!$od3CZQC<!#;&4C[QC\!#=f'f0O2Q!sb51cQ:!#Gr%:=O4SCm!#>h6R!vn&n!s4$!$Xs$SCo!#;j'pO3!&;g11eg03fBSCqQCXQCUO2ef?O6O6Q28!#;O$2SfGO3g03g_SCr!#[<$2Tp+01efHp+01gf<!-dW&!sA$fH!xx&DQ1E!$|W$R!u'$!#?[%I!th$!#VA9W!#T{1W!#VA6!%sJ3!#S}-37p+036p+035p+034p+03!s]$op!#^j4!#eV6!#oQ1!#T9+!#Yi+V!#S}%XO!&Rm%!#W_'J!tG01Cf~fz!tP,!#Wb2X!ue2X!#Wb5vfrfnfj!$$u+!u9Q!$$m&!#Wb$!%r7%2WQ!'G-13f8!wx&K!ua$!{|,KO2SCs!x,+L!#Bs/6O2SCt!z5&!#jN<Z!u^2Z!xE7!%hn3!+%d-?PQ@i!&gh&!'N3%1!&Zo&?PO!'79&@iO!+%Y/CvQ!'6C%PQ@iO3SCw!+%Y%?PQ1!'%F/3<p+03;p+03:p+039!x90!#`;7!#eU6!wV,!#Z|+!#Zr+[!yP&]!yP4O!tG0!,k%,@!tV,!yV3]!vv2]!yV6{fwfsfo!#v'+!u?Q!#ux&!yV%]!#~G$\Q!&Vq0!''k'!']e$Ck!wb$!ye$!z5%!/yF,2Q1HQCi!#Ke%xp+01L!/yI'Np!z[$CxO4!sr&<O!sx$I!#5F23Gf0O4SC!&$i6Ci!zP&z!s4$!&$_1!{#0<O2SC{!t[&|Q2!+/P&Bf;!sN0;O2SC}!sN&~p+01MO6!te61cQC!%7$%C~!#L?@9O2SD!#OC%D1Q1HQD1!#LB/D2O3!st&!&ub0C|O!'B5$!vR$Qp+02Z!t%0=!#_G%!}l+R!v#${!t;&3!}_<!%QH$SD4!yj,!%QN4D5!xr$!#7+?!zs$?p+03>!t_$!|_+8p!#dI9!zUA!#52+!|d,_!|Z&a!|Z0f2!tD0!%km$!|\+!tS&!|W3!$5_$SD6!un,a!|Z5p!&eF%!|_+!uBU!$E0$fW!|]%a!~Z%2`Q1|fS!|^/i2k4POSTpB112ki2l2PC!s2$l!z]$S!xj&!sd$YQC!&%,+Q!xX$}!#kp@_!#3>1_!#766[!xO3g03iA!y<,g03icSD7!#71$!s>+3QD4O2QD6Q2xQ!sD/b!sD%!tu%V!zn0@O2SD8!z\&9!u,,1@!|C$:g03jFSD!'%B%f1!u0,d!wl5Q<@!vr$!+a@1P!sB$!zn;!y2$Cp+03Bp+03A!zs+<p+033p+03!yn$1p!#?5/!xf<!#6E+!zx,c!zn&e!zn0!'$n43CO2SD!-TG$SD<O2!te0!%df$!{<+!tt&!vI+Q!vD+!xN-!%F&4D=O1!tH'!#UC'D>QD=!vU2B!x{$!-\N&!{b+!v4Ufg!{b%!{`%e!{`&dQ1|fW!{`1m3ERR!{S$mf1!yV,c!yV$SD?!&aw%1iQ1CQ<!/??%fX!va0BO2SD@!yh&A!yh5QD:Q8WO1SDB!yF&b!yFPFp+03Ep!yP0!#5E+!#EP+!vBK!#5@+!#>~+eQ!+\>'!yC>EO2SDC!yC&DO2SD!te1!&2<$Np!#Es&!tt%!v#-BQD>Q8W!xf9Fp+01Bf}!#w+$fm!uTU!#vy&!xf%g!xf&fQ1|fY!#?$0112mi2n2He!s2$!0Su$P!#P=&!'uy&i!#gY%i!+T&'!xm$W!v30!v'$F!xm&G!xm7!xe'a!xeD1X!s]%O1Q1{!s-&!s6&!y$~!y$<Q1iO1SDH!y+/!xaQf0!x`;SDI!xc~!xc8012RQ7w!vq+DB!w4,!xG$YQ1HQD!/K<%DJ!x:5f0!x9&c!x9ASDK!#E[%Rf0!x9'g03kfQ2U!#sO<!#sI2!#cJ$!#c-'!''k\@B!#\VG!'-8%o!s2$A!&j[%<CO2!#`,,!#\&:!#Z,&!,@{$!s1&!+qJ$f0!#X-,!#p>5O2SDLO!0DF&XQ!#6C,!zM$!vx1M!|6&:Q=CQ8W!+O^$DNQ8kQ8l!+=i58W!+=e'SDOQ=L!s[$!tC$PO6SD!'Nu&DOQ8oO3SDR!'^8-3Gp!}#5!#EH+6!znT!#C#+!#Lh+fQDHOFSDS!#6x;FO2SDT!#6x%UO2SDV!ta0!+gq,K!tp,Q8Wp!&B9&Cf~fz!#U8$!u/U!#Uj&!|r%h!|r&gQ1|fZ!|r'Q=OQ!+Hi1!s+BhQ3u!'#h$DW!-JN'DXQ;!/7u,!'$}&31O!,i:%DY!'%<,!#:1$Z!s~4!sE'5!s\+[!,=[+!sG-2!/9G'D!'HG$D]!''@27!,{W+3?O2SD^!sm6!/<?'D_!+H+$!t_;3!sO+`Q74Q77!tD%aO4SDb!'+'8!-Zr&p!#F<&c!s~60!s~+d!v=/DO2SDe!t\<4!s\+fQ8e!-[o%SD!,l@&DVO2SDh!tb6!sk/6!sk+iQ8y!v;6!/;J'DjO4SDkQ<W!ss<2!sR+lQ!/<e/r!s=&mO4SDnO4SDoO4SDpO4SDq!zT%!'Sz2;Q!'ZG+O2SDr!zs5O7Q!+Nv1?P!+Nv'DsQ=UQ!+N#U!u+,!'3`%!-HB&DtQ<KQD!/C--!~9%!0FS&DiQ:6QDj!wN%v!zJ36nQDcQ!xQ$!+qf'DfQ6mQ6p!sY%wO4SD!--~9!-U1&p!#@D&yQ!|[$!|N+D[Q90!-UC&D!0Es3!#4<'GO2SD!#Wp%D|O2O2SD}!ux:!t?'7!xG+~Q4JQD_O4SE0Q!+yp'D`Q6kQ6iO4SE1!'3@'2iQ!w}%hQ1|f[!#=f,!$`[$CQDO!-'4&!#7\$DSQ!x~'!x_7!'ls9!'ZC-!s5-9z!'Yu,E2!'Z03E3!']S%E3O2O3SE4g03mJQ4SQ2y!'][:!sn$!sT$5!sI'!0>e,9y!']y%4VO5SE6!#6O5D!x6-GO2SE7QDaO4SE8Q1|Q!{y$E9!{y9!u^-:@!u;':!|3-E;!|37SE<!'\P/E4O2SE!'li2DrO2QE=O3dSE!'li0E4!'\P'E!'li9!u`$O!s~$!'li/!sa$E@!sa$Ag03n6SEBQ1!0>>+Z!'\,%DVQ4cO3SECQ2?Q32g03o_Q19g040H!s-&ff0O1O4i2o2bs!yW$oSED!vf$Q!~=%!0>3,Q4hQ!+v]'E5f!-S'&!|m/DzQ!{`2D~Q8y!{E&EQ<TQE1O4SEF!{9$5!{9%!u#&r!'gH$EG!{G'O5f[O!0>F2E<O2SEHg041fSEIQ1EfZQDUfH!$AL$3GQECf!0wc$!00$0B!y6%!$?<$EJQ4sQECQ1HQDT!09E$EK!s4$U!0+0%v!u^$C!~N,DU!/j1$ELO2SEM!s?&EK!sS8!#j2$DVO2SEN!/fy%QEMQ4yQDVQ!0<@%Q4z!s|'!,fO1EL!th'}O2SEOQ!0;v$EOQELQ51QDT!0;q0Q52!u>%!0;l%!0;a$SEPO:Q54QEHO1O;!~q,!{v'!{E7!+0jB!'h,7!s>'7!/z'$EQ!~z5!,_o4E!,_o&E!,_o$E!,_o0!~e/E!,_o&!sA6Q!sA,3c!-@f%!s/$!s{%UO4SE!-UX0!~x%!z_&gQDuQDo!#6`&!#;~6!~q1W!#;~7!~n0TO2SE!-UP2E;O2QEX!}q$Y!~n1!,`j'SEZ!~n:!-UV'E[!~n0TO1QE[!sa$\!#=0ADv!#6#+HO2SE]QDwO4SE^!}x04JQ!}V%!}T%!uf%!#9g;!+,i$DV!+:++EUO3SE_O3SE`p+03F!|,'`!vy&D!v=$a!sB8!{\%2!|v$bO2SEcQEa!sK7!$<l$SEdO2SEeQEc!sK6E!$bo$O2QEeQ4N!}0&EU!}0+!sD$!}02d!tR&!0F8$!t3%fO2SEg!};'gQEd!};,2E!};+!sn0bQDTQ8NQDTO1SEh!0FO$43OSEi!#@v$1O6SEj!+@;,!#4m$!+qX/Q7lQ7t!ww%1!+0/1D!t<%!sM%iQ19Q<@Q7mO3SEk!s[4!'F{%!#8&'!s]&n!t+6!'x=$!s>%GO!+QI+D{O2Q!u3%G!+0A$HQD{!#R>$8NQD{!s;$4b!#AL&!+yf$ElQ4y!s6%!-y2+Em!u-0El!+yh$En!tE,!'xr%Eo!#Q5/Hp!#Q:4Ap!#OH&!$#g6!#O1@!#m;+!#g]+gQDH!+0R'!|&2E7!|&&SEp!|,=!+{V/!sO'!w/+!|]7!+{c2EWO!+{c&Eq!+{cY!s+&hQ3!+yT%Er!-_i'EsQ<LQD`O4QE7!#=A+:`QD!+2b$!#3/'IO2SE!-Tq07;Q!#GR&!,-7'D[Q7Y!/;`%O!'S}9!-kv&p!#gL%Eu!#Ir$!#Ie-9H!-l0%QE]!uD:!si'8!#Gi&EvQ8yQDdO4SEwQ!,93'DfQ7=Q7@O4SEx!#Gi+j!#|7$iQ1|f\!#5#5!zQ%!{,+H!{,$!z^&y!x4,f0O5g0455SEzQ1E!%9j$dQD!%gR&!$ZN4R!$ZN23H!#cv/3SE{f:fF!'Q9~!'Q99!030'!$PJIE|!tg&!'Q'&64!$O]7E}!$O]-JO2SE~p!#[7&a!$O_6SF0O!$/6&!vq&1HQD|Q2BQ57QE{!#<t%F1O4Q2AQ!$,c,!vp%2SF!$\U$HQF!$]B%F!12N%F4O3SF5!sZ&!sM%F!%m{$SF6!'p8/V!#d6%!'md,!s9+!un$H!s7%!/Sj$SF7!'pH1F8QF2QF2!$/^%F2O2QF4QF6!0#~bF3!u%$!s|%3!0#~$2EQ!1?B$!'OdN!$CYD6P!#dT'!'O5?F!1'$+f0Q6S!#mg%9SF!076-3KO2SF;!1&q/!xb&O4SF<QF5!#sd&!$]+0IO2SF!-W=$!x5&>!sL$!y9$^!yd$!$-b,1QF=!'WQ$!sF$]p+02fQF=!#dT$2xQ2yQ2x!#mU%38!%]AB!s/~!s/'!%;00?!#mq$p+03\p+03[p+03Zp+03Y!'Dc'3Up+03T!#yc%@Q8WQD>!#y\0!&lp33K!}8$!vo$p!#<79!#|x,!%ci/3=!#5M%\O1p!#{9$!%4f1SF?Q!%%^?p+03[O2SF@!$V1$F@!$0p@YO2SFA!#n8$FB!}_$BQ!$Y523;!}3%CQ!$xN,!s;'DQ!%4v538!tH$SFE!#j|%0!s~$!#o>&!vo&p+039Q4i!$$m3!$tV1!s$%!z7$!&OMe!s-$!'D|E!s-$d!s-&e!#>ED6i!,l1'FFQ<TQDi!#=v-JO2SFG!#<S;:!#<S&FH!#`:&!sd/LO2SFI!sd07]QDeQDf!+av-Ev!#_0+O4SFJ!#>_89JQDZQD[O4QEt!ta<9!ta+KQ:6!-d\&FL!sH,KO2SFM!v07!sm-;!sm+NQ8yQD`O4SFO!#b#,~!#b#&SFP!#>}+m!{r&L!#CO$lQ1|f_!#[a,FQ!#Go&g046WSFR!#3p~!#3ph!#3k,p+03X!#3p+Tp+03SQ8W!#3W4!#3RKp+03A!#3W0<!vc&[!#3W$!%GYM!#3$'ZO2SFS!#3T%S!#3T@XO2SFT!#3T%UQ1HQFU!#3T4:!#3?$V!#3T/!s;&W!#3T77!tH$SFX!#3T+U!#wR-38!#3;~!#3;\SFY!#3>DDm!-]~'FZQ<W!}N2FKQ;{QD!,z?$!|{2!#qY-CO2SF[!#K1$!,0Y'D~!#pn+O4SF!,;,993!#3Q'!#J+'EvQ9n!-39%SF]Q!#4j1FH!~'$lO4SF^!#t$+Di!#se&SF_!~',!#Sc&K!~'%kQ1|f!0}r-F`g0485SFaQ!}r~!}rT!#8CEu!+pr&Q!'}E+hQD!,`h%Fb!#7k-!|,$c!sl1h!w8$!sR$d!+S#+3hQDc!s=&e!#8X0!}F$f!sk0<!-eP+3RO2SFg!t+-!#{1%Fh!'|s-fO!,1g1hQD!sO'iQ<^Q9p!yI'j!yI9!,Va&p+03SO2SF!08#,F[!sq&!#sw/WO2SF!08#3E7!sR&nQ=<Q<I!tC%o!s],YO2SF!1=\9E!042%Fq!#xP/D!,s@%FrO4SFs!um,bO2SF!#;73D!#TZ%FuQ<H!,so$Fv!zz+3;!zz&Z!#6B$:Q1|fm!#VP,!#8+'!#8#,!uf$!#8++S!w`$!#8+7!#8#Kp+03@!#8+0!th7!#8+,SFw!#8/=F!0Dg%FA!#7z@!w}$x!#7z%yQ1HQFy!#7z49!#7e$z!#7z/!s;&{!#7z76!tH$SF|!#7z+y!#7z/7!#7z8SF}!#7}~!#7}>SF~p+01WQ!#4U~!#4U?!#4LQ7;!,<p&Q@TQ!}E$!}8+Fn!+pY+3hQD^!{k%G0!#9_$!}$1<!,N-+3QO2SG1QFr!#3W-e!#3W'FuQ<eQ9!,L;%SG!/Sw9<dQFgQ!#4D/3VO2SG3!sn'iQ<wQ<M!sl%4Q!#671FdQ8yQFeO4SG!/+%,aO2SG!-LM&FbQ<L!,}:$G7!~/,!#eJ&Y!|E%9Q1|fl!~/7!~&-!tm$!u_$!~2'!zb$Q!~28!~,Lp+03?!~21!tk7!#C8HFT!~/&T!~/A!w+$!$PX%G9Q1HQG9!~/58!}r$G:!~/0!s;&;!~/85!tH$SG!%%q&0!s~$!~/-6!~/:G=!~/~!~/8p+01S!}|~!}|9!#?ARn!,V&&Q?h!|8%!|'/!#OZ'!#N&->O2SG>!~$&?!~$%!|F1<U!sT,PO2SG@!|S$!|P,dO2SGA!|P-TQ9J!~''B!~':\Q!~p33UO2SG!+Zc&FuQ<[Q;~!sl%DQ!#>F1FnQ8yQG0O4SGE!tY,`O2SG!#m7&FlQ<K!-}m$GG!~',9!|>&X!|>%8Q1|fk!~'7!}~13!%-@$!t4$!~-%Q!v0$!~-8!~%Lp+03>!~-1!tn7!~-Jx!~-&x!~-A!w/$H!~-&I!~-$I!~-57!}q%J!~-0!s;&K!~-84!tH$SGL!~-,I!~-05!~-;M!~-~!~-0p+01O!}~~!}~0!#<jR5!,mD&Q?C!|&%!{u/!#Na'!}u/=!#Xy&GN!}r%!|51!-8,&p+03!x\$O!|B$!|?,cO2SGP!|?-W!-3_%O4SGQ!}r:bQ!~b33TO2SGR!sn'bQ<aQ:c!sl%S!#43+!sE&i!}r$?O4SG!,A&,_O2SG!#?F&FhQ;{!-Mb$GV!}r,8!|&&W!|&%7Q1|fj!}r7!}m13Tp!&Xq&_p!&sQ%3P!v3$!}u8!}pLp+03=!}u1!tq7!}uIG8!}u%G8!}uA!w2$W!}u&X!}u$X!}u56!}`%Y!}u0!s;&!'5k733!tH$SG[!}u,X!}u04!}u;\!}u~!}u$p+01K!}m~!}dV6z!-%s&Q>r!{t%!{g/!,z>'!}d/<!}d+]!}d$!|#2<I!sQ,NO2SG^!|4$Q!#Q7'Fh!#P~&!|i%_!}W:_Q!~G'!#Sk'Fl!#TS+SG`!#3`+!sE&u!}J$NO4SGa!#W?+FrQ;}!-sj$Gb!}=,7!{J&V!{J%6Q1|fi!}=7!}813Sp!'3m&^p!'Q7%3!|C$N!$To%V!}@3!};Lp+03<!}@1!tt7!}@JH!}@&H!}@ASO2SGc!}@&d!}@$d!}@55!}'%e!}@0!s;&f!}@8!tH%SGg!}@,d!}@03!}@;h!}@{p+01G!}8y!#;mR>!-?[&Q>U!{L6wQF!#;R$!{I2<M!|l,MO2SGi!{V$Q!#Oc+r!#Oc&!|3%!#]^:XQ!}O+!#^u&Fh!#Qy+SGk!~h,!sE&b!|l$]O4SGlQ!+\z'FeQ:!/S~$SGm!|l,6!zv&U!zv%5Q1|fh!|l7!|g13Rp!'=V&]p!'Zx%3N!ud$!|l&Up+01Q!|o1!|jLp+03;!|o1!tw7!|oJW!|o&W!|oARO2SGn!|o&o!|o$o!|o54!|Z%p!|o0!s;&q!|o81!tH$SGr!|o,o!|o0!%{g9SGs!|osp+01C!|gp!#:gRl!-L/'GtQ=x!{A6[QFH!|a%!{>1;~QFI!{>$Q!#N4+e!#N4&!{s%u!|T:UQ!}7+!-HS&Fr!#PJ+SGv!~5,!sE&lQ8y!~;$SGw!+gC+G0!#yb&SG!$8[+35!z[&T!z[%4Q1|fg!|T7!|O13Qp+!+L7-Xp+03Mp+03L!|T&Tp!$~n'!|W/!|RLp+03:!|W1!tz7!|WJc!|W&c!|WAQO2SGy!|W&z!|W$z!|W53!|B%{!|W0!s;&|!|W80!tH$SG}!|W,z!|W01!|W;~!|Wkf~!|Lg!#9{R3!-SR'H0Q=Y!{06aQFK!|C$!{,2:cQFM!{,$Q!#L]'G0!#L]&!{b$H1!|C:P!|~,!-7d&Fe!#Ns+SH2!}o,!sE&h!|C$HO4SH3!,5:+G?!#wR&SH4!|C,4!zG&S!zG%3Q1|ff!|C7!|>13!{u$!#Mq'1Wp+03Lp+03K!|C&!$ql01G!|F,!|ALp+039!|F1!t}7!|FJn!|F&n!|FAPO2SH!18X%H6Q1HQH6!|F52!|1$H7!|F0!s;&8!|F72o!tH$SH9!|F+H6!|F0!$4C9SH:!|Fcfz!|>^!#9RRw!-]b'H;Q=<!zz6^QE!24:$!zw29pQFG!zw$!#KU+G?!#KU&!{T%<!|5:I!|p,!sa+0!#MQ+SH=!}a,!tX&r!|5$KO4SH>!#|D+GNQ9Z!/{c$H?!|5,3!z6&R!z6%2Q1|fe!|57!|013!{g$!#Li'1Vp!$=T'!|5&!%,:0!%+b&!|8&!|3Lp+038!|81!u$7!|8Jy!|8&y!|8A!|0$!%8'%HA!|8$A!|85!$G{$HB!|80!s;&!+'s72n!tH$SHD!|8,!%%l0o!|8;E!|8[fv!|0U!#96R<!-kF'HF!#Kz&!zl1eQD!24h$!zi29]QEt!zi$!#Jh+GN!#Jh&!{F%!2509<M!|b+G!$}s&G?!#Ld+SHH!}S,!|#&eQ8y!}Y$SHI!#xN+G]!$T~&SHJ!|#,2!y}&Q!y}%1Q1|fd!|#7!{z13!{Y$!#K|'1Up!$9|'!|#&Qp!-xr/Ep!+qZ%!|#$!{zLp+03!''j0!u$8!|#IH5!|#%H5!|#ANO2SHK!|#&L!|#$L!|#50!{j%M!|#0!s;&N!|#8m!tH$SHO!|#,L!|#0n!|#;P!|#Sfr!{wL!#8oRp!-v?'HQ!#K/&!z[1!$FU$!#9,-!{n&JQE]!zX$!#J&,]!$Df+O4SHR!{n9;~!|Q+Gi!sa'N!#K~+SHS!}B,!sE&0Q8y!}H$SHT!#vI+FN!$F}&SHU!{n,1!yl&P!yl%0Q1|fc!{n7!{i13!{H$!#K>'1Tp!$1f'!{n&!%K-0!%Ix,p!{iOp+036!{n1!u$7!{nJ!$O_%H!$O_AMO2SH!1QK%HW!{n$W!{n42!+#d$HX!{n/!s;'!&o=8l!tH$SHZ!{n,W!{n0m!{n;[!{nKfn!{fC!#8MR7!/&`'H\!#JI&!zJ1!$Bt$!#8c-!{]&3QE7!zG$!#ID+FN!$Ap+O4SH]!{]9:c!|@+!$O@'G]!#K@+SH^!}1,!sE&?!{]$iO4SH_!#t1+FH!$Cl&SH`!{],0!y[&O!y[$2oQ1|fb!{]7!{X13!{7$!#JX'1Sp!$/9'!{]&!#JX,p!%=9+p!{UOp+035fr!{Z/!t}7!{ZJK!{Z&K!{ZALO2SH!1X_%Hb!{Z$b!{Z5!+6t$Hc!{Z0!s;&d!{Z8k!tH$SHe!{Z,b!{Z0l!{Z;f!{ZCfj!{R:!#8$R|!/5f'Hg!#I]&!z60<HQD!-{m$!z328!$}O$i!,qw-FH!#HX&!zh%h!$Jv9p!|++!$L$'FN!#JT+SHi!|u,!tX&!$U{$[O4SHj!#qn+FKQ6s!0i|$H!,C#+2o!yJ&N!yJ%nQ1|fa!{I7!{D13!z{$!#Il'!#OJ$!$+T$!{I&!#Il3}fyfup!{DOp+034fqfm!',?+!t}7!{IJV!{I&V!{I8F!%Oc%Hl!{<$l!{<5m!{#%m!{<0!s;&n!{<8j!t;$SHo!{<,l!{<0k!{<;p!{<;ff!{41!#7NR@!/<,'Hq!#Ha&!yp0!$vj%!#7d-!{'&9!$^0'!#G\'FK!$u\+O4SHr!{':]!{f+!$Rb'FH!#IX+SHsQ!$`%1G]!{'$fO4SHt!$wb+Ev!$wb&SHu!{',!$|{&M!y+%mQ1|f`!{'7!z~13!z]$!#Hp'1Qp!$%b'!{'&!#Hp5xf!t9$!z~Lp+033fpflfh!{''!t}7!{'Ja!{'&a!{'8E!3</%Hv!{'$v!{'5!+OO$Hw!{'0!s;&x!{'8i!t;$SHy!{',v!{'0j!{';z!{'3fb!z{$!zr1FQ!we,!w`13!w?$!#Dg'1Pp!#|/'!we&!#Dg6fs!w`Pp+032!%zX&!we%!$df6!$9gI;!$9g%;!#3j8=!we&{!we${!we5!+[,$H|!we0!s;&}!we8h!t;$SH~!we,{!we0i!we:I0!we'f^!/WA%38QF`!wT,!$q>51!#d'0!#vl%!wT&!#@^3fr!wLPp+031!&,]&!wQ%!$^4BI1!wT>E~!wT%E!%{j8F!&Hy%I2Q1HQI!'cV/O3SI!wW$jf^O3SI4!wW0!s;&5!wQ$TQ1Ef^O2SI6!wa,!$x;$!tH$SI7!wa&^!t3$!wa-h!wa/SI8O4SI9O2SI:O2SI;O2SI<!/[0$38QI1!/[0$I4QI<fF!s1$5QI;fE!s1$6QI:fN!s1$7QI9f0f!#Gd%!s$E!#AM%F~O2eO4Q<!-8|$iO2g048OQ1iO1O6!%hU/!$wH6!#|g+!x_Qp!%qx/!%^c+j!%4J$F`O3ei2p2STpB212!37w$Ni2q2FR!s2$qOBi2r3sf!%b9$rOBOBOB!s2%!s+$mQDBQDLO!,DO$!3Ab$np+01d!|Q$1_O7i2s2e!%$M$sf0O1QCYQD?O!%gE&VQ!%y#6QD:!%xo+!%xaM!%lZ,3:!%s~%eO2SI=!%lb7!$2Q6!#JD+!vm6!%u{A!&0P+!&77+d!%y+%f!%rgBDO!,~_'I>!tb0!#]i1!tq&!%l~1!vM%fO1!%rg8!#<S-fpfl!uWU!'5U$f\!#3E$f!%c6%eQ1|fX!#7i-!xY$!%m&0:!%zf+O1SI?!%m91!%hl/!%m-4!%x$C!t@%f0QI=g0491!t9$!/f0~!/f0C!-lk'!,X//I@!%6EF!%m8%=!#60$!/ex$IA!%7/'IA!,XiCIB!sh$>Q<R!,X[/IC!}L%hp!$H]$!%0S52SID!%mL'WQ!%vz/W!zg%!+5^4!%mQ+D>!/8&3D>!%DB1D>!/7+,!%mi+D>!%mi+IEQ=L!ss$!/6_-IEQD>!-Lv4!%w`~!%w`/p+01gO1OFSIF!%w_OD>p!%w<~!%w</!%mHV!2{p%SIG!1E='IHQ;}!%dC$D!%AA,!/}c'!%hY-!1z]&O4O4SII!%e63zQG>QDj!/AU$!sq&lQ6yQ6|!sY%JO!%Cr96uQD^QD_O4QF!%&p'`!#Ss&O4SI!-89&DE!$s;1D[!s@'>O2SILQD\O4Q!/e_'DYQ!2%k/E!um&!$fP$INO4SIOO4SI!%qK%!%c}$!%{G2Q!%iDC!%n>-DgQ!%lf1DiQ4J!v9&WQD!#hZ%p!%e?;!%E7,!{s$!%ey,IFQ!tz?QE4Q!%c~7IIQDuQIJO4SIQQ1|Q!um%R!sq%!%Zy$!um3SISQE>QE?QEAQ!%ao0Y!%_n&E!%ao$ITQ2?Q!%aE$FQ!%aEL!vUCIL!vU0SI!#jp$5!vZ%!%a4$g!%a4$ZO!%a42ISO2SIVQ!%a/$YQDDfG!%a/%FQITfD!%a/:F!%a/$Q4sQITQ1HQD!2sK%IW!s4$D!%a+-IT!%Vg,D!%a+$IXO2SIY!s?&IW!sS81F!v`%O2SIZ!%a+&IYQ4yQDE!%a+/D!%a+6IX!th'}O2SI[!%Vo%I[QIXQ51QDC!%a+5C!%a+2!%a%$IV!%a%,IFQ!y-?QETQ!%^a1I!$Zu,IKQDZQIN!{H'g!%RS%!|b4EYQEZQ!%\v=!%__14JQ!xl%!xj&W!|F@!%\X%EQE_O3SI\p+03E!wK'!3L~%QDCO2SI]!sB8!vz%2!x<$^O2SI_QI]!sK7D!%J2$I`O2SIaQI_!sK6IZ!%\J&IaQ4N!xN&!%\J'D!%\J6I`!tR&EfO2SIb!xN'bQI`!xN,!%\?9I^QDCQ8NQDC!0Nd$!%Z&%E!s4$!%\40F!%\4:GO!%\43T!t1$!sM$!%[~'!sM,!%[~,F!sv-n!sv6!%[~-!|}$QEaQ!%^',QEbQEh!%[i-F!%[i$Ic!%[i%FQ!1vr8IcQ7kO3!t&,!#?15!&,o~!&,o+!#?1$hO!-e;+!%gr4!{9%SId!{<=!%[g/!sO'!vp+!{l7Q!%[MC!%]@4!#6w/~QIL!#<~$!%q;%!}-'i!#Y%&!%f_9!%_{-f0O5Q!%X>$Z!v4$QD!%;7&!%X>4Q!%X>3G!#ES/3SIef9fE!#Ie/E|QE}f0QF=p!#CQ&`!%U~6!%U{'!tV&!%g9%BQ57QI!-w^$2O!%Ux,D{Q!%VF%CO2SIfO3SIg!sB4!~T$h!%U`IF8QD{QD{!%T<%D{O2QIfQIh!%U:bD|!t[$!s|%|!%U:>F9QF:f0QE~!%S^8QIg!~E&F4!tR$!vQ$!%Rs$!%S;02!%S;,\p+02eQF2O4Q50Q2x!&Q2%!+OS$SIiQ4!2fq'ZQ!0,I%:!-HK$SIjQ4:O3QCY!vG%f2f1O3SIkO1SIl!&m&%CYQF7O1!sb,2f1O2SIm!sb$!sK%SInQIl!sI,!2/a$!sF,g04:!3t;%!2-b8!uS$!#>}&!t}%InpB1!s;$1121!#Mi$lQ1i!'3S?!&}H1=QC_Q1CQC`!&}=-Q!-H44!#Q]D!&uW9!%Z:E5{!#Pp&6SIo!#Pp+o!07jG!%ZI%1iO3!&r=,!%]f$!s<1!#Q;-!#3-$1f=!#Q56!s+$!&?g&!}f%NO4!x+&4:QIiO3Q7w!s4&!%Yx~!%Yx\!%Wk$!%VM$!%V>-!%V+F!#Si&2=O2!%V6~!%V6t!%T;-FL!%IA2FNQI!%m?%<[Q!%RgNIp!#>X'!%Rb~!%Rb~!%Rb/D>!%Rb~!%Rb9!%QD$!%Q5-!%P{8!z>,<!'kL<!wT$!z0~!z0L!%OU,!%O$7IL!%rw$<aQ!%NlNIqQ!%Ng~!%Ng_!%Kv-Fo!%@V2FqQIL!%'S$FtQ!%I\x!z~7!%I\}!z~&z!s+$!%H9,!%H#8!z~,;!z~~!z~XSIrp!%H+~!%H+[!%FA-!%E_7IL!%#X%6Q!%E>{!yl7!%E>~!yl$!%D,$!%Cv-!%Cd8!yl,:!yl~!ylPp!%Ci~!%CiR!%An-!%A47IL!$|%$GFQ!%@k~!y[7!%@k~!y[%J!s+$!%?K,!%?98!y[,9!y[~!y[Hp!%?>~!%?>I!%=F-!%<d7IL!$xj$GUQ!%<C~3O!yM8!%<C~!yM%Y!s+$!%:{,!%:i8!yM,8!yM~!yM@p!%:n~!%:n@!%9'-!%8V7IL!$uc$@OQ!%8B~3N!#wi%!%8B~!%8B8!%71$!%6z-!%6h8!y?,7!y?~!y?8p!%6m~!%6m7!%5E-!%4p7IL!$r\$@TQ!%4\~3M!y-&!%4\~!%4\;!%3K$!%3<-!%3&8!y1,6!y1~!y10p!%3/~!%3/-!%1i-!%1<7IL!$oU$?hQ!%1$~3L!xx&!%1$~!%1$>!%/o$!%/`-!%/N8!x{,5!x{~!x{$!%/S~Q!%-5-!%,`7IL!$lN$?CQ!%,L~3K!xg&!%,L~!%,LA!%+;$!%++-!%'r8!xj,4!xj{!%'wv!%&Y-!%&+7IL!$iJ$>rQ!%%p~3J!xY&!$7K0!%%p~!%%p6!%$_$!%$P-!%$>8!x\,3!x\s!%$Cm!$~}-!$~P7IL!$fL$>UQ!$~<~3I!xK&!$~<~!$~<D!$}'$!$|t-!$|b8!xK,2!xKk!$|gd!${I-!$zt7IL!$c[$=xQ!$z`~3H!x:&!$z`~!$z`D!$yO$!$y@-!$y-8!x:,1!x:c!$y3[!$wm-!$w@7IL!$gK$=YQ!$w+~3G!x%&!#<8,p!$w+~!$w+5!$us$!$ud-!$uR8!w~,0!w~[!$uWR!$t9-!$sd7IL!$lu$=<Q!$sP~3F!wm&!$sP~!$sPA!$rL$!$r=-!$r'8!wm+!,2}T!$r0I!$pj-!$p=7IL!&Dm$<wQ!$p%~3E!w\&!$p%~!$p%A!$n}$!$nn-!$n\8!w\,!,=9K!$na7Ip!vE,!$naL!vE%!$na~!$naA!$m]$!$mN-!$m<8!vE,m!vEC!$mA-Iq!v4,!$mAL!v4%!$mA~!$mA:s!v4%!$l:$!$l'$!$ky$!$kg8!v4,!,Jl3SItO2SIuO2SIvO2SIw!$kl+s!$kl+w!$kl+v!$kl+u!$kl+tf1f6!}a%!s$E!#7b%Ir!$kl&p!$7x%O2!0J},!$g_-!$'y6!#Uz+!w,Lp!$De&!'ao+!$\k+i!$DV%kO!/MJGIM!2MR'Ix!%/W&!&RP/!$Zo%!$~i-!s+%6uQ!&vD&!%-R'Di!$Y]+!$Z=:8gQ!&TC&!&xN-!%0K'!&_f2FKQIL!&xA%!$[P'[!$[P&SIy!t;%!yz%!z1%J!z1%jQ1|f]!}</!/Sw$!$nq%!s+$q!$nX&!$nd5I?QID!$nd&i2t3Hne!s3$tf0O1i2u1rn10212K12u010211!1D8%4f2!$AL%K!s+$u!xv0!#E[6!xg+!'m+Lp!$mM&!'}T+!+U++^!xv&`!$mWB>O2SIz!$mZ%!tb0!~s/!tq,Q@gQD5O1!'Q;+fj!,Em$!u/Q!,:N$fV!#33$`!$bu%_Q1|fR!wy2012!5%9$lp!-O$'f1f3O8i2v3zhW!w&$v!s+$lQ@i!}5,!sb/!$C6$n2011000010!$m3$000i2w2WM!sX$wi2x2MU!s2$xi2y4zhS!'XB$yi2z4zhL!s4%z!yS%!tG%i2{3zhS!s3${i2|3zhL!s3$|f}f=!yW&ki2}3MI!$DI$}!t[20!t[,!sS'~3WMc!s3$~!sSBNi303MU!sS$30!sS'1!sS<11E!sQ$1!sQBki323x13!sS$2!tS7!sV%!sS'33x12!sS$3!sSE43x11!sS$4!sSE53x1!s3$35!sSE62x9!sR$6!sRE72x8!sR$7!sRE82x7!sR$8!sRE92x!xd$39!sRE:2x5!sR$:!sRE;2!+<g$3;!sRE<2!+=I$3<!sRE=2!56+$3=!sRE>2!56f$3>!sRE?2x!w~%?!sRC!s+$1!sLHeO6i3@3HsppB213@i3A3E!s3&A!}-$S!#7o&Q>}g04;<f!$Qr0IBQICf0f?f:O!/N`62O6!#8e+!s-9Q=Fg04<ef!+`j0!5AS%\Q3VO1SI{O2!4?P+!s4$!5AH%_Q1`!s7$SI|O!+?H/!4?X/I{!4?X2!4?U/!sb0125Q1!$zPV!$xu,!$z[9!$yyH!/p]+1!2T'$!+I@,!$P%E<>Q1ZQ!1S5&I|!#Fc$!uS+9f0f=f8O!4$3A!x&7!1<|+E!1<|1g04>ISI}fEO1O6Q<l!#C@-<Q;xQ<kfu!1I+%tQ1|fD!#::'8SI~g04@0SJ0Q!1H:%<qQ<pQ<pQ1Sg04@nSJ!%yU%21Q1:Q2OO2O1SJ2O6!tJ$AfSJ3!t1=!s|4J2O=!%1p0!/&s7Np!#Ou&Dp+!1PQ=zfuftfqfpfsQ<Sf5!$b9$<QI~Q<<f!2=,%!#<n$nf9!v9%0!/nn&2!$XF'!#<8,!sF$Q!s+$P!3_g$CQ<G!#Nw&9f6Q!1a6'1O2O!,2j&!$Ze'!'Bp$!1a701O2!1Y8%!1`e%!uv0!ug$Qp+!1Y7Z4CISJ4!'{w%!1U=2!tz'3!tz'!1UE$!s='!#p_$!1UM%!u:'5!u:,SJ5!u=,!1Uc+!u=$SJ6O!1Uh{J4!1Uh%J7Q!1Pb7!t{'4!w77!1Pu+!w7'1ZQJ5QJ!z8'J7Q3<Q<g!v$$Y!y=%!vU%!s|%7!s|78!s|%8!s|&!$`S2Ij!sV%Ik!$_i%J8QF7!sC'm!vn&9!#5z%J9Q!$[z$!3ga/4Dg!zY%f1!$_{;!$Un$!$bp$CQJ8pB1!s;$1124f0f:!/ys$!3im%!s5$O!5;S&2UQ1C!wy0!-BU+Zp+!0RjlJ4f0!}B'!1Zl7!0Rp$?G!0RO+!#N%+!0Og=!zt%y!wE$!0On5!#41$!0OO18Q<AO2!$YE%OQ!+{{'!1Vl,Q8!/s\6!0a6$>t!0`x0!sB&XQ!0j}1!0U-0fx!tr%!0jo/O4SJ:O5f{Q<lfzQ!1M{-J!1M{;Q!+{e0!wx}Q2U!+{T&!y~%Q<tQ!1T@=]p+!0L5v!tW+SJ;!#UT8?B!/wy&Q:T!0B]'!sB&!0K>,@R!0OT-SJ<f}f0f|!w>0L!1R;JKQ!1R;'!tf%J<f}Q<s!0C6$0!s^4!1R6&<{Q!1Ql'<}Q<~Q=2Q!1P>-!1P$$!$wW$:EQ:EO3e!1P70=5Q=6O6Q=7Q=8O6Q!1O9'J;!tT1!0M$+!$ux-!sI$:E!0E/3Q!1NwO?gQ?hQ@R!w;&!0C4/?lQ!0B4'@U!0A@+O4SJ=!0@B>!1L_3Q!+%r'!v/%8WQ8WO3eQDOQDPO6Q!+%G0!-{z7Wp!zG'Mp!zGOf~f}fzfyf|!zB,QJ=f~Q:E!u72!%8{/!sI$=Q!uZ4Q=T!'wYY!1eO$!&MU&=zO4SJ>Q@TQ@U!0jQ7!0GE,?kO4SJ?O4SJ@!#]S8:0!0'C-@RO4SJ!1<J&?uO2SJB!sV0@PQ4J!0lA$JC!#7[&!#]E%1@Q=Qf~Q1|fN!xK6!'ue+!%&=&Q8WQ!1CN24i!|y'SJD!sP&!#[''2U!sV$O2QJ!%3d$:Q4iO!0wd&4i!sd$!0wd,8X!sV'!2Ks$!s3$!3X^'WQ=hO3SJE!2LG+!1CB/JEQ4i!0gX5!/&~6Xp!z&'!#F'+!z&K@f~f{fzf}!z$-!w4%!w|/JAQ!wR58y!wR&F!wR,SJG!wU<Q=nQ!1BA=!yn%!s2%!0Lh'4iO2SJHQ<!#dd$:TQJ!29P%!t7-q!xf4Q=sQ=tQ!1@TI@NQ@OQJC!t/%!02M0!01h&Q@I!%@,1@!|%$=AO4SJI!01P+SJJ!tg%AQ=!wx$!01S2!zR+!xQ$!zR-=|Q4iQ!1>07!18V&i!05:-SJKO2SJ!0_F'SJM!zr0!192-!vf%NQ!1:G'JOQJMQ!19xKJNf!19N&!t?+!18~&!+I<$!sZ%>@!sF/!|4%JLO2QJNg04EGQ1ig04G2!$}B?!+=F{!$|\'!sSA5{!0B31!+=3D1!~h$^Q1!4t#$!+=31!#Sa82!1;D8JO!va$e!x~&!%Q?+>D!s60!#3R$>EQ4iQ>FO3SJPQ>HQ4i!1:Z3JPQJL!#3R5!-VC+!#3W+Yp+!0>ih!#3U2!}#5!#3O'JH!0=4&!}5-!|UAQ>LQ!18Z=!t/2!}x%JLO2SJQ!t:@>N!t:5O7Q>PQ>QQ!16xVb!#<-'?CQ>wO4SJR!&O0+@XQ4JQ=A!t_'!sa/:z!0?C'!#<^%SJ!0?p?!0BE$Q@OQJF!&vl&!}{&?}!#UB$!tt5hQ<T!#ta$JTQ8y!0_~$JU!#=#&O4SJV!v;%B!v;&AQ1|fP!#4~6PQJL!#<R0JLQ!15k;JK!+W^,JWO2SJX!#4y+Y!#<m2JK!14s&JY!#3_&X!#<m'JXQJX!15S5JL!15S/!sk'!#<u&JLQ>bO3SJZQ4NQJL!15E3JZQJX!|I6!/2#6!#Ls+!#Y4+!|NK!#W%$f}!0IM$@!|L@!yW2JQ!yW-!y8'!w{AQ>gQ!134=!t/2!|L&XO2SJ[!t:Ak!t:5O7Q>mQ>nQ!11BV\!|L,hQ?KO4SJ\!&as+JT!|L$!115:!{w2SJ]!|L>!}T&QGUQJIO4SJ!4H13!#x3&1aO!10|,J_!u47hQ<!&[6%J`!|d$zO4SJa!~#'O4SJb!vS%C!vS&BQ1|fQ!|d7ZQJX!|d->yQJXQ8W!#>d7zQ>2QJWQ>4O2SJ!4F}$SJdO2SJe!#PT/C!sO&!1/};!2k<%!s]+!#=c'eO!+wO&!y$%fQ>BQJW!1/b6Jf!sm/e!0zb%!u4%3SJgQ?3!uB'!}#,gQJe!}#6!/<,6!#UC+!#c:1!}+F!#Vt%~!0<t$A!}#A!z21J[!z2-J]O4SJh!{n$!xA@Q?9Q!1,A1J!$?2,J^Q!ya2J`!}0'eO2!#8V/!#La&CQ?<!t75O7Q?>Q??Q!1'YVd!}#+@TQ?oO!&uG,J`!up$z!z}%i!}#6!|R4jO4SJk!}&=!~2%QGFQJUO4SJ!0pI3@!3`,&SJmO2SJ!0p?:!'J;%JoQ4J!~S0!vI'D!vI&CQ!$%I1!|u+gQJe!|u+!#b~6cp+!09t~01B!#\_-p!y=-!v`-JlQ!u{2J!#MA&<@O2!urQ!~8'?QQ!1%y'Jp!tDK8y!0Zu$Jq!t?,SJr!tB?Q?WQ!0~87JiQ?[QJ!#Zi%JrO4SJs!sn&^!u27SJtQ?aQ?bQ!0{f=JiQ?e!s|0!sy&f!v,8!0{H,!tK+!sPAJt!0{NVy!|r,OQ@P!'1%-JoQJ[!vu$O4SJu!0zK5!|B4v!#:s=!}z-Ja!#DA1!#:p-c!%zV+Jw!#DV;a!u'%8y!#FF%x!~G'O4SJy!v{%E!vQ&DQ!+{U1!|v'!0yeGJu!x}$!uQ&!t&+!%Nf$!t%:!0yk&!0yO%JmQ1:Q!0yE,JwO!0yE3@c!++G$Jz!#<<+CQ!0y'1e!v;&SJ{!|@&SQ!0xw'dO!0j$,@c!#Ok$@cQ!0xm$Q!0xh$Up!~<%{fV!0xk&!s8$O2Q!0xi$@!5Ti%J|!0x\%@H!sn$GQ@!wZ$}!t4%!s<+!0x9%J~Q5lQ@HQJ}!sX-!0wv%@HQ@H!0wv%@HO!0wv&!s=$!0wvB@7!sp$G!%Vz%@G!0wV'!0u&,J~!#Tp;@DQ!0lD6lO2SK0O2p+01IQK0f5f6!|n$!0lDB!s+$T!$$<%!0l86J{O2SK1O2QJ{!0l88@JQJzO3Q@KQ1EQ!0k|,dp!%,n/^p!0:MR!&~$&Cp!#Rk/BfU!0kZ'!{y$!/F~1!t<[p!t40!#z^+E!#@Q,!#42C=!0kd+GFQJTO4QGA!~O4!'jE$QJ[Q?!&z:$!0j[4!#4p,JqO4!#4:=GUQ@XO4QGPQJxO4Q!0it;w!#3m'!#4j-!#:k&G!#8_%FQ1|fU!#A&,!0id,!w',!/Yk7Q8W!#EM$Q!0id4!wRU!#Xa<!~V%!wh%!#?<%J!%l6$DQ1EfV!sD$!0im3K!$\s$!sI-QJ|!0hn'Vf2!0dv2!sY+GQ!,0d&@!'>d%K!&;X/1D!$Ng0!sy&Z!sy%fe!tr1[!tJ%!0il3!t;&!sE&1cQJ!%d^$!sM&!0io0@]Q!0gK0hO2SK3p+01Ef~O!0gNI!t`&!,gk&K!0rR%!0gN+K!$T3+!0gN<@aQ!0dD0jO2Q!tZ%@O!0dDU@eQ@ff0Q@Gf|O!0b9F!~_,!zK,!$,~6!z3=!#3p%Dp!z#0CfV!0ar~!0arj!/&4&!%QF&!0@5,8WO1SK4!0?h~!0?h;@kQ!0>d0!0>X<!0`+/!0>X0!'7S%O!%J|~!%J|M!s-&!0^}0!v+$!/L%1!vk,!#sK+!zRK!#5K+!#sU+H!$'D,!0_%~!0_%f7p+026!zN,2p+021Q!zF7!vT2!zPB!zF1!0>NI@qQ!0=J0!0=>;!0]J/!0=>1!'R7%!zF~!zFR!xk~!xkP!0]J28!xp$!0]J'!0=`&!xk7i!xpP!xk1!0=3I@uQ!0</0!0;{;!0[k/!0;{1!xk%W!xk~!xkP!#4'/mp!/KZ4!vh,!$8X6!#4?@!#Bd+!#45+L!#4',!0[l~!0[l]:p+029!0[l'!0<F&!z57!vF,!z?G!z51!0;qI@yQ!0:m0!0:a;!0Z5/!0:a1!z5%Y!z5~!z5J!xZ~!xZG!0Z52;!x_$!0Z5+6!x_$!xZ8l!x_P!xZ1!0:VI@}Q!09R0!09F;!0XP/!09F1!xZ%Z!xZ~!xZH!#3a-!/K;7!ve,!$$s6!#3u@!#@z+!#3k+P!#3a,!0XQ~!0XQT=p+02<!/,C+!#:w$!y|8!v8$!#7/6!z-8!y|1!09<IA4Q!0880!08+<!/R8/M!y|6\!y|~!y|B!xI~!xI>!0Vl2>!xN$!0Vl+9!xN$!xI8op!07y~!xI%:Q!07#0!06s;!0U/0R!xI6]!xI~!xI@!#3?/!#<k$p!/Jb-!vb-!#Q$Fp!#3S/!#@6+!#3I+T!#3?,!0U0~!0U0K@p+02?!/,m+!#:D$!yk7!06i~!06i&A@Q!05e0!05Y<!0SK/X!yk6_!yk~!yk:!x8~!x85!0SK2A!x=$!0SK+<!x=$QK4!0Rv3!05N~!05N&AFQ!04J0!04><!0Qf/^!x86`!x8~!x88!~u0!#6e$p!/I}/!v_+!#UaQp!#?J/!#3#+X!~u-!0Qg~!0QgBCp+02B!/-7+!#9i$QK4!0Q:3!044~!044&ALQ!03:0!03-;!0P&0c!yZ6b!yZ~!yZ2!x#~!x#+!0P&2D!x+$!0P&+?!x+$QK4!0OU3!02{~!02{&AQQ!02%0!01u<!0NO/h!x#6c!x#~!x#0!~S0!#Gm$p!/IZ/6!v\'!#N^Qp!#>^/!~],\!~S-!0NP~!0NP9Fp+02E!/-Y+!#96$QK4!0M{47p+!01k~!yI$WQ!00q0!00e;!0Lk0m!yI6e!yI~!yI&!wn~!0Lk2G!ws$!0Lk+B!ws$QK4!0L>48!wsP!wn1!00ZIA]Q!0/`0!0/T;!0K-0r!wn6f!wn~!wn$!~10!{F%p!/I#/!#_f$p!#FVNp!~E'!#=r+!~;,`!~1-!0K/~!0K/0Ip+02H!0K/+!#8[$QK4!0JZ4!ug,!yBG!y81!0/JIAbQ!0-X0!0-L;!0IT0w!y86h!y8}!w]u!0IT2J!wb$!0IT+E!wb$QK4!0I#4;!wbP!w]1!0-AIAgQ!0,G0!0,;;!0Gy0|!w]6i!w]{!}g0!vN%p!/HL/!#Eg$p!#EVSp!#=-/!}q,d!}g-!0Gz~Zp!0,^+!0Gz'!#8$$QK4!0GM4!#?f6!y1=!y#1!0,1IAlQ!0+70!0+';!0FG/!0+'1!y#%k!y#u!wLl!0FG2M!wQ$!0FG+H!wQ$QK4!0Er4>!wQP!wL0!0'xJAqQ!0&t0!0&h;!0Dl/!0&h1!wL%l!wLs!}E0Ip!/G`4!#?r$p!#?aSp!#<B/!}O,h!}E-!0Dmz!wd$N!0Dm+!#7M$QK4!0D@4!#>l1!xxB!xn1!0&^IAvQ!0%d3!0%U;!0CE/!0%U1!xq%n!xqm!w>c!0CE2Pp+02O!0CE+Kp+02JQK4!0Bp4!#C16!wC=!w>1!0%JIA{Q!0$F3!0$7;!0Am/!0$71!w>%o!w>k!}%0!#4Y$p!/G|/!#Nu$p!#8mNp!}=&!#;\,!}3,l!}%-!0AnqRp+02Q!0An+!uE%QK4!0AA4!#=x+!xjG!x`1!0$,IB1Q!0#;3!0#+<!0@>/H!x`5!&'adO!0@>jSp+02R!0@>+Np+02MQK4!0?i4!#B+1!w2B!w,1!/~yIB7Q!/~/3!/}x;!0>\0!#xD5!&4|d!|_0!zE$!#47$p!vH'!#8N$p!#8=Sp!#g-/!|i+20!|_-!0>]hUp+02T!0>]+!u7%QK4!0>04!~|,!xYG!xO1!/}nIB<Q!/|t3!/|e<!0=#/!#xJ5!&EP^!vtQ!0=#2Vp+02U!/HP+!y2%QK4!0<R4!#A#+!vyG!0<R0!/|ZIBBQ!/{`3!/{Q;!0;?0W!vt6!&O2[!|=0!z7%p!/O>/!#3d$p!#3SSp!#:2/!#D?+4!|=-!0;@_Xp+02W!0;@+!u%%QK4!0:k4!#FI6!xH=!0:k0!/{GIBGQ!/zM3!/z>;!09j0\!x>6!&`RU!vcH!09j2Yp+02X!09j+!xk%QK4!09=4!#66+!vhG!09=0!/z3IBLQ!/y93!/y&;!08<0a!vc6!&jPS!{s0!v9%p!/Re/!#@p$p!ydOp!|/'!#9F+!{},8!{s-!08=V[p+02Z!08=+!#5:$QK4!07h4!#E,1!x7B!07h0!/xxIBQQ!/w~3!/wo;!06_0f!x,6!&|[M!vR?!06_2!&&6$!06_+!xL%QK4!0624!#H^6!vW=!0620!/wd/!vR>VQ!/v`+!vR&!'zj&!s8,!v^4:!0551l!v^6!'/%K!{]0]p!/[X4!ym%p!y\Tp!#8f/!{g,<!{]-!056M^p+02]!056+!}X%QK4!04a4!#Cu+!x2G!04a0!/vC/!x$>!04H?]O!+$P%K5Q1HQK5!++~31P!x^4P!x^<<!04B0K!$ZU52=!x^E!w'6!04B2_p+02^!/2K+!xo$YQK4!03m4!#H#1!w0B!03m0B!w'&A!w'B`Q!/yD+!vM3Q!vM<=!02p1q!vM6>!vMC!{}0ap!/514!v9%p!v$Tp!#8p/!|/,!%BV,!02qE!t`%!02q+!}j%QK4!02D4!#:U+!twG!02D0D!wo&C!woB!02'?`!{t+6!{t$!+nU41S!xM4S!xM<?!01}0K6!xM6@!xM=!vr,!01}2!+&S$!01}+!#5c$QK4!01P4!#GH+!vwG!01P0E!vr&DQ!01P?BkQ!/zg+!00L2!s8+!00B3@!00B1!#vg52A!v<;!{[0!-?3+!'zf+!#7'$p!/wyM!u},!#8n+!{e,D!{[-!00@>!tU%!/9;+!}=%QK4!0/h4!#L56!tl=!0/h0G!wa&FQ!0/h?!0/E@d!{U+7!{U$7!{U5W!0/B3!s8+!0/83C!0/80K7!x?6D!x?<!u,0!0-L?e!u,+8!u,$8!u,5X!0-L3X!0-L;D!0-L0K8!u,6E!u,9!zD0!wV$!&Da1!}_%p!/z9M!xj,!#75+!zN,!$t#-!0,w1!0,^4B}Q1H!s+$!v=3Z!0,F3[!0,F&!0,<3G!0,<<hO!/{/5!vO%H!vO:!tB/\!0+i&!0+_3H!0+_<i!tB=I!tB7!wi0!&I`6!wn$ep!/{,Np!w}'!}U,!ws,!$ke-!0+21^!0+2&!0+$3K!0+$<l!ug=L!ug81ZQ!0'K3L!0'K0C!#Bv6M!st5!v[/!'rZ7!&MB+!#?Z1!#Hm6!vo2!{Z,!ve,!$b_-!0&a$!0&W3O!0&W0CP!uA6!2W45Q!0%r8!&[M&!0%r'!y9%QK4!0%B4!#9S+!#BD6!uh3!0%B0!2So%2TQ!0%B?!&Y46!&Q[,d!tUT!zt,!w5,!$ZK-!&+j&!0%9G>!'tQ3!,V|0!0%9<C=!0$|D!-{u$AO2SK!0YP$SK:Q!0$q,K9O2O2SK!7v-$!sg$K:QCn!sG%Co!sG+<!0$Q$K=!%5;;C9Q!/}',C!2O%%!/|`'ip+!/|`9!s+$!/v#&;wQ!t:$!t5=AQCDf0QCj!sz%2PO!/v{LK;QK=O2eQ!/vv'CGQCpO3SK>Q!v@%3eQCIQ!s5,SK?eQK?Q!/vB-!/v%8<!#</%@Q1HQK@!#8p4g!/v%$Ct!wX&A!/ut16!/ut/KA!/ut>U!y;0!/ut:Cu!/ui+Q!/ud7D!7Ja$QD0O!+m7?!2<q'KB!uU$!-FI/SKCO3SKDp!#4?%1j!/uW$mQ!/uR'CWQ!sK%EQ!sN$1j!/u9&Q!/u4/i!t]$SKFf!/u4+iO2!#4&$!/u41j!t`&Gf!/u4-K!0@+$SKH!s]&2!/u4?QCfQ!/f,&D8QIzf6Q!/e^E!s+$!/eS2!/dj5KFQCi!vy5KGQKH!y3+f!/eN/CmQD2!/d[5QCqQ!v]$!/dV/!w<&fGO3Q!/dQ'Zp+01k!/dQ$m!/dQ0Z!/dQ5X!/dQ0D1!#8M5!$};3!#6a/!&ac'!&pL,!&i0'!&cGK!#71+!#6u+!#;++!$Rb,!#9i/J!tE0!/c|+!tN%QK4!/cL4!t_Q!/cL0!${{%2]Q!/cL@ZQ!/c?/!/XF1!vs%!/Wm4CvQ!/a[=Bp!'8s4!w7,!#?36!#B|6!ue,!#;=+!#;3+a!w,:O!tE0!&v9-!tT,QK4!/a%3!teR!/a%0c!#UK$bQ!/a%P^!/a%2D8!#6r%I!~6%!/a%/]QKI!/a%:!/`q4D!+<O$!-+G1!s:$@!t3&JQ!/`Y2DF!sA&Kp+!/`L=K!25J%K!+}EA!1~d'KLQ1HQK!,6f1!sn&!%\c0KJO!/`F2`QD<!za+R!+XV/!za+b!~V@Fp!+R\~!+R\&!zO+SKM!#Uq+2!tE0!/_Q2!tT%QK4p+!/^v4!+RYR!/^v/!+RY/!/^v/pB112k!s+$!/^h5_QKJ!w4+Q!+X+/!w4+a!w441!/OgB!v1-!+Uh3!v29!/M~$!v2~!v21!/M{CSQDJQ!/M66Q!/I{,!z]$DMO4QDQQ!/H`~!/H`;!zD-N!w6'V!tC0!'0J1!tR&!xI%!+d,-fh!tfU!+d,$fX!w6%!/H?/T!w6'!+YuNmQ!7Ud%Q9H!/>347YQ!/F}%KO!/F}3<!+Xf'!5<s'D`Q7ZQEr!sY%PO!%_s97>!/@<'DeQExO4SKQ!+Sg+Dk!5eP+DlQ7?Q4H!sx%RO4SKSO4SKT!uu%!+WG,T!#O`,!/C#\}Q!7]3%Q9Z!-wz46s!/Ba&KU!+\Q3w!/Ba+!+[$'fQ6vQ!+Zo%KVO4SKW!v196zQ!/BT,IyO4SKX!/99+E0Q!5R+'D`Q6{QIGO4SKY!%bv'!/AG0!%bv,!#o2%!/AG4KNQ!ve?!+ZL;KOQE7QKPO4SKZQ1|Q!wX%[!sq%!/6G,!wX-SK\!+ZL:TQ!/=/$!/<]S!vi/!vJ0EQ;}QKYO4SK!,k]$5!v>%!/<>/UO!+Z02K\O2SK^!+Z0%TQDUfB!/<9-?QEJQ!/9>&K^!+W;,KNQ!uu?!+W;5K!7-_,KQQDuQKR!x7'!+N#/!{</!+W;C!sv&UQE]Q!z+%_!vA04JQ!v0%!v-&W!yF@!/4b&EjO5QEmQ!/-?~!/-?;!#E[+!u<&!uH1E7!uH&SK`!uK=!&Za/!sO'!'2:$!/-D-!%l;-!/-&\qQ!7gQ%Q9n!'4F48e!/,n&!/,a23!/,a+!%nW&D[Q72QD!'n<%!#6J95Q!/,T,F_!'6n/w!/Y%+DfQ76QD!&`O%!xq%!/+o-V!xp7!/+T1!+S7%Up!/+O&E{f4f@Q!/$x,!sB&F1O4Q!-{Q-!-{1-X!xI$!-{1<!x0$!-{1%!+BO$!-fdF4H!7]s':`!-fa4!#:}%O!-fa4>!'97'!/0?+~!/0?&!w?>;!-fQ-Hu!,:\/^!#;Z,i!#;Z+!w?'!'@[6!+z^,SKa!+>>~!+>>`!s+5!,|5$FbO!+7a,FdQ<[Q!-e1%!-d|1;~!-W@'!,|5+i!,|5-!w89<UQFk!-Y[4!,|2'!+?r+Fs!,Xr+Fu!,Xr-!wF$!+>07!'qq-FwO3Q!-^E~!-^EAKbp+01Q!+=?~!+=?W!s+5!,x\$!wZ5aQ!-]~8:c!-R#'!-F;+u!,x\-!xj:P!yJ,!-]W-!,xY&!z8,G5!,V#,b!,V#-!xj%!+=-6!'qt7Yp!+>s4_!-]3~!-]3G!-Zj~!-Zj<M!+>#~!+>#N!z@6;Q=<!y06!-9j$O!+D}39p!-NM'!-C>+b!,vg-!z@:I!zx,CQFv!{X/GE!,Th,l!,Th-!z2%!+=]6!'sM7!z,1!+?M$^p+01Z!-Y:~!-Y:E!-Vq~!-Vq4I!+>Y~!+>YE!y|6!,td$!-Vc2<eQ!-VH89]!-Jr'!-@N+l!,td-!y|:M!z\+GRQG7!{</G!4d2,Fh!,Sa-!y|%!+>46!'t~7!yw1!+@#$!&dj+!s:$Pp+!-UD~!-UD<!-R{~!-R{+E!+?3~!+?3<!yn6Q!#A^&!-Rm/<TQ!-RR89J!-Gt'!#@p+h!#@p-!yn9;~!-RB-GG!{-/Ga!,r?,r!/:>-!yn%!+>c6!'vZ7!yi1!+@Y$!&x-+!s:$!xt$!-Qu&P!+@Y~!+@Y4!-OT~01A!+?e~!+?e3!y`6\!#BT&!-OF0W!-OF993!-E$'!#Af+r!#Af-!&A@9c!-O6-GV!zx/Gl!,pB,e!/50-!y`%!+?:6!'x97!y[1!+A3$[p!'x9/Np+!-Ni+Op+01K!yc1!y^Lp!+A3V!-LHtf|!+@<~!+@<&!yO6g!#Ac&!-L40H!-L498g!-B4'!#A'+e!#A'-!yO99p!-L1-Gb!zg/Gw!'ft+G0!'ft-!yO%!+?f6!'ys7!yJ1!+Ab$!';T+!s:$Mp!-Kd,Np!'ys'!yR/!yMLp+!+AbU!-ICmx!+@n}!yA6q!#A$&!-I20L!-I2989!-?@'!-5a+0!#@H-!yA:]!-I/-Gm!zY/H3!,l^+G?!/eB-!yA%!+@=6!'{X7!y<1!+B<$!#A7'!'{X$Lp+!-Hb+!#r401A!yD,!y?Lp!+B<V!-FAet!+AHt!s+5!/SZ$!-F04K!-F097]!-<L'!#?e'G?!#?e-!y3:J!-F,-Gx!zK/H>!/Qm+GN!04n+!y3'!+@l6_!y37!y-1!+Bn$!#@T'!'~F$Kp!-E`,!#|Q01@f{!y3'!y-Lp!+BkV!-C<]p!+Awk!xz6Z!#?_&!-C'/;{!-C'971!-9X'!#?#'GN!#?#-!xz:3!-C$-H4!z:/HI!/Ld+G]!0AK+!xz'!+AC6^!xz7!xu1!+CE$!#?n'!$5#$Jp!-B[,Kp!+%42!xw$!xrLp!+C?V!-@4Ul!+BKb!s+5!'~4$!-?{3;}!-?{96u!-6a'!#>>+]!'~4G!-?x,H?!y~/HT!'}p+FN!,ZB+!xf'!+Ao6]!xf7!xa1!+Cq$!#?,'1!s:$Ip!-?S,!#?,$p+!,^`,p+!+Ck~!xf$[!xfKfh!+BwY!s+5!/{{$!-<s3!#q-%O!-<s37;!-3m'!#=R'FN!/{nG!-<p,HJ!ym/H_!#qf+FH!#qf-!xU%!+BF6\!xU7!xP1!+DE$!#>A'1!s:$!#fQ$!xU&!#>A-!$1B%p!+DBTl!xU/!+DBD!-:#Ed!+CNP!s+5!0Jc$!-9n3:6!-9n96n!-1-'!#<c'FH!#<c-!#v89]!-9k-HU!y\/Hj!0I0+FK!0I0&!xD+!+Bu7[!xD7!x?1!+Dt$!#=R'1!s:$!#d`$!xD&!#=R0wfsfop!+DqTkfg!%-r+!+DqD!-7/=`!+C}G!x36X!#<T&!-6v/!$#r%O!-6v375!-6v'!#;t'FK!#;t-!x3:1!-6s-H`!yK/Ht!$$R+Ev!$$R-!x3%!+CL6Z!x37!x-1!+EK$!#<c'1!s:$!#bl$!x3&!#<c/!0]#%!x'Lp+033!$OE%!x0&!+EED!-445\!+DQ5!#;y>H!#;e&!-:\/!$95%!vu/!s+%6z!$#^'!#;,'Ev!#;,-!ww96u!/sY-Hk!y70O!$9j,~!$9j+!ww'!+D~6Y!ww7!wr1!+F}$!#;t'!$Si$!#`r$!ww&!#;t0!,sV$!wrLp+032!,sV0!+FwD!-4F,X!+F'+Ka!u:,!u51!+F'$!#8Y'1!s:$!#\I$!u:&!#8Y0!-#|$!u5Lp+031!-#|0!$+KCc!$y@'!-3K&XO3SKdQ1!-3K/!s;$!6`~$TQ1EfXO2SK!9'8$!$0U,!-3K$K!+}g&XQI2QI8O4SKhO2SKiO2SKjO2SKk!+FC'Kc!+FC$KdQKkf@!s1$eQKjf?!s1$fQKifH!s1$gQKh!-31UKb!+FC$!$P1-!w\6!#`p,!w6Qp+!-2r:!$8}+Ka!+B~R!-2d%!u+0!#iG6!#>g+!tf6!-0kW!$Y`4Q!-0L2!#KZ,!tR,QK4!+An3!tcR!+An0!-/w/!+AnL!v_$!+Ag\!sR$w!s+$x!s+$y!s+$!+AK/!s+$!']W$!+A=/!s+$!+A6C!s+$!+A/Cp!+A$Gp!+@{Gp!+@tGp!+@mGp!+@fGp!+@_Gp!+@YGp!+@SGp!+@MGp!+@GGp!+@AGp!+@;Gp!+@5Gp!+@/Gp!+@%Gp!+?{upB213@p!+?m6Jdg04HQQJcO1!+?BD!+:^<K!'}G2I}fK!+:Y:J:f{!++C%!5dV18SKlQJ0Q8W!+:P-QJ1O1Q!+:;$QJ3!sf=!s^0!+:25!&dU6Tp!#Dx&Jp+!+&~Hp+!5k_0!$Jx,<QKlQ<?Q8W!+:C%f;f0O6i3B2Hv!wH$!vY%Ni3C2_H!x\$C!s+$B!x<+!+:[8N!+;/71!sR8!+;/$Of0O1i3D1sn0113D!+U_/!sC$!tY$!sS%Qi3E3ans!tZ$E!s9$@O4O=!#:|$!s$/!y9Q!#;l-!s81i3F2m0!v2$!9BZ$!#<L$!#7d%i3G3zhI!sE$!9Bs$mi3H3zhD!s9$!8u,${i3I4zhL!u?$3Ii3J5Hl_st!s5$Ji3K5Ha!s5'Ki3L5Hn!s5'Li3M3zhT!s3$!+Si$!#8z%i3N2C!t-$3Ni3O2M!tS%Oi3P2H!u2$3Pi3Q3zh!s3%Q!tY%!s+$|!s+$q!uc+!uI%!#9o$!#:a$q!s+$>!x/7!}q-Ni3R3ST!s3$3R!x\?212?O9p!vX0S2TP!s`$Si3T4SEP!+M,$Ti3U2LO!s2$Ui3V2FD!s2$VfO!yp,!s8$!sJ$!-L-%pi3W2lo!s>$Wi3X4errv!s4$Xi3Y2fd!s2$Y!sR$3i3Z2f!+UF$Zi3[1F!s1$[!sC$W!s+$X!s+$!sU%Zi3\3s!+St%\i3]3s!+ST%]i3^2s!+S4$^i3_2s!+Rl$_i3`2s!+RL$`i3a2s!+R+$ai3b2s!+Qd$bi3c2s!+QD$ci3d2s3!s2$di3e2s2!s2$!#?j$!tf%\!s+$]!s+$^!s+$_!s+$`!s+$!:f[$0i3f2!:Z8$3fi3g2s!tv%g!sD$!9%F$!+Xb$di3h2tp!sD$hi3i2g!s2%ii3j2s!s2%ji3k2r!t$$3ko").
Qed.

(** close(-1): the harness closes what a failed mkstemp returned (node [NCloseNeg]). *)
Lemma close_neg_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (errv : word) (lo : Z),
  stk rsegs m lo (bv_unsigned sp) ->
  rw_cells rsegs m (errno_addr tp) [C4 errv] ->
  mem_inv rsegs m ->
  a0 = Z_to_bv 64 (-1) ->
  (lo <= bv_unsigned sp - 32)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 32 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  impl rsegs (at_node rsegs) (enode NCloseNeg dec_close)
       (epost (close_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 0x2c494) fc None m (seg_rom rsegs)).
Proof.
  intros until lo. intros ST ERR MI -> LO SEP1 TP.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl rsegs m) as WM.
  apply impl_enode.
  carve_frame 16%nat ST.
  do 20 step.
  step_ecall.
  split. { at_node_solve. }
  intros rsp ans Hdec. apply dec_plain_Some in Hdec.
  destruct ans as [e|v].
  - destruct Hdec as [-> He]. unfold efferr, eff0. sys_nret.
    do 2 step. rewrite sextw_errno by lia.
    do 4 zstep. rewrite eintr_mask_errno by lia. step.
    call_sp sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ]. rename PC into ST; rename POST into ERR.
    unfold sysret_val, sysret_errno in *.
    destruct (Z.eqb_spec e 4) as [->|Hne].
    + rewrite errno_of_lit in * by lia.
      do 4 step. release_frame FR ST (bv_unsigned sp).
      unfold close_post, close_ret, close_errno, EINTR. rewrite Z.eqb_refl. finish.
    + rewrite errno_of_errno_ret in * by lia.
      do 4 step. release_frame FR ST (bv_unsigned sp).
      unfold close_post, close_ret, close_errno, EINTR. replace (e =? 4)%Z with false by (symmetry; apply Z.eqb_neq; lia). finish.
  - destruct Hdec as (-> & Hv & _). apply Z.eqb_eq in Hv. subst v. unfold eff0. sys_nret.
    do 6 zstep. rewrite Z.land_0_r. step.
    call_sp sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ]. rename PC into ST; rename POST into ERR.
    unfold sysret_val, sysret_errno in *. rewrite errno_of_lit in * by lia.
    do 4 step. release_frame FR ST (bv_unsigned sp).
    unfold close_post, close_ret, close_errno. finish.
Qed.

(* ------------------------------------------------------------------------- *)
(* gzio: write, lseek, remove, open                                          *)
(* ------------------------------------------------------------------------- *)

Definition write_entry := 0x2c528%Z.
Definition lseek_entry := 0x2c4e8%Z.
Definition remove_entry := 0x26a98%Z.
Definition got_ssp := 0x2d758%Z.
Definition ssp_guard := 0x5ed38%Z.

(** The C result of a raw answer [v] ([GzioNodes.ret_z]): -1 with errno [-v] on a failure. *)
Definition cret (v : Z) : word := if (v <? 0)%Z then Z_to_bv 64 (-1) else Z_to_bv 64 v.
Definition cerrno (v : Z) (errv : word) : word := if (v <? 0)%Z then Z_to_bv 64 (- v) else errv.

Lemma dec_ret_Some : forall rsp v, dec_ret rsp = Some v -> exists r, rsp = eff0 r /\ v = ret_z r.
Proof.
  intros [r ws zs us cs ci] v H. unfold dec_ret in H.
  destruct ws, zs, us, cs, ci; try discriminate H. injection H as <-. exists r. split; reflexivity.
Qed.

Lemma sysret_cret : forall r errv, sysret_val r = cret (ret_z r) /\ sysret_errno r errv = cerrno (ret_z r) errv.
Proof.
  intros r errv. unfold sysret_val, sysret_errno, cret, cerrno, ret_z.
  destruct (errno_of r) as [e|] eqn:E.
  - apply errno_of_Some in E as [_ He]. replace (- e <? 0)%Z with true by (symmetry; apply Z.ltb_lt; lia).
    rewrite Z.opp_involutive. split; reflexivity.
  - pose proof (bv_unsigned_in_range 64 r) as R.
    replace (bv_unsigned r <? 0)%Z with false by (symmetry; apply Z.ltb_ge; lia).
    rewrite Z_to_bv_bv_unsigned. split; reflexivity.
Qed.

(** What a one-syscall wrapper leaves: the C result in a0, errno, and only its own frame and errno written. *)
Definition sys1_post (fr : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (fc : bv 32) (errv : word) (lo : Z) (m : word -> option byte) (v : Z) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (cret v) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom rsegs)
    /\ munch [(bv_unsigned sp - fr, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m m'
    /\ wmono rsegs m m' /\ mem_inv rsegs m'
    /\ stk rsegs m' lo (bv_unsigned sp)
    /\ rw_cells rsegs m' (errno_addr tp) [C4 (cerrno v errv)].

(** write(fd, buf, |bs|) of the bytes [bs] at [buf] to a file fd. *)
Lemma write_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (fd : Z) (bs : list byte) (errv : word) (lo : Z),
  stk rsegs m lo (bv_unsigned sp) ->
  bytes_at rsegs m (bv_unsigned a1) bs ->
  rw_cells rsegs m (errno_addr tp) [C4 errv] ->
  mem_inv rsegs m ->
  a0 = Z_to_bv 64 fd -> a2 = Z_to_bv 64 (Z.of_nat (length bs)) ->
  (3 <= fd < 2^32)%Z -> (1 <= length bs)%nat -> (Z.of_nat (length bs) <= MAX_RW_COUNT)%Z ->
  (bv_unsigned a1 + Z.of_nat (length bs) <= 0x800000000000)%Z ->
  (lo <= bv_unsigned sp - 16)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (bv_unsigned a1 + Z.of_nat (length bs) <= bv_unsigned sp - 16 \/ bv_unsigned sp <= bv_unsigned a1)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  impl rsegs (at_node rsegs) (enode (NWriteF fd bs) dec_ret)
       (epost (sys1_post 16 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 0x2c528) fc None m (seg_rom rsegs)).
Proof.
  intros until lo. intros ST SRC ERR MI -> -> FD N1 NM TOP LO SEP1 SEP2 TP.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl rsegs m) as WM.
  apply impl_enode.
  carve_frame 16%nat ST.
  do 18 step.
  step_ecall.
  split.
  { at_node_red. split_spine.
    all: try solve [reflexivity | lia | assumption | symmetry; apply Z_to_bv_bv_unsigned].
    pose proof (bv_unsigned_in_range 64 a1) as Ra1.
    exists (bv_unsigned a1). split; [symmetry; apply Z_to_bv_bv_unsigned|]. split; [lia|]. split; [lia|].
    assumption. }
  intros rsp v Hdec. destruct (dec_ret_Some _ _ Hdec) as (r & -> & ->). unfold eff0. sys_nret.
  do 3 step. release_frame FR ST (bv_unsigned sp).
  step. call sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ].
  destruct (sysret_cret r errv) as [E1 E2]. unfold sys1_post. rewrite <- E1, <- E2. finish.
Qed.

Lemma write_specR : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (fd n : Z) (errv : word) (lo : Z),
  stk rsegs m lo (bv_unsigned sp) ->
  rw_cells rsegs m (errno_addr tp) [C4 errv] ->
  mem_inv rsegs m ->
  a0 = Z_to_bv 64 fd -> a2 = Z_to_bv 64 n ->
  (3 <= fd < 2^32)%Z -> (1 <= n)%Z -> (n <= MAX_RW_COUNT)%Z ->
  (bv_unsigned a1 + n <= 0x800000000000)%Z ->
  (lo <= bv_unsigned sp - 16)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  impl rsegs (at_node rsegs) (enode (NWriteR fd n) dec_ret)
       (epost (sys1_post 16 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 0x2c528) fc None m (seg_rom rsegs)).
Proof.
  intros until lo. intros ST ERR MI -> -> FD N1 NM TOP LO SEP1 TP.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl rsegs m) as WM.
  apply impl_enode.
  carve_frame 16%nat ST.
  do 18 step.
  step_ecall.
  split.
  { at_node_red. split_spine.
    all: try solve [reflexivity | lia | assumption | symmetry; apply Z_to_bv_bv_unsigned].
    pose proof (bv_unsigned_in_range 64 a1) as Ra1.
    exists (bv_unsigned a1). split; [symmetry; apply Z_to_bv_bv_unsigned|]. split; lia. }
  intros rsp v Hdec. destruct (dec_ret_Some _ _ Hdec) as (r & -> & ->). unfold eff0. sys_nret.
  do 3 step. release_frame FR ST (bv_unsigned sp).
  step. call sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ].
  destruct (sysret_cret r errv) as [E1 E2]. unfold sys1_post. rewrite <- E1, <- E2. finish.
Qed.

(** lseek(fd, off, whence), whence SEEK_SET/CUR/END. *)
Lemma lseek_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (fd off whence : Z) (errv : word) (lo : Z),
  stk rsegs m lo (bv_unsigned sp) ->
  rw_cells rsegs m (errno_addr tp) [C4 errv] ->
  mem_inv rsegs m ->
  a0 = Z_to_bv 64 fd -> a1 = Z_to_bv 64 off -> a2 = Z_to_bv 64 whence ->
  (3 <= fd < 2^32)%Z -> (0 <= whence <= 2)%Z ->
  (lo <= bv_unsigned sp - 16)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  impl rsegs (at_node rsegs) (enode (NLseek fd off whence) dec_ret)
       (epost (sys1_post 16 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 0x2c4e8) fc None m (seg_rom rsegs)).
Proof.
  intros until lo. intros ST ERR MI -> -> -> FD WH LO SEP1 TP.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl rsegs m) as WM.
  apply impl_enode.
  step.
  step_ecall.
  split. { at_node_solve. }
  intros rsp v Hdec. destruct (dec_ret_Some _ _ Hdec) as (r & -> & ->). unfold eff0. sys_nret.
  step. call sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ].
  destruct (sysret_cret r errv) as [E1 E2]. unfold sys1_post. rewrite <- E1, <- E2. finish.
Qed.

(** A node, then a continuation on its decoded answer. *)
Lemma impl_ebind_enode : forall {A B} n (pl : resp -> option A) (f : A -> itree node (exc B))
    (Q : B -> machine_state -> Prop) ms,
  evt rsegs (fun ms1 => at_node rsegs n ms1 /\
               forall rsp a, pl rsp = Some a -> impl rsegs (at_node rsegs) (f a) (epost Q) (nret ms1 rsp)) ms ->
  impl rsegs (at_node rsegs) (ebind (enode n pl) f) (epost Q) ms.
Proof.
  intros A B n pl f Q ms H. cbn. eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
  intros rsp. specialize (Hk rsp). destruct (pl rsp) as [a|]; cbn; [apply Hk; reflexivity | apply evt_done; exact I].
Qed.

(** musl's remove(path): unlinkat(AT_FDCWD, path, 0), and on -EISDIR unlinkat(AT_FDCWD, path, AT_REMOVEDIR). *)
Definition remove_tree (path : list byte) : itree node (exc Z) :=
  ebind (enode (NUnlinkat path false) (dec_rz zero_ok))
    (fun v => if (v =? - EISDIR)%Z then enode (NUnlinkat path true) (dec_rz zero_ok) else Ret (Ok v)).

Lemma sextw_m1 : Z_to_bv 64 (bv_swrap 32 (bv_unsigned (Z_to_bv 64 (-1)) + 0)) = Z_to_bv 64 (-1).
Proof. vm_compute. reflexivity. Qed.

Lemma remove_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (path : list byte) (errv : word) (lo : Z),
  stk rsegs m lo (bv_unsigned sp) ->
  bytes_at rsegs m (bv_unsigned a0) (path ++ [Z_to_bv 8 0]) ->
  ~ In (Z_to_bv 8 0) path ->
  rw_cells rsegs m (errno_addr tp) [C4 errv] ->
  mem_inv rsegs m ->
  (lo <= bv_unsigned sp - 32)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 32 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  impl rsegs (at_node rsegs) (remove_tree path)
       (epost (sys1_post 32 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 0x26a98) fc None m (seg_rom rsegs)).
Proof.
  intros until lo. intros ST SRC NUL ERR MI LO SEP1 TP.
  (* The model's NUnlinkat conjunct (Lib/Nodes' [at_node]), from the spec's own SRC and MI; no premise added *)
  assert (PB : (bv_unsigned a0 + Z.of_nat (length path) < 0x800000000000)%Z).
  { assert (NE : path ++ [Z_to_bv 8 0] <> []) by (intros E; destruct path; cbn [app] in E; discriminate).
    pose proof (bytes_at_below _ _ _ _ MI SRC NE) as TOP. rewrite length_app in TOP. cbn [length] in TOP.
    unfold UTOP in TOP. lia. }
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl rsegs m) as WM.
  unfold remove_tree. apply impl_ebind_enode.
  do 4 step. step_ecall. split.
  { at_node_solve. }
  intros rsp v Hdec. apply dec_rz_Some in Hdec as [(e & -> & -> & He) | (-> & Hok & Hz)].
  - unfold efferr, eff0.
    destruct (Z.eqb_spec e 21) as [-> | Hne].
    + replace (- 21 =? - EISDIR)%Z with true by reflexivity.
      apply impl_enode. sys_nret.
      step. rewrite sextw_errno by lia. do 2 step. if_false. do 3 step. step_ecall.
      split. { at_node_solve. }
      intros rsp' v' Hdec'. apply dec_rz_Some in Hdec' as [(e' & -> & -> & He') | (-> & Hok' & Hz')].
      * unfold efferr, eff0. sys_nret.
        carve_frame 16%nat ST. do 3 step. rewrite sextw_errno by lia. step.
        call_sp sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ]. rename PC into ST; rename POST into ERR.
        unfold sysret_val, sysret_errno in *. rewrite errno_of_errno_ret in * by lia.
        step. try rewrite sextw_m1. do 3 step. release_frame FR ST (bv_unsigned sp).
        unfold sys1_post, cret, cerrno. replace (- e' <? 0)%Z with true by (symmetry; apply Z.ltb_lt; lia).
        rewrite Z.opp_involutive. finish.
      * unfold zero_ok in Hok'. apply Z.eqb_eq in Hok'. subst v'. unfold eff0. sys_nret.
        carve_frame 16%nat ST. do 3 step. try rewrite sextw_small by lia. step.
        call_sp sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ]. rename PC into ST; rename POST into ERR.
        unfold sysret_val, sysret_errno in *. rewrite errno_of_lit in * by lia.
        step. try rewrite sextw_small by lia. do 3 step. release_frame FR ST (bv_unsigned sp).
        unfold sys1_post, cret, cerrno. finish.
    + replace (- e =? - EISDIR)%Z with false by (symmetry; apply Z.eqb_neq; unfold EISDIR; lia).
      apply impl_ret_ok. sys_nret.
      step. rewrite sextw_errno by lia. do 2 step. if_cases Hc; zify_cond Hc; [| exfalso; rewrite unsigned_errno_ret in Hc by lia; lia].
      carve_frame 16%nat ST. do 3 step. rewrite sextw_errno by lia. step.
      call_sp sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ]. rename PC into ST; rename POST into ERR.
      unfold sysret_val, sysret_errno in *. rewrite errno_of_errno_ret in * by lia.
      step. try rewrite sextw_m1. do 3 step. release_frame FR ST (bv_unsigned sp).
      unfold sys1_post, cret, cerrno. replace (- e <? 0)%Z with true by (symmetry; apply Z.ltb_lt; lia).
      rewrite Z.opp_involutive. finish.
  - unfold zero_ok in Hok. apply Z.eqb_eq in Hok. subst v. unfold eff0.
    replace (0 =? - EISDIR)%Z with false by reflexivity.
    apply impl_ret_ok. sys_nret.
    step. try rewrite sextw_small by lia. do 2 step. if_true.
    carve_frame 16%nat ST. do 3 step. try rewrite sextw_small by lia. step.
    call_sp sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ]. rename PC into ST; rename POST into ERR.
    unfold sysret_val, sysret_errno in *. rewrite errno_of_lit in * by lia.
    step. try rewrite sextw_small by lia. do 3 step. release_frame FR ST (bv_unsigned sp).
    unfold sys1_post, cret, cerrno. finish.
Qed.

(** musl's open(path, fl, mode) at the twenty-one words gzio passes: gz_open's [gz_oflag] (read; write or append,
    each with or without 'x' and 'e'), the sealed mkstemp's 577 (O_WRONLY|O_CREAT|O_TRUNC), and (zlib 1.4, mode 'N')
    the ten [gz_oflag] words again with O_NONBLOCK (2048), which openat ignores on a regular file
    ([Open.open_ignored_flags]) and musl passes through; they follow 577 so its position stays.  musl ORs in
    O_LARGEFILE (already set in gz_oflag's; for 577 it makes the "w" word, the harness's [MKSTEMP_FLAGS]), calls
    openat(AT_FDCWD, path, fl, mode), and for an O_CLOEXEC word that opened an fd makes
    fcntl(fd, F_SETFD, FD_CLOEXEC), ignoring its result. *)
Definition open_words : list Z :=
  [32768; 557056; 33345; 33473; 557633; 557761; 33857; 33985; 558145; 558273; 577;
   34816; 559104; 35393; 35521; 559681; 559809; 35905; 36033; 560193; 560321]%Z.

Definition cloexec (fl : Z) : bool := negb (Z.land fl 524288 =? 0).

Definition open_tree (path : list byte) (fl : Z) : itree node (exc Z) :=
  ebind (enode (open_node path (Z.lor fl 32768)) (dec_rz fd_ok))
    (fun v => if (0 <=? v) && cloexec fl
              then ebind (enode (NFcntl v) (dec_rz zero_ok)) (fun _ => Ret (Ok v))
              else Ret (Ok v)).

Definition open_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (errv : word) (lo : Z) (m : word -> option byte) (v : Z) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (cret v) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom rsegs)
    /\ munch [(bv_unsigned sp - 112, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m m'
    /\ wmono rsegs m m' /\ mem_inv rsegs m'
    /\ stk rsegs m' lo (bv_unsigned sp)
    /\ rw_cells rsegs m' (errno_addr tp) [C4 (cerrno v errv)]
    /\ (3 <= v <= 4096 \/ -4095 <= v <= -1)%Z.

Lemma open_node_rd : forall p fl, Z.ldiff fl LinuxProcessSemantics.LinuxProcessSem.Sys.Fs.Open.open_ignored_flags = 0%Z -> open_node p fl = NOpen p.
Proof. intros p fl H. unfold open_node. rewrite H. reflexivity. Qed.

Lemma open_node_wr : forall p fl, (Z.ldiff fl LinuxProcessSemantics.LinuxProcessSem.Sys.Fs.Open.open_ignored_flags =? 0)%Z = false -> open_node p fl = NOpenF p fl.
Proof. intros p fl H. unfold open_node. rewrite H. reflexivity. Qed.

(** The fd test musl makes on the raw answer (bit 31), and the fd it hands fcntl (the low 31 bits). *)
Lemma errno_bit31 : forall e, (1 <= e <= 4095)%Z ->
  Z.land (bv_unsigned (errno_ret e)) 2147483648 = 2147483648%Z.
Proof.
  intros e He. rewrite unsigned_errno_ret by lia.
  assert (Hall : forallb (fun k => Z.eqb (Z.land (2^64 - k) 2147483648) 2147483648)
                   (map Z.of_nat (seq 1 4095)) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in Hall. apply Z.eqb_eq. apply Hall. apply in_map_iff.
  exists (Z.to_nat e). split; [lia|]. apply in_seq. lia.
Qed.

Lemma fd_bit31 : forall v, (3 <= v <= 4096)%Z -> Z.land v 2147483648 = 0%Z /\ Z.land v 2147483647 = v.
Proof.
  intros v Hv.
  assert (Hall : forallb (fun k => Z.eqb (Z.land k 2147483648) 0 && Z.eqb (Z.land k 2147483647) k)
                   (map Z.of_nat (seq 3 4094)) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in Hall.
  assert (Hk : In v (map Z.of_nat (seq 3 4094))).
  { apply in_map_iff. exists (Z.to_nat v). split; [lia|]. apply in_seq. lia. }
  specialize (Hall v Hk). apply andb_prop in Hall as [H1 H2]. apply Z.eqb_eq in H1, H2. auto.
Qed.

(** A word cell seen as its eight bytes, so a narrower load can read part of it (musl's open reads the 32-bit
    mode from the slot its va_list saved the 64-bit a2 in). *)
Lemma cells_c8_cb_props : forall cs k v, cell_at cs k = Some (C8 v) ->
  cells_bytes (cell_upd cs k (CB 8 (le8 v))) = cells_bytes cs /\
  cells_size (cell_upd cs k (CB 8 (le8 v))) = cells_size cs /\
  (cells_wf cs -> cells_wf (cell_upd cs k (CB 8 (le8 v)))).
Proof.
  induction cs as [|c cs IH]; intros k v H; cbn [cell_at] in H; [discriminate|].
  cbn [cell_upd]. destruct (Nat.eqb k 0) eqn:E.
  - injection H as ->. cbn [cells_bytes cells_size cells_wf csize cbytes cell_wf].
    split; [reflexivity|]. split; [reflexivity|]. intros [_ Hw]. split; [|exact Hw].
    exact (cbytes_length (C8 v) I).
  - destruct (Nat.ltb k (csize c)); [discriminate|].
    destruct (IH _ _ H) as (E1 & E2 & E3). cbn [cells_bytes cells_size cells_wf]. rewrite E1, E2.
    split; [reflexivity|]. split; [reflexivity|]. intros [Hc Hw]. split; [exact Hc| apply E3; exact Hw].
Qed.

Lemma rw_cells_c8_cb : forall m A cs k v, rw_cells rsegs m A cs -> cell_at cs k = Some (C8 v) ->
  rw_cells rsegs m A (cell_upd cs k (CB 8 (le8 v))).
Proof.
  intros m A cs k v [[Hwf Hb] Hw] Hk. destruct (cells_c8_cb_props cs k v Hk) as (E1 & E2 & E3).
  split; [split; [apply E3; exact Hwf | rewrite E1; exact Hb] | rewrite E2; exact Hw].
Qed.

Local Ltac c8_cb_at FR k :=
  lazymatch type of FR with rw_cells ?segs ?m ?A ?cs =>
    lazymatch eval cbv [cell_at csize Nat.eqb Nat.ltb Nat.leb Nat.sub] in (cell_at cs k) with
    | Some (C8 ?v) =>
        let H := fresh "FRc" in
        pose proof (rw_cells_c8_cb m A cs k v FR eq_refl) as H;
        cbv beta iota zeta delta [cell_upd csize Nat.eqb Nat.sub] in H;
        first [clear FR | rename FR into FRold]; rename H into FR
    end end.

(** Normalize the two masks musl's fd test applies to the raw answer. *)
Local Ltac bit_norm :=
  first [ rewrite errno_bit31 by lia
        | lazymatch goal with
          | |- context [Z.land (bv_unsigned (Z_to_bv 64 ?v)) 2147483648] => rewrite (unsigned_lit v) by lia
          | |- context [Z.land (bv_unsigned (Z_to_bv 64 ?v)) 2147483647] => rewrite (unsigned_lit v) by lia
          | |- context [Z.land ?v 2147483648] => rewrite (proj1 (fd_bit31 v ltac:(lia)))
          | |- context [Z.land ?v 2147483647] => rewrite (proj2 (fd_bit31 v ltac:(lia)))
          end ].

(** Step (deciding branches) until the pc is [pc], or no step applies (an ecall, a return). *)
Local Ltac go_until pc :=
  repeat (lazymatch goal with
          | |- evt _ _ (MS _ _ (Z_to_bv 64 pc) _ _ _ _) => fail
          | _ => first [ if_true | if_false | step | bit_norm ]
          end).

Lemma open_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    (path : list byte) (fl : Z) (errv canary : word) (lo : Z),
  In fl open_words ->
  stk rsegs m lo (bv_unsigned sp) ->
  bytes_at rsegs m (bv_unsigned a0) (path ++ [Z_to_bv 8 0]) ->
  ~ In (Z_to_bv 8 0) path ->
  rw_cells rsegs m (errno_addr tp) [C4 errv] ->
  rw_cells rsegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] ->
  rw_cells rsegs m ssp_guard [C8 canary] ->
  mem_inv rsegs m ->
  a1 = Z_to_bv 64 fl ->
  (lo <= bv_unsigned sp - 112)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 112 \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (bv_unsigned a0 + Z.of_nat (length path) + 1 <= bv_unsigned sp - 112 \/ bv_unsigned sp <= bv_unsigned a0)%Z ->
  (bv_unsigned a0 + Z.of_nat (length path) + 1 <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned a0)%Z ->
  (ssp_guard + 8 <= bv_unsigned sp - 112)%Z ->
  (errno_addr tp + 4 <= ssp_guard \/ ssp_guard + 8 <= errno_addr tp)%Z ->
  (got_ssp + 8 <= errno_addr tp \/ errno_addr tp + 4 <= got_ssp)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  impl rsegs (at_node rsegs) (open_tree path fl)
       (epost (open_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 0x246f4) fc None m (seg_rom rsegs)).
Proof.
  intros until lo. intros Hfl ST SRC NUL ERR GOT SSP MI -> LO SEP1 SEP2 SEP3 SEP4 SEP5 SEP6 TP.
  (* The model's NOpen conjunct (Lib/Nodes' [at_node]), from the spec's own SRC and MI; no premise added *)
  assert (PB : (bv_unsigned a0 + Z.of_nat (length path) < 0x800000000000)%Z).
  { assert (NE : path ++ [Z_to_bv 8 0] <> []) by (intros E; destruct path; cbn [app] in E; discriminate).
    pose proof (bytes_at_below _ _ _ _ MI SRC NE) as TOP. rewrite length_app in TOP. cbn [length] in TOP.
    unfold UTOP in TOP. lia. }
  unfold got_ssp, ssp_guard in *.
  pose proof (munch_refl [(bv_unsigned sp - 112, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl rsegs m) as WM.
  pose proof (bytes_at_bound _ _ _ _ SRC) as BP. rewrite length_app in BP. cbn [length] in BP.
  unfold open_tree.
  cbn [open_words In] in Hfl.
  repeat destruct Hfl as [<- | Hfl]; [ .. | contradiction ].
  all: first [ rewrite open_node_rd by reflexivity | rewrite open_node_wr by reflexivity ].
  all: apply impl_ebind_enode.
  all: carve_frame 96%nat ST.
  all: zidle_begin sp 96%Z MUz WMz.
  all: do 9 step.
  all: zidle_end MUz WMz.
  all: repeat (first [if_true | if_false | step]).
  all: try (lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 149328) _ _ _ _) => c8_cb_at FR 48%nat end).
  all: repeat (first [if_true | if_false | step]).
  all: step_ecall.
  all: split; [at_node_solve|].
  all: intros rsp v Hdec; apply dec_rz_Some in Hdec as [(e & -> & -> & He) | (-> & Hok & Hz)].
  (* an errno: no fcntl *)
  1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41:
    replace (0 <=? - e)%Z with false by (symmetry; apply Z.leb_gt; lia); cbn [andb];
    apply impl_ret_ok; unfold efferr, eff0; sys_nret;
    go_until 149464%Z; rewrite ?sextw_errno by lia;
    call_sp sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ]; rename PC into ST; rename POST into ERR;
    unfold sysret_val, sysret_errno in *; rewrite errno_of_errno_ret in * by lia;
    go_until 0%Z; release_frame FR ST (bv_unsigned sp);
    unfold open_post, cret, cerrno; replace (- e <? 0)%Z with true by (symmetry; apply Z.ltb_lt; lia);
    rewrite Z.opp_involutive; sys_finish; lia.
  (* an fd *)
  all: unfold fd_ok in Hok; apply andb_prop in Hok as [Hv1 Hv2]; apply Z.leb_le in Hv1, Hv2;
    replace (0 <=? v)%Z with true by (symmetry; apply Z.leb_le; lia); cbn [andb];
    (lazymatch goal with |- context [cloexec ?f] => let b := eval vm_compute in (cloexec f) in change (cloexec f) with b end);
    first [ apply impl_ebind_enode | apply impl_ret_ok ];
    unfold eff0; sys_nret; go_until 149464%Z.
  (* an fd under O_CLOEXEC: the fcntl, whose answer musl ignores *)
  all: try (lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 149412) _ _ _ _) =>
         step_ecall; split; [repeat bit_norm; at_node_solve|];
         intros rsp' v' Hdec'; apply dec_rz_Some in Hdec' as [(e' & -> & -> & He') | (-> & Hok' & Hz')];
         [unfold efferr, eff0 | unfold eff0]; apply impl_ret_ok; sys_nret; go_until 149464%Z end).
  all: rewrite ?sextw_small by lia;
    call_sp sysret_spec; [exact ST | exact ERR | exact MI | lia | lia | lia | ]; rename PC into ST; rename POST into ERR;
    unfold sysret_val, sysret_errno in *; rewrite errno_of_lit in * by lia;
    go_until 0%Z; rewrite ?sextw_small by lia; release_frame FR ST (bv_unsigned sp);
    unfold open_post, cret, cerrno; replace (v <? 0)%Z with false by (symmetry; apply Z.ltb_ge; lia);
    sys_finish; lia.
Qed.
