(* SPDX-License-Identifier: MIT *)
(** * GzU.UGzLibP — U4, on the UBSan image ([usegs]), ported from GzP.GzLibP — gz_error's contract on gzio_fuzzer's image (c1)

    gz_error (gzlib.c, at 0x17648): the old message freed (unless the old error was Z_MEM_ERROR), x.have
    cleared for a fatal error, the error stored, and for a message other than Z_MEM_ERROR's, "path: msg"
    allocated with malloc(strlen(path) + strlen(msg) + 3) and written by a tail call of
    snprintf(new, n, "%s%s%s", path, ": ", msg).

    The callees by their statements: [GzCallees.malloc_spec] / [free_spec], and two assumed here as
    section hypotheses, for the instance to discharge:
    - [strlen_cspec]: strlen of a C string that an owned allocation or read-only memory holds;
    - [snprintf3_cspec]: snprintf(buf, n, "%s%s%s", s1, s2, s3) into an owned block of [n] bytes.
    The caller's world by [GzEnvLaws.env_laws].
    [gz_error_ok2] proves [GzContracts.gz_error_stmt2]; [gz_error_ok] the weaker [gz_error_stmt] from it. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzFrame GzContracts GzCallees GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzLeaf GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU UTrap.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_UGzLibP () := KReplay.lz_vm "#%ndI99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only2Gz6GzDefs4gzst00I47Corelib7Numbers7BinNums1Z!sD/4Init9Datatypes6option!sH>4li!t-1!sF3prod00I45stdpp9bitvector;definitions2bv00K!tq=N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!ur25Logic2or!v44!s@&eq!uc@Z01C!xts6x_have!s~t3g_x!s{t8set!t}y7set_msgK!{VC2!x$83and00C56Stdlib6ZArith6BinInt1Z2le!sB<3opp!sC=pow!y#@2!tB>t!yCug_self!t}=add!tCt4zlenC!w^;3snd!u^wpathC4!u^&5Lists4List2InK!#5$@1!tz=fst!yU,!s{%7ListDef6Forall00!uCm5GzRel5fp_ofC!#6d?;bv_unsigned!xK=subK!tkl;GzContracts5gz_fn06!tI<6modulo!v9j3Lib2FP4frm0C:!syiGzU7UGzLibP5GzErr6ge_invK!#;d@2!zyt=GZ_STATE_SIZE!vPn4Step8rw_cells!t#kGzU6UImage5usegs!#5C?3I!uEm5Cells4cell00K!s~y5!xl<3nat!#?{-!sE71!tdz1!zRB!tF{2!#42@7Z_to_bvC!#5w:firstn!#5ur7pad0_14!}?t5x_pos!#:9vmod!#A7t4g_f!#<7wsize!s~wwan!#@ot8g_direct!zD;5skipn!#EUtg_level!t#t:g_strategy!{Hug_err!#8XlP6GzLeaf4keep!t|m!#?P-4cstr!#;[m3Mem8ro_bytes!#4Ir8gz!t#&!#8v;appC!#KV7no!|'u;Z_MEM_ERROR!#Qv9x!#Ls=6of_nat!uC<6length!uF88eq_ind_!x&k4Spec5Monad5implM!#D6{5ge_k2!{4y7gz_post!u3|4ge_K!{=s:msg!sE%s!u/~e_R!~Fn6MState2MS!s{n5Frame3mk!txk6Common8PropExec7seg_rom!x0m9GzEnvLaws8env_laws!t'w;law_mem_inv!t-w7law_stk!t&w=!t&%ack_s!#:en!wA-law_perm!u5|own_write!u5}ush!xH|po!w>x?law_frame_local!t2w>!t2,refl!u=~ame_trans!u=~ame_mono!u=~ame_above!u=|client!~'{@!t1-!}%o!#9W,stk!#o@:?!s<2>Riscv!#o_+wview!t`n3Mem2wa!sxr3mrd!#l#C1!#fL'9micromega9SatDivModCZ_mod_nonneg!s,&!#FH;>pow_pos!sN&!#G274True!#G4=:pow!sf&K!#Gr8q!#sF3!uK,:comparison!t2>7!sL%eI!up5:ZM!s1';!s\%!wM$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#yO<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE!#ap<!ur%1!vY<8B!u#&C!y&@CZ!sT$Checker_sou!w6?bool!#zW-!sF81!t@A=!t@0C!y~<4find!#nEx9gz_callee0<!t0~!t0%>!t0~!t0%;!#6dj!#Mt,;ge_sp_minusK!#3\L2!{`D5Psatz06!sOK2!tLN1!#5&?3!sD@!~5F4!sIE3!#3rE5!smE6!sIE5!#3jH1!#x4<mul!#Yy76!#Yy$!#9c<mod_add!uaF7!#;x75False!#3N3!$/[+1!#V,{;disj_K_hea!#izm!}N/8!t0$all!t,y5keeps!#B5q7!#T0p!#f`,:keep_intro!#Fms:munch!#MTn!t&,5!t&$!u%uwmono!u%zw!#N?m3Lib7SysStep=impl_from_evt!#}0nNodes4node!$/4k!s~,7at_nodeI:!t#mITree3Exc3exc!u&q!t%$5epos!#l>j!#a[26v_addi!$@J@3Sem2w0!#}X@9bv_!$2b$K!$BrC1!sqAD!#~K%_obligation_1!vvn4StepD!$4a&_!t<'add!u~E5alu64K!sN@5Instr5aluop01!$DFH4sex!xS{8alu!xU%!vbm8StepFast;sf_evt_stepI!#VgX=machine_state!|Qv4impl!wzHinstr08K!wzItree02!sSO1!#Z&Y:fetch_wo!#X:=!#N$$2!t0Z8is_ecallI!vFM0!{BBDecodeC:d!s-$_any!z@w8sf_congTK!upY>!z='result!wj\8store_o!#_VZ<write_to_mem!sjK6BvBase=Z_to_le!#~q&!#4uClow32!#Daq3le4!#7Ms!$>r&_!v|'_at!#3#nCells7cell_at!#X4;3nat!#4Gp!tF$5c!$57m!vR+>!vI%!xy$_4'!#<[@6!#;@%!#9qx9b_add!#:zm!~X0=sf!y,&goa!#8/N7!sRHmsize03!u0w@sf_install!u8%I!}iD4core00K!sOJ1!u,w7sf!#Kor!zp$7zhandl!{pt5z!|nr!}m%:!#4@%!}rw!#5F'bou!$WCk3Lib3Tac5dfact!#7Js!#V%%!}B&cbytesK!#o~<!#IBsA!#8s3!xat6c!$=<n!x]6!#xMs!u,$8cell_upd!u/s4ztgt!#ko5;ZifyClasses;rew_iff_rev!sQB5mkre!#bY88!sh%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!sKB7!uv&!sMB9and_morph!uXCeq_iff!#fcH!#gxE7!#3dnMem:!$Bb$_!#D5p3Tac?!#3`%tx!#an$K!t,q4ib!#xb$!z=63an!$el4!$E-+!$/k$!sD77f_equa!#jn<sym!#jn;9add_assoc!#8Prib!#5up3Tac9!we+!uG34Znat5Nat2Z9is!$&9B7div_mo!$gl=div!sC<=mod_po!#<$%K!$%tF!#Lpn9LiaTuning9zify_done!#ouE6!wRr4z!$3rl!sz'@!#:D'!$61$!{W95proj1!sA=2!tdr:zsep!#>0$!w-F!#I=n!#j{$6inside!x-tins!szr=!#o|$!#V^$h!wMtin!#BW%!w%t;!#p&$!#AR$!#xNz<!$p{$!t4%!#PSM5!sRG;branch_co!#9=$!#aaF6bv_eqb!vln!#^j3!#P+w<sf_!ue&p!#:Vn4Exec3evt!#8f<!vMq!$T_%A!#m9'lit_wra!%&I<6eqb_eq!zb|9mod64_inj!vvs8evt_don!}sk!$^[,1M!szj!$[D$Ops4gre!$byt7set!$h[m!t|+5gbi!%,6n!s|%7gm!sC$!z&|:implM_!w1$!t2{7ge_exi!t/}:ge_R_noms!#EE=eqb_n!}l~5ro_nz!$rl:3ma!$kF89False_i!#[EpMem8!#g9$!$je35Peano2lt!%3z69nth_error!sD7!#OZ&!uB53Nat3add!s\?a!%9t,5!wc$8!tY$Na!se,!#Jp<7inj!#i2m3Lib7ZBridgeBinr64_!#8O-!t4v6zr_lit!#?ZM6!#i/M4!#=zv?!#i/,load!#ms@:bv_extract!%0j=N!#vqL!#uE%@!#u@&_to_word!#B7H9bvmap_set!v9{load8!$~D&!t2v=sf_addr_ztobv!t0w6!t0$2!zRN!#p/w:sf!#YR$MR!t,w7sf_btgt!#B+r7evt_cu!#:v|=call_mret_ev!u5lGzU5GzPcU@!s_$!$Oj$_pc_u!u?|8str_hom!#O>|9str_slack!#?L|path_carry!$_n9x!#b592or02!tf|>!um$_of_owne!#;gn!#M1%6ret_pc!%Z]=N0!$>/A5bv!#MH~:head!wa%!{&}fr!t0~zErr;!#WB%call!u=}ge_K_sub!#GP<add_0_r!#5,|ro_cst!vm~!vm%!{~+!$PJk!$-p25v!#Eiq4StepF!$ED6!%4?k!%+%3!$Cw%!#>CM:!wz}!#QE%!#SRm!#WJ,!#RK%!$REq3Mem5wr_a!#>G|6ge_snp!u'r3le8!#CUzevt_mem!u$r!#yk+8".
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** "%s%s%s", as gz_error passes it to snprintf. *)
Definition fmt_sss : list Z := [37; 115; 37; 115; 37; 115].

(** A stack pointer lowered by [k] (the stepper's form). *)
Lemma ge_sp_minus : forall (sp : word) k, - bv_unsigned sp <= k <= 0 ->
  bv_unsigned (Z_to_bv 64 (bv_unsigned sp + k)) = bv_unsigned sp + k.
Proof.
  intros sp k Hk. pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. cbn in R.
  rewrite unsigned_lit_wrap. rewrite Z.mod_small; lia.
Qed.

Lemma disj_all_cons2 : forall a b W K, disj_all [(a, b)] K -> disj_all W K -> disj_all ((a, b) :: W) K.
Proof.
  intros a b W K H1 H2. unfold disj_all in *. rewrite Forall_forall in *. intros iv Hiv.
  specialize (H1 iv Hiv). specialize (H2 iv Hiv). cbn [disjoint_from] in *. tauto.
Qed.

Section GzErr.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Variable stack_of : gz_fn -> Z.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Hypothesis Halign : law_owned_align addr env.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.

(** Where a C string lives: inside an allocation the gz layer owns (its NUL too), in read-only memory,
    or in the caller's frame, above the callee's stack pointer [sp].  (strlen reads the aligned word
    holding the NUL; the instance shows that word readable.) *)
Definition str_home (sp : word) (O : list (ptr * Z)) (P : Z) (bs : list Z) : Prop :=
  (exists p n, In (p, n) O /\ addr p = P /\ zlen bs + 1 <= n) \/ ro_bytes usegs P (gz_bytes (bs ++ [0]))
  \/ bv_unsigned sp <= P.

Definition str_slack (m : mem) (P : Z) (bs : list Z) : Prop :=
  exists slack : list byte, bytes_at usegs m (P + zlen bs + 1) slack /\ (- (P + zlen bs + 1)) mod 8 <= Z.of_nat (length slack).

(** strlen(P): no effect, the length in a0. *)
Definition strlen_cspec : Prop :=
  forall (O : list (ptr * Z)) (P : Z) (bs : list Z),
  call_contract usegs env frame (gzio_callee_pc_u CStrlen) (cstack_of CStrlen) O (mret (zlen bs)) []
    (fp_of addr O) (fun _ => O)
    (fun _ _ m sp a0 _ _ _ _ _ _ _ => cstr usegs m P bs /\ str_home sp O P bs /\ str_slack m P bs /\ a0 = wz P)
    (fun r _ _ a0' => a0' = wz r).

Definition snprintf3_cspec : Prop :=
  forall (O1 O2 : list (ptr * Z)) (q : ptr) (n Fm P1 P2 P3 : Z) (bs1 bs2 bs3 : list Z),
  zlen bs1 + zlen bs2 + zlen bs3 <= 80 -> zlen bs1 + zlen bs2 + zlen bs3 + 1 <= n -> n < 2 ^ 31 ->
  call_contract usegs env frame (gzio_callee_pc_u CSnprintf) (cstack_of CSnprintf) (O1 ++ (q, n) :: O2)
    (mret (zlen bs1 + zlen bs2 + zlen bs3)) [] (fp_of addr (O1 ++ O2)) (fun _ => O1 ++ (q, n) :: O2)
    (fun _ _ m sp a0 a1 a2 a3 a4 a5 _ _ =>
       a0 = wz (addr q) /\ a1 = wz n /\ 0 < addr q /\ addr q + n < 2 ^ 63
       /\ ro_bytes usegs Fm (gz_bytes (fmt_sss ++ [0])) /\ a2 = wz Fm
       /\ cstr usegs m P1 bs1 /\ str_home sp (O1 ++ O2) P1 bs1 /\ str_slack m P1 bs1 /\ a3 = wz P1
       /\ cstr usegs m P2 bs2 /\ str_home sp (O1 ++ O2) P2 bs2 /\ str_slack m P2 bs2 /\ a4 = wz P2
       /\ cstr usegs m P3 bs3 /\ str_home sp (O1 ++ O2) P3 bs3 /\ str_slack m P3 bs3 /\ a5 = wz P3)
    (fun r _ m' a0' => a0' = wz r /\ u8arr usegs m' (addr q) (gz_bytes (bs1 ++ bs2 ++ bs3 ++ [0]))).

Hypothesis Hlaws : env_laws usegs addr env frame client.
Hypothesis Hmalloc : malloc_spec usegs gops gzio_callee_pc_u cstack_of addr env frame.
Hypothesis Hfree : free_spec usegs gops gzio_callee_pc_u cstack_of addr env frame.
Hypothesis Hstrlen : strlen_cspec.
Hypothesis Hsnprintf : snprintf3_cspec.
Hypothesis Hslack : law_owned_slack usegs addr env.
Hypothesis Hcstk : forall cf, 0 <= cstack_of cf.
Hypothesis Hstk_free : 48 + cstack_of CFree <= stack_of FGz_error.
Hypothesis Hstk_malloc : 48 + cstack_of CMalloc <= stack_of FGz_error.
Hypothesis Hstk_strlen : 48 + cstack_of CStrlen <= stack_of FGz_error.
Hypothesis Hstk_snprintf : cstack_of CSnprintf <= stack_of FGz_error.

(** A string filling an owned block: its NUL word's tail is readable ([law_owned_slack]). *)
Lemma slack_of_owned : forall c s m O sp tp lo (p : ptr) bs,
  env c s m O sp tp lo -> In (p, zlen bs + 1) O -> str_slack m (addr p) bs.
Proof using Hslack.
  intros c s m O sp tp lo p bs He Hin. pose proof (Hslack _ _ _ _ _ _ _ He) as HF.
  rewrite Forall_forall in HF.
  specialize (HF (addr p, addr p + (zlen bs + 1)) (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) _ _ Hin)).
  cbn [snd] in HF. unfold str_slack. replace (addr p + zlen bs + 1) with (addr p + (zlen bs + 1)) by lia. exact HF.
Qed.

(** A literal's NUL word's tail, in rodata. *)
Lemma slack_of_ro : forall m M bs sl, mem_inv usegs m -> 0 <= M ->
  ro_bytes usegs (M + zlen bs + 1) sl -> (- (M + zlen bs + 1)) mod 8 <= Z.of_nat (length sl) ->
  M + zlen bs + 1 + Z.of_nat (length sl) <= 2 ^ 64 -> str_slack m M bs.
Proof using.
  intros m M bs sl Hmi HM Hro H8 Hb. exists sl. split; [| exact H8].
  apply ro_bytes_at; [exact Hmi| unfold zlen; lia| exact Hb| exact Hro].
Qed.

(* ------------------------------------------------------------------------- *)
(* The model, cut where the machine code meets its callees                   *)
(* ------------------------------------------------------------------------- *)

(** The old message: freed (unless the old error was Z_MEM_ERROR) and forgotten. *)
Definition ge_head (g : G) : M St G :=
  match g_msg g with
  | Some (p, _) =>
      gbind gops (if negb (g_err g =? Z_MEM_ERROR) then gfree gops (Some p) else gret gops tt)
        (fun _ => gret gops (set_msg None g))
  | None => gret gops g
  end.

(** The rest, once x.have is settled. *)
Definition ge_k2 (err : Z) (msg : option (list Z)) (g2 : G) : M St G :=
  let g3 := set_err err g2 in
  match msg with
  | None => gret gops g3
  | Some m =>
      if err =? Z_MEM_ERROR then gret gops g3
      else
        let path := snd (g_path g3) in
        gbind gops (gmalloc gops (zlen path + zlen m + 3)) (fun p =>
        match p with
        | None => gret gops (set_err Z_MEM_ERROR g3)
        | Some q => gret gops (set_msg (Some (q, path ++ [58; 32] ++ m)) g3)
        end)
  end.

Definition ge_k (err : Z) (msg : option (list Z)) (g1 : G) : M St G := ge_k2 err msg g1.

Lemma gz_error_split : forall g err msg, gz_error gops g err msg = gbind gops (ge_head g) (ge_k err msg).
Proof using. reflexivity. Qed.

Lemma implM_gbind : forall {A B : Type} (c : M St A) (k : A -> M St B) s Q ms,
  implM usegs c s (fun a s' ms' => implM usegs (k a) s' Q ms') ms -> implM usegs (gbind gops c k) s Q ms.
Proof using gbind_mbind.
  intros A B c k s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'.
Qed.

Lemma implM_gret : forall {A : Type} (a : A) s Q ms, evt usegs (Q a s) ms -> implM usegs (gret gops a) s Q ms.
Proof using gret_mret. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

(** A callee whose action is a pure return, called from machine code. *)
Lemma call_mret_evt : forall {A : Type} (pc stk : Z) (O : list (ptr * Z)) (v : A) (K : list (Z * Z))
    (O' : A -> list (ptr * Z)) pre (R : A -> St -> mem -> word -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z),
  call_contract usegs env frame pc stk O (mret v) [] K O' pre R ->
  env c s m O sp tp lo -> pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  evt usegs (gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] K O' R v s)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz pc) fc None m (seg_rom usegs)).
Proof using.
  intros A pc stk O v K O' pre R ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
         s10 s11 t3 t4 t5 t6 F fc m c s lo Hc He Hp Hl Hs Hf.
  exact (Hc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
            F fc m c s lo He Hp Hl Hs Hf).
Qed.

(** The kept regions of gz_error: the z_stream and the caller's [Orest]. *)
Definition ge_K (A : Z) (Orest : list (ptr * Z)) : list (Z * Z) :=
  (A + GZ_OFF_STRM, A + GZ_STATE_SIZE) :: fp_of addr Orest.

(** gz_error's result relation (the statement's, with the state block at [A]). *)
Definition ge_R (g : G) (err : Z) (msg : option (list Z)) (A : Z) (Orest : list (ptr * Z))
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) : G -> St -> mem -> word -> Prop :=
  fun g' _ m' _ =>
    err_result g err g'
    /\ (g_err g' = Z_MEM_ERROR -> g_msg g' = None) /\ (msg = None -> g_msg g' = None)
    /\ rw_cells usegs m' A (head_cells addr g' nxt inp outp start skip how eof past rst pad0 pad1)
    /\ forall p bs, g_msg g' = Some (p, bs) ->
         u8arr usegs m' (addr p) (gz_bytes (bs ++ [0])) /\ 0 < addr p /\ addr p + zlen bs + 1 < 2 ^ 63
         /\ Forall (fun iv => addr p + zlen bs + 1 <= fst iv \/ snd iv <= addr p)
                   ((A, A + GZ_STATE_SIZE) :: fp_of addr Orest).

(** Inside gz_error's frame: [env] at the lowered stack pointer for what the gz layer owns ([O]), the
    client framed and the kept regions unchanged since the entry ([s], [m]). *)
Definition ge_inv (A : Z) (Orest : list (ptr * Z)) (sp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem)
    (O : list (ptr * Z)) (st : St) (m1 : mem) : Prop :=
  env c st m1 O (wz (bv_unsigned sp + -48)) tp lo /\ frame c s st m m1 sp [] /\ keeps usegs (ge_K A Orest) m m1.

Ltac ileave := lazymatch goal with |- evt _ _ _ => apply evt_done | _ => idtac end;
  lazymatch goal with
  | |- ITree.impl _ _ (?c ?s) (ITree.epost (fun p => ?Q (fst p) (snd p))) ?ms => change (implM usegs c s Q ms)
  | _ => idtac
  end.

(** A C int compared through its 64-bit pattern. *)
Lemma mod64_inj : forall v k, - 2 ^ 31 <= v < 2 ^ 31 -> - 2 ^ 31 <= k < 2 ^ 31 ->
  v mod 18446744073709551616 = k mod 18446744073709551616 -> v = k.
Proof using.
  intros v k Hv Hk E.
  pose proof (Z.div_mod v 18446744073709551616 ltac:(lia)) as Dv.
  pose proof (Z.div_mod k 18446744073709551616 ltac:(lia)) as Dk.
  pose proof (Z.mod_pos_bound v 18446744073709551616 ltac:(lia)) as Bv.
  pose proof (Z.mod_pos_bound k 18446744073709551616 ltac:(lia)) as Bk.
  set (qv := v / 18446744073709551616) in *. set (qk := k / 18446744073709551616) in *.
  set (rv := v mod 18446744073709551616) in *. set (rk := k mod 18446744073709551616) in *.
  clearbody qv qk rv rk. lia.
Qed.

Lemma sub_fp_head : forall (lo hi A : Z) (W : list (Z * Z)), In (A, A + 248) W ->
  sub_fp [(lo, hi); (A, A + 136)] ((lo, hi) :: W).
Proof using.
  intros lo hi A W Hin x [H1 H2]. pose proof (outside_mem _ _ _ x Hin H2) as H3.
  cbn [outside]. split; [exact H1|]. split; [lia| exact I].
Qed.

Lemma sub_fp_head1 : forall (lo hi A : Z) (W : list (Z * Z)), In (A, A + 248) W ->
  sub_fp [(A, A + 136)] ((lo, hi) :: W).
Proof using.
  intros lo hi A W Hin x [_ H2]. pose proof (outside_mem _ _ _ x Hin H2) as H3.
  cbn [outside]. split; [lia| exact I].
Qed.

Lemma disj_K_stk : forall lo hi A Orest, A + 248 <= lo \/ hi <= A ->
  Forall (fun iv => snd iv <= lo \/ hi <= fst iv) (fp_of addr Orest) -> disj_all [(lo, hi)] (ge_K A Orest).
Proof using.
  intros lo hi A Orest H1 H2. unfold disj_all, ge_K. apply Forall_cons.
  - cbn [disjoint_from fst snd]. unfold GZ_OFF_STRM, GZ_STATE_SIZE. split; [lia| exact I].
  - refine (Forall_impl _ _ H2). intros [a b] Hab. cbn [disjoint_from fst snd] in *. split; [lia| exact I].
Qed.

Lemma disj_K_head : forall A Orest, Forall (fun iv => A + 248 <= fst iv \/ snd iv <= A) (fp_of addr Orest) ->
  disj_all [(A, A + 136)] (ge_K A Orest).
Proof using.
  intros A Orest H. unfold disj_all, ge_K. apply Forall_cons.
  - cbn [disjoint_from fst snd]. unfold GZ_OFF_STRM, GZ_STATE_SIZE. split; [lia| exact I].
  - refine (Forall_impl _ _ H). intros [a b] Hab. cbn [disjoint_from fst snd] in *. split; [lia| exact I].
Qed.

Lemma ge_K_sub : forall A Orest O, In (A, A + 248) (fp_of addr O) -> incl Orest O ->
  forall x, ~ outside (ge_K A Orest) x -> ~ outside (fp_of addr O) x.
Proof using.
  intros A Orest O Hin Hinc. apply not_outside_sub. unfold ge_K. apply Forall_cons.
  - exists (A, A + 248). split; [exact Hin| cbn; unfold GZ_OFF_STRM, GZ_STATE_SIZE; lia].
  - apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
    unfold fp_of in *. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn). apply in_map_iff. exists pn. split; [reflexivity| apply Hinc; exact Hpn].
Qed.

Lemma ge_inv_init : forall A Orest sp tp lo c s m m0 O,
  env c s m O sp tp lo -> In (A, A + 248) (fp_of addr O) ->
  disj_all [(lo, bv_unsigned sp); (A, A + 136)] (ge_K A Orest) ->
  munch [(lo, bv_unsigned sp); (A, A + 136)] m m0 -> wmono usegs m m0 -> mem_inv usegs m0 ->
  0 <= lo -> lo + 48 <= bv_unsigned sp ->
  ge_inv A Orest sp tp lo c s m O s m0.
Proof using Hlaws client.
  intros A Orest sp tp lo c s m m0 O He Hin Hd MU WM Hmi Hlo Hsp.
  pose proof Hlaws as (_ & _ & _ & _ & Lown & Lpush & _).
  assert (MUw : munch ((lo, bv_unsigned sp) :: fp_of addr O) m m0)
    by (eapply munch_weaken; [apply sub_fp_head; exact Hin| exact MU]).
  destruct (Lown c s m m0 O sp tp lo He MUw WM Hmi) as [_ Hf].
  split; [| split].
  - apply (Lpush c s m m0 O sp _ tp lo He); [rewrite ge_sp_minus by lia; lia| exact MUw| exact WM| exact Hmi].
  - exact Hf.
  - eapply disj_all_keeps; [exact MU| exact WM| exact Hd].
Qed.

Lemma ge_inv_write : forall A Orest sp tp lo c s m O st m1 m2,
  ge_inv A Orest sp tp lo c s m O st m1 -> In (A, A + 248) (fp_of addr O) ->
  disj_all [(A, A + 136)] (ge_K A Orest) ->
  munch [(A, A + 136)] m1 m2 -> wmono usegs m1 m2 -> mem_inv usegs m2 -> 48 <= bv_unsigned sp ->
  ge_inv A Orest sp tp lo c s m O st m2.
Proof using Hlaws client.
  intros A Orest sp tp lo c s m O st m1 m2 (He & Hf & Hk) Hin Hd MU WM Hmi Hsp.
  pose proof Hlaws as (_ & _ & _ & _ & Lown & _ & _ & _ & _ & Ltrans & Lmono & _).
  assert (MUw : munch ((lo, bv_unsigned (wz (bv_unsigned sp + -48))) :: fp_of addr O) m1 m2)
    by (eapply munch_weaken; [apply sub_fp_head1; exact Hin| exact MU]).
  destruct (Lown c st m1 m2 O _ tp lo He MUw WM Hmi) as [He' Hf'].
  assert (Hs : bv_unsigned (wz (bv_unsigned sp + -48)) <= bv_unsigned sp) by (rewrite ge_sp_minus by lia; lia).
  split; [exact He'|]. split.
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hf (Lmono _ _ _ _ _ _ _ [] [] Hf' Hs (fun x H => H))).
  - eapply keeps_trans; [exact Hk|]. eapply disj_all_keeps; [exact MU| exact WM| exact Hd].
Qed.

Lemma ge_inv_call : forall A Orest sp tp lo c s m O O' st st' m1 m2 Kc,
  ge_inv A Orest sp tp lo c s m O st m1 ->
  env c st' m2 O' (wz (bv_unsigned sp + -48)) tp lo ->
  frame c st st' m1 m2 (wz (bv_unsigned sp + -48)) [] ->
  keeps usegs Kc m1 m2 -> (forall x, ~ outside (ge_K A Orest) x -> ~ outside Kc x) -> 48 <= bv_unsigned sp ->
  ge_inv A Orest sp tp lo c s m O' st' m2.
Proof using Hlaws client.
  intros A Orest sp tp lo c s m O O' st st' m1 m2 Kc (He & Hf & Hk) He' Hf' Hk' Hs Hsp.
  pose proof Hlaws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Ltrans & Lmono & _).
  assert (Hs' : bv_unsigned (wz (bv_unsigned sp + -48)) <= bv_unsigned sp) by (rewrite ge_sp_minus by lia; lia).
  split; [exact He'|]. split.
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hf (Lmono _ _ _ _ _ _ _ [] [] Hf' Hs' (fun x H => H))).
  - eapply keeps_trans; [exact Hk|]. eapply keeps_sub; [exact Hk'| exact Hs].
Qed.

(** The state block's head across a call that keeps the state block. *)
Lemma head_carry : forall O m1 m2 A cs, keeps usegs (fp_of addr O) m1 m2 -> In (A, A + 248) (fp_of addr O) ->
  rw_cells usegs m1 A cs -> cells_size cs = 136%nat -> rw_cells usegs m2 A cs.
Proof using.
  intros O m1 m2 A cs Hk Hin H Hsz. apply (rw_cells_agree usegs m1 m2 A cs H). rewrite Hsz.
  change (Z.of_nat 136) with 136. eapply keeps_agree_iv; [exact Hk| exact Hin| lia| lia].
Qed.

(** The saved registers (above the callee's stack pointer) across a call. *)
Lemma fr_carry : forall c st st' m1 m2 (sp' : word) a cs, frame c st st' m1 m2 sp' [] ->
  rw_cells usegs m1 a cs -> bv_unsigned sp' <= a -> rw_cells usegs m2 a cs.
Proof using Hlaws client env addr ptr.
  intros c st st' m1 m2 sp' a cs Hf H Ha. pose proof Hlaws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Labove & _).
  apply (rw_cells_agree usegs m1 m2 a cs H). intros x Hx. eapply Labove; [exact Hf| lia| exact I].
Qed.

(** The path (in [Orest]) at a later memory. *)
Lemma path_carry : forall A Orest m m1 (pp : ptr) path, keeps usegs (ge_K A Orest) m m1 ->
  In (pp, zlen path + 1) Orest -> cstr usegs m (addr pp) path -> cstr usegs m1 (addr pp) path.
Proof using.
  intros A Orest m m1 pp path Hk Hin [Hb Hf]. split; [|exact Hf].
  apply (bytes_at_agree usegs m m1 _ _ Hb).
  eapply keeps_agree_iv; [exact Hk| right; exact (in_fp addr Orest _ Hin)| cbn; lia|].
  cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia.
Qed.

(** A read-only string at any memory. *)
Lemma ro_cstr_carry : forall m m' P bs, cstr usegs m P bs -> ro_bytes usegs P (gz_bytes (bs ++ [0])) ->
  mem_inv usegs m' -> cstr usegs m' P bs.
Proof using.
  intros m m' P bs [Hb Hf] Hro Hmi. split; [|exact Hf]. destruct Hb as (H0 & Hl & _).
  apply ro_bytes_at; assumption.
Qed.

Lemma ro_nz : forall P l, ro_bytes usegs P l -> l <> [] -> P <> 0.
Proof using. intros P [|b l] H Hl E; [congruence|]. destruct H as [[_ H] _]. subst P. vm_compute in H. discriminate H. Qed.

Lemma er_k : forall (g : G) err hv e' mg, (hv = 0 \/ hv = x_have (g_x g)) -> (e' = err \/ e' = Z_MEM_ERROR) ->
  err_result g err (set_msg mg (set_err e' (set_have hv (set_msg None g)))).
Proof using. intros g err hv e' mg Hh He. exists hv, e', mg. split; [reflexivity| split; [exact He| exact Hh]]. Qed.

Lemma set_have_same : forall g : G, set_msg None g = set_have (x_have (g_x g)) (set_msg None g).
Proof using. intros g. destruct g as [self x]. destruct x. reflexivity. Qed.

(** The epilogue at 0x17aac: the saved registers back, the frame popped, the return. *)
Lemma ge_exit : forall (g g' : G) (err : Z) (msg : option (list Z)) (A : Z) (Orest : list (ptr * Z))
    (nxt inp outp start skip how eof past rst : Z)
    (pad0 pad1 j : list byte) (O0 : list (ptr * Z))
    (rao sp gp tp s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s st1 : St) (m m1 : mem) (lo : Z)
    (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3' t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  env c s m O0 sp tp lo ->
  ge_inv A Orest sp tp lo c s m ((g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ Orest) st1 m1 ->
  rw_cells usegs m1 (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
  ge_R g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1 g' st1 m1 a0 ->
  frm0 fc -> lo + 48 <= bv_unsigned sp ->
  evt usegs (gz_post usegs env frame rao sp gp tp s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo []
               (ge_K A Orest) (fun g'' => (g_self g'', GZ_STATE_SIZE) :: msg_allocs g'' ++ Orest)
               (ge_R g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1) g' st1)
    (MS (mkR ra (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3' s4 s5 s6 s7 s8
             s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x17d78) fc None m1 (seg_rom usegs)).
Proof using Hlaws client.
  intros g g' err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1 j O0 rao sp gp tp s0o s1o s2o s3 s4 s5
         s6 s7 s8 s9 s10 s11 c s st1 m m1 lo ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3' t3 t4 t5 t6 F fc
         Henv0 (Henv1 & Hfr1 & Hk1) FR HR Hfc Hlo.
  pose proof Hlaws as (Lmi & Lstk & _ & _ & _ & _ & Lpop & _).
  pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as Hst0.
  assert (Hlo0 : 0 <= lo) by (destruct Hst0 as (? & _); lia). clear Hst0.
  assert (Hs48 : bv_unsigned (wz (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply ge_sp_minus; lia).
  pose proof (stk_of_rw_cells usegs _ _ _ FR) as Hsfr. cbn in Hsfr. change (Z.of_nat 48) with 48 in Hsfr.
  replace (bv_unsigned sp + -48 + 48) with (bv_unsigned sp) in Hsfr by lia.
  pose proof (keep_intro _ Hsfr) as Ksfr. clear Hsfr.
  pose proof (keep_intro _ HR) as KR. clear HR.
  pose proof (keep_intro _ Henv1) as Kenv1. clear Henv1.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  unfold keep in Ksfr, KR, Kenv1.
  apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
  split; [exact Hfc|].
  split; [eapply (Lpop c st1 m1 _ sp _ tp lo s m O0 Kenv1 Henv0); [rewrite Hs48; lia| rewrite Hs48; exact Ksfr]|].
  split; [exact Hfr1|]. split; [exact Hk1| exact KR].
Qed.

(** The result relation for a handle left with no message. *)
Lemma ge_R_nomsg : forall (g : G) err msg hv e' A Orest nxt inp outp start skip how eof past rst pad0 pad1 st m' a0,
  (hv = 0 \/ hv = x_have (g_x g)) -> (e' = err \/ e' = Z_MEM_ERROR) ->
  rw_cells usegs m' A
    [C4 (wz hv); CB 4 (firstn 4 (pad0_14 g pad0)); C8 (wz nxt); C8 (wz (x_pos (g_x g))); C4 (wz (g_mode g));
     C4 (wz (g_fd g)); C8 (wz (addr (fst (g_path g)))); C4 (wz (g_size g)); C4 (wz (g_want g)); C8 (wz inp);
     C8 (wz outp); C4 (wz (g_direct g)); CB 4 (firstn 4 (skipn 4 (pad0_14 g pad0))); C4 (wz how);
     CB 4 (firstn 4 (skipn 8 (pad0_14 g pad0))); C8 (wz start); C4 (wz eof); C4 (wz past);
     C4 (wz (g_level g)); C4 (wz (g_strategy g)); C4 (wz rst); CB 4 pad1; C8 (wz skip);
     C4 (wz e'); CB 4 (firstn 4 (skipn 12 (pad0_14 g pad0))); C8 (wz 0)] ->
  ge_R g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1 (set_err e' (set_have hv (set_msg None g)))
    st m' a0.
Proof using.
  intros g err msg hv e' A Orest nxt inp outp start skip how eof past rst pad0 pad1 st m' a0 Hh He Hc.
  split; [exact (er_k g err hv e' None Hh He)|].
  split; [intros _; reflexivity|]. split; [intros _; reflexivity|].
  split; [exact Hc|].
  intros p bs E. discriminate E.
Qed.

(** From 0x176cc, malloc having given the new message block [q] of [n] bytes: its address stored,
    strlen(path), strlen(msg), and the tail call snprintf(q, n, "%s%s%s", path, ": ", msg). *)
Lemma ge_snp : forall (g : G) (hv err : Z) (bs : list Z) (sl : list byte) (M : Z) (Orest O0 : list (ptr * Z)) (A : Z)
    (q : ptr)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 j : list byte)
    (rao sp gp tp s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s st2 : St) (m m5 : mem) (lo : Z)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  (hv = 0 \/ hv = x_have (g_x g)) -> err <> Z_MEM_ERROR ->
  A = addr (g_self g) -> 0 < A -> A + 248 < 2 ^ 63 ->
  zlen (snd (g_path g)) < 32 -> In (fst (g_path g), zlen (snd (g_path g)) + 1) Orest ->
  Forall (fun iv => A + 248 <= fst iv \/ snd iv <= A) (fp_of addr Orest) ->
  A + 248 <= lo \/ bv_unsigned sp <= A ->
  lo <= bv_unsigned sp - stack_of FGz_error -> bv_unsigned sp mod 16 = 0 -> frm0 fc -> 0 <= lo ->
  env c s m O0 sp tp lo ->
  ge_inv A Orest sp tp lo c s m
    ((q, zlen (snd (g_path g)) + zlen bs + 3) :: (g_self g, GZ_STATE_SIZE) :: Orest) st2 m5 ->
  rw_cells usegs m5 (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
  rw_cells usegs m5 A
    [C4 (wz hv); CB 4 (firstn 4 (pad0_14 g pad0)); C8 (wz nxt); C8 (wz (x_pos (g_x g))); C4 (wz (g_mode g));
     C4 (wz (g_fd g)); C8 (wz (addr (fst (g_path g)))); C4 (wz (g_size g)); C4 (wz (g_want g)); C8 (wz inp);
     C8 (wz outp); C4 (wz (g_direct g)); CB 4 (firstn 4 (skipn 4 (pad0_14 g pad0))); C4 (wz how);
     CB 4 (firstn 4 (skipn 8 (pad0_14 g pad0))); C8 (wz start); C4 (wz eof); C4 (wz past);
     C4 (wz (g_level g)); C4 (wz (g_strategy g)); C4 (wz rst); CB 4 pad1; C8 (wz skip);
     C4 (wz err); CB 4 (firstn 4 (skipn 12 (pad0_14 g pad0))); C8 (wz 0)] ->
  keep (cstr usegs m (addr (fst (g_path g))) (snd (g_path g))) ->
  cstr usegs m M bs -> ro_bytes usegs M (gz_bytes (bs ++ [0])) -> zlen bs <= 46 ->
  ro_bytes usegs (M + zlen bs + 1) sl -> (- (M + zlen bs + 1)) mod 8 <= Z.of_nat (length sl) ->
  M + zlen bs + 1 + Z.of_nat (length sl) <= 2 ^ 64 ->
  0 < addr q -> addr q + (zlen (snd (g_path g)) + zlen bs + 3) < 2 ^ 63 ->
  Forall (fun iv => addr q + (zlen (snd (g_path g)) + zlen bs + 3) <= fst iv \/ snd iv <= addr q)
         (fp_of addr ((g_self g, GZ_STATE_SIZE) :: Orest)) ->
  evt usegs
    (gz_post usegs env frame rao sp gp tp s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] (ge_K A Orest)
       (fun g' => (g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ Orest)
       (ge_R g err (Some bs) A Orest nxt inp outp start skip how eof past rst pad0 pad1)
       (set_msg (Some (q, snd (g_path g) ++ [58; 32] ++ bs)) (set_err err (set_have hv (set_msg None g)))) st2)
    (MS (mkR (wz 0x17d0c) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz M) (wz A) (wz (addr q)) a1 a2 a3 a4 a5 a6
             a7 (wz (zlen (snd (g_path g)))) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x17d0c) fc None m5 (seg_rom usegs)).
Proof using Hstk_snprintf Hstk_strlen Hstk_free Hcstk Hslack Hsnprintf Hstrlen Hlaws client cstack_of.
  intros g hv err bs sl M Orest O0 A q nxt inp outp start skip how eof past rst pad0 pad1 j rao sp gp tp s0o s1o s2o
         s3 s4 s5 s6 s7 s8 s9 s10 s11 c s st2 m m5 lo t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
         Hhv Hne EA HA0 HA1 Hplen Hpin HE3 HsA Hlo Hsp Hfc Hlo0 Henv0 Hinv FR Hhead Kpath Hcm Hro Hbl Hrosl Hsl8 Hslb
         Hq0 Hq1 Hqsep.
  pose proof Hlaws as (Lmi & _ & _ & Lperm & _ & _ & Lpop & _ & _ & Ltrans & _).
  pose proof (Hcstk CFree) as HcF. pose proof (Hcstk CStrlen) as HcS. pose proof (Hcstk CSnprintf) as HcP.
  assert (Hs48 : bv_unsigned (wz (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply ge_sp_minus; lia).
  assert (Hsp48 : bv_unsigned (wz (bv_unsigned sp + -48)) mod 16 = 0).
  { rewrite Hs48. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  set (n := zlen (snd (g_path g)) + zlen bs + 3) in *.
  assert (HinA : In (A, A + 248) (fp_of addr ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest)))
    by (right; left; rewrite EA; reflexivity).
  assert (Hinc : incl Orest ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest)) by (intros x Hx; right; right; exact Hx).
  pose proof (disj_K_head A Orest HE3) as HKh.
  assert (Hbl0 : 0 <= zlen bs) by (unfold zlen; lia).
  assert (Hpl0 : 0 <= zlen (snd (g_path g))) by (unfold zlen; lia).
  pose proof Hinv as (Henv5 & _ & _). pose proof (Lmi _ _ _ _ _ _ _ Henv5) as Hmi5. clear Henv5.
  pose proof (keep_intro _ Hinv) as Kinv. clear Hinv.
  pose proof (keep_intro _ Henv0) as Kenv0. clear Henv0.
  pose proof (munch_refl [(A, A + 136)] m5) as MU. pose proof (wmono_refl usegs m5) as WM.
  zstep.
  unfold keep in Kinv.
  lazymatch goal with Hm : mem_inv usegs ?m6, MU : munch _ m5 ?m6, WM : wmono usegs m5 ?m6 |- _ =>
    pose proof (ge_inv_write A Orest sp tp lo c s m _ st2 m5 m6 Kinv HinA HKh MU WM Hm ltac:(lia)) as Hinv6;
    clear Kinv MU WM
  end.
  zstep. br K.
  zstep. zstep. zstep. zstep.
  (* strlen(path) *)
  destruct Hinv6 as (Henv6 & Hfr6 & Hk6).
  eapply evt_cut.
  { eapply (call_mret_evt (gzio_callee_pc_u CStrlen) (cstack_of CStrlen) ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest)
              (zlen (snd (g_path g)))).
    - exact (Hstrlen _ (addr (fst (g_path g))) (snd (g_path g))).
    - exact Henv6.
    - split; [exact (path_carry A Orest m _ _ _ Hk6 Hpin Kpath)|].
      split; [left; exists (fst (g_path g)), (zlen (snd (g_path g)) + 1); split; [right; right; exact Hpin| split; [reflexivity| lia]]|].
      split; [exact (slack_of_owned _ _ _ _ _ _ _ _ _ Henv6 (or_intror (or_intror Hpin)))|].
      reflexivity.
    - rewrite Hs48. lia.
    - exact Hsp48.
    - exact Hfc. }
  intros ms7 Hpost.
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F7 & fc7 & m7 & Ems7 &
                     Hfc7 & Henv7 & Hfr7 & Hkp7 & Hb0).
  subst ms7 b0.
  replace (ret_pc (wz 97572)) with (wz 97572) by (apply bv_eq; vm_compute; reflexivity).
  zh_drop_all_tac.
  pose proof (head_carry _ _ m7 A _ Hkp7 HinA Hhead eq_refl) as Hhead7. clear Hhead. rename Hhead7 into Hhead.
  pose proof (fr_carry _ _ _ _ _ _ _ _ Hfr7 FR ltac:(rewrite Hs48; lia)) as FR7. clear FR. rename FR7 into FR.
  pose proof (ge_inv_call A Orest sp tp lo c s m _ _ st2 st2 _ m7 _ (conj Henv6 (conj Hfr6 Hk6)) Henv7 Hfr7 Hkp7
                (ge_K_sub A Orest _ HinA Hinc) ltac:(lia)) as Hinv7.
  pose proof (Lmi _ _ _ _ _ _ _ Henv7) as Hmi7.
  clear Henv6 Hfr6 Hk6 Henv7 Hfr7 Hkp7.
  zstep. zstep. zstep.
  (* strlen(msg) *)
  destruct Hinv7 as (Henv7 & Hfr7 & Hk7).
  eapply evt_cut.
  { eapply (call_mret_evt (gzio_callee_pc_u CStrlen) (cstack_of CStrlen) ((q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest)
              (zlen bs)).
    - exact (Hstrlen _ M bs).
    - exact Henv7.
    - split; [exact (ro_cstr_carry m _ M bs Hcm Hro Hmi7)| split; [right; left; exact Hro|]].
      split; [| reflexivity].
      apply (slack_of_ro m7 M bs sl Hmi7); [| exact Hrosl| exact Hsl8| exact Hslb].
      destruct Hcm as [(HM & _) _]. exact HM.
    - rewrite Hs48. lia.
    - exact Hsp48.
    - exact Hfc7. }
  intros ms8 Hpost.
  destruct Hpost as (v0 & v1 & v2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & v3 & v4 & v5 & v6 & F8 & fc8 & m8 & Ems8 &
                     Hfc8 & Henv8 & Hfr8 & Hkp8 & Hd0).
  subst ms8 d0.
  replace (ret_pc (wz 97584)) with (wz 97584) by (apply bv_eq; vm_compute; reflexivity).
  zh_drop_all_tac.
  pose proof (head_carry _ _ m8 A _ Hkp8 HinA Hhead eq_refl) as Hhead8. clear Hhead. rename Hhead8 into Hhead.
  pose proof (fr_carry _ _ _ _ _ _ _ _ Hfr8 FR ltac:(rewrite Hs48; lia)) as FR8. clear FR. rename FR8 into FR.
  pose proof (ge_inv_call A Orest sp tp lo c s m _ _ st2 st2 _ m8 _ (conj Henv7 (conj Hfr7 Hk7)) Henv8 Hfr8 Hkp8
                (ge_K_sub A Orest _ HinA Hinc) ltac:(lia)) as Hinv8.
  pose proof (Lmi _ _ _ _ _ _ _ Henv8) as Hmi8.
  clear Henv7 Hfr7 Hk7 Henv8 Hfr8 Hkp8.
  (* the epilogue, then the tail call *)
  pose proof (stk_of_rw_cells usegs _ _ _ FR) as Hsfr. cbn in Hsfr. change (Z.of_nat 48) with 48 in Hsfr.
  replace (bv_unsigned sp + -48 + 48) with (bv_unsigned sp) in Hsfr by lia.
  pose proof (keep_intro _ Hsfr) as Ksfr. clear Hsfr.
  pose proof (keep_intro _ Hinv8) as Kinv8. clear Hinv8.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  (* snprintf(q, n, "%s%s%s", path, ": ", msg) at the caller's stack pointer *)
  unfold keep in Ksfr, Kinv8, Kenv0.
  destruct Kinv8 as (Henv8 & Hfr8 & Hk8).
  pose proof (Lpop c st2 m8 _ sp _ tp lo s m O0 Henv8 Kenv0 ltac:(rewrite Hs48; lia) ltac:(rewrite Hs48; exact Ksfr))
    as Henv8'.
  assert (Hz2 : zlen [58; 32] = 2) by reflexivity.
  assert (En : zlen (snd (g_path g) ++ [58; 32] ++ bs) + 1 = n)
    by (unfold n, zlen; rewrite !length_app; cbn [length]; lia).
  eapply evt_mono.
  { eapply (call_mret_evt (gzio_callee_pc_u CSnprintf) (cstack_of CSnprintf)
              ([] ++ (q, n) :: (g_self g, GZ_STATE_SIZE) :: Orest) (zlen (snd (g_path g)) + zlen [58; 32] + zlen bs)).
    - exact (Hsnprintf [] ((g_self g, GZ_STATE_SIZE) :: Orest) q n 0x105f6 (addr (fst (g_path g))) 0x10677 M
               (snd (g_path g)) [58; 32] bs ltac:(rewrite Hz2; lia) ltac:(unfold n; rewrite Hz2; lia) ltac:(unfold n; lia)).
    - exact Henv8'.
    - split; [reflexivity|]. split; [reflexivity|]. split; [exact Hq0|]. split; [exact Hq1|].
      split; [apply ro_bytes_b_sound; vm_compute; reflexivity|]. split; [reflexivity|].
      split; [exact (path_carry A Orest m _ _ _ Hk8 Hpin Kpath)|].
      split; [left; exists (fst (g_path g)), (zlen (snd (g_path g)) + 1);
              split; [right; exact Hpin| split; [reflexivity| lia]]|].
      split; [exact (slack_of_owned _ _ _ _ _ _ _ _ _ Henv8' (or_intror (or_intror Hpin)))|].
      split; [reflexivity|].
      split.
      { split.
        - apply ro_bytes_at; [exact Hmi8| lia| cbn; lia| apply ro_bytes_b_sound; vm_compute; reflexivity].
        - apply Forall_cons; [lia| apply Forall_cons; [lia| apply Forall_nil]]. }
      split; [right; left; apply ro_bytes_b_sound; vm_compute; reflexivity|].
      (* ": " is followed in rodata by "unkn" (0x10654), the rest of its NUL word *)
      split; [apply (slack_of_ro m8 0x10677 [58; 32] (gz_bytes [117; 110; 107; 110; 111; 119]) Hmi8);
              [lia| apply ro_bytes_b_sound; vm_compute; reflexivity| cbn; lia| cbn; lia]|].
      split; [reflexivity|].
      split; [exact (ro_cstr_carry m _ M bs Hcm Hro Hmi8)|].
      split; [right; left; exact Hro|].
      split; [| reflexivity].
      apply (slack_of_ro m8 M bs sl Hmi8); [| exact Hrosl| exact Hsl8| exact Hslb].
      destruct Hcm as [(HM & _) _]. exact HM.
    - lia.
    - exact Hsp.
    - exact Hfc8. }
  intros ms' Hpost.
  destruct Hpost as (x0 & x1 & x2 & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & x3 & x4 & x5 & x6 & F' & fc' & m' & Ems' &
                     Hfc' & Henv' & Hfr' & Hkp' & Hy0 & Hu8).
  subst ms'.
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc'|].
  split.
  { cbn [g_self set_msg set_err set_have set_x msg_allocs g_msg]. rewrite En. cbn [app].
    eapply Lperm; [| exact Henv']. cbn [app]. apply perm_swap. }
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr8 Hfr')|].
  split.
  { eapply keeps_trans; [exact Hk8|]. eapply keeps_sub; [exact Hkp'|].
    apply ge_K_sub; [left; rewrite EA; reflexivity| intros x Hx; right; exact Hx]. }
  assert (HinA' : In (A, A + 248) (fp_of addr ([] ++ (g_self g, GZ_STATE_SIZE) :: Orest)))
    by (left; rewrite EA; reflexivity).
  pose proof (head_carry _ _ m' A _ Hkp' HinA' Hhead eq_refl) as Hhead'.
  unfold ge_R.
  split; [exact (er_k g err hv err (Some (q, snd (g_path g) ++ [58; 32] ++ bs)) Hhv (or_introl eq_refl))|].
  split; [intros E; exfalso; exact (Hne E)|]. split; [intros E; discriminate E|].
  split; [exact Hhead'|].
  intros p0 bs0 E. cbn [g_msg set_msg] in E. injection E as Ep Eb. subst p0 bs0.
  split; [rewrite <- !app_assoc; exact Hu8|].
  split; [exact Hq0|].
  assert (En2 : zlen (snd (g_path g) ++ 58 :: 32 :: bs) + 1 = n) by exact En.
  split; [lia|].
  cbn [fp_of map fst snd] in Hqsep. rewrite <- EA in Hqsep.
  replace (addr q + zlen (snd (g_path g) ++ 58 :: 32 :: bs) + 1) with (addr q + n) by lia.
  exact Hqsep.
Qed.

(** From 0x1769c (x.have settled to [hv]): the error stored; with a message (not for Z_MEM_ERROR)
    "path: msg" allocated and written. *)
Lemma ge_tail2 : forall (g g2 : G) (hv err : Z) (msg : option (list Z)) (M : Z) (Orest O0 : list (ptr * Z)) (A : Z)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 j : list byte)
    (rao sp gp tp s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s st1 : St) (m m1 : mem) (lo : Z)
    (ra t0 t1 t2 ws a0 a2 a3 a4 a5 a6 a7 s2 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  (hv = 0 \/ hv = x_have (g_x g)) -> g2 = set_have hv (set_msg None g) ->
  - 2 ^ 31 <= err < 2 ^ 31 -> A = addr (g_self g) -> 0 < A -> A + 248 < 2 ^ 63 ->
  zlen (snd (g_path g)) < 32 -> In (fst (g_path g), zlen (snd (g_path g)) + 1) Orest ->
  Forall (fun iv => A + 248 <= fst iv \/ snd iv <= A) (fp_of addr Orest) ->
  A + 248 <= lo \/ bv_unsigned sp <= A ->
  Forall (fun iv => snd iv <= lo \/ bv_unsigned sp <= fst iv) (fp_of addr Orest) ->
  lo <= bv_unsigned sp - stack_of FGz_error -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  env c s m O0 sp tp lo ->
  ge_inv A Orest sp tp lo c s m ((g_self g, GZ_STATE_SIZE) :: Orest) st1 m1 ->
  rw_cells usegs m1 (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
  rw_cells usegs m1 A
    [C4 (wz hv); CB 4 (firstn 4 (pad0_14 g pad0)); C8 (wz nxt); C8 (wz (x_pos (g_x g))); C4 (wz (g_mode g));
     C4 (wz (g_fd g)); C8 (wz (addr (fst (g_path g)))); C4 (wz (g_size g)); C4 (wz (g_want g)); C8 (wz inp);
     C8 (wz outp); C4 (wz (g_direct g)); CB 4 (firstn 4 (skipn 4 (pad0_14 g pad0))); C4 (wz how);
     CB 4 (firstn 4 (skipn 8 (pad0_14 g pad0))); C8 (wz start); C4 (wz eof); C4 (wz past);
     C4 (wz (g_level g)); C4 (wz (g_strategy g)); C4 (wz rst); CB 4 pad1; C8 (wz skip);
     C4 (wz (g_err g)); CB 4 (firstn 4 (skipn 12 (pad0_14 g pad0))); C8 (wz 0)] ->
  keep (cstr usegs m (addr (fst (g_path g))) (snd (g_path g))) ->
  match msg with
  | None => ws = wz 0
  | Some bs => cstr usegs m M bs /\ ro_bytes usegs M (gz_bytes (bs ++ [0])) /\ zlen bs <= 46 /\ ws = wz M
               /\ (err <> Z_MEM_ERROR ->
                   exists sl, ro_bytes usegs (M + zlen bs + 1) sl
                              /\ (- (M + zlen bs + 1)) mod 8 <= Z.of_nat (length sl)
                              /\ M + zlen bs + 1 + Z.of_nat (length sl) <= 2 ^ 64)
  end ->
  implM usegs (ge_k2 err msg g2) st1
    (gz_post usegs env frame rao sp gp tp s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] (ge_K A Orest)
       (fun g' => (g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ Orest)
       (ge_R g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1))
    (MS (mkR ra (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 ws (wz A) a0 (wz err) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x17cdc) fc None m1 (seg_rom usegs)).
Proof using Hstk_snprintf Hstk_strlen Hstk_malloc Hstk_free Hcstk Hslack Hsnprintf Hstrlen Hmalloc Hlaws client cstack_of gbind_mbind gret_mret.
  ltac2:(KReplay.run1z_chk (kr_t_UGzLibP ()) [] "#NwDp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp%Sp%Tp%Up'2p'3p'4p'5p'6g0000p,3ptrp,2DSp,2ISO3S10Q10g001HS11Q11g001fS12g002HS13Q11O1O1Q11Q13g002hS14!sn%Q11O2S15O1S16Q16!sJ$!s%>3g003HS17g003kS18g004IS19Q!s%$g004nS1:O1O1S1;O1S1<O1S1=O1S1>O1S1?Q!s%&7Q18Q!s^'Q!sM%@O1S1AO1S1BO1S1CO1S1DQ!s%Op,2Clp,2St!s'$!s;$2Q!tI%EpB1000S1FQ1F!uD$D!s%Sg005SQ!ul$6?S1G!u1$!ud&HO1S1IQ1DO2S1J!uW'!uD$KO1S1Lg006dS1Mg007>S1NQ11fkg007XS1OO3Q!s8,86g009NS1P!x\3fmO4O1O3O2!sU$0fmg00:cS1Q!sP4lg00<=S1R!s@3g00=VS1SQ!xs,!y9&2S1TO1S1UfnO5O5O3g00>8S1Vg00>SS1Wg00>oS1Xg00?LS1Yg00?iS1Z!u~/[Q1ZQ1G!s%-!s?&\O1S1]O1S1^O1S1_O2S1`O1S1aflO2g00@GS1bflQ1`O2!uW&1fhp,4addrg00@cS1c!u^4p!v0%Q1bQ1OfiO2Q1bg00B;S1dfjQ!tk&!s%%^!tX%e!s,%fO2Q1YQ!u$,!tf$gO1S1hO2S1!sr,XS1j!|g%CnS1k!vU1g00DKS1l!th4sO4!wp%Z!xv&m!u]$EcS1nQ15g00F:S1o!}@+g00FZS1p!t,1Q!t$6tO4S1qO3Q1dQ!th$Q!tc3Q1q!tJ+:O1O2O4fn!x?$G7S1rQ14!~1%O2S1sQ1sQ1MQ1WQ1dfnQ1fO2S1tQ1p!sJ%f0O3S1uO2!sH$k!s;/vfnO2O2i202ivpB0120g00GXS1w!u''!x+$foO3O3!t3'tfL!ss$g00HnS1xQ1Cf`O2!sr%Q1rQ!ta0vfN!tI&!sO$bO2S1yQ1uO2O2!tA%Q!t<3q!t<%WfNg00IXS1zQ1yp,8stack_ofg00J5S1{!v7$!z$&g00KSS1|!t5&c!v[&@O1S1}O2Q1O!v]$L3S1~f=O1p,3envfVfUfSftfefcfQO7g00MFS20ftfvfffdfRfWfVfTg00NfS21Q15Q!xa-Q!{76|O4g00OFS22O4fvO3fUfSO;g00PeS23g00R>S24fT!xl$!t{$g!yo$SVS25!{T-9!}4-26O1S27!s2%8O1S29O2Q21g00T4S2:g00ULS2;g00VdS2<Q!s%7g00WCS2=!sl%>O1S2?O1S2@O1S2AO1S2BO1S2CO1S2D!}A$21Q!t&$WbS2EfaO1!s8%Q2Efb!s3/c!s3/d!s3/h!|o$Y:S2FQ2:O1O3!s$-4Q23Q24fUfv!t9+YZS2Gg00[2S2HQ1Cf|O2S2I!sz,;Q2@g00[XS2JQ1>!s4%\7S2K!wQ4~flO5S2L!|Y$!ta'Q!s}%uO2!tv-!s;%g00]OS2MQ!#7`5~O4!z,$!sZ+G!sZ+^fS2N!sW8!sU8`>S2O!sUC!t`&!{x&Q!#3\F~O4O3!tr;aTS2P!trMblS2Q!trJft!s;7s!t#9dDS2R!t#C;Q2@Q!xL-e^S2S!s4%Q!x<$!x>-!t%&fp!sg<Q!sb&D!sb4!tz'r!tz6fo!s;7n!uL9f<S2T!v|MgUS2U!sUJfm!uO3fk!u85q!t79i1S2V!w4P!vK'!#3?-DO1!s$%S2W!vb;Q1OO2S2XO1S2YQ!~K+S2Z!~P0!s$I4g00jHS2[g00k_S2\Q24fW!{rNp+01@O4S2]O3O!#<L5!s>$4O1Q12!s:'p-0f|Q1VQ!t<%Yf|f0O4Q1Vg00m:S2^Q24f|g00nRS2_g00okS2`Q11f0Q2!#H+$OQ2F!#Bh$3S2aO3O1S2bO3Q1VQ1W!#>#$f0!#:6%9!#B<&HO1S2cO1S2d!w%%eO2S2f!s[$NQ1DfRQ2IO3g010HS2g!#B5%~g010aS2hO3O1g012>S2i!#Hj&VQ!t|$Q1dQ1df~!tH&2O2S2j!#?:-S2kf0!tn,|Q1XQ2kO1!sH$<O1S2lO2g012XS2mg0138S2nQ1>f0O2O1S2o!#=n%dQ2kQ!s4%!#Bm'BO1S2pO2S2qO2!#?J$12slpB0121O2!#IB$!s@%!#=X%DfQQ2XO3S2ri223msgi232bsn10112200021112300g013XS2sQ10Q!#G`4!xj$Q!#G^4Q1Up+01BO5O5Q10g0146S2!#K/%24!s9%5NS2u!sh$f~f0O3f[g016mS2vQ24!#K_%!s}&Cl!#?%$p,5frameQ10fmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\fZfX!y>$sO1S2wg018KS2xfzf|O2Q1!yc%!#?KC0O4Q22O4S2yQ2`Q15g019i!sM7S2zf}O3O3i242g'!wG$4g01;DS2{p+01C!ue'zf|fyfxfwfvfuftfsfrfqfpfoO@OOg01<bS2|g01>7S2}fW!~V'!#@S&lO2Q29O2O2!uy$VfUfTfS!#4N%zO2fR!s2%!}R%2S2~fQfPfOfNfMfLfK!vM6JfIfHfGOOfF!t<'Z!#AQ,!s%%9!s/-!s2'2dO1S30!|_$3!#4k&32!#4v&!s$&2S33fEQ1SQ1DO1S34fYg01?LS35Q24O1O7O7i252g!#E~$5p,5Hlawsg01@k!x~84addr!y,1p,6clientO8Q1Vg01BH!ya<O5S36!sL%Ch!sL@7!sL%ED!tR@O5!sM%Ff!sp:!#56$1HC!uDKO!tG&Ie!sXCO!u?&KB!u?>!sI%L^!|kD!st'NB!#Ut&Cl!sB+3!sB%Oe!sB=QI!sB=Rl!sB=TP!v5B!xK'6g01V3!u>D!sW,7!#5S&!s$1S38O2S39Q!#4H/Q!#4C$A!#52%!#5J7B!#5J<D!#Ue$f\Q!#4vIn!#4xE[fYQ2wQ2xf{f}!#4i-!#4A&Q2zf~O3O3!#3z$Q!#3u$D!u?,f{f}fz!#3z6O@OOQ2|Q2}fX!#3n2m!#3n+lfkfW!#3p$!#3n%{O2!#3z&!t6$O2fR!#3m/!uB5K!#3m$OOfGQ33fFQ34fZQ!~a-f0Q36Q39Q1VQ37Q38!wb8E!uS$!wb:F!wb=H!wb&`!wbK!#7;%!wj@_f]!wb%!w-$!y4$!wh:p+01C!wk4H!uH,!sh,f~f}f|f{!wy1!wq-\!wq3q!wq,pfof[fZfYfXQ2~!#94&!t5$O2!#8{&!wr&!uJ5!x+&OOfKQ33fJQ34f^!wj37Q38f1!sX$b!u1$ftfrf`f>O8g01WXQ24fbf`!tj&tO2O4!#A1&OfaO2S3:!s6'x!#P0%Q2qO2Q11!s>%fb!#CE$bf0!sI&v!#@N&VQ!#By%Eg01XmS3;Q24feg01YjS3<f1!#]z$S!#cR$3=O3O1Q2iQ1>!s%$!s_&[<S3>Q24ffQ3<f2O1O3g01\OS3?!#BU%S3@O3i261b!wv$6O2!#B&&i271apB1127!#Bu%OfbO2f0!s2&c!tu%!uT+x!uT4e!uT3yO2S3A!uW3Q!uR%hQ!uM+!uE8Q!u@%i!u@+Q3@!y|&!u+-!u#'g01]1S3BQ3AQ1}O2S3C!u-%Q3A!uE'!s?&D!s4'!#[1&{O2S3E!sD&F!t$-000S3Gg01]bS3HQ1[Q1hO2S3I!#bK$Q1[O2S3J!sv'h!ut$!s1$i!sl'S3K!s/'L!sN'!s\$Mg01^JS3Ng01^fS3O!t,%f1!uZ$!wV$82Ha!uf$8S3PQ3MQ3N!si'iO2S3Q!uy-8S3RQ!tr&_O2S3SQ!tg,_!tg,`!tg,T!s/'U!t&&!tR&_!tR,!tL'V!tL1`O2S3W!tL1Xf1g01_JS3Yg01_dS3Zg01`J!uh'O2Q3JeS3[O1S3\Q3Tf4Q!s3%]Q3KQ11Q2Fg01`kS3^O1Q13Q3^O1g01aWS3_Q11f1O2S3`g01b5S3a!#eQ%1bSS3bg01c7S3c!s;'cbS3dg01dAS3eQ3eg01daS3fg01eAS3gQ!sQ&Q3dQ!sG$Q!sB%eS3hQ11g01fPS3i!#NS$O2S3jg01g3S3kg01gZS3l!sA$:O2S3mO4g01h=S3nO7S3oQ1SQ3eO1Q3oO8g01h]!t<,fO2S3pg01i?f0f2Q!vJ$j1S3qg01jQS3rO2S3sQ1NQ!s9$k1f0f!vY$rO!uG$k]!tb%f1O3O4S3ti294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1!xG$<S3u!su$!~>$!~{$v!s3&!w2$w!xP-<S3xf0fmf9O2i2=7__arith!s|$=i2>7__sat15!s7$>i2?!s7&3!s7$?i2@!s7&2!s7$@!s='A!s=&4!s7$A!se'B!s=&6!s7$Bi2C2_H!u'$Ci2D1!s1%Df1f0O2n20110!s#$12!s/&Q3:p,5Hcstkg01l<S3yO!u_&p,9c!#g-&Q3yO1O2!sQ-m^S3z!sQ9z!sQ2o@S3{!sQ9{O1O2g020bfyQ29Q3CQ3GQ3IQ3LQ3PQ3RQ3SQ3UQ3VQ3XQ!{u$Q!{n+!s%+21Q3^g022AS3|g022mS3}!z]$23VS3~!sJ$@O2S40Q!s?$Q!s:&?O2S41!s:1>O2S42!s:1<Q2=O1O2!s6'=O2S43O3S44!#Y?$g024?S45O2Q2F!}G$O3S46!}T,24kS47!tb%5IS48!{O$f1Q!s;$Q!}o%3O2S49f2!s;04O2S4:f4Q!sZ&O4O4O4Q!~7&Q3b!}Z7Q!}q9Q!}l$Q3jQ3kQ!}R&HO2S4;O4Q!}M$4<!}M,!t$b2cO2S4=!t$+>!t$`4=Q3kg025gS4?!t9$m!u8'!#l&%2S4@O3!t=+A!t=_g026JS4B!t7$!#55$ZQ28O1S4CO2S4DQ4;O3Q3kQ4@!t@+E!t@'g026mS4F!tEW7QS4G!uV%O2!vk$!tM$29O2S4H!t:&!vIBH!s^$j!sS&O7O8!s$%Q3pQ3!#57$9!#5L$!#5C$!#5;$i2E4__x!#T1$Ei2F4__x!#?-$Fi2G4__x4!s4$!tm$!s%,WQ1Of2O2S4I!s3&!zq$JQ1Wf5Q1zf2f3!#@i$WQ1dQ4Cf5O2S4Kf4!#A_+Xf4O!u[%Q1WQ29Q1O!#@I/!s+512<!s+$E!s+$F!s+$Gf0fm!#4:3!#t},Q1{O1!#@[$!#Hy%f9f;fNp,;Hstk_strlenO8!#7T$!#6b$!#7#$!#73-!#7$-!#6u$!$#{&!t%%!#Hk+3A!x#&L!uw$4LO3Q2s!sO$!#I0&zO2S4M!sM&!sj%!s+%|f0Q!#vN'i2H1z!wC$HS4OQ3BQ4M!sD&WQ1OQ4MO2Q!#C74|O2!sL$!vh1!#6^J!#4x%!#4s&Q3`!#3|+!z>@!|E%mg0284S4P!|S,25!#vh,4QO2!|k'}O2S4R!#6H%8WS4S!sl+Q4HO3S4T!{a+!{&?!v^-df0g029>S4UQ4Q!t1&VO2!s@$!w6&WO3!ya%!#HX&!#Nc$2O1!xp%i2I!#<N$5!#<|$Ii2J!s7&0!s7$Ji2K!s7%4!t\%K!s='L!sN&!sp%L!se'M!s=&!#>,$M!t{+Q4MQ!tl$4N!uz$9[S4X!sA&3E!sA$S4YQ4O!yV&3F!ua+f0!y9$S4Z!y7%fGQ1|Q4Y!ui$g02:7!sh$QQ1}Q3BQ!#I7%!yA&3E!yO8}!yO]!yL3!#:U%!yQ'g02:XS4[!#8PURQ4S!#5,,6S4\!x|;!vv'}!v9&]g02;<S4^!#IA%4_f!x/%!~C%I!w|%!x0/!w}/!wr%O4O6!wU&29O2f0O!#BS$D!~T04NO2O2S4`f0O6!~&+Q4`!~',g02;YS4a!sD$sQ1o!sJ$1!#q+41!#hkAp+01RO4S4b!#hq$4cO3O1S4d!yg$d!#qD,1Q!sB$2O4!t=,+01JQ1d!s-&fO!sh$eO3Q1nQ1sQ4e!$+\2p+01LO3!#4r&!t~'4bO1S4f!zN'!uGcS!#k7&4g!uD%h!uD$h!uD1g!uD2f0!~6%1fO2S4iO4O3i2N1A!{y$NQ3Y!tg/Q4f!sz$f!um&O2!u{$fPO6!uu>!#Zq%4c!u~+!x9$<3p+01Kp+01MfL!s9$=X!sR$s!w20K!w2&K!$6$0G!#r_$4jO1S4k!#j_%4l!uS$2wO3!#\I%!t-%O2O2fFQ20!tQ$p+01Nf}f{fifnfmfk!#o8Gp+01T!w&&!sh$O3flfjO;Q1V!$0y%o!ssPU!ss-OO3!#]12~!#]1+|fjO7!t5$!#_K$!#_B,~Q2wO7g02?7S4mQ24!un&M!s|%2flfkO4O2!#aH7!{o%!#aH9T!#aH<V!#aH%n!#aHIp!#e#+!#`07!#r#+!v_%!#aN&Np+01PO!#aN<Q!#aN3V!uN,!sh,!v/+!xi$!y%$Jp+01Ip!#b$&Gp+01Fp!#b2/C!#ao,j!wd2p!#s%$!wg'~f}!#aF&!#am+NO2fe!s5,SO2S4n!#hs1!u{5]f\f[fZOOfYQ33fXQ34fl!#b#0!z+&qfofm!z+LW!z+-Q!z+4p!#hY$!uF,l!z/1!#fQ'p+01B!z2$Q!z,/!w%$RO2fofn!z,$!sb-!xK+!vs$!sb5Q!v<&fpfoO4!zg8Wp+01V!zg:X!zg=Z!zg&r!zgN!xo-!uc$p!z{Eqfo!zs,!z6$T!zs>U!zs4Z!uZ,!sh,p!v9'!vz$Op!{4'!{/B!zs-n!xS6D!xS+p!uX+!#km&!zj,RO2S4ofi!s8,WO2S4p!#l51!v+5!{>&OOf]Q33f\Q34fp!z|3!y-&!{Z+p+01E!y-5!ux$VO2fsfrO4fGfwfufs!{WL]!{W-W!{W8G!v&0Efrf5O8g02@SS4qQ24fsO2g02AjS4r!#92%!wf$X!w4+Ffs!uq$u!tdL^!td-XO3fvftO;S4sfPO2Q2[Q4sO1Q4!#wc%!vw$v!tA+!xT$GftO7S4tfR!sW&tO1g02CGS4u!#<+5X!#<+%XQ!#;b,S4vfv!uR$DcS4wQ4vfvfvO3g02F:S4xQ24fw!sF$GVS4y!s5$fw!sF$Hmg02JNS4zQ24g02KfS4{!xL$g02M?Q14Q10!|v$O2S4|O1S4}!}{&_!uv$!}{:`!}{=bO5O5S4~fzO4g02NZS50Q4|Q4|!~4N!|IGp!#8R5p!~a8zfx!~O,[p!z+$!~O=^!~O4cp+01`p!v3'!sh%p!~h'Yp!x`'!~r,!v$$!{x$!#:{+!~|%O@Q1p!w;'f0O3S51Q1k!s812OQi2O1p!tT$OO2!#3$%v!{|6L!{|0!vG%!}b'!~n,ZO2S53fq!s8,_!#vB%!#xD'p!vmJ!#<#%OOfeQ33fdQ34fx!#3:+S54Q2sQ1Dg02P1S55g02QOS56g02R4S57Q18Q27O1S58g02R\S59Q58!$0W6GQ1g!$>$'5!#ST$5;O1S5<g02S?S5=Q58Q5<O2O3S5>O2S5?O2Q1D!$7f%0!vN&25Q1!s^$@O2S5A!#s<&S5B!ty%!vu-OQ5?O2O2Q5BQ3YQ1DQ5AO!$8^%Q5AQ5AO3e!wM2Q2XO2S5C!sa&g02T2S5D!ss+6g02UWS5Eg02V?S5FQ!v+$VkS5G!uq$CQ5>O3O3S5Hg02WVS5IQ56!uR$>O3O6S5J!tP'HQ5AQ1DeO3S5Kg02Y6S5L!~:%ZVS5Mg02[]S5NQ!~P$Q!~K&Q!~4+ap!}t%!~48b!~4=dO5O5f|O4Q!~+V!#;YPp!zGH|fz!~2,!}C$_!~2>`!~24ep+01bp!v1'!sh%p+01\p!~A'!~<LO@Q51Q52OQ!}g'f0O7i2P3ms!$;#$PQ2}fw!}u6M!}u+S5!v@$!v6%!#@:&!}f,[O2S5P!~2/`O2S5Q!$'C0p!v_M!$%I%OOffQ33feQ34fy!}~'Q59Q!#O%%!$:j19!s21!s8/!s%45;!$:{+S5R!$;2/!s9$S!s95TQ5=Q1KQ5T!~4%Ug02]3S5VQ5F!td$I!#31&HO1S5WO1S5X!sZ$!s?$!sy$2O3!sQ'O!sA-R!sA'>O4S5Y!sn$!~u$ZQ2|g02]_S5[!|t$!s+?g02^L!$=7$5\Q3?Q1DfgO2Q5\O4S5]!s8&nO2S5^!s;$!s8&tO2S5_!sp'!s`&!wb$O2S5`!sf&a!sV'!xz$O2S5b!tQ1!s_-GO2S5c!s_&d!s>%Q5QO2!sR2f~O2S5e!sO&f!#pf$!s?$wO2S5g!u`7!sa'l!uP+h!t/'P!t/4!yn$O2S5i!sR&j!t0+vO2S5k!u9<EO2S5l!s\&m!sZ&pO2S5n!tX3i!tX+oO4S5p!u=%4!ws=!s_'m!s_+q!s8&sO2S5r!t]6BO2S5s!sT&t!wQ/KO2S5u!u><FO2S5v!s_&w!t5&qO2S5x!t]3j!t]+yO4S5z!t4'Q5O!vw,!u>7k!s_+{!sX'!w;$|!t^6@O2S5}!sU&~!wT+uO2S60!u<<D!t0'61!sW&oO2S6!yf4h!sN+3!#wM$O4!#SP&!#[<0!#30&32O1S64O1S65O1S66!~P+2S67!#4&1O7Q3YQ12Q1LO1S68!tC$LQ5UO2S69O2S6:Q1NQ68g02_9S6;Q24Q33O2Q69O3dQ3YQ3qg02`;S6<O2S6=!$%v&2`[S6>Q5UO1Q6<O3dS6?!t:'4g02a[S6@Q1!td$AO1S6BQ3?Q6AQ1oQ!s?$Q5YQ5ZO4O2S6C!#>U$6Bg02bGS6D!s~&C!s~$Eg02c8S6FQ!$rG%2dUS6GQ5MQ2|!zr=!s+$63Q6!w#%Q60Q61!zF/MO2S6H!x0<HO2S6I!wc&J!y=&!#9$'aO2S6KO2Q5~!~c-xO2S6L!sy1q!sa3\O2S6MO2Q!{}$5gQ5zO4O4S6N!}:B!#5[%S6OQ5_Q5aO4Q!#5%+!#4c%frO2S6PQ5{O4S6QO4S6R!tO/!#;x/N!#;x'O2S6S!t>1!#4S%f0O2S6TQ5jO4Q5kQ!#34$O4fgQ67ffQ34fz!#RE,2i2Q1tpB012Q!#BA$f0O5!#DJ%55Q5PQ57Q58Q!#F%29Q1]!#:Y'6UQ!#Eg$6UO2O3S6VO2S6W!#Eg+2Q1FO1S6XQ3qQ6Xg02e]S6YQ24fzf0Q2@!wY&Fg02f]S6Zfzf0g02gaS6[Q2@!uz$Kg02h^S6\Q6K!$n,$S6]!$qQ$S!t-&^n0!$-u%20100!sz%Q6ZfzQ3<!#Po%\Q2mQ!$k]9!s%~!s%~!s%~!s%@W!xk%_O1S6`!#@^2!s$5S6a!sKE!s$~!s$VS6bO1S6cO2O1g02iFS6d!z<$S6eO3S6fO2S6g!#Ml'6h!#Ml1p+01[Q6WO2O2Q!sD&?Q6dQ5QO1S6!$a]$NQ!{~'Q!{y&!sf0\!|d%2S6j!|7-!{;%6jf0!{h$!{`46gO3i2R1!$`u$RQ2sQ3qQ3rQ3q!t@/f!|206jQ!uN%k!sy;!u_%Q3Y!sZ&y!ua3!ty&lQ6iO3S6m!#PP%!sS&!};+[Q!vs%S6n!sP&oQ6mO3Q4X!sS$fQ1F!tv'?Q1F!#5,$p!t{,{!sr,]!sr&Q6d!#7\+bO2S6q!%'g$O3i2S1o!u2$SQ3Y!w0$gO2Q6k!#x2,!wB%yQ6l!w,$g02jYS6r!s;$!u%%!$lB'6K!$ky;K!#Pl6cp+01QO5S6s!$kv053O1S6tQ!$l/1!$uM7!so$!$uP9Q!$uK4!sU'!sS7O!sSF!$uLT!sk'!$uO8Q2P!tqOQ!tqN+01Y!yc%u!sA6X!sA%v!t14R!t1F!$qG7@Q!x6$!$uP4p+01U!t=%w!sh@D!sh4EQ4pO1S6x!sy6T!sy%y!sA,4nO1S6z!uI4T!w%OU!sSH4o!v+1p!#u@%!w/5VO2S6{!t76V!t7>S6|!vH@W!vH-!$tnUS6}Q6bQ6|!w|$lfS!#Fs%2:O1Q3?Q2:Q6|O2S6~!#4W%!sA%g02l>S70Q!se$O2Q6~O3eQ3Yg02mWS7!$D\%7!sZ$!s4$g02n6S73Q6|O1!sR%Q1DQ6n!#_%'6lQ6nO3eO<O6Q!#@d,Q6\Q5Q!#@_%74g02oMS75!s:%6!vb&!#_W'5PO2!#9G&5Dp!#9V+6g030lS76!sL%Q!#_G'6VO3S77O3S78g031QS79!sG$8!sA$!$-B$6Xg0332S7:!#5[$78Q2@Q74O5S7;!#6t&oO2S7<O3e!#7@%7;Q7<Q6XeO3Q5LQ24Q5MQ!#_g<!#\a$!#_g9c!#_g<eO5O5f}!#_gX!#tGUp!#\3E}f{!#_j+^p!#]&$!#_j;aO!#_j2fp!#8e&b!sh,p!#_t&!#_oP!#_j8!#_c%!#Mn%!#Kr,6RQ!#JZ45|!#JP3S7=!#JS6!#^^9!#^O4G!#^g0!#_01!sD-26O1S7>O1O1S7?O1S7@!#B`,7AO!#C%?O1S7B!#^x%7BO2O3S7Cg034TS7Dg035@S7E!#^},G!#^8$7FO1S7G!#^b+!t6$!#^},ZQ2cO1S7H!sI-@!sI&6VO4S7IQ5ZQ2|Q!vF$!}]&!#l9,!#UA+S7JO2S7K!vh$Q6f!#mI,7LQ3YQ!#U@'7CO2S7M!#Sf%8Q!#U8$67O2Q7MO3dQ!#U$&Q6>Q7C!#T{&!sj$!#T`3!to$O4O2S7N!#T`&Q6D!s^%7NO3dg035lS7OQ24!tb'fzQ!#3I$6MQ77O3Q2@Q6]!#Bo%6GQ14g037QS7PQ1FO2S7QQ1oQ!s4$g038:S7R!#Rr<!s+%oQ5n!#U:$5kQ5m!#U:-NO2S7!z[2!#U:,IO2S7T!#S\$7U!#S-%6qO2!z{$!#U,'yO2S7V!sl06OQ!#U,1]!#6A$aO4Q6LQ6Q!#_;E!#WA2!#W4'6JQ5rQ5h!tR,!#7]1p!$4R$!#Tl'!t$1q!}5$!#V\/O4fh!wO'7!ss&5ZO2S7WO3fgQ34O5f0O4O2i2T1x!~K$TQ!#Y\$7LO2S7Xf0g038cS7YQ7XO1O;g03:?S7ZQ13!#;F$!#=>'6q!#FNPdp+01RO5S7[!#FN1P!#B|3!#FK<d!#FKPd!#FKNd!#FKfd!#FKRd!#FKN!sS1!#I{'!#FB+!#F#@d!#F#G!wg$!#F#/!#C$-!#Er9!s[2!#Ga'!#FS'!#Ea-!#EP>d!#EPN!v-2z!ts/p+01Q!t_,!#GK2!#E99!vAGW!ud-!%:~V2!|\+3YQ11Q4lO2S7\g03;WS7]!sD'p+01]f0Q2mg03<mS7^f!%/9$7_Q4lO5g03>IS7`Q24f|p+01^f1fV!s>$?hS7a!$ut'!sB$O!$Xy%!s3$!#]eV6b!#<34!s96cO1S7dO!$tL$O2O1f0!tW0_!tW/_Q!sQ-S7eeQ7eg03A=S7fQ24f~!#T`+`!#UT&7g!#LW/e!s;%hf:g03BbS7ig03C>S7j!sg$!sa$f3Q6b!xhCh!#J{%7kQ73Q7hO1fX!#Ip47kO2O2Q3YQ71!sN$k!~K$:O7Q4qQ24Q6Zf~Q7gg03D`S7l!so$O3O2g03F8S7mQ24p!$}&&af4!tgFi!tg'n!uo0f!s;%ofY!tt6!%T:$72Q7iO;!%M}$Q6Z!tG$!vq,a!#XS&7lQ7oO1O3!s<$g03GWS7p!tk%7oO3O4Q!#8Q,7pf5!u,/p+01gO2!%]o&!sL'\Q!{11cf0Q!zx&Q!wk$I1S7qp+01dQ4lQ6UO3S7reQ7rg03JFS7s!$V>&!t{$e!t{$S7tO2S7u!sA3UO2S7v!w+$K1S7w!$NQ%1WQ11f!$vG$T!s4%Q11g03KVQ1W!$o#$O1i2U1y!sJ$U!sP%S7x!t+$O!}W&1OO2S7yQ7tQ7vg03L4S7z!t1'!s%/d!t=0!s19d!sS&!t%$g03LZ!td+M=Q1d!td&4O2i2V1m!s]$Vi2W1n!s1$WS7!$&p+!#PA$!v}$eO2S7|Q6cQ6Ug03MaS7}Q7!tk-2mQ2m!tc:7!#49&2mf0O1!%Z8%TS7~Q6bQ6U!sD&6UO2O<S80OBO<g03NFS81!~<0eO2S8!~?-e!~?$S83!~B$S8!$et%!sI14l!~b,85g03NmS86Q82Q84!sQ2!u&-4lO1S87O2S88!sd$g03OVS89!s_$2Q3Yp-0Q8!%E6$!s1%Q82O3eO3Q!y7=7xQ83Q88Q!xO_!wh07|Q7dQ87Q!wVO~Q7cQ4lQ7\O<S8:OBQ2qQ2q!wl'!vj$!$\~&!s@$O3eS8<O<O6f5O4Q85Q3B!#Dv+XO2S8=!$`1-8=!$`16p!$:[%8>!$`7CB!$]7/!#F3-[!#sy-8?!tD0?!tD7!sj6]!sj&S8@!sm%A!t_8HQ1[Q2pO2S8B!%&P+2pO!%&P&2q!%&P'8C!s/'D!%&P/2p!%&P38E!%&P/!w5%F!$m<,8S8G!$c288Cf8!%&8$8H!$ihE!$udWg03P<S8IQ3mO!$s,%8J!$tG+!$vID!$i|'!$jG$!#w$%8K!st&!$r2BS8L!{&$b!%$G&8M!#76'f!su%S8N!%2B/<S8Of0p+022fwO!$in$=i2X!$i/%!%$G$X!$deLi2Y!sa&!%$I$Y!sg%i2Z!s=&!#kh$Zi2[3HB!$el$[O4Q7uQ2s!#_d$!}C$W!z4$dp+01g!#9W$8P!#5['!yT&012WQ!#:+%!sS'f!sS&Q!}}$@O1S8RO2S8S!yC&T!sT3!v2$U!#NN$8V!%6y$!#44@SQ8V!#44aQ8QQ8U!#4yef!u<%!#9c'fO2S8W!#9c$Q80OBQ8RQ5Z!#59Q2@Q5Z!#5%%!v7%XO<S8Y!#5D'8;O<Q8!$x\%Q8Q!#3N+!vm$Z!v`A!#=X$7yQ8Q!wN+!sK-6UO1S8[O2!v>m!v1%8[!v1$O<f0O4Q8ZQ!#;j1gO2S8\!y7%!z7%!#;j$]!yR&^!#;j%!sI0!#;j/_Q86Q8\Q8^!sL2!#;U$`!yu%89!sJ$\!#;P&\!#;P+\Q8\!#;PF]Q8`!v=fg!tl%!yU+gO2!#;Z%!#:y,!#:\%7O4Q8_Q3BQ!#9{%!xa'>!#:O:!uN$!#:LC!#98%!st'A!#:#I_!#:#'aO2!t798BQ8DQ8EQ!#8b<Q!#8[z!#7p1!}O%bO3Q8Ig03PcS8cQ!%,D+[O2S8dQ18!$OQ$!%-U'8e!#94H!t<%8K!sv&5ZO2!%--$!t4%8dQ1CO3S8f!#9?Kg!tf$bQ4i!%AL$8h!{5%Q8N!t,$!#=W,!#9>&i!#9>$4fx!#9>&!#93R!#9$-!#8u$!#8n$i2\4dHa!#8|$\O4Q8TeQ2nQ1>!#~e/kO2S8jO1O2g03QFS8kQ!s5$6!u1'!#8c$!s^$7lQ2G!sE%1O2!#9K'S8leQ8l!#5R%8PO2Q7!$w`$1Q8P!#:/+UO2!%i8$S!%ag$8mQ12!s1&ng03R`S8o!sU&i!#:1%p!tL3!u/+n!tP$!tV$S8q!sZ$g03T?S8rQ3?Q!#>H%!s1&1ZQ1eO1S8sO!$5C$1!tV&1O1Q8mO5S8tf3f2g03UUS8u!u4'p!t],UO2S8v!%h0%!%#y&8pQ8!ux$w!sO+8s!#?f$xQ1VQ3N!s+&3NO2S8yO2S8zO2f1Q8uQ8xQ8zg03V0S8{!sw,!y@$1dQ8v!#9>%|!t&+1dQ6!#<e&}O2S8~g03VNS90Q!#4z,f0!sI$!zT$QS9!u=$8vf1O6g03VkS92!uR$~Q8|g03WGS93!uZ'Q5ZO3O4O6Q8uQ3NQ8yQ7i!s2&3NQ7iQ7iO4O4S94O4O4g03WjS95!up&pQ8wQ8tO4eO7g03Y?S96!vA%!sG&t!#T&0!#],+Dp!#Zt%!s9&Ep+01V!#cE,p+01W!s62X!s62Y!s62]O1Q!%}@6!#]H3CO2S97!#U8,Q8@!#U6%CO5!#=J&!#A6&l!zY%98!zY;21!zY-99O2S9:!#:c$!sm2UO2Q99!|T'9;!#:^@9:!sc/8[O2S9<!sM/99O1S9=!#>BcQ98Q9<!#;pel!ty%!#;p'lO2!#?9,Q99Q9=!wJ&!u,$!|e%!s=$O3e!#<:/f5O4Q9;!#Av+!u~%m!wR&>O2S9?!sA3!$6I$9@!#B8I9>!sa+!#B$im!st%!uw+m!uw0O<f7O4Q9@!#B22nO2S9AQ!#AA'n!#B2$9B!y?&C!#B2$!sI14lO2S9D!#B5&9EQ86Q9AQ9C!sO287O2S9F!#B5'9AQ9A!#B5%9A!#B5'!s=$!#B5E9BQ9F!vJfn!tl%!vJ+!u{$G!#B8;>O4Q9Eg03ZXS9H!}>94O2S9IO1O1S9JO2S9K!%M9&Q2mQ9KO1O2!#VX/bO2S9L!#B9-9L!#C/:!wX$M!#VX]e!#VX'S9NO2S9O!tG0O!#CZIg!#WG-9P!#CZMg03[=S9Q!t%<j!t%-!tj%2gQ4]O1S9R!#;J&!sa:k!td0SQ1dQ4UQ1}g03[^S9TQ9S!tx&Q1|!s3'S9UO2O3!u+%g03\;S9V!sC%Q3YQ3Zg03\!wj$W!%\2&}O2eS9X!%~7+OQ9UO2Q1bQ9U!t0'7ig03]HS9Y!t~<l!ua3S9ZeQ9ZQ!v='!}u&S9[!v$%!ux1!zo+\!u`+Q9TQ9\!u[/!s3%S9]!u[,Q9V!s>%Q!u:2]!u:&]!u:,Q!u5'p+01oO2S9^!sw&_eQ9_f0Q3NQ3Mf8f0f!#c{&7Q3MQ3W!%bx$S9`f9!#Zm$9aQ3Tf3!sX&=!sX38F!sX'bf>!sX$Q8Cf6!sU&C!t/4Q!sU'cfD!sU%!%V=111Q21Q3^Q3|!%UM0AO2S9d!s:&!%V:'!%V/'42Q43O3S9eO3S9fO3O3Q!%UY0!%A;+7!sW$!s+%:f2!%T{+f!sC2!%Uo%5!%UT%5O2S9gO4S9hf3!%UY-!%UWe!%Qq+9i!%UL`lQ11Q7>O2S9!t$%!%TP1;O2S9k!#Lt+9l!t>Bg03^gS9m!#Ne[!tF%!&MC%2S9nQ8b!#MW$9!%Do&!uJBm!sS$n!#Mv&7S9o!%Wg`!tg$4DQ4@O3S9p!t,$k!v0+q!t'+!ul]4TQ4D!u\&n!u\H!s^%9n!#Pu%!#==$r!%X$%!%N1&O7O8S9s!%VBF!s+$E!s+$F!s+$Gi2]4__x5!s4$!%ek$!s%-4I!%U|'1f4!#4;$!&M6&3Q1fO2f6O2Q1W!%VC-4K!s;%!sO&Q1df4!#V8$9tQ4CO2f5!#FM&f5!#Zm$9tO!%VMU!s+$]f0p+01f!%VE2!%dM3p+02H!#5['2:O2S9ufrp!$?[&Ip,9Hstk_freeO!v[%!#SW-Yi2^2z!%gP$^!#SK,L!s8-!#Su-^!ux/!tF,0!#Y=&9v!v'$p+02>O!#r9+2>!v1&vO2O2ei2_2H!#fX$_i2`2H!%QP$`i2a2H!#UL$ai2b2H!%R#$bi2c2H!#Tf$c!s+$D!ta-!#UXGi2d4cstr!s4$d!s+$[!s+$\i2e4dHl!t+%eg03_KS9wp+01lQ4l!#;Y/^!u\&Q4CO4S9xeQ9xg03`_S9y!#~6%LQ9!#BS32!#Lk$S9zQ5ZQ8af2Q4CQ8Xg03b?S9{Q9?!#;-&dQ9>!#M[+9z!#VR$S9|!#Ff%}Q!#Pi$mQ9>Q9|Q8tO4S9~O2S:0f3O3Q9{Q9}Q9~g03bZS:1Q9?Q!sA%O3f1ffg03c5S:2!sk%4lQ8aQ4C!#RF$f0Q3sO8O>!$#7/LQ3<Q9>O1Q9zO3!u5$O4!#Oh2n!#K<$:3!#Oh;3O2S:4!#Ok':5O2S:6!#Ok4n!#Ok$:5!#Ok&:7!#H<@:6!sc/8[O2S:8!sM/:5O1S:9!#Okd:3Q:8!#INl9G!#Oa-:5Q:9!#Oa%!t{$!#B&$!s=$!#Oa37O4Q:7!#Oa2o!wK&:!#GY'!s>+!#O^$:;!#O^I::!sa+!#O^io!st%!#L:'o!#O^29O4Q:;!#O^120O2S:<!#3M+0!#O^$:=!y2&>O2Q1VQ!sI1!#jj-:?Q86Q:<Q:>!sL287O2S:@!#O[':<Q:<!#O[%:<O!#O[&!s=$!#O[E:=Q:@!vGe20!tl%!vG'20!#jj=@O4Q:?Q!#OS:6!#3~%:AO2S:B!#OP-:B!#OP&!#No%S:!&&p&9M!#OF:fO2S:D!#Me5S:E!#OI2!#N5%S:F!s}'P!#N|Ii!#Ok+:GO!#kX6S:H!#k[Lp-0Q!#k^@!#A19!%pXU!#CF%!#}M'!#lJI9rO3S:IQ3kQ:I!#A5'g03dOS:J!sh7f3O6S:K!%hgBi2f4__p!&#6$fS:L!v'&1M!|s%f0!&22$W!#dQ$4lO2S:MQ:!%[9$!&NF$!#@2&fS:Nf0Q4^!#=q%!t6$!#kaj!#=#/!s+$e!ts+!#60+!ty%9DQ9DO2O2Q4^O2S:OeQ:Oeg03e3S:PQ!%I<4nQ9D!%I2&:Qp!#[a&3eg03fKS:RQ!s</S:SeQ:Sg03g_S:T!sv6!#kW&o!%J4/:Up!$[R&NQ::Q9J!#6>%tf5fFg03i<S:VQ!sM%o!$:p$!#<b'7O:Q4w!sC&N!#<g%NQ3<Q::O1Q9JO3O3g03jVS:W!#?P%O!s'$!$=D'20!$A7&:X!~g35!~g'YfFO6Q4!#@;&O!t8&OQ:XQ:YO3O3!s8&P!s~,1!$>D&:AO3!$TA$l3S:Zp+022p+0!sq%!v0$bp!$^W&!$\9+RQ!%ODI2:!%OD+24O3S:[p!%=j&Qf0fKfWfVf2f1fAQ:CQ!#3y1:FQ:H!~h5f5!#U4$:\!#T-5!&%a+!#Rf1!#R|83Q9gO4!&%_'4:f5!#Rz+S:]!#S#c9jQ4S!#Lp+!#O_B!&%lD!&%4D!&$?D!&#G+!#4|AD!#5Q/!%~<&S:^!#N}T!s+$!#Nu31NQ11f4Q4WO3!#9=$f3O2S:_!s3&5O2S:`Q1Wf6Q1zf3!#OA&WQ!%~?$6!#Nb+!%~M$!#NX=!#N^CS:a!%we&!#:b+9[!#^p'p+01Y!%~TD9[fbfdfffy!%~L1!v@%=!#64,!#6XGOC!%Yb$!}PI!|p&f0O;!$k3E29p+028!$k382:!$k3;2<O5O5p!%k{%!$k6Uhp!$,:&fp!$An&!uL$!$ic+!%M_$p!%Xw'p!$imH!v'$S!$k<'25p+0!&GG$!$k<828O!$k<12=!us$!v=+!sh%!wC'23!wR+!#CS$p!#G1&np!#os&lp+01kp+01j!$k<E!s+<~Q!%ES%!$ay+!$cm-[O2S:b!$cm$:cO!$dN,dO2S:d!$bv2!sE+_O2S:!%F+%:f!$cx128O2S:g!%EY7WO2S:h!s_&i!$cM+p!$x;$S:j!tB1!%EF%Q:4!su8YO2S:k!su&l!ss/OO2S:m!u7<]O2S:!$gC$S:oQ7TQ5tO4S:!%F1>w!%;\,!sq-ZO2S:q!sq&r!tR/cO2S:s!tR<^O2S:t!s_&u!s>,JO2S:vQ5aO4S:w!sw'Q9N!$fM161Q!%E/7XO2S:x!s~&yO4Q!$i_=\O2S:z!sR&{Q6I!$iW%O4O4S:|f~Q7Kf}Q34f1!$qNG!$q34!$q]:!s/$!%y]$S:}!$[O%:~!s,$;0O1!s$AS;1!$qA%;1O2O3S;2g03mYS;3g03nES;4!$pn%!$pf-!s~$!$q1+!%QK-!tQ$!so$5!sD$8Q7>O1S;6!$py/19Q7FO1S;7!tW,8Q5=Q;6Q;8!sf%9O4S;:!$qi%!va$3qQ1Dg03o7S;;Q1CQ:gQ5AO3S;<!#8u&Z!vG4!vM-!&h\$S;=!tA'>!v#/?O2S;@!so965O1S;!$u/'S;BO2S;C!%6-,000S;D!xQ2!%IU$!$s3';2O2S;EO!$s307KO2Q;E!$s32;2!$s3@!v9$O4O2S;FO!$s3,!s^$;F!$s3$odS;G!{J$!%H]H5jQ!%Gy%Q7SQ:{!}</eO2S;!%H]<`O2S;!%H]%;!%H]229O2S;KO2Q:y!#4[0QO2S;!%H`1!%Pc%Q9IO2Q!~i$:jQ:w!#3Y=dQ6HQ:cO4Q!#6k':fQ5uQ61!$rA6:D!$r79mQ5|Q:lO4Q:mQ!#4s$!%ow$@f0f~Q34f2!%Gr-pB012U!zV%Q;<!$r^%7KQ5GQ;!s2$;9O3O3!s?,7WO3!%<T/1Q;Dg041AS;M!si$JQ;?Q;BQ5Z!{s$!#]L&!z]%N!s4'BO2O9O4Q;<Q3qQ3YQ3qf0O2S;O!yX&!|/%;K!|/$f0O3!%>F%!sA+!wa+;O2!sK+g042bS;P!#@<C=p+02<!#@<9>!#@<<@!#@<&Y!#@<X!#=f,p+01ip!#@PkYp+01W!#@<+9!v:'!#@<:<!#@<3A!us$!v=+!sh%p+028p!#@F&6p!#@U&!#@PA!#@<?!%S]D1Q5u!}~%;LQ:f!}$/hO2S;Q!}~3:!%[Q%;R!}q3<O2S;SO2S;T!|q$!sr/TO2S;U!sr0!$}}'!sg+7!|v$:o!s_/!sv$V!tS3!sE+aO2S;W!t`&XQ6HQ5!~]$O!$~0B:!%]/%;YQ:jQ:u!tB/gO2S;Z!tB<bO2S;[!se&\Q7SQ5d!#3C,:G!#>u2JQ5|!#5z1RO2S;]!sG&;JQ5bQ5m!#>F&p+01C!#33$f1Q;@Q!#972p+01BQ34f5!#3k,3i2g1KpB112gf1!}y9:!}y&S;^Q3rO3!#3+%!%sn8!s%~!s%W!%uC$!s$~!s$2S;_O2S;`!#lq%;_!#Pv%5AO2S;aO3S;bdS;cQ;b!&H#%;a!#S#%3qg0446S;d!#QR-!~N$O2S;eO2S;f!#7,$g!wN$!}e$Hf1Q;_!&D&&3qQ!se+;SO2Q!t]%h!w~%!&IW$;!&Ap&!sS$f0!sJ&i!sz/0Q1|!tH$!#kr$;jg044SS;k!t]%1!t</;j!sh&l!t4%!#UH%V!t1,1!u+%m!sF&NQ11f2f1O3S;n!#g=%;o!s>&!'KE$;p!sd,2f1O2S;q!sd$S;r!$32%;r!sX&3f2O3S;s!s>%g0467S;t!tC%f1n20!{l'1!{m$00!#k~$V!s+$WS;!&e@$1Q;o!{m$V!s+$WS;v!u|+?!%eb6!s%~!s%gBO1S;wO1S;x!ztE!s$sS;yO2S;zQ;_!xU%{!{v'zQ;_O3S;|g046Wp+02@Q2h!#4j%BQ!$9F&!#n6%[!#n61!$82%!$?HL9vO2S;}O2S;~!t$/;~!#o8H22!#o8+<0O2S<1!tP8Bp+02DQ;y!t0'!s6$!t=,yO2S<!#x$'!yk$F!s<$!so3!#d336!#d3$<3!&RIE!#o^W!&a3$!$[++8!'YC$3S<4O!&aF,5@O2S<5O!#p+F<5Q8IQ<4!sS&!#oQ<!#x~&a!t,$Q1bQ5@!'[k%f!&S5-Y!#_+L!s+$X!t#,2!&xJ%2h!t#&ef0O5!zM%!z='O3S<6g048:S<7!#EsC!xZ$A!#Es9C!#Es<EO5O5S<8p!&:l%!#EvT!#\wGp!#F7W^p!%iA$!#Ev&>!v:$O2S<9!#Ey;A!#Ey+S<:!#E|%F!u|$!vF+!sn%p!#IJ'p!#F3&!#_]+!#F=<!#E|`7UQ:j!#E|$!#Ax'VO2S<;!#CW,d!#Bp$<<!sL/mO2S<=!#CQ2;Q!sR&>!#EY2AO2S<?O2S<@Q;JO4O4Q:k!#Dp87S!sk&AQ;TQ;\O4Q:x!#Dc;fO2S<B!sX&CQ!#D&'5\!#HO&S<DO4S<E!#F;Fm!sX&F!t/,UO2S<GQ;R!uu/lO2S<!#T93;Z!se&IQ!#H%+\Q5!#bw%<JO4S<K!#Rl49\!#Rl9!sh'6H!sh&LQ5|Q;XO4Q:h!tL4!sK'MQ;LQ;Y!#Ft-HQ;@p+01GQ34f:!#Xl,!'O%+!'O410Q!'O4&!{b'2A!'O:%!'M7$!s8$Q!'Na&!'N2,p+01WQ<?O3!'/\&!}J$CQ!'N-$Q!'N%9!sJ&!'Mz0<N!'Mz3<NO1Q2lO2Q!'MY,<N!s4%!$/=$!#Un%!'M@3S<O!tq,VQ2XO3!'M64S<P!&P662Cf1!#5#9D!#5#<F!#5#$Q!%8j$_!#4v~!#4vU<9Q!#4C1f!tE$!#4@a!&P3$!|u<!s+$<D!}a$!~;&<C!|k/oO2S<!%R21!~P-jO2S<!#3&&T!#3o2C!|T$;\!#3i$b!|^9!#5K%S<!#S13>!se$<<O4Q:q!tz'>Q;UQ<LO4S<VO4O4S<W!#3OA;L!t/&XQ:hQ<M!uU/nO2S<Y!uU<iO2S<!#3O&[Q<GQ<AO4S<!#7K'Q;}O2S<]!vn1F!~x$R!#6V$<KO4S<^!tz%_p+01J!~_&IQ34f<!&S<-i2h4HmsgpB112h!xh$!~q+<O!%tt/!{}13qg049SS<`!s<%10O2S<af0g04:gS<bQ!s@&O1!|D4,4gopsQ10g04<<S<!$%h7E!|~:!'D><2!'D>$5S<dO7g04=US<e!tUF2!s@%O1!t`%>kS<f!s]F!$I[$!'t19!%R>3Q<!%R<$2!#5;+!&vv'<gO2O6!tW0!s1&Q<af0Q!vkI!v673?Q1T!$,u,!tm%f0Q2`!u-L!wd8G!wd:H!wd=J!wb%hO5S<iO4O3!tS&2!#Rm$!'`g'9Q1\O1S<!$y-$!sF+m!'aX+O3S<kf!'1_$4O2Q<iO5O7!vEK!uG5Q2h!u]:F!u]:G!u]=I!u]%l!zJ$7i2i1q!#9]$O!#9]&i!#Sg%OO9!#\o/1p+01a!#8tM!#|oPp!#8~M!#8y$!#Fl+@p+02BO2S<m!#Fl;!'Ly,S<n!#9O%Hp!~%$3?!z:+!$+n$!sx&p+02?p!#f5/!#9fF!#9\ILQ;U!#9\%qQ<>!#7,,21O2S<o!#7,2<!#A{&p!#8h2EO2S<q!#8k%O4Q:n!#8I9!#:u$S<r!sh3@!#9R$CO4Q:z!tp'TQ<;Q<FO4S<s!#ExE;V!t+&tQ:kQ<I!uH/0O2S<!&C}<kO2S<!#et%<wQ:hQ<UO4S<x!#9O'<0!#EW1<XQ5|!#:]$:bQ<\!#E#$S<yp+01L!#9I%KQ34f>!#9I-!xq$6g04@CS<z!}$9p!#Ao$!|j8E!|j=G!|j%{O5S<|!zf$!|<N!|7xap!#o;&!'V4+!{8%AO2S<}!|<<B!|</~!|<&G!v6%!|<-1O2S=0!s{,p!|:Tp+024O@OOS=1!|BFJ!y{'!yx+!yk+<w!{:3DO2S=2O2S=3Q;R!|#%z!yZ3!sZ2?O2S=4O2!yo2!{`9<r!#DO'<RQ<s!#MT4!#\w'!vH$5!#Ma8<U!{0$!#C^%!#CM$!#M1$K!{,&JQ34f=!%s/,=6g04AgS=!vi$GQ!z-$2DQ!wSfp!#7a&@p!zU~!#vo&f=p!$8>?Q=4Q5AQ=2p!&g8Dp!t['!%}r<fWf<fAg04CHS=!uu$!{;&!vW%E!s3$p!vaf1`f=Q5Ap+01IQ!'11%1!t++D!#jf&!s3$!#]Y$=9!$V8+DO2O3fMOHf{Q3BQ=5!#d'-=5!$U<923O2S=:!#e:Q!zd/4!${/-=;!tD0;!#eII6O2S=<!#eL&==O2!#eI<H!#eI1HO2Q!#e>1J!#e>GQ!#e7$!$EM1!$wL8BO2S=>Q9f!$v}M9g!$vx$9O!'Lxl!vH%?!#e<%S=@!$IFB!$vtE!$sy`!$XR$!$w3$9nQ!$w$,!$txh=?O3S=A!$tx0=B!unDqQ!%FBM3m!$u'4!$LA&!$t?V!s+$]S=CQ!yt24JQ:_!$t@%3Q1zf4f6O!$K}/8O2S=Df7!s:/7O2!s>%E!s:%f6!$t1$7!$LCE!$LID=Ff0!$L%C!$t83!}s,;O2S=Gp+01gfrfsftp+01H!$LO0!$tE/;!#lU^OuO6!#Tg1!#M<J|O7p+01`Q=1Q=6O7eQ;d!#6K'2S=HQ:!#{k&=H!#zW,p+02EQ2h!%-2'=9!#zI'!sB+!'`e$!sG&;t!s~,f!%D=$!#_i6DQ=0Q<{!#_3$!te,!yT$h!s+$3f0O1!#`r+U!+/:$=IQ!#E]>BQ<8O5S=Jp!#La$!#D~K!#=Exp!#=C&[!#D~+=p!#An$!#D{;@!$4z3E!uQ%1S!#Dx&O1S=K!ss,p!#@?W2!#Dv$L!#DvD;Y!#^D&!#^A'!#^4'<[!#DB2BO2S=MO2Q;X!#Ds$q!#CE0!#kW%Q;eO2!#]}/O4S=!&`e9<UQ<;!#Cz$<=Q<V!#k?5^!#<y,O!sc1AQ5|!#n<'<EO4S=P!#Db&I!#Db%HQ34f;!#Db-QQ!#D]$EQ!ye$2BQ!w:fp!#DN&>p!z4~!$<D&f;p!&@Z?Q;eQ5AQ=Mp!#DS>!#DN+!t[$!&CG<fUf:f?Q!#DX$!zs&!vR%!#uy+!v\c1^f;!#DX%G!#DX/!t+$B!#4g-BQ2h!$6~&!sC%2O3fKOHfyQ3B!$&=&!#Au%9^!#C71!#Dt%!#DH@!$%W%!s\&<1!sj3;!#CS<F!#CS1F!#CS4H!#CSN=CQ!#:mb9O2S=!xk$efpfq!%0'$F!#:m~!#:mX=J!#:m$^Q=LQ=QO7e!#9Z7BQ=KQ<8!#9Z$!sR,!#9Z$!#`U$S01!#`U$R01frO1O4i2j2Ee!tp$j!s+$g!s+$D!s2-!s8+01!#ul$3qQ;^Q6<O3Q!$:J9Q;g!sF$!sZ$!$9{4h!sc%!$9h5i!s]/0Q;jQ!$9L5l!se%1!$9A1m!s=%2gQ;nO1!yU%S=S!s7$pO!t1+q!sM$S=!'|6%Q=T!sH$s!sY'g04DlS=U!$8rC!&+b&=V!tY&=SpB1!s>$1!s>$WQ;{!t&$|O1Q<6f1!vG&2h!uh&1!'e/%!|$$;_O3i2k3err!t#$kQ;`p!#zZ%6O1i2l1!#EP$lQ2gQ<6O1S=XeQ=X!#{P-<PQ!$MXEDf2Q<{p+01`!$-%X!#f;~!#f;&<mQ!#e`1f!#Vw+!#eS\!$,K@!#sy'Cp!#sy63!#sq9!$#W-_!tn$f1!$#W1BQ2_!#mK$f1Q!+OL%=YO!+OL01O2Q2eO2!$#x/XQ=M!{>%=9!$#k@D!sm&3O2S=Z!$#u/=[!$#u3=[!$#u5=[!$#uD!yyGF!#a?-3O2Q<!y#$b!z-Y!$QlFp!z8X!z3%!#F,+!$=B$!#F,=E!#F,3Jp+02G!uf/!'`Q$!sr&p!#[q&!zw$!zrL!zhD!#i@&!zh$!#i@33f0!zQ,a!tW$f3!zQ2E!zQ,4!zQ&!zN24O2S=\!zQ5[Q<q!$/K1G!$/KEG!s}&!#Rg%!z[,]!z[5]!z[7]!z[F!uX/F!uX,5!uX95O2S=^!uX5\!#IW+FO2S=_!ue2H!ueFH!t2&7!ue3`!ue5`!ue7`!ueC!}@GJ!zX/7O2!#nx9K!#nx<MO5O5S=a!|M$!}wY!#JJO!~3P!~-$d!}w,F!w@$O2S=b!}z<I!#n~,=c!}}&N!u|%!vK-8!}}%!sx%p!#g#/!#IW+!~9B!$@4`<XQ!$rd%Q:tQ<p!#v2-!zx$!$x,3<!$>8%=e!#Q^2IO2S=fO2Q<>O4O4Q;W!tE7\Q<;!sh&gQ=3Q<TO4Q;I!sK4Y!sK&hQ:qQ<t!#v]%=i!#R-8:iQ:nQ<w!u6/4O2S=j!t#4R!t#&k!$4q,\!#{R&S=lO4S=!&`U'Q==O2S=!#zn9<G!s[&oQ5|Q<[O4Q:e!sK4=!sK&pQ:kQ<r!u>%q!#S6&P!#6_%OQ34fB!#6_2!#3n&H!#3n+7Q2aO3S=r!#3q38!#=s6_Q=f!#3a1K!#3aEK!sz&:!#3a2s!#3a4s!#3a6s!#3aC!u1/9!u17`!yr,JO2!u;2L!u;FL!t+&;O2S=t!u>1u!u>5u!u>7u!u>A!#5wFN!~R/;!#5w;O!#5w<Q!$mp&j!#5tX!#w%Y!#60Ejp+01h!#5t+Jp+02LO!#@m<M!#@m3Rp!us$!vB-<!#5n$!sr%p+02Ip!#5x&Gp!#6/&!#6&A!#5n`=oQ!%%$%Q;[Q=e!#3^-9O2S=v!~E3=!$A-%=!#~F3MO2S=xO2Q<!%+g$!$y^1:!$/33H!|,$=hO!$x@,!t6+!tU+2O2S=y!tC&zQ:tQ!%/R$!#~l::cQ;WQ=k!uA/8O2S={!t1<3O2S=|!t1&}Q:e!${$/!#ab,u!$#@8:lQ5|Q=pO4Q!%-a4<o!t#&~Q:nQ=gO!$Mj,T!#5k%SQ34fF!#5k11WQ=t!#344cQ=x!#3&1O!#3&EO!#3&%>!#5?1>0!#3#3>0!#3#5>0!#3#A!tr/!&7R+2N!#5$3P!t|FP!t|&?!t|31!t|51!t|71!t|?!#4{FR!}_/?!#4{;S!#4{<U!#4{&n!#4{X!#LZUp!#57Hnp+01l!#4{+Np+02!+$W=2!+$W32Vp!us$!vB-@!#4{$!sr%p+02Mp!#5,&Kp!#5<&!#57A!#4{`:lQ!%-;%Q<BQ=!#A[/=O2S>!$Xi1\Q={!}R%>3!#4J2QO2S>4O2S>5Q=e!~k$<!$ym0!%9\&!sZ,!+CT$=zO4Q!$}24!tX+6O2S>6!tF&7Q;[!$}#%!#4~;fQ;HQ=}!uD/<O2S>8!t1<7O2S>9!t1&:Q:sQ:{!#4~6!#f?'>O!&{+9:oQ5|Q=~O4Q!$|d4=!$`e%>;Q;WQ:r!#50-X!#50%WQ34fJ!#502!#3-&!+,e+2PO2S><!+9;%DQ>4!tx$!#3=,T!#3=ET!#3=%C!#3=2=!#3=4=!#3=6=!#3=6S>>!#3@NV!{|/C!#3@;W!#3@<Y!#3@%22!#3@X!#MuUp!#3TH!~A$0!#3@+Rp+02!++|=2!++|32Zp!us$!vB-DO2S>?!su,p+02Qp!#3M&Op!#3\&!#3WA!#3Cao!$hu&Q<SQ>3!|}/AO2S>@!{e3>8!{e&A!~g3!%lz$>!#42$!#yq$!sb/;!}a&Q><O2Q>7O4Q<!%<B;2:O2S>C!t9&DQ<BQ:fO4S>!$h[=!%1v&f1O2Q>:!uA/@O2S>F!t;<;O2S>!#OT%>HQ;ZQ;JO4S>I!#3C=B!#3C'S>J!#3F1;XQ5|Q>;O4Q<!#Dy4!$Jh%>KQ;HQ:u!#3F-\!#3F%[Q34fN!#g`1000i2m2ws!xK$m!#3,/S!#3,ES!#3,%B!#3,2L!#3,4L!#3,6L!#?D8S>M!tl%f0fCO1Q>M!tT&>>!#3?FWQ>?!#339!+8S<2Z!#33&3!#33X!#K'Fp!#38W3p+021!#33+!u@$U!#33=V!#333[p!us$!#33,E!#?M$!sr%p!#3:&!#35P!#30au!$p6&Q<vQ>K!|m/BO2S>N!{O3>!'mU%>!':-22V!z@$>;!#3,$Y!}|3>5!}u%<=Q>I!~N=<<!s~3T!s~%3O4Q!#4g'>AQ;Q!$0'&!~';C!~'-P!~'3\!~'$!#4^%!#4/$!}d%]!}d&\Q34fO!#>+2!}97V!}9&E!}93Q!}95Q!}97Q!}91!t16!#Yj&F!t13Rf1!t13R!t1+!&&;%f!&%{$>S!t@,RQ!s4$!t@%!~-G[!zv/H!#>G;\!~:=^!~:'7!~:Y!#HBFp!~NX!~I$5!~:,Wp+02Y!~:>Z!~:4_p!us$!vB-I!~:%!sr%p!#K+&!v$$Tp!~S'!~NB!~:a;\Q!$pG%Q<RQ>O!~:/FO2S>T!~:4@!~:&!$rf3Z!}:%K!|~$=y!}h1IQ>BQ>HO4Q!$aw4!t@+?O2S>!$`<%>WQ<v!$ao%!~f<!%%j3X!tR%A!u>/EO2S>X!u>4F!t6&YQ<HQ<M!#3+?GO2S>Z!$Xu9CQ5|Q>D!$[;-!uQ5>O2S>!%H7%>\Q<S!$[A%!#3X&a!#3X%`Q34fS!#gU6!~G,Y!~G&H!~G1f3!~D2!sW+Z!sW&I!~x3]!~e4!'7_$>!'<k'Q>]Q!s4$!~e&!t-8[!t-&J!t-3_!t-45!t-%`!t-,_Q!s4$2q!#3kH_!|O/L!#3k;!+EW<2b!#3k&;!#3kX!#HjFp!#4#W;p+029!#3k+[p+02!+Ea=2!+Ea32cp!us$!vB-M!#3k$!sr%p!#KW&Yp+02Xp!#4+&!#4#A!#t;aC!#p;&Q=|Q>U!}S/JO2S>a!}S4X!|8&b!~?3^!~?%O!}e$>6!t61!#ey3Y!sT%WO4Q=!#eH<CO2S>!+5~%>dQ<R!#u@%!#3};!$oO3\!t6%Y!uP/IO2S>e!tC<DO2S>f!tC&gQ<uQ<[!#42?K!#WZ:<TQ5|Q>!v}$!#um3>N!t1&hQ<YQ<I!#3z-e!#3z%dQ34fW!#ed4!~D2]!~D&L!~D1!~A47!&s}%!~>%!se+^!se&M!se1!s^,8O!&t]+g04E!|q$_!#uw+N!$4l&>ifF!{E%!$-$'!|N%`!,Ve$!#v[&aQ!$5>$WQ2j!#g~$!#6G1cQ!$4[0f=!sU%!uo2dQ=\!uh@>!#5'$j!uk5eQ=^!ud9?!ud-!#O7&?g04FlS>!,uI$>!xs$=O1S>l!uy&6!uy%4S>!$}o$>O1S>nO3O1i2n4HslbpB112ni2o4Hsl8!s4$oi2p5Hrosl!s5$pi2q3Hb!s3%qi2r3Hr!%Pr$ri2s3Hcm!s3$sfN!v|,<!wQ&!%#2%!w&-`!wf+!sD'!#ze$>o!#ze$!#Ek%!sa+2S>p!wR8bQ>p!wR0<!wR8c!sM2!wR4=O2S>qO1S>r!wU5d!sd2Q!wz$!wI$!wF$Q2!w>,Q1OO2Q>nO3S>s!s-&tQ4XQ1?Q>sQ1!#6`$>!%=O$4^Q3N!$Fi$R!%$#$!$C8&i2t1!$G1$tS>uQ7iQ>nf0O6Q4^g04GHS>vQ4^f0O2S>wpB!&P^$012DQ2gQ>tO1e!y4+Q!y/+>lQ>oO4!td$O!t,&!'H;$!'~>$!+Uo$q!s+$!$C[$!,&L$!#8a$!xF,@!vq%21Q!%X2&!xJ/d!xJ-!sH$2f1O3!$4},!xK+!sD$3f2!%0y$!xL6f!sP04f3O3!#@K1@!x]8g!s^05f4!s^3!xn4A!#4+8h!so06f5!so3!sh,BO2S>xO1S>y!y3<f7O2Q>mO3!y/&z!y/&!sI/8O2!wx0=rO4O3Q!xs2Q!xd6z!xd<!wT/7f6!wT'!xxP!s+$!$M8'f0O2!zw'102012112H12RfJfFfBf5!sI$6!t]-i!t;'O4!#\x/_Q1OO3O1Q1Vg04GgS>{!#7C/!#7p+O!yZ'4Q1!&<m$1Q1VQ8M!,O3%ZQ;x!xK$2i2u1!v8%uS>|fO!#F`%b!$Tz%aO2Q1b!s0$!#Ew%fKQ!tE+?!#3^$!tE+Q!tE-!#FE$!sk$!,Pw,!#3i%!&V0'!sa+R!sa'!#7[,71g04I?S>}f0!sV3S!sV,!yT%!,Pm%p+02B!&@X+eQ2mf1!s}&3g04IWS>~!sp0T!sp&f1!#Cr$!#aC$v1ipB112vO!-->$1Q>|fS!v<2e!v<+e!v<&!#`<&!us,e!us2f!us6U!us8Q!un7V!sQ+S?0!uq5E!uq,h!uq0Q!ul2W!#>&&?!uo0!uj,!u%-gQ2mQ?0!tj;?!wK8F!tX,i!tX@X!tX+2!tX5!wB,W!wB2i!wB+i!wB7!tG+!ts'2!v{FZ!yk>I!uF,l!uF@[!#=6$?!yi2!uF3Z!$Xu$71!tS&!#43-?!%>?$!'KT&p+02m!'KI6f2!sc$1Q?3O2S?4g04J5!sm26!sj,l!x6$4!u},!tN,1!u3&\!ux%!tJ1n!tJ80g04JTS?5!sg%f\O!t\'2aO2O2S?6g04Jk!s}-6!uF1Q?6!tZ,8!t?2Q!t#+]O2S?7Q2!,LK&S?8O1S?9O2S?!'2q-!s`%1d!sc$7O1S?;!#S1,?<!t8&S?=!&Zu@?:!ss,!sB,?<O1S?>!&^Xf2n!t+%!$fN'nO2Q?9Q?>!'MDQ?8Q?<Q7zQ71!s%&!s`'g04KJ!se&2mQ1dg04KjQ?7Q?;!%wn%?;O2!vs'!vF'!%x1,!#>;$BO<!&be00O4Q?=!&\n'fIO2S??!&\V-??!xC$!sH&1f_O2S?@!sH0@O1S?A!',M02`O2S?B!$hT-?B!%-o:bO2!%-l]cO!&nx%?CO2S?DO2S?!,?S/?E!%-rI!'-<+O!%-l<37!$j?037!$j?339!$j?6!&^/;B!#CI-3:!#O^%i!#C?2S?F!#CB$!uL&F!s1+2lO2S?G!uW-!sv-<!sv&k!sv5H!s`&!xd$J!t{09Q!sk0;!sk&jO!#D|8!#@e%Q2l!#@c%S?K!s9&?HQ!'+m$2lQ9TQ!tC&O2Q?I!'+b0!s@$Q!'/,'2lO2eS?L!#8w$?JQ1bQ?I!sc'!'+i%!tq-=!tq&l!u^5M!u^&NeQ?NQ9Qp+03@!x4%!u0+;y!u0+O!#C&'3A!u2&;yQ9T!s7%!xH%!xW&!s5%S?P!uA0!s@'!uC,;y!uC$Q!#bP+OQ?PO2!uK$P!sz'!uK$p+03B!s}&ReQ?RQ!'4<<30!zp3Q!'44B31O2S?S!$z3+?TQ!'1U-?T!{`&Q1|!s3'S?U!wq2T!'1U4?!'3i%?!'3i,Q!'3d<32!u13S?VeQ?V!'3d-33!uM9p+034O2S?W!u21W!u2/!s3%S?X!u22W!u26X!u2&X!u26p+035!tr+YeQ?Y!'3^'?!'2U-S?ZQ9`f@!%x:$?[!'3U-D!sO1\Q9bfE!sO&]!'3O-K!sO1^Q9cfL!sO&_!%:{5!s%8!%;876`O!,b>06_O!'3Q$!'3GN!,aY,6O2S?`f<!s5&8O2O4!'3`4!sW-:O2f<!'42,!'3t&7O2S?aO4f3!&`E7!t/'<O2O4f<!sy0;O2f9!,c&0O!%=2D!&^g9\!%9WH!%=N$<jO2S?bQ!,V2'!,Vp$4R!,aV+7>O1S?cO2O3!s;']O2S?d!%<?'O8!%=@`!%?--dO2S?eO!%=@k3m!s/&?e!,bk+!#B]&!'9m$3kQ!'[Q'!&beC[!%?pW!,T&0!vLa!vF$4jO2!w{,?bQ4H!%@nh!wS%!%@`'!v-D!,iif!%@i'S?g!sugj!v#K!%E8`?d!xF0!sr`!'>9-?bQ!,kS,!v/c8I!yI&5WO2!xDKE!}0f4DQ9k!,lV1!s}jn!s};!&3;98J!}XD8I!~c,S?hO7S?i!%H8-!s$7!%HLXi2w4__x6!s4$wi2x4__x!#vU$xi2y4__x8!s4$yi2z4__x9!s4$zi2{5__x1!#N&${i2|!s5$!&|D$|i2}!s5$!#<b$}Q!#<OF4_!#?u$f8!#?g'f<O2f9!#?R,1WQ1O!$c-$WQ1df2Q1df<!#Ep,!#d[,1f3Q1OO3Q!,aa&!s<&=Q1df;!#A^$!&pA&8O2S?j!s3&:O2Q!s3+!'<^&Of!'3E'fB!s~%1WfAQ1zfBf=!#AW$bQ1Of!-0I&dQ4CfAO2S?k!$W2$WQ?kf@!sD/@O2!sU%!#ZS%!sD%bf@!#ZM/!s+~B!%L`>!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}f0Q9T!#C_+@O2S?l!#E:$!#\L%1p!,0M$O!#Gj3?l!$:Z&?m!#E;%!sa&?lp+02lp+03N!%:H5!-#b1!'CZF3Qf<fPfRfap!$A'&7p!$A?&9p+02:f[p!$&3&Mp+02T!%:p2!s4%malloc!%:~/!%:Z$=i2~!+&'%7!s7$~!s+$!''W$!'D#$!%:w$I!s8-!sa%!%;I$^!#`Q-3GO!#`Q%3G!y&&ei303H10pB2130i312H!~L$31i322H8!s2$2i332H!tO$33i342H6!s2$4i352H5!s2$!++l$_!s+$`!s+$a!s+$b!s+$!'D?Y!s+$~i36!uz&!t]%6i375cstr!u+%!v7%di383!'DP%38i392Hl!s2$!uE%9i3:3_H0pB013:pB012C!s2$9!-/$11!-/$+!sL$!%<Z$8!sLC!sF+!%:>+!s/&!#dr/`!wG'2!'~^$!#ZU+>f;O2S?n!#ZU/n!#Zw0QO2S?o!sH0o!sH$!#Zt-RO2S?p!#YS/p!#Zt:TO!#Zt^UO2S?q!#Q],r!tD0r!#ZqIW!#ZqA!#Z3H2k!#V[%!$<b$!#V[/s!#Z3/sO2Q!#Z$92m!sk&\!sk3!#W{%!tg/f2!#OZ%tQ3TQ:\Q8CQ9aQ3KQ3uQ3xf0Q?Af=O!'7'-Z!{O-!{a%!{sTp!{Y-!u:'!u%$P!wJ%ueQ?u!yI+!&&xFp+02gO4O3S?vO2S?w!yw0w!zA'>q!s>+>r!z22SO2S?x!xl0x!xl2?q!z$^V!y9+S?yO2S?z!t:0z!z$JXO2S?{!z'gl!w;&[!z'5|!z'0|!z'>n!sk&]!z'FQ!y|=!#;Z&!xZJ36O4S?}O3O2O1f>!z^~!z^0Q?v!x-%~eQ?~!'/0Ff!$=I-SO!$@e:g!$@e<i!$@e&B!$@eX!$K=Pp!$A0MBp+02@!$@e+bp+02dO!$@e<e!$@e3jp!us$!vB-T!$@e$!sr%p+02ap+02`p!$N#&^p!$@~&\p!$A5&!$A02!'/D]=p!$~X&Q>C!$=u5HO2S@0!$<j$@!,C$-2QO2S@2!$>V;LO2S@3!s_&4!$?O2eO2S@5O2Q>g!$A8$!so1=z!sW3!/4I$!$>M+!+mn%@6O4Q!$p`4>a!sE&7Q>6Q=kO4S@8!$A?<=}!t=3cO2S@9!'0=62GO2S@:!t-&;!v0/PO2S@<!v0<KO2S@!%6'%@>Q>9Q=eO4S@?O!$Ac3?p!$AY8=~Q5|Q>bO4Q>G!uk4!'3R%@@Q=dQ=h!#`D&S@A!$y-$!$A\$kQ!-Zb-!'-GH9!&<M,!s%2GQ!&d1+S@B!&c66!s$/S@C!'-2%@CO2O3S@DQ;3Q!'-$'2l!',e+!st$!,X28;wO1S@E!sD'!',x/9Q!',p,@F!',p%@F!t=%GO4S@H!',p%!v8'!&~C%;Q1CQ@9!%mP$@IQ!',$5GQ!'+x,@JO2S@K!'+x1@L!w,5!'+{1@DO2S@!+y02;CO2Q@MO3dS@N!'+~/@D!,O0'@O!',%8!uJ$O4O2S@PO!',%,!sa$@P!sa$QQ!',#O=h!$xy&Q>GQ@@!{R/RO2S@!&N#;2MO2S@!&N#%@!&N#3fO2S@UO2!{0$O4Q>[!}EB!+D0$!||$>2Q@?!~%>!$MR3dO2S@VO2S@WQ@1O4Q!#4c'@4Q={Q=~!$Ku6?x!}8:zQ5|Q!#3}&!#3[$!$KL$m!'mo$lQ34f_!$KK,!#XM$U!yz356!',1';C!',J+@GO3O3S@X!sB,7WO3S@Y!',P1@LQ;MQ@IQ;BQ;?Q@J!',K%@GQ!',@'!z^%ZO9O4Q@IQ3qQ!',91@!&Wp$!',96@U!sA,!$WuEj!v_$!#:r%W!#>6;k!#>6<m!#>6&F!#>6X!$U`Pp!#>JMFp!%z@$!#>6&fp+0!&io$!#>69i!#>63np!us$!vB-X!#>6$!sr%p+02ep!#>@&cp!#>O&!#>JA!%>Ba~!%/n&Q>[Q@4!~=/UO2S@[!~=3@<!~0&\!|s3iO2O2S@]!|p$!$n{-!s+%>7Q@WQ@7O4Q!$zc=NO!$p~%@^Q>CQ=}O!$Wc=>:!tR3gO2S@_O2Q@!&H{/TO2S@`!tC<O!tC+aQ>G!$~8&!t%%?y!~\2>;!~\$@O4Q>!&e|&@TQ=vQ=!,+7%!'Y[$0Q!'+X,!#8o4bp+01oQ34fb!$WT-i3;2K2pB113;!'+\1@5!#:3%c!&&K$7y!#}M&OQ5CO3S@ddS@eQ@d!%jA%5!&/v$!'#+&!#Ms,p!z{%S@fO2S@gf0O2S@h!'%%01O!'%%6!v{$1OO2S@i!'%%-@g!t:/!-KF$2S@j!'%%/!tE$g04LM!s0'N3!s0$Q9HQ>x!#Q]+y!#Q]$?{!#P</{!#X\:ZO2S@k!#Q]][O2S@!#b_'@mO2S@n!tJ/@n!#Q`I]O2S@o!sp+p!#Qc^31!#Pv%`!#Qc3@q!#Qc-@q!#Qc<33!sk&b!#QcX1!+Y+V?i!#obB3oQ?h!+WJD!yk$!$Md+2!$l#'3wQ1bf1!#j?212<!y}$36fE!#S#v2d!xF%r!|$-!{$%!{V%s!{z%;uQ;v!{V%j!-n0%S@tQ!$Pm'j!-Q:$@uQ>v!#<HFn!#9+-[!#<H;o!#<H;31!#<H&J!#<HX!#Q4Ap!#<\\Jp!%[B$!#<H&jp+0!{B%!#<H9m!#<H232p!us$!vB-\O2S@v!su,p+02ip!#<U&gp!#<d&!#<_A!#<K>S@w!#<ND>;!%8y&Q>NQ@\!#:3-YO2S@!&z83@!,{d%@y!#:z2m!z9%zQ@!#;Y$!$xV1>!&UM$DQ@fO2Q@^O4Q>f!t+4!%aP%@{Q>[Q>:O4S@|!#P/$}!#<R9H!tV3!$@;$@!,}T-2XO2S@~!t<3!sE+S!#<O&A0Q>VQ>3O4SA1O4SA2!t+/Q1dQ@k!#hf+A3!tY1KQ5|Q@TO4Q>c!uP4!t0'4Q>!%<G$SA5!#R[%A6p+024!&6t$23Q34f!,Ha,O3!#l9+EO2SA7!#dv-A7!#ko&@l!#8`/l!#8`1@o!#9w]^!#ji,SA8!t7/A8!#9q@?B!#9d&A9!#9d_4!#8w%c!#9d3A:!#9d-A:!#9d=6!sk&e!#9dWp-0!+#89!$9r6!$:e1`f1!+Gj0!$9o+!s4/!&P'`lQ11Q;7O2SA;!$06O!+%#WjQ8IQA!-w0&Q:K!t6-!+$J94O6!$+3Ifi3<4__p2pB013<!wB,4Z!$#p+1O2f2O2f4!x#/!#~n,fpB113<!$mM$!#z@$9!$Wa$+039f>fHO!#yW$!#<uspB213!&8[$D!s2,!s8,013;!#=:%@c!&4D$!#GC:@h!&6#0!#Fy/@i!&6#-!#Ff-@j!&6#/p+02hQ!#>Y,@s!s`%=VQ=WQ@tQ2gQ@uO1!#jb%@wQ!#4G&@K!#4G4!#_|<!#_s1!,YU3!sD,BO1O1SA<!s,%=!#_o3A>!s95?!#`&%A?O2O3SA@g04OMg04P9SAAQ3r!'fs5!sn$!sT$B!'gT&!,Y_,!tG$!#`4%58Q1m!,~z%1m!sZ%CO5SAD!#_u%!#7w$!#:+-A2Q!#8W4!#:2-!,OJO30!,OJ&SAEO2!#9E'!#8{&!wW%!#a%2!vp'64O1SAFO1SAG!vQ,HO2SAI!#9R6SAJ!#a'/A@O2SAKO!#a'0@KO2QAK!'g$2A@!'g$@!vR$O4O2SALO!#`},!s^$ALO3dg04PeQ!,[2,f!#\A%@f!,gU+ACO3O3SAMQ2D!$}N$RIQ1Cg04S2!s-&Pf0O1O!-~%$3QAEQ!#aw$!,[Q,Q7Rg04TP!xa$DQABf0!#?35!x307!%GB&!wE$!#Vy/ZO2SA!%Gq3@!%9&%A!%Gq3n!#;F$P!x<$O4SAQQ!%=D1>HQ@]!#@C$>XQ!#?b$RO4SAS!#A,9!%U/3!$Wb$@\O4Q!#C<'@yQ>FQ>KO4SATO4SA!%>G&@mO2SA!']v0>DQ5|!#Bw'!#BU$O4!#Hd$5!w^'!'gH$!zC%34O5fgO4!#au%!,[4&AJO2SAWg04U@Q24f!#\,$fuQ6aQAEQAMfvQ3!,Jr22EQAE!}=$2g04VdQAM!#zk%h!}>$SAX!s6+2mQ6aO1O2Q8{Q1DQAM!#B},g!}m%2!s9&AXO2Q79!yg$8!ya$!,nc$!s}&O6g04XF!s7'Q6a!$c~&mO2O4O5O:Q7YQAWO1O!$d\$D!}24GQ!|z/YO2SAZ!{U%1DQAZQAZ!,n_%1D!vd&AI!#d_$A[QAZ!-Oh$!#zVFoQ@v!#Mp830!#Mp<2!#Mp&K!#MpX!#x'Fp!#MuWKp+02I!#Mp+kp!#Jd$!#Mp;n!#Mp33!us%!#Mp,]O2SA\!su,p!#Mz&!#MuP!#zME!}Q/AUQ!|\5!#8R\1!,`v'2!}G2SA]!#8R$5Q!#7x$4Q34fg!#=';G!#<n0!#v+4!#=-4!#=:19Q!'3o&!s$ASA^!s95_!#=C&_!#<9$`g04YaSAa!,of,:O1!#<z,^!#vN,8Q1GQ5WO1SAbO1SAc!#;80G!u=79Q30O1SAdO1SA!01C$Af!tg5gQ5=QAcQAg!tg%hO2SAi!#=z/!xH&Q!x6&AZO2SAjQAR!#fm$A]O4SA!y{$5!#<~6!vz5!s5$Ad!t[3!tc,lO2SAm!xD5O7SAn!#=>0`O2SAo!#=>1AIO2QAo!#=>3`!#=>Ai!#=>'p!#=>/`O1QAp!#=>$ZMSAq!#w<8!vA,[O2!v>0p!#91,AIQ5GQAc!s2$h!#=i$r!ub7O2!t5,!v~'!sPBAnO2Q!-Hn&!#y1J>:Q!%OL%!|m$!'p6-2[O2SA!+1H;2V!#V-'t!#<u2o!}k+O4SAuQ6!#=~1!#=N3j!#=N+>TQ!#==$v!#mh;OQ@z!#?s$!#?f'AOQ>@Q>DO!%Eh>\O!%Eh9!#Y61!#4VP2!#4V-!#@J,O4SAw!xm%6!x&&5Q34fh!#yj3QQA[QAZf0O5!#~7>AuQAjQ!v6'AwO4SAx!t,$!#LF$!t+:UQArQAmg04[lSAyQAHQAl!~U$h!#=~%!}&%zO5O4O5!/+}'p!#a3'fg!#:%%!+KHC31!+KH,kO3Q@!~$$Yp+02G!-}i/p!#wo5fgp+02[!-w13!#:U$k!#w/$I!#BL$!#ehE30QA\!#>j91!#>j<3!#>j&L!#>jX!$7tKp!#>oR!wT%!#>j+lp!#G}$SA{!#>m;o!#>m34!uv%!#>m,^!vx%!su%p!#>t&!#>oP!#{%B!zh&Q!#8%$!zi43ff!z4,!uc%fi!z4L3!z4-mO3Q@pp!w;'I!z44!#iV2f!u_$^!z4/A{!s@&O!/+z0p!#CK5f!vK$_!zs5!u_$o!vy%MfkO4!zqG4!w^/a!#m[:35!z}=7!z}'P!z}Y!$$cKp!{9S!vX$N!z}+30!#6<$2SA|!z};33!z}48!uv%!vE-b!#]_$!su%p+02op!{/'!wJ$!{>$!{9B!$'$`>H!%W^&Q@0QA!-e?-2_O!$Ar3A!%X2%A!$5V23!%IZ$@!&2'$A!%Xk0>YQAPQ@yO4Q!%\o4@~!sy&~Q>f!%\]%!#<-;!%j$231O2SB0O2SB1QA!%jr/^!u45@!+GT%B2Q>XQ>\!#<a,A9!#<G2W!#<GG?}!#<0'A0O4Q!%\u=W!#?\&B3Q>cQ>AO!$'U,:!#3e%9Q!/9l13!/1n+p!#6`5f!s\$a!~a0|!sE$fnO4g04]HSB4!~9$!|VG1QAZQ?!t}$!%Ib&!w0'4O2SB5QB!|y$Bp!|`XRf!{G$OQ2w!/F&9!#60D9!#60%SB6!|u&SB7O3SB8Q!%Nn%!slG!+bN,34O3SB9!,lS$SB:Q11!vE$Q1!#Eh$NQ!/$N+f!-Tl$3=3a0'pB013=!,m3'000i3>1r!s=$>SB!%5O%!$SEJ9O4SB<O3SB=O2SB>!vN$OQ!#6s@7!#3T-d!#6s;8!#6s<:!#6s&S!#6sX!#{-Fp!#7&WSp+02Q!#6s+3p!%0\&!#6p96!#6p3;!us%!vB-e!#6p$!sr%p!#6u%31p!#7+%!#7#G!#6pa!%k:'Q@=QB2!#4b-bO!$Qd<]!#3E%!#5X26O2SB?O2QAO!#6z7dQB1QB3O4Q@!+Uv3A!+B4$Q@:Q>Y!#6w?!$Ug$DQB5O2QA~!u'/a!u'>\!u''@0Q>U!#6n,?D!#6n2h!#6nG!|0%@O1SBAO2SBBO2!#:T$@!#l2&A}Q>TQ>W!#6\-=!#6\%<Q34fo!#6\+g04^`SBC!%GN$`GSBD!$qm5zO1QB7QB>QB8QB:!{r&!#3$,!s%;!0Ig&9!#NVQEO4SBEO3O1SBF!#3F4BEO3SBG!0<P%4aiSBHf8!#5QKE!#5Q,?O3QBFQ!ss,cKSBIf9!s;&!'3@$Df!-Cx&BFO2!%`\$O2!#5N-!s+Ai3?2a!$p0$?i3@2sp!s2$@!|@$V!sP/QB;!#9w2p!$Fz0QB5QB0QBBQB?p!%xRH!#3{O!&-$<!#:Y$!#:e$p+02Op,7H!$vm$!y4$AQB=O3f5Q8u!xe&o!s;&4Q1VQBHQ?D!sO,4SBJ!s=$I!sM+3SB!%Fw$D!uU$BO3SBLO2SBMO2g04dn!#4X'3p+02QfoQB@QB=!,ii%p+01iO9Q8uQBJQBMQ4aQ2!0I,'!y%$2!%71$!'/w$n!yD2f1f0O4SBN!y_L;!y_-5O3SB!%aj&NQ!/_1'f1O1!{dR;O4SBPO!%io+!'t4;!sL$!%iP-0!zY+12W!s-&OSBQO2Q1M!%jG%BA!%k2+B=!%k%/?EQBA!#o&%fRSB!#;z%QBQ!w0$R!v\>!uSK:O4SBSO3SBTf0O4QB9!vR5QBTO1SBUQBU!uxDSO3O2SBV!u{;Q1dQB>!sD,SBWQ8u!u66B@QBWO4SBXQB7!tb-!z[$AO3SBYQ1WQBWQBWO2SBZ!vD%lSB[!sO$5QB6QBXO!/bl$5QBX!zh$!#ss%O3SB\!zY$YQB!,}m&BA!$zE-NO2SB]O1SB^!$55+B]!u'%_!$ru/dO2SB!/hm$SBa!sT&B`!$HN:f!$3~7SBb!$5UJ!,[Z/Bc!tG&!$nE&Bc!$HKIi!$z/@SBe!$5b>!%QA&Bf!t8&?M!$5?=?!$5?%!0pF%!$5??SBg!$H$T!%D3G?fO3SBhQ3kQBhO!$3,%!$GxDW!/j8%!zs,iQB!0;~$!/uP%!#H#NG!+#~$!/ux&!$1c,!$2Gf!#?L%O3!{D$KQBLg04gF!#8z+foQB7!#:q%ap+02O!#7]%5QB\!#z4'BB!%Lq$O!/N1$1Q?!$2_$Wp+02PQ1z!'FE5O2SBj!~G&HQB^QB_QBaQ!{>2BdQ!yo>BfQ!xl;!s%2!%P#'9f!%OYG!$;L%2!s625Q?`O!%OR/:!,[m0SBk!$;J_!%Mn-9n!/|z$Bl!z;&SBm!$;PB!'dt~!'dtX4;!,\v+Bn!%Fp`p!t$$!05S'B!twa!'e`$!su-p!su,!uWKBl!%HG-SBq!%Cuf!s+$wSBrQ!{/5!%@k$5!-?6$!%AU$SBsQ:`!'ef%1Wf4Q1zf5!'7;$SBtQ!'eA&Q4Cf:O2SBuf9O2SBvQ1Wf7Q1zQ1df8!ss$f!$Fk$Bw!$?x1!s+A!%@-CSBxf0Q?T!%>OQzO1Q?Sp!#G+%!'@l$hp!'5s&kp+02>!%>9>O!#6,$!#63qQ?!-#G%6p!'Ys&nOdQ5M!#];M!#<M'B`!#<C%p!#V}'!#R{+5!$2h&p!#f/$p!#J8&!#W5Ufpp+02P!#]R6!#CL$1QBO!#L6+B!&t6$f0ORQ2i!#Oy%!s/~!s/JJQ1J!s/$LQ1L!s/$!1:R$VQ1NQ5MfCQ2|Q2}!w%0!#@P&37!%5F+Byp+036!w'$fAf@f?!w/,HO2SBz!s6,EO2f>f=f<f;f:f9f8f7!vz'!#YqLf6f5f4f3OOf2g04hnSB{QAZO1SB|f1Q34f0!$S;/1VQ1~f1O1!#xe/hp+02f!0vV%!#LSFM!#LS,GO3SB}Q!uq%5p+02c!#qZ3!t/%!s''1Df0QBy!#eu$1V!#ex%!yU4}!'Z/$D!+PQ$NQ1Df>!wE'!#@yNM!#@y%!#TS'O2O2i3A2m!#c3$AO2i3B3fc!s5%BO2i3C2F!s4%CO2i3D2t6!s4$DO2i3E2t5!s4$EO2i3F2t4!s4$FO2i3G2t3!s4$GO2i3H2a7!s4$HO2i3I2a!sl%IO2i3J2a!sl%JO2i3K2a!sl%KO2i3L2a!sl%LO2i3M2a!$OU$MO2i3N2a1!s4$N!#@s$3?O2i3O2t!s4%OO2i3P2t!sJ%PO2i3Q2t!#Vf$Q!#t`F:!#aO-g!#dk;;!#dk<=!#dk&V!#dkX!$a&Up!#4kHVp+02T!#dk+!}_$8!#dk=9!#dk3>!us%!vB-h!#dk$!sr%!{j'!#}+$3p!#dzI!#dk>f2!&L>$!#5~~!#5~jE!#5~>9!#5~,~!vL+7!#5~2JO2SC0!s6,G!#5~8X!w#P!#5~-Q!#5qNjp+02h!#5qMO!#5q,IO3SC1Q!ud%!u+$e!#5q3!t/%!s''1Ff0QB~!#5qAC!-mO%F!#5qbO!#5q6pB!#5k$!s-$B!s-&C!s-&D!s-&E!s-&F!s-&G!s-&H!s-&I!s-&J!s-&K!s-&LO!#4z'!s-$!#4t,!s-$O!s-&PO2!{M~!{MB!{VLF!{V?:!{V,C!$_A$!{[$fB!{V1KO2SC3QBz!{L7Yp!#3RN!{L\kp+02i!{LNP!{L-JO3SC4Q!uZ%8p+02f!{L4!t/%!s''1Gf0QC2!{LC4!{L%G!{LcP!{L~!{Lb!#=$F>!#9d-k!#=$;?!#=$<A!#=$&Z!#=$X!$0EKp!#=<RZp+02X!#=$+:p+03<!#=$==!#=$3B!us%!vB-l!#=$$!sr%p!}/+p!#7'%!#Hn%p!|h@!#=$?6!#=$~!#=$G!#4GBH!#4G><!#4G,!u}$;!vM$fD!#4G0MO2SC6QC0!#4G6[!vgKp+02n!#4G[!z8$k!#4GMR!#4G,LO3SC7Q!uZ%:p+02h!#4G3!t/%!s''1If0QC5!#4GB7!#4G$I!#4GbR!#4G~!#4GZ!{;~!{;bI!{;?=!{;-!~I$!~X$;fEfA!{;/NO2SC9QC3!{;7\p!#3%N!{;\np+02l!{;NS!{;-MO3SC:Q!uZ%;p+02i!{;4!t/%!s''1Jf0QC8!{;C:!{;%J!{;cS!{;~!{;Z!#<TFB!#98-o!#<T;!,3P<3E!#<T&!,3MX!$6-Qp!#<hM^p+02!,3M+!#Q{$@!#<T=A!#<T3F!us%!vB-p!#<T$!sr%p+03=p!}++p!#<m&!#<hA!#<T?:!#<T~!#<T>!#46BK!#46>?!#46,;!v?+=fGfC!#46-PO2SC<QC6!#466^p!#@CN!#46Z!z&%n!#46M!0`q,3OO3SC=Q!uZ%=!z`$!#462!t/&!s''1Lf0QC;!#46B=!#46$L!#46bU!#46~!#46R!{&~!{&YL!{&,?mp+03?p+03>fHfDf@!ze,QO2SC>QC9!ze7_p!~EJp+032!ze\1p+02o!zeNV!ze-PO3SC?!uZ&>p+02l!ze4!t/%!s''1Mf0Q?m!zeC?!ze%M!zecV!ze~!zeR!#;mF!+9U/s!#;m;!,$y<3I!#;m&!+:1X!#e5Vp!#<%H!&1a&!#;m&Bp+03!+:1=3!+:133J!us%!vB-t!#;m$!sr%p+03Ap!#;w&!}%%p!#<%D!#;m?>!#;m~!#;m5!#3`BN!#;d>!'\&,C@!v+,!&}B$!#3}+SO2SCAQC<!#3}6ap!#?NN!#3}[!yt$1!#3}MX!#3},RO3SCBQ!uZ%@!zR$!#3}3!t/%!s''1Of0QC@!#3}BB!#3}$O!#3}bX!#3}~!#3}J!zq~!zqPO!zq?!'Xp,C!{&%p+03AfKfGf!%e1+3TO2SCDQC>f?!zq5bp!#GFN!zq\!z9$2!zqNY!zq-SO3SCEQ!uZ%Ap+02o!zq4!t/%!s''1Pf0QCC!zqCE!zq%P!zq-?!zqWY!zq~!zqJ!#;hF!+C}/w!#;h;!+C}<3M!#;h&!+CzX!#cuVp!#;|Hfp!';]$!#;h&Fp!$-W$!#;h;I!#;h3N!us%!vB-x!#;h$!sr%p+03Ep!#;r&!|~-p!#;|?!#;h?B!#;h~!#;h+!#3lBQ!#3l>E!#3l,F!uv,fMfIf!06<+3VO2SCGQCAfA!#3l4dp!#?;N!#3l[!yf$4!#3lM[!#3l,UO3SCHQ!uZ%!uI$1!#3l3!t/%!s''1Rf0QCF!#3lBH!#3l$R!#3l,A!#3lV[!#3l~!#3lB!z`~!z`GR!z`?F!z`-Ip!}]+fNfJ!1~+&p+03WO2SCJQCDfBf>!z`3!xM$!#FzK!z`\7p+035!z`N\!z`-VO3SCKQ!uZ%!}<$2!z`4!t/%!s''1Sf0QCI!z`CK!z`%S!z`-B!z`W\!z`~!z`B!#;FF!+IL/{!#;F;!+IL<3!+IL&2!+ILX!#bgVp!#;ZH!$0{$!#;F+Jp+03!+IL=3!+IL33Rp!us$!vB-|!#;F$!sr%p+03!z8$Hp+03Gp!#;_&!#;ZA!#;F?F!#;F~!#3[CT!#3[>H!#3[,L!uh,fPfLfH!#3[+YO2SCMQCGfDf@!#3[2gp!#>cIp+03:!#3[[!yX$7!#3[M!152,3XO3SCNQ!uZ%!x?$4!#3[3!t/%!s''1Uf0QCL!#3[BN!#3[$U!#3[,D!#3[V^!#3[~!#3[:!zO~!zO>U!zO?I!zO-Op!}>+fQfMfI!zO,ZO2SCPQCJfEfAf=!zO1hp!#F9N!zO\:p+038!zON_!zO-YO3SCQQ!uZ%!}'$5!zO4!t/%!s''1Vf0QCO!zOC!,s~%V!zO-E!zOW_!zO~!zO:!#:|F!+OM-p!1Ld%!#;#8!+OP<3!+OP&2!+OPX!#ayVp!#;;H!#~x$!#;#+Np!#tZ$!#;#;!+OP33Vp!us$!vE1A!#;&$!su%p+03Mp!#;4&Kp!#;C&!#;>A!#;&?J!#;&v!#3PBW!#3P>!'t^+SCR!uZ,fSfOfK!#3P+\O2SCSQCM!#xp$!#3P0jp!#RmN!#3P[!yM$:!#3PMa!#3P,[O3SCTQ!uZ%!x1$7!#3P3!t/%!s''1Xf0QCR!#3PBT!#3P$X!#3P,G!#3PVa!#3P~!#3P2!z>~!z>5X!z>?!1F7+SCUp!|w+fTfPfL!z>,]O2SCVQCP!#xI$f<!z>/kp!#EVIp+03>!z>\=p+03;!z>Nb!z>-\O3SCWQ!uZ%!|r$8!z>4!t/%!s''1Yf0QCU!z>C!%w:$1Y!z>-H!z>Wb!z>~!z>2!#:`FV!#7A1D!#:`;!+Vp<3!+Vp&3!+VpX!#`qVp!#:tH2p+03!+Vp+!#N-$!+Vp=3!+Vp33Zp!us$!vE1!+Jf$!su&p+03Qp!#:j&Op!#:y&!#:tA!#:`?N!#:`m!#3?BZ!#3?>!12_+SCX!uL,fVfRfN!#3?+_O2SCYQCS!'v#%>!#3?-mp!#QyN!#3?[!y?$=!#3?Md!#3?,^O3SCZQ!uZ%!w{$:!#3?3!t/%!s''1[f0QCX!#3?BZ!#3?$[!#3?,J!#3?Vd!#3?~!#3?&!z,~!z,+[!z,?!0cx+SC[p!|X+fWfSfO!z,,`O2SC\QCV!#vw$f?f;!z,,np!#Y,N!z,\@p+03>!z,Ne!z,-_O3SC]Q!uZ%!|a$;!z,4!t/%!s''1\f0QC[!z,C]!z,%\!z,-K!z,We!z,~!z,&!#:>FZ!#6w1!+Rg;3[!#:><]!#:>&6!#:>X!#_iUp!#:RH!#oC$!#:>+Vp+03X!#:>=Y!#:>3^p!us$!vE1I!#:>$!su%p+03!u~$Tp+03!vK$Rp!#:RD!#:>?R!#:>d!#3-B]!#3->Q!#3-,^!u>,fYfUfQ!#3-+bO2SC_QCY!#v9$fAf=!#3-'!%lB$!#Q#K!#3-[!y1$@!#3-Mg!#3-,aO3SC`Q!uZ%!wm$=!#3-3!t/%!s''1^f0QC^!#3-B`!#3-$^!#3-,M!#3-Vg!#3-~!yt~^!yt?R!yt-ap!|9+fZfV!2tv,3cO2SCbQC\!#uM$!#A,%!yt&1p!#WzN!yt\!tW$A!ytNh!yt-bO3SCcQ!uZ%!|P$>!yt4!t/%!s''1_f0QCa!ytCc!yt%_!yt-N!ytWh!yt}!#9tF^!#6U1!+Xp;3_!#9t<a!#9t&:!#9tX!#^[Up!#:0H!#fQ$!#9t+Zp!#\q$!#9t;]!#9t3bp!us$!vE1!+Xs$!su&p+03Yp!#9~&Wp!#:5&!#:0A!#9t?V!#9t[!~uC`!~u?T!~u-d!u0,f\fX!2t1&p+03eO2SCeQC_!#tg$!#Y?%!~u&3p!#P,Ip+03F!~u\!x{$C!~uNj!~u-dO3SCfQ!uZ%!w_$@!~u4!t/%!s''1af0QCd!~uCf!~u%a!~u-P!~uWj!~uw!ycua!yc?U!yc-gp!{r+f]fYfU!yc,fO2SChQCb!#s{$!#@R'!yc$!wt$!#VoK!yc\!$99$!ycNk!yc-eO3SCiQ!uZ%!sD$A!yc4!$:B+Dp+01bf0QCg!ycCi!yc%b!yc-Q!ycWk!ycu!#9RFb!#631P!#9R;!1E~<3e!#9R&>!#9RX!#]MUp!#9fH>p+03<!#9R+^p!#Te$!#9R;a!#9R3fp!us$!vE1Q!#9R$!su%p+03]p!#9\&[p!#9k&!#9fA!#9R?Z!#9RR!~dCc!~d?!'cH+SCj!tz,f_f[!3%\,3hO2SCkQCe!#s7$!#XB'!#cz+!x8L!~d\!xm$F!~dNm!~d-gO3SClQ!uZ%!wQ$C!~d4!t/%!s''1df0QCj!~dCl!~d%d!~d-S!~dWm!~do!yRld!yR?X!yR-mp!{S+f`f\!35N&p+03iO2SCnQCh!#rK$!#?w+p!#jS&!#UdFp+03J!yR\Ip+03G!yRNn!yR-hO3SCoQ!uZ%!|-$D!yR4!t/%!s''1ef0QC!$k<Co!yR%e!yR-T!yRWn!yRm!#90Ff!#5i1T!#90;!'cg<3!'cg&3!'cgX!#\?Vp!#9DH!#Wu$!#90+bp+03!'cg=3!'cg33jp!us$!vE1U!#90$!su%p+03ap!#9:&_p!#9I&!#9DA!#90?^!#90I!~SCf!~S?Z!~S-p!tl,fbf^fZ!~S,kO2SCqQCk!#q_$!#WE+p!#b^&!x&L!~S\!x_$I!~SM40!~S-jO3SCrQ!uZ%!wC$F!~S4!t/%!s''1gf0QCp!~SCr!~S%g!~S-V!~SV40!~Sg!yAcg!yA?!16G+SCsp!{4+fcf_f[!yA,lO2SCtQCn!#ps$!#?D+p!#Uy&!~JLf7!yAZLp+03J!yAN!&`Y,3kO3SCuQ!uZ%!{u$!&`\3!t/&!s''1hf0QCs!yACu!yA%h!yA-W!yAW1!yAe!#8fFj!#5G1X!#8f;!'^?<3!'^?&3!'^?X!#[1Vp!#8zH!#P3$!#8f+fp!#G?$!#8f;!'^?33np!us$!vE1Y!#8f$!su%p+03!yG$dp+03cp!#9#&!#8zA!#8f?b!#8f@!~BCi!~B?]!~B-v!t^,fefaf]!~B,nO2SCwQCq!#p/$!#VH+p!#aB&!wtLf9!~BZ!xQ$L!~BN!&dg,3mO3SCxQ!uZ%[p+03!&dj3!t/&!s''1jf0QCv!~BCx!~B%j!~B-Y!~BW3!~B_!y0Zj!y0?!'IG+SCyp!zm+fffbf^!y0,oO2SCzQCt!#oC$!#>i+p!#gQ&!~'Lf:f6!y0X!~`$M!y0N4!y0-nO3SC{Q!uZ%!{d$J!y04!t/%!s''1kf0QC!%x@BC!-e}%k!y0-Z!y0W4!y0]!#8DFn!#4}1\!#8D;!'Z;<4!'Z;&3!'Z;X!#Y{Vp!#8XHJp+03!'Z;+!#IQ$!'Z;=3!'Z;342p!us$!vE1]!#8D$!su%p+03ip!#8N&gp!#8]&!#8XA!#8D?f!#8D7!~1Cl!~1?`!~1-|p!#:&'fhfdf!-7,+41O2SC}QCw!#nW$!#UK+p!#rf&!wfLf<f8!~1X!xC$O!~1N6!~1,40O3SC~Q!uZ%^p+03L!~14!t/%!s''1mf0QC|!~1C~!~1%m!~1-\!~1W6!~1W!xwQm!xw?a!xw,D!}6$!zN%fifef!&l>+4!sF$1QCz!#mk$!#>6+p!#e|&!}dLf=f9f5!xwV!~A$P!xwN7!xw-1O3SD2Q!uZ%!{S$M!xw4!t/%!s''1nf0QD0!xwBD2!xw%n!xw-]!xwW7!xwU!#7zE42!#4[1`!#7z:43!#7z<5!#7z&N!#7zX!#XmUp!#86H!#C/$!#7z+n!~S%!#7z;41!#7z36!us%!vE1a!#7z$!su%p+03mp!#8+&kp!#8;&!#86A!#7z?j!#7z-!}xCo!}x?c!}x-3p!#9R'fkfgfc!}x,4O2SD4QC}!#m#$!#TN+p!#^g&!wXL!#mF$!}xV!x5$R!}xN9!}x-3O3SD5Q!uZ%!yh$O!}x4!t/%!s''20f0QD3!}xC5!}x$20!}x-_!}xW9!}xO!xfHp!xf?d!xf-6p!#??'flfhf!-?^+45O2SD7QD1!#l;$!#=[+p!#vm&!}EL!$,S%4!xfT!}z$S!xfN!&|_,44O3SD8Q!uZ%!{B$P!xf4!t/%!s''21f0QD6!xfC!-u/$21!xf-`!xfW:!xfM!#7XF6!#491!&}?;47!#7X<9!#7X&R!#7XX!#W_Up!#7lH!#<S$!#7X'42!#4K%!#7X;5!#7X3:!us%!vE1!&}B$!su&p+041p!#7b&op!#ZO&!#7lA!#7X?n!#7X$!}g@r!}g?f!}g-9p!w'+fnfj!3D~,47O2SD:QD4!#kO$!#SQ+p!#oB&!wJL!$D5%6!}gT!x#$U!}gN<!}g-6O3SD;Q!uZ%!$7_$!}g4!t/%!s''23f0QD9!}gC;!}g%3!}g-b!}gW<!}gG!xU?s!xU?!&ln+SD<p!#>V'fofk!2GP&p+048O2SD=QD7!#jc$!#=$+p!#c#&!|~L!$'H&OOf3!xUP!}[$V!xUN=!xU-7O3SD>Q!uZ%!xC$S!xU4!t/%!s''24f0QD<!xUC>!xU%4!xU-c!xUW=!xUE!#76F:!#3o1h!#76;!&Ob<4!&Ob&3!&ObX!#VQVp!#7JH!wd$!&Ob+!#G5$!&Ob=4!&Ob34>!us%!vE1i!#76$!su%p+045p!#7@&3p!#7O&!#7JA!#76?r!#76$!}V7u!}V?!1'|,D?p!vu+fqfm!3Lx,4:O2SD@QD:!#iw$!#RT+p!#m\&!w<L!$A`&OOf5!}VP!wq$X!}VN?!}V-9O3SDAQ!uZ%!yL$U!}V4!t/%!s''26f0QD?!}VCA!}V%6!}V-e!}VW?!}V?!xD6v!xD?!1X=+SDBp!|@+frfn!3RP,4;O2SDCQD=!#i3$!#<M+p!#s#&!|_L!$%=&OOf6QB|f2!xD;2!xD2!}<$Y!xDN@!xD-:O3SDDQ!uZ%!zx$V!xD4!t/%!s''27f0QDB!xDCD!xD%7!xD-f!xDW@!xD=!#6lF>!#3M1l!#6l;!&IN<4!&IN&3!&INX!#UCVp!~jI!}#%!#6l+:p+04!&IN=4!&IN34B!us%!vE1m!#6l$!su%!~\$p!#6v&7p!#7,&!#7$A!#6l?v!#6l$!}E-x!}E?l!}E-Ep!vg+ftfpfl!}E,=O2SDFQD@!#hG$!#QW+p!#}P&!w-L!$?3&OOf8QB|f4!}E;4!}E2!wc$[!}ENB!}E-<O3SDGQ!uZ%!y>$X!}E4!t/%!s''29f0QDE!}ECG!}E%9!}E-h!}EWB!}E7!x3,y!x3?!4QW+SDHp!{y+fufqfm!x3,>O2QDC!#gX$!#;o+p!#q,&!|=L!$#/&OOf9QB|f5Q!0sE0!x0+5!x02!|r$\f!'T>K4C!x0-=O3SDIQ!uW%!zd$Y!x04!t/%!s''2:f1QDH!x0CI!x0%:!/BW$!x0$i!x0WC!x05!#6GFB!#3$020!#6G;!&CA<4!&CA&3!&CAX!#T2Vp!yDI!wY%!#6G+>p+04!&CA=4!&CA34F!us%!vE11!#6G$!su%!y6$p!#6Q&;p!#6`&!#6[A!#6G?z!#6G$!}4${!}4?o!}4+p!vY+fwfsfo!}1,@O2QDF!#fi$!#PT+p!#j7&!vuL!$<X&OOf;QB|f7Q34f3!}168!}12!wW$_f4!}1LF!}1-@O3SDJ!uq54!,gT+SDK!ut+\!}N4!tL%!s''2=f4QDK!}NCJ!}N%=f4!}N+l!}NWF!}N6!vC%9!vC2!w&$`f5!vCLG!vC-AO3SDL!vC61!vC-Mp!|q']!vC4!tL%!s''2>f5QDM!vCCL!vC%>f5!vC+m!vCWG!vC3!#4iFF!}J24!#4i;!&<=<4!&<=&3!&<=X!#QeVp!#4}H!wW%!#4i+Bp+04!&<==4!&<=34J!us%!vE15!#4i$!su%p+04Ap!#4s&?p!#5&&!#4}A!#4i?~!#4i$~f;!{G2!uR$c!'[\L4J!{G-DO3SDN!{G6!0'd+SDOp!$0L&`!{G4!tL%!s''2Af8QD!%`]BD!%h-$2Af8!{G+p!{GWJ!{G4!v7/!xh$df9!v7LK!v7-EO3SDP!v765!v7-Qp!z`&3a!v74f!z1+dp+02Bf9QDQ!v7CP!v7%Bf9!v7+q!v7WK!v71!~VGJ!{728!~V<!&3'<4!&3'&3!&3'X!#MOVp!~jI!wU%!~V,Fp+04!&3'=4!&3'34N!us%!vE19!~V%!su%p+04Ep!~`'!yE$!~o$!~jB!~V?p!4ph$!43W&!uF,f;!{>L!':w,4G!4'+647!#@}-!w8$3!';63!vk%g!s''2Ef<!sp68!sp+!{RB!u3KN!u3-H!wZ$!tJ%!|/+t!|/WN!|/2!u`1j!w,+hp+02Ff=!u`69!u`s!'0s,!z<&!tJ%!u`+u!u`W!'/t/!~gGN!{H2<!~g<!&&L<4!&&L&3!&&LX!#IoVp!~{I!xJ%!~g,Jp+04!&&L=4!&&L34Rp!us$!vE1=!|J%!su%p+04Ip!~q'Gp!#3$&!~{B!~gCGO!++R0!uH-jp+02H!&FB+!zg-;!zgs!&zm,4L!zg'If@!zg+x!zgW!&yn/!tse!&tM,!x1&+02JfA!ts+y!tsW!&sN,!|ZG!%x#12!%x#;4!%x#<4!%x#&3!%x#X!#E`Vp!|nI!|i$!%x#+!#;h$!%x#=4!%x#34Vp!us$!vE1A!|Z%!su%p+04Mp!|d'Kp!|s'!|nB!|ZCKO3f0!yzb!&n9,4O!yz'LfC!yz+|!yzW!&eS,Q2sQ!+M:$!#WO94A!#=P/!xT+!03_$Fp!4J$$H!sS&RO!'Xr+4OO2SDRf}fy!#b2$!#az$p!#Qa%!y-M!#bT&OOfMQB|fIQ34fE!#We+Q5!&=8F4!%mX12!%mX;4!%mX<4!%mX&4!%mXX!#CCVp!vEI!we$!%mX+!#9:$TO2SDS!|<<!%m[34Zp!uv$!vH1EO2SDT!s{,p+04Qp!|I'Op!|X'!|SB!|??SDUf0O3i3R3ms!ta$3R!3mF0!{GOW!{G'Q1!$Lu&D!&5V>4B!{K0!wW+!0<1$Gp!4Qi$!{>'S!{K/PO2f0fzfv!#z&$fff!#cQ'!x-M!#zI&OOfNQB|!58G$!/^#/i3S2b!'W6$Sg04jGSDVQ17!0HS$7!$#A%!~r$7f2O!-lD%!s6$1Q1xf3f!v'$xf3f!+z\$D!5/~%!sI,2f1!sI%2f0!~x$!ss%3O!-lo%!'x-%DXQDW!sB&4O!-lm%!sB%g04jef2!tJ%f0!0476i3T2b!#x~$Ti3U2b!'Yg$!04I$WSDYQ!uM4DXpB113T!s+$!04Z$WSDZf0Q1CQAZQB|!+Yv&YO2!uE+!sC%!uG$Q1CQB|O2O3dO!2C1$!+B#%!sd%!,$~%!s4$1!$S;GWQDT!#3@9!/EW<4!/EW&4!/EWX!#CeGp!#3EW3p+04!/EW+4!#9p%!#<S<!/EW34[p!us$!#3=0F!|\%!su%p!#3D&!#3?P!#3:>!~/?!&i5&SD[O2SD\p!vL/!0GE$Hp+01!+@K+4T!~5/Q!s3'!#4#P!&f''f{!#l;$!#l'$p!#aN%!w^M!#l]&OOfOf0fKQ34fG!~o/!uy$6g04kISD]!#?7K!&qd,4R!#?5$Of!yq$PQ!3PF0p!xW$2SD^O!2q2'!3XNE4Xp+04FO5SD_O!3XN/DR!so,!3XNB4X!3XNO!sU$!sS7O!sSF!3XNW!sk$3!tq:P!tqOQ!tqN+04N!s>:M!t'8R!t'F!3Xl9!x,$!3Xl/!t:+J!seDD!se4!ty-L!ty6p+04I!s>:H!uQ8T!w'OU!sSMp+04G!uW3p+04E!uC8K!si:UO2SD`!vEBW!vE-!3wgVDaf2p!%Mo%2_Q!3T[%^QDa!zX$9!5yn%!~>&DaO4g04lmSDbp!#De/2p+02PfGQD\QD[!u%-D!uo3p+04=!z?-p+04>!s62?!s62@!s62DO!2}S7SDc!&%M$T!+3}%D[Q11Q1Wf0!#8%/DO2SDd!#8+%e!$94$2H!+=S'p!1?~%DfO!,Kb,DfO!,Kb%Dd!,JQ-Dd!+=@94FO!-8F]4GO2SDg!#l6'hO2SDi!tG0i!+=@H4!&TI,DjO!,K|]4!/<x%p!,sw$O!,L#0Dk!,L#-Dk!+=f<4_!sn,OO!+=iD!+=fqTQ!2e4-!36vAD!-]E$WQ4WQ4WO!+=L%SDmf!53y+4QO2SDn!+=&x!xE&D\!$'n$9O6!3]=&fGQD[QDc!}J$nOSDop!#Mw/!}1$Bp!#XX%!#OO-Q!#>'JZ!#>',TO3SDpQDpp!#Cx&3p+02QfH!#s'4pO3Q8u!#l~'!#DT+2QQD!#vF&De!#z/,0!#l:2!#Zv62Qp+04DQ2wO7SDq!#Xi%DS!sF,O4SDr!s}$1WQ8uQDqQDrp!4^O+4O4!$h2$g0504SDsp!vQ+!uP%38!v8$nQ15f!vU$UO3Q!+J4'!vPE!&ox&!/^9$!sm$1p!#Fp$!#QU$V2HxpB013!1k8$TO5!#4#-20O2SDt!#4#/tO!-ET14EO2SDu!~k0u!~k2Dg!#4&]!&h+,DvO2SDw!t:0w!#4#IJ!sm-x!#4#_^!#37+N!#4#4y!#4#/y!#4#=`!sn,P!#4#[!s%/!2MO4!+DN19h!+DL-9f2Q!2M5e!+DD%!2M53!2K$\SDzQ!2I>6!x:+RO2SD!-C\&SD|!$:e&!2INCD{p!$Ww&Jp!$C:&_!2IZ=!+L<lE!2Ix$!#5iH!#5-%fHO;p!$dP%!#M`$4fI!#6-K!''8,4U!#ze-Du!#[d,!vo$1f=O8!3op$fIO2SD}!4U-+!s]&!#PFN!&z{%SD~O2SE0!4Un0O!,U[&OO2O3SE1O2SE!#]s%!#g+$0!tBW]!#Qb&SE!#T}&6SE4!4M|1QD~QE!$-y$!sB&1QD~!t5$N!sN+f0O2SE5Q!so+H!+PY%E!/=d&DQE0QE0O3e!sz&1OO2g051VSE6QD~!4<}6!sc$!tJ&5D!tW+6Q5EQ5FQE0!,TG+E1O3SE7O3SE8Q5I!sB$8!s<$!5D5%DQE8QE0!,LPK4!&?O12IO!#gT:!/nW<4!/nW&4!/nWX!#nEGp!#[NW7p+04!/nW+4Wp+04YO2SE!1p1;4!/nZ34_p!uv$!vH1JO2SE:!s{,p!#q;&!v1$!~#$!vV$!#[TA!#[@@}QAZQDhp!v//!0{U$!#Zz$!#NG+XO2SE;QD`QE3p!5|}%!#Z9'p!$1/%!v[M!$Gp&OOfSQAZfOQ34fK!#Z8&!,bh9!,L?<!s%%5W!,HP3E<!s95=!,L1%E=!~g%>Q!4tn1;7O1SE?!,L2+!sl$!2J\55X!sh%@QE1O4SEA!,K55!s+<!+vR%f!,+s&!47b&SEBQ6I!+vx44=!,,D&E!1gd-4FO2SED!+wV:4A!s\+EQ5}!sG69!sG&O!+ya5!4v0&QD`O!-Ju54;!t'+FO4Q!2Tq2!sO-?!sO+GQ!4u&+!uy'_!sD+HO!+zQ=!4pi'E;O2SE!vB7<!sp+J!vB/EO2SEK!tl<@!s\+L!t`&{O2SEM!tv3c!sN+NO!+{?+Dh!+{u2!s\0QE3O2SEO!xS%EO!tN6:!s~+PO!4kH-!sO4>!sO+QQ!4uz3f[!sD+!/u4'!%{c+!,R$0AFO1SE!4}x+2SET!};2!-It1E>O2SEUO!,QW1ZO2QEU!,QW2E>!,QW@!|8$O4O2SEVO!,QW,!s^$EV!su$!,OcQ!v&2X!|d'!4CO%SEWQ7TQEQ!y,/GO2SEX!w4<B!vn+YQ5iQEP!|176!0H\&D^O2Q!z5$!2P+'ELQ!4qr+!th'`!s|+Z!wj%SE[!{V:!,%w0!#9Q&\O2SE]Q!~d$!~W+E!1bP$Df|O2SE^!tC3d!tC+_!tA%`!u+'vO2SEa!vi96!-WW$!tT/!#ASP!'27+2SEbQEF!2bn-EGQ!5&Q3f!,,5&SEcO4SE!+kT%fTQETfPQ34fL!#l,,!#]K$Q!#@X&3QE7O3QE3!4s#0E;Q!#Cn2E\!#C1+eQ!4j/34X!#C3'!sD%1!s;%!#C5'E5!si,!#C'';!#C'+;QE;!#C'$!s_&OO2QE6!s3$!#C&7;!#C&-!tP-!#C+';!uR$SEfQ5IQE;!#Bv4fQE;!#BvL\QE:!#Bg9]!#Bg<_!#Bg&8!#BgX!$23Kp!#BlR8p+046!#Bg+Xp+04ZO!#v{<[!#Bd3`p!us$3!#Bd/KO2SEg!sx,p!#Bn&!#BiP!#Bd?!{t&!~c-E`Q!}I;E!20&%EhQ!|_-!|6?!#B'KGQ;w!#A\+i!#Ao4j!#Ao&j!#A,$k!#Ao/!,}5-!sd$!#Ag+!-^^'2l!s<$!#Ad$l!#Ad/!uvAEhQE]!ue7!#:|2GQ!#:t+SEmO2SEn!#3?3!#:w0kO2SE!,eP2ETO2QE!,eP3Ek!#:wAl!#:w'!,eP/!s^$Ep!#:weY!#:w'!,L%%EqQ:vQEG!#:w-HO2SEr!sg8p!#}m%!sb%sQ5s!vu$O4SEt!#D,3o!#9w2!4fT$ECO4!290+EEQ!4Wq+!tu'a!t1+u!t'%vO4SEw!#;/9!5-P24Z!#9%$x!#=G$!#=:'EY!t,&}O2SEy!tC3e!tC+!5-~$E!#D_&DjO2SE|!vv>!#:|V!'>d+!tE'}Q6T!#>B$!2q0'ELQ!57;+!tw'!,C@&SE~O4SF0!{5&UQEnfQQ34fM!#;+<\!#;+%\f0O5!,z`9!s%1!2mU$SF!s'$2O1SF3!|1+F4O2SF5!#:Y'F5QF5!,z}2En!,z}$F6QF5!#9[L]QEg!#9[9^!#9[<`!#9[&9!#9[X!$DmPp!#9`M!#UI$!#9[+Yp+04[!#9[=\!#9[3ap!us$!#9[0LO2SF7!sx,p!#9e&!#9`P!#9[F!}7-E{Q!{x2E}QEx!z}+!zT%SF8!zW9!,z7o!sA$?c!#9i2!s$5SF9!s95:!#:6%F:O2O3SF;Q!,z,<!sf$!#:8%!,yu/!u;1!,yX5F<!,yX%F!5W9$F=O2SF>!#UI5E!,sJ&F5O2SF?QE!,oM%F8O4SF@fUQAm!~F4SFA!#:6/F;O2SFB!#:62nO2QFB!#:62F;!#:6@!tv$O!~J$C!#:6-!s^$FCO3dQ!,x[:!uD,6O2!uA0fU!~~,!,xX'F=O3O3SFD!#4w5!t/,!u{$!sJ?FA!,xOU!#6d1Z!#;q&6P!#6l$FEQ5uQEL!#;q-IO2SF!-f];4!5G\'FGQ5`!|'$O4SFH!,xU25yQEI!#:L$!2L9'!#:L'zO2SF!#WU2fb!t%+!s{&K!#XG:!4m134[O2O2SFL!#>6$!#>%'EsQ5e!t63f!t6+!0M>-DxO!#W\?!#;VU`!#;V1QFL!#>i$!30]'EEQ!5P>+!tn'^!tn+N!#;N$SFOO4fVQFDfRQ!0e$1!#;S&F6QF5!,y[BFHQF?Q!vv'FOO4SFPfVf0!s~;UQFDQAmQAyQEm!,yP%F=Q!,yE6!#K>%fM!#o~K!'XP,4YO3QDjp!#:4&!'XM3!$?z3fM!zk$!$`h$!#~1$E!#:-$fM!,y9I4^QF7!#<~9!&t><4!&t>&4!&t>X!$ZrVp!#='H!wH%!#<~+Zp+04\O2SFQ!#=%;!&tA34bp!uv$!#=%0!&tA$!sx&p!#=0&!#='P!$G[BFPfVQAm!zJ53f4!y},!u`%fO!y}L!'R},4[!$rd7K!$Sm/!wR$!'S<3!#Sl3f!uK$L!z?/FQ!s@&!,yP4!#Av3f!sR$M!se/!w{%[p!w\$2!sL&!,yPG4!&j'12!&j';4!&j'<4!&j'&4!&j'X!$YrVp!{SI!v[$!&j'+4^p+04`O2SFR!{?<!&j-34fp!uv$!vH1!&j-$!sx&p+04]p!{I'!wP$!{X$!{SB!{?C!#9L5!#7;-NQ5!3BW%FSQ:mQF!#Qq/M!#:52\QEr!sU&TQ5cQELO4O4QF?!sM0!#;i4!/M/$EYO!2a26ED!sy&UQ5eQ!#;_$!#n5;!s['!#?,'V!t:3_O2SFWO2SFXQEs!uE/L!uE6!0Xn%FYQ5`Q5!1<k7!}b+!5X_-!td9!#=E[d!#=E3XQEE!#@O-!u%,K!u%&ZQFIQ!#@>$O4O4fZQAmfVQ34fR!#4o/!$tl-!#7g3f!tM$O!#3Q/R!sE$fTO4Q!,z;OF!$+W'dQDn!$Ee$F[O2SF!{:$!}U%!wo,bO2SF]QF!&TFW!'9r'SF!|N$!~AU@f!|U$=Q!,{4\4!'=E,4aO3SF_O3SF!0Jy'!siG!'7:,4bO3SFa!,{1%FbQ!,zC&p!/;6%Fc!u/$!,ymA4e!#3n1!/Lt;4f!#78<h!#78&A!#78X!$%LKp!x+SAp+04?!#78+ap+04c!#UQ=d!#753ip!us$!vE1!/Lw$!su&p!#7:&_p!#7I&!#7DF!#75`EuQ7!0ql%FdQ;]QF!0d7-4PO!,wq;4K!#3?&:vQEs!#7<6!sZ+!#c3&FeQFXQFZ!2-p45\QF!0r4$Q5sQ5o!#78H!/Nc%F!3VH&F]O2SFgQF!0hv-4O!u;>J!u;'5vQ5q!#72,F\!#6p@F!#K~&QFg!#:b$!2xT'FTQEyQE!/5t'f]QAmfYQ34fU!#hT,BCQ11Q!,yW;F_QFcQF`QFb!{Y&!,yWO+04np!+r/%1VQ!,x_N5!&YA,4mO3!sr4I!t-0!,xb1!s@$O!%BJ'!,xdLpB013?!s+$!,xX9F5Q!#7~-p!21%&Vp+01RQ!#8$$F]p!${_0!${B&Q!#7]Q!${r&!${@$p!#7k'p+04=!,x:,F!}f$b!#60$!,x>/U!s?-!,xB&F\!sW14SFh!vs&!sU/3SFi!#ej&]QF]O3SFjO2SFkO2g0527p+04?!sY/p!-Be&Jf;O7Q8uQFhQFkQB[!,xDD!,x2L4i!y2-cO3SFl!%Vw%!,x22!#5\$!,^e%!#9J'TO!,wECO!,wB+!uT$!,wD'!u]$!,wF'SFm!t'$xQ1C!}d$SFnp!#=z&oO2Q4aQFmQFo!v2$O3!,kW$FiQFjg053^!vZ3=f;!$PT/=O2SFpO1SFq!$PW+FpO1O2SFrQ3BQD!/=E$SF!52Z&D!/=H:4!/n~8SFt!$P]J!'=V+O2SF!$Qn$SF!6|q%QFu!$P]I!/o%ASFw!$P]Jk!xB,!/h&4Fx!,tI$Fy!to'x!$P`=m!sq,!/h0FSFz!/&h7Q!/=QW!0-&<!/$L/3o!/$2H!4%J&VQ8Mf1O2Q!7%P0!/#j$f0!/#a$50!/#a&50p!2El$!sx$!$O'qp!/}|&5p+024O!2Zt$!#;t$!#<V%!$Jq$F!$fj%p+04>Q!,sQ,FqQFrQFsQ!zo2FvQ!yH>FyQ!wq7QBrQBx!$S-=_O2SF!/od+!,iXUF{p!#88%!&9w$Vp!&:-&Yp+03l!,iX~!,iX9Fnp+03GO6p+03FfM!,iUOF5QD|p!#FR'!#<W+c!${u-`!${uX!'XD'p!#GBXfVp!yF$!#LC5FaO3!u6$l!#=[+!~J+S!%1^%!,j/~!,j/~!#Q2-!zz+!4ak,F!wx$dp+04c!,[/156O2SF}!s6,3!,[/4!x9V5;!x9/!#JeK!'1%0{QF5O1SF~!&4rK!#[h$T!%}5L5!-87,55O3SG0Q!vL%cp+04Q!#bl3!t/%!t4%if0QF!&f:BG0O3fi!%}/,!+so/p!-1z$O!&TtG!s-$!+JOe!s-$!,[AE!s-$!,h}F4h!#P\1V!#S{;i!#S{<k!#S{&D!#S{X!$:mUp!#3nHDp+04B!#S{+!|X$f!#S{=g!#S{3lp!us$!vE1W!|,%!su%p!z3'bp!#T7&!#T2F!%kJ?!,i'~!,i'y!#4z7!&LT,G1!vL+e!#4z28O2SG!#9}+55!#4zh=!#4z-!w_L!#4z/!#4rNXp+04!&M>M5!&M>,57O3SG3Q!vD%ep+04!&M>3!t/&!t4%kf0QG1!#4rB3O3fk!#4r>h!#4r~!#4r^!{W~!{WB!{`LF!{`?h!{`-4p+04gp+04f!,i5159O2SG5QF}!{Vg>!{V/!#4<K!{V\Yp+04W!{VN>!{V-8O3SG6Q!v:%!~t$T!{V4!t/%!t4%lf0QG4!{VC6O3fl!{V?i!{V~!{V^!#=BFl!#9{1Z!#=B;m!#=B<o!#=B&H!#=BX!#x1Kp!#=VRHp+04F!#=B+hp+04j!#=B=k!#=B25!tp$m!vE2[!{u%!su%p!}?+p!#6e&!#H+$p!|@@!#=B?!,iE~!,iEp!#4W7!&Rq,G7p!#m}&h!,iE15;O2SG8QG!#=/g@!#4W-!wGGp+04\!#4W[!zs$!&SQM5!&SQ,5:O3SG9Q!v:%!y\$!&SQ3!t/&!t4%nf0QG7!#4WB9O3fn!#4W>k!#4W~!#4WV!{E~!{EbI!{E?!53l+SG:p!~b'i!,iO15<O2SG;QG5!{EgA!{E/!#3kK!{E\\p+04Z!{ENA!{E-;O3SG<Q!v:%!~Y$W!{E4!t/%!t4%of0QG:!{EC<O3fo!{E?l!{E~!{EV!#<nE50!#9O1^!#<n:5!/:m<5!/:m&4!/:mX!#}oQp!#=&MLp+04!/:m+!#RW$n!#<n=!/:j35!yg$1!vE2_!{m%!su%p+04kp!}<+p!#6Q&!#=&A!#<n?!,i_~!,i_g!#4F7!&Y+,G=!v?+k!,i_15>O2SG>QG8!#4FfC!#4F-!#A=K!#4F[!ze$\!#4FM!&Yg,5=O3SG?Q!v:%!yI$!&Yg3!t/&!t4%qf0QG=!#4FB?O3fq!#4F>n!#4F~!#4FN!{4~!{4YL!{4?n!{4-@p+04mp+04l!,j-15?O2SGAQG;!{4gD!{4/!#3LFp+04`!{4\_p+04]!{4ND!{4->O3SGBQ!v:%!~H$Z!{44!t/%!t4%rf0QG!,]dBGBO3fr!{4?o!{4~!{4N!#<LF4!#9,1b!#<L;!/H<<5!/H<&4!/H<X!#fEVp!#<`HPp+04!/H<+50p+052!#<L<53!#<L38!us%!vE1c!#~:+5!{o$op!#<V&!}9%p!#<`D!#<L?!,j>~!,j>^!#4565!&aH,GC!v+,!,j>15AO2SGDQG>!#45fF!#45-!#@eK!#45[!zW$_!#45M!&dy,5@O3SGEQ!v:%!y;$!&d\3!t/&!t4%tf0QG!,c$BGEO3ft!#45=31!#45~!#45F!z{~!z{PO!z{?!&f$,GF!~3'4o!,jH15BO2SGGQGA!,jH2!z{WG!z{/!#HgK!z{\bp+04`!z{N!&iY,5AO3SGHQ!v:$!~7%!&i<3!t/&!t4%uf0QG!,^7BGHO3fu!z{-?!z{32!z{~!z{F!#<&F8!#8c1f!#<&;9!#<&<;!#<&&T!#<&X!#e,Up!#<>H!&>p$!#<&+!x|$6!#<&=7!#<&3<!us%!vE1g!#<&$!su%p+053p!#<4%51p!}6+p!#<>?!#<&?!,jX~!,jXU!#3|73!#3|,I!uv,!,jX15DO2SGJQGD!,jX2!#3|VI!#3|-!#@5K!#3|[!zI$b!#3|MI!#3|,CO3SGKQ!v:%1p+04_!#3|3!t/%!t4%wf0QG!,cSBGKO3fw!#3|,A!#3|24!#3|~!#3|>!zj~!zjGR!zj?!&rI,GL!}g,!,jb15EO2SGMQGG!,jb2!zjWJ!zj/!#G~K!zj\!yf$c!zjN!&uz,5DO3SGNQ!v:%!u#$!&u]3!t/&!t4%xf0QG!,^bBGNO3fx!zj-B!zj35!zj~!zj>!#;`F<!#8A1j!#;`;=!#;`<?!#;`&X!#;`X!#cwUp!#;tH!$2/$!#;`+8p+05:!#;`=;!#;`3@!us%!vE1!/}s$!su&p+057p!#;j&5p!#;y&!#;tA!#;`?!,jr~!,jrL!#3k76!#3k,O!uh,!,jr15GO2SGPQGJ!,jr2!#3kVL!#3k,!#?]Gp+04h!#3k[!z;$e!#3kML!#3k,FO3SGQQ!v:%4p+04b!#3k3!t/%!t4%zf0QG!'&GBGQO3fz!#3k,D!#3k27!#3k~!#3k6!zY~!zY>U!zY?!/:I,GRp!}H+!,j|15HO2SGSQGM!,j|2!zYWM!zY/!#G=K!zY\hp+04!/:jM5!&~q,5GO3SGTQ!v:%5p+04!&~Z3!t/&!t4%{f0QG!,_/BGTO3f{!zY-E!zY38!zY~!zY6!#;>F@!#7w1n!#;>;A!#;><C!#;>&\!#;>X!#biUp!#;RH!$#w$!#;>+<p!#v%$!#;>;?!#;>3D!us%!vE1!02>$!su&p+05;p!#;H&9p!#;W&!#;RA!#;>?!,k-~!,k-C!#3Z7!/7},GU!uZ,!,k-15JO2SGVQGP!,k-2!#3ZVO!#3Z-!#S{K!#3Z[!z,$!/8SM5!'-^,5IO3SGWQ!v:%7p+04!/8S3!t/&!t4%}f0QG!,dKBGWO3f}!#3Z,G!#3Z2:!#3Z~!#3Z-!zH~!zH5X!zH?!/6o,GXp!}%+!,k815KO2SGYQGS!,k82!zHWP!zH/4!zMK!zH\kp+04!/7OM5!/7O,5JO3SGZQ!v:%8p+04!/7O3!t/&!t4%~f0QG!,_TBGZO3f~!zH-H!zH3;!zH~!zH-!#:tFD!#7U032!#:t;!4\><5G!#:t&!3~BX!#a[Vp!#;0H`p+04!4eW+!#NY$!93O=5!93O35H!us%!vE13!{E%!su%p+05?p!#:~&=p!#;5&!#;0A!#:t?!,kB~!,kB:!#3I7!/5q,G[!uL,!,kB15MO2SG\QGV!,kB2!#3IVR!#3I-!#S%K!#3I[!yw$!/6QM5!':b,5LO3SG]Q!v:%:!zU$!#3I3!t/%!s''1Af0QG!,dsBG!,ds%A!#3O,J!#3O2=!#3O~!,kR~!,kR6!z=8!/4s,G^p!|h+!,kR15NO2SG_QGY!,kR2!z=WS!z=/!#ZEK!z=\np+04!/5SM5!'@+,5MO3SG`Q!v:%;p+04!/5S3!t/&!s''1Bf0QG!,`&BG!,`&%B!z=-K!z=3>!z=~!,kbH5H!#7?16!#:^;I!#:^<K!#:^&d!#:^X!#`YUp!#:rH!#om$!#:^+Dp+05F!#:^=G!#:^3L!us%!vE17!{C%!su%p+05!|T$Bp+05Ap!#:w&!#:rA!#:^?!,kb~!,kb1!#3>7!/3{,Ga!u>,!,kb15PO2SGbQG\!,kb2!#3>VU!#3>-!#R;K!#3>Z!yi%!/4[M5!'EH,5OO3SGcQ!v:%!$IG$!#3>2!t/&!s''1Df0QG!,eLBG!,eL%!/nb-M!#3>2@!#3>z!z+~^!z+?!8m@+SGdp!|I+!,kr15QO2SGeQG_!,kr2!z+WV!z+/!#YFK!z+\1p+04!/3zM5!/3z,5PO3SGfQ!v:%>p+04!/3z3!t/&!s''1Ef0QG!,`[BG!,`[%E!z+-N!z+3A!z+y!#:<FL!#6u1:!#:<;M!#:<<O!#:<&h!#:<X!#_WUp!#:PH!#fw$!#:<+Hp!#]m$!#:<;K!#:<3Pp!us$!vE1;!{;%!su%p+05Gp!#:F&Ep!#:U&!#:PA!#:<?!,l&~!,l&$!#3,7!/2J,Gg!u0,!,l&15SO2SGhQGb!,l&2!#3,VX!#3,-!#QMFp+054!#3,[!y[$!/3&M5!'@D,5RO3SGiQ!v:%@!z9$!#3,3!t/%!s''1Gf0QG!,e}BG!,e}%!/jV-P!#3,2C!#3,r!ysua!ys?!/1L,Gjp!|&+!,l:15TO2SGkQGe!,l:2!ysWY!ys/!#XGK!ys\!y;$!/2+M5!/2+,5SO3SGlQ!v:%Ap+04!/2+3!t/&!s''1Hf0QG!,a4BG!,a4%H!ys-Q!ys3D!ysq!#9rFP!#6S1>!#9r;Q!#9r<S!#9r&l!#9rX!#^UUp!#:-Hlp+04j!#9r+Lp!#U]$!#9r;O!#9r3Tp!us$!vE1?!{3%!su%p+05Kp!#9|&Ip!#:3&!#:-A!#9r?!,lJ{!~t8!/0T,Gm!tz,!,lJ15VO2SGnQGh!,lJ2!~tW[!~t/!xpL!~t\!yM$4!~tN!'+z,5UO3SGoQ!v:%!v%$!/143!t/&!s''1Jf0QG!,fVBG!,fV%!/gc-S!~t3F!~tk!ybld!yb?!//V,Gpp!{c+!,lZ15WO2SGqQGk!,lZ2!ybW\!yb/!#W<Fp+058!yb\7p+05!/06M5!/06,5VO3SGrQ!v:%!|v$!/063!t/&!s''1Kf0QG!,aeBG!,ae%K!yb-T!yb3G!ybi!#9PFT!#611B!#9P;U!#9P<W!#9P%50!#9PX!#]GUp!#9dH!#XE$!#9P+Pp+05R!#9P=S!#9P3Xp!us$!vE1C!{'%!su%p+05Op!#9Z&Mp!#9i&!#9dA!#9P?!,ljr!~c8!'EX,Gs!tl,!,lj15YO2SGtQGn!,lj2!~cW^!~c/!xbL!~c\!y?$!//>M5!//>,5XO3SGuQ!v:%!w{$!//>3!t/&!s''1Mf0QG!,g/BG!,g/%!/e5-V!~c3I!~cc!yQcg!yQ?!'X=,G!w/$!{D%!,lz15ZO2SGwQGq!,lz2!yQW_!yQ/!#3:K!,mZ/!yQO:p+05!/-@M5!&Tn,5YO3SGxQ!v:%!|e$!&Tq3!t/&!s''1Nf0QG!,b>BG!,b>%N!yQ-W!yQ3J!yQa!#9-F!'sK1!z-$!#9-8Y!#9-<[!#9-&4!#9-X!#\9Up!#9BH!#PK$!#9-+Tp!#H#$!#9-;W!#9-3\p!us$!vE1G!z{%!su%p+05!vA$Rp+05Qp!#9G&!#9BA!#9-?!,m2i!~R8!/+b,Gy!t^,!,m215\O2SGzQGt!,m22!~RWa!~R/!xTL!,mj/!~RO!y1$!/,BM5!&YC,5[O3SG{Q!v:%Ip+05!&Y+3!t/&!s''1Pf0QG!,g`BG!,g`%!/bB-Y!~R3L!~R[!y@Zj!y@?!/'d,G|p!z}+!,mB15]O2SG}QGw!,mB2!y@Wb!y@/!~sL!,mz/!y@O=p+05!/+DM5!/+D,5\O3SG~Q!v:%!|T$!/+D3!t/&!s''1Qf0QG!%{[C!,bo%Q!y@-Z!y@3M!y@Y!#8dF\!#5E1J!#8d;!'8S<5!'8S&5!'8SX!#['Vp!#8xH8p+05!'8S+!#J9$!'8S=5!'8S35`p!us$!vE1K!zs%!su%p+05Wp!#8n&!v0$Tp!#8xD!#8d?!,mR`!~A8!/&f,H!w=$!#:J$!,mR15_O2SH1QGz!,mR2!~AWd!~A/!xFL!,n2/!~AO!x{$!/'FM5!/'F,5^O3SH2Q!v:%Lp+05!/'F3!t/&!s''1Sf0QH!,h9BH!,h9%!/_O-\!~A3O!~AS!y/Qm!y/?!/%h,H3p!z^+!,mb15`O2SH4QG}!,mb2!y/We!y//!~TL!,nB/!y/O@p+05!/&HM5!/&H,5_O3SH5Q!v:%!|C$!/&H3!t/&!s''1Tf0QH!,cHBH!,cH$1T!y/-]!y/3P!y/Q!#8BF`!#4{1N!#8B;a!#8B<c!#8B&<!#8BX!#YuUp!#8VH!#C7$!#8B+\p!~;$!#8B<_!#8B3dp!us$!vE1O!zk%!su%p+05[p!#8L&Yp!#8[&!#8VA!#8B?!,mrW!~08!/$j,H6p!#9r'!,mr15bO2SH7QH1!,mr2!~0Wg!~0/!x8L!,nR/!~0O!xm$!/%JM5!&k',5aO3SH8Q!v:%!zH$!/%J3!t/&!s''1Vf0QH!,hjBH!5^s%!/\\-_!~03R!~0K!xvHp!xv?!/#l,H9p!#?o'!,n&15cO2SH:QH4!,n&2!xvW!&KA-!~5M!,nb/!xvO!u7$!/$LM5!&p8,5bO3SH;Q!v:%!|2$!/$L3!t/&!s''1Wf0QH!,cyBH!,cy$1W!xv-`!xv3S!xvI!#7xFd!#4Y1R!#7x;e!#7x<g!#7x&@!#7xX!#FmAp!#84\!#<K$!#7x+`p!#4k$!#7x;c!#7x3hp!us$!vE1!&Qd$!su&p+05_p!#8&&]p!#89&!#84A!#7x?!,n:N!}w8!-~n,H<p!w'+!,n:15eO2SH=QH7!,n:2!}wWj!}w/!x&L!,nr/!}wO!x_$!/#NM5!/#N,5dO3SH>Q!v:%!z:$!/#N3!t/&!s''1Yf0QH!,iCBH!,iC$!/Yc/b!}w3U!}wC!xe?s!xe?!-}p,H?p!#?-'!,nJ15fO2SH@QH:!,nJ2!xeWk!xe/!}nL!,o&/!xeO!~K$!-~PM5!-~P,5eO3SHAQ!v:%!sD$!-~P3!t/&!s''1Zf0QH!,dRBH!,dR$1Z!xe-c!xe3V!xeA!#7VF!&U<13!&U<;5!&U<<5!&U<&5!&U<X!#WYVp!#7jH!w<$!&U<+!#Gu$!&U<=5!&U<35lp!us$!vE1!&U<$!su&p+05cp!#7`&ap!#7o&!#7jA!#7V?!,nZE!}f8!-|r,HBp!vu+!,nZ15hO2SHCQH=!,nZ2!}fWm!}f/!wtL!,o:/!}fO!xQ$!-}RM5!-}R,5gO3SHDQ!v:%!%5a%!}f3!t/%!s''1\f0QH!,itBH!,it$!/Vj/e!}f3X!}f;!xT6v!xT?!-{t,HEp!|P+!,nj15iO2SHFQH@!,nj2!xTWn!xT/!}OL!,oJ/F~!,oJK!~+%!-|TM5!-|T,5hO3SHGQ!v:%!{h$!-|T3!t/&!s''1]f0QH!,e'BH!,e'$1]!xT-f!xT3Y!xT9!#74F!&O-13!&O-;5!&O-<5!&O-&5!&O-X!#VKVp!~RI!|g%!#74+hp+05!&O-=5!&O-36!tp$!&O-13!&O-$!su&p+05gp!#7>&!xY$dp!#7HD!#74?!,nz<!}U8!-zv,H!uj$!vg%!,nz15kO2SHIQHC!,nz2!}UV60!}U/!wfL!,oZ/F~!,oZK!xC%!-{VM60!}U-jO3SHJQ!v:%!yv$!-{V3!t/&!s''1_f0QH!,jPBH!,`$$!/Sq/h!}U3[!}U3!xC,y!xC?!-yx,H!tk$!|1%!,o215lO2QHF!,o22!x@W1!x@/!},L!,oj/F~!,ojK!}b%J!,ojL6!-zU,5kO3SHLQ!v7%!{T$!-zU3!t/&!s''1`f1QH!,eBBH!,a}$1`!,oj:p+03\!x@1!#6gE6!&I#13!&I#;6!&I#<6!&I#&5!&I#X!#U:Vp!xtI!w1%!#6g+lp+05!&I#=5!&I#364!us%!vE1!&I#$!su&p+05kp!#6q&ip!#7$&!#6{A!#6g?!,oB6!}D8!-xz+p!vY+!,oB1!ug$HI!,oB2!}AW3!}A/!wUL!,oz/F~!,ozK!x7%M!,ozL6!-sJ,5nO3SHM!vQ6!-vC,HN!vT+!-sg3!tL&!s''1cf4QHN!}^CM!}^%c!,oz:!yT&!}^0!us%!,oR1!vZ%N!,oRL65!us-oO3SHO!us6_!us-!t0$!}%$K!us4!tL%!s''1df5QHP!usCO!us%d!,oR:p+03`!us/!#4QF!&A+13!&A+;6!&A+<6!&A+&5!&A+X!#R5Vp!#4eH!w/%!#4Q'60p+06!&A+=6!&A+368!us%!vE1!&A+$!su&p+05op!#4[&mp!#4j&!#4eA!#4Q?!,o&:!uR%Q!'R#L68!zw,62O3SHQ!zw6b!zw-!vW$!wJ$N!zw4!tL%!s''1gf8QH!%d-BH!0Pa%g!,o&:!vo&!zw-!ug/!x@$R!,nZL6!-d{,63O3SHS!ug6!-gt,H!t0$!z8$!-e@3!tL&!s''1hf9QHT!ugCS!ug%h!,nZ:p!-c]$!ug'!}^G!&6`13!&6`;6!&6`<6!&6`&5!&6`X!#L_Vp!}rI!w,%!}^,!x'$!&6`=6!&6`36<!us%!vE1!&6`$!su&!y#$!}h'61p!#OO&!}rB!}^?p!,n23!uF&!,n2L6!'>G,65!'zL65e!#?m/!w8$!'>^3!vk%U!s''1k!,n265!-`&+!{&B!u3K!-^O,6!2aa$!tJ%!{_+t!{_3g!{_-!u81X!v]+Vp+01l!,mb65g!u8s!'4r,!yl&!tJ%!u8+u!u83!'3y'!}oG!&+o13!&+o;6!&+o<6!&+o&5!&+oX!#GgVp!~'I!wz%!}o,8p+06!&+o=6!&+o36@!us%!vE1!&+o$!su&!wa$p!}y'5p!~0'!~'B!}oC!,m:2!uH-Xp+01n!,m:65i!z?s!&~&,6:!z?'o!,m::!v;&!z?&!tKd!&w0,!wa&+020!,lj:p!-La$O!,lBH6!%y;13!%y;;6!%y;<6!%y;&5!%y;X!#BxVp!{vI!{q$!%y;+!#9x$!%y;=6!%y;36D!us%!vE1!%y;$!su&!w_$p!{l'9p!{{'!{vB!{bC!,lBe6!&p<,6=!yR'2!,lB:!uP&O!,kr2!#T#7!-DC/!x+,!,kr76@O!'HH+6=O2SHU!,kr2!tW/!#T=JE!#T=-!y>L!,lR/F~!,lRY6!%nh14!%nh;6!%nh<6!%nh&5!%nhX!#AcV!vEJ!|X$!%nh+!#8R$BO2SHV!|L<!%nk36H!uv%!vH13O2SHW!s{,p+06?p!|Y'=p!|h'!|cB!|O?SHX!,A{$W3ms!2BV$W!,lR4p!-IX$O!,l&,H!%z^>60!{[0!w/+!,l&76A!{[/>O!,l&3!{XWFO4SHY!{[,!xAL!,le/F~!,le7X2d!'z}$XQDYQ!,in&F5QF~!,in%F4O!,in0!+_;$!s1%~O!,in5!sd$!,in'F5Q!,inG6EQHW!|\:!7fg<6H!|\'a!|\Y!#@AFp!|aXap+05_!|\,Ap!|=$!#:#<D!|Y4I!us%!|Y1!6p]$!su&p!|`'!|[Q!|V?!{s?!&h[&SHZO2SH[p!vL/!,in76B!{y/?O2!}C32O!,iF3!|4W!&i%-!wnM!,i~IQ!,iyL6!&pg,6@!#<l$5fF!wd$Q!,`V36DO2SH\!,`V;!,iy66!ss$4O5SH!:pQ$!,al'HU!,^I,!vc&!,iy:6F!,iyO!sU$!sS7O!sSF!,iyBHY!,ibO!tZ<Q!tZN+06<!s>:;!t'8R!t'F!,ib9!wn$!,ib768!seDD!se4!ty-:O!,gE767!s>:6!uQ8T!w'OU!sSMp+065!uW3p+06!uC99!si:CO2SH^!vEBW!vE-!,ibVH_f2p!%uD%1^!,ib+H_O!,ib26>QH_O4QDbp!#Ap/`p+026fGQH[QHZ!t|-D!uj3p+05k!z:-p+05l!s62m!s62n!s616!vJ$!,i]5H`f7!u:%!+%q$H!::v$!,i]162O2SHa!#7s%b!$3o$!,i]03]O2SHcO!,\\,Hc!,\\&Ha!,[;-Ha!+2}964O!,i]]65O2SHd!#g9'eO2SHf!tG0f!+2}H6!&S&,HgO!,\\]6K!#:Y+;O!+221SHh!,\\-Hh!+2z<6M!sn,=O2SHiO!,\_UDlQ!,h;/6?O2SHj!,h;~QH!'^9%g!,h;/HZQH`O4QDop!#I[/2p!#>a&^p!#K30Q!#<@JH!#<@,BO3SHkQHkp!#B@&ap+027!,h65Hk!,h60!#Bt+27QHk!y;&!{b$!tq+!#f>3!#Vj527!uN$Q2wO7SHl!#T]%HV!sF,O4SH!/%J$!,h6$HlQHmp!,h65QDs!vL,!uK%4f!v3$!,h1'6C!,h1O6!&lg&!,h116DO3f0!#@^$!,h'83^O2SH!5-{/HnO!,h'163O2SHo!}90o!}92Hd!~P^!&e=,HpO2SHq!t:0q!~MJ!-Y|+SHr!~M`L!}],<!~M5!5-U/H!5-U=6N!sn,!6qs1!~JL!,e[@6@O2SHt!um&!#G-$l!,eXDHtp!%>{&8p!%,G&M!,eX~!,eX2!#33H!~P&!,eX%!%@w$d!sF$!,eXL6!&}X,!|f$!vc+Ho!#U:+61p+05_f=O8Q!,eN&g055!$sVV6!&xv%SHuO2SHv!si/p!-jk$SHwO2SHxO!,eG6d!t<Q!-im%SHy!t1,6O2SHzO2SH{O2SH|!#LB&SH}!,eb2Hu!#81&xO2SH~!|N$I0Q!sP8Hw!sE%1QH}!+BU%I1O!,6,&I1QI1O3eQI0g056`QHwQHuO2!,IY4HvO2Q!t:%Q5D!t$$~!,IW,HvQHxO3SI2g058G!s6&2!,IV'I2QI1!,6yK6!&9;14!7=X;6J!#Vr<L!#Vr&e!#VrX!#gQFp!#W-W!#:R$!#Vr+Ep+06GO2SI3!#Vu;!-g{$B0124SI!#Vx&M!uy%!vK18O2SI5!s~,p!#jJ&Cp!}x'Ap!#W7DO@SI6!#V~>}QF5QHep!v5/!,eT76FO2SI7QH!%B{%Q!{O$I8p!,e_2!sE'yO2SI9!vuP!,eh/F5!,ehKG!,7p3!,?f1!s8'A!:f<'SI:!,6\3I;!s95<!,7~%I!,6o$I=g059f!,K88!sf$!,K8+!,f<-!t<$2O3QE@O4SI>!,e{A!,eU95!;TP'I?!+bz,64O2SI@!+b}:5o!s\+A!,eU75!;\L&!+eU7!,eU&H!3ny,!sb-!;Y+'IB!,eU?5!;Xt'ICQ5gQ!,e=II7O2SI!sv7!;X5'IE!v&/3O2SI!,6J;5n!s\+GQEMQ!,ds/He!+f+@I!,hu&!sV'|!v08!;Wc'IHO!,dx>5l!sO+IQ5rQ!,d`?GQ!,GW+O2SIJ!,dX@I=O2SI!4MI2F5O2QI!4MI3I=!,=O@I!,=O'I!4MI/!s^$IL!,P_P!,d2$I!8A;-65O2SIM!vF;60!vF+NQ5iQIH!zf7!,d2'H\O2Q!y&$!,d2'IGQ6LQ!,cr'IO!,crI6GO2O2Q!|{$!|n+IAQE^Q!,cJ%IP!tD'pO2SIQ!s|7!+|M\6!',l%SIR!#=J$!u{$SQ6TQ!||$!,cM'ICQ5_QEcO4SIT!yZ&TQIJ!,c5BI9QI8O3QH|!,c50H|!-$F/<g!-$F%<!4@#$IUO2SIV!#A}:dQIR!#AK+!3F,$IW!sc%2SIX!#AM'IY!#@{3{QI!6rA$IY!,Pf0!sB$!si'!4L9+IZQIZ!;v05!}R$!sq&5D!s~+!#@y'|!-#X+IUO3SI[O3SI\Q5I!sB$8!s<$!#A0+\QI!4M&L6JQI5!#@y9!/-O<6!7WS$I]p+05!/-RX!$%TLp!#A%Rfp+05!/-R+!#j7$HO2SI^!#@|;!7WS-I_!#@|%N!u|%3!#@|/9O2SI`!s~,p!#A-&!#A%PO@SIa!#@|=!|;&!~]-IPQ!}k2!8Yu%!z6'IWO2SIbO2!}$+!|o?!,cnM!#@117?O1SIcO1SI!4HZ1SIe!#?}4f!#?}&f!}G%g!,d5;!sd$2!9JT7Ic!sA%SIhQIUO4SI!4K20!vGJIX!v<9!#:a2!#:d$2O1SI!4Nz'SIkO2SIl!,dM@IgO2SIm!#:l1IJO2QIm!#:l3g!#:lA!4Jw'In!#:l/gO1QIn!#:lQqQ:vQI!-%C-66O2SI!6tR;61!#7o'pQ5s!vW$O4SIq!#BW3!,d#26E!#:++!,d#'IAQ7VQ!,cg%IrO4SIs!,cgI6!6r]$IIO4Q!#<l'IN!,#]+SI!,S}&H!wG$u!s|7!#:|]!':7%SIv!#:|,wQ6T!#=U$!,cE'IGQ60QE~O4SIx!yu&UQIl!,c,BIbQI[O3QIX!,c,=GQ!zL/yO2SIz!#9T+zQIz!,bh2Il!,bh$I{QIz!#8cLKQI!</=96L!#8c<N!#8c$|p+!%Jo$!#8cU!$;>Pp!#8hM!#Rf$!#8c+Gp+06IO!$&U<JO!$&U2Op!uv$!#8]0:!#[c$!su%p!#8d&!#8_P!$4,?I!#Lt&!|;/ItQ!{I2I!5LB/!#@j&v!#@j+8O2SI~O2Q<gO2SJ!$4[$!z{'!zj%SJ1!zm9!,cCQ!s%/!sA4A!#8q3!s$1SJ2!s953!#9:%J3O2O3SJ4!,c9=!sf$!,c96!t_+!s%'A<!tM75!,c>%J5!t:%6O2SJ7!#Rd5I!#4T&IzO2SJ8QIr!#P2$J1O4SJ9!&QR&!#9N2!s%A7F!tc5!to1:O2SJ;!,d?4J<!#:$/J4O2SJ=!#:$2lO2QJ=!#:$2J4!#:$@!uw$O!sx$>!#:$-!s^$J>!,d?>!vE,{O2!vB0!,d?'Il!,d?+J6O3O3SJ?!,d??!v|$!sJ?J<!,d?O!,cq$I!,Mq-67O2SJ!#WQ;6!#8V'JAQ5`!|Y$O4SJB!,cq5ID!#:Y$!,JH'IN!,J7+SJCO!,cOJ6!7-T$ICO4Q!#=N'Ip!,NS+!#;K&rO!,Lmq6!/IQ%SJD!#;H'!#3x5JD!#3x+9O2SJE!#3x'F!#>Q+!,cg'IAQ5kQ!,cO'JGO4fVQJ?!,cO<I{QIz!,cOBJBQJ8Q!vv'JGO4SJH!,cO@J?QJ;QAyQIkQJ:!~^$!;u'$1QJ:O2!,cW%!9?B$I}QJ<Q!9$H$6<Q!9$H5!8|DO!8PD76KQI|O5SJIO7Q!9#KSQ!9#FvJ!'pX%Q!xC+!9#9~!9#9t6M!#@b9N!#@b<PO!9'w$JJO!9#6+<k!$'m$3!8~\%JJ!8~\y6L!u$:!&pb<6O!u$'KO5O7!8~WM5g!#Tl~!#TlUI^QI_QIa!8|x$JHfVQJ;!}x4SJL!#Ab%6g05:R!{oVJ0!{/~!{/`!x?%!z83:O3SJM!z;'K!z;eJIO5O7SJN!yE;!w_$!#ty~!#tyUI3QI4QI6OOSJOQJ<!$y?/!ya%!,stL6!'`h,6GO3QHg!u/'5!'`e3!$Ip3fM!uf$!$gJ$!$1o$I3!s@&!wk$!#8n-!y~,!zZHFO6!t<$!s_-!sr%5M!#9m1!zu/2!zu~!zuIRO4O3SJP!zx0=!#62'!#5F8O!#5F9P!#5F<R!#5F$!#7$zN!t`:!/`3<6Q!t`,!|^5f1!|UN!$]RFp!|iX!#Rr$!#Rm+Ip+06KO2SJ!,xZ;6L!#Rp3Qp!v@$!#Rp0!8-7$!sx&p!#dQ&Gp!#RzNO@OO!#Rb+i3Y2!<[B$3Y!s8$7QJLO7!,xE,!#31$h!,xEL6!'_\,6I!$|w669!$`0-!w8$5!'_s3!#4V3fPp+06:!~h/!w#%!u{$J!$6>$h!,xQ6!#5N3f!v|$;!sq/JQ!s@&O4!#3Y]!#C~-JPO2SJRQHi!#Hv'S!#3w$k!#3w~!#3wvV!#;n3A!#3tAS!~::!=+,<6V!#3t~06!=,g96!/cM<6U!#3tk!$a#Up!#40Hm!yg%!#3t'Mp!}8$!#_c<P!#3q3!#8:$!#3q1!8,,$!su&p+06Lp!#3{&Jp!#42&!#4,A!#3q0!#3k/!#V->SQ:mQJ!7^z-6;!#Sz2\QI!87F%JTQ5cQIGO4O4QJ8!#U;A!7[a$IN!,|y7I!7b2%J!,|yE!,|h36MO2SJVO2SJWQI!8Kp-6:!u46M!t9&X!,|hD6!'^L+!#VyFJR!#VD8JS!ur%A!,|F7I!7bf%JY!,|F3J;!,|F47!%'x0!#;N2f!|i$=!#7R4!y\$N!$Fj%fTO4g05<7!#6mf!#4yI!'ME%SJZ!#YD+!9Hl%gO2SJ[!#7I$!=9:I!t},I!<On+QHj!$ZD$J\O2SJ]p!~U+!yC,PO2SJ^QJ!&kS&JZO2SJ_p!~gXnfU!~d+!%#kZ!'Ne,6OO3SJ`O3!#Nw716!%a>6!$]B%!wSR!/e,%!wP,B!wP+O!%RnL!=9:,6QO3O3!s`L!'JL,6P!9g8%3>00021012O!,rf%>!#=E31!#d'$!s<&p-0f!%U3$NQ1Df1!xT&!wG%!7>P$SJaO3SJb!sL$bQ1O!sD2c!s?'d!s?-!vpWZ!vp3E!{B-dO2Q!>TL$Vg05=TSJeQ24f2!tB/JdO!8dS$!8'M,!$yB$2o!t_W[!#Kr$f!tb/F!tb-gO3!7M@$f3!tU'1O!4kt$Jh!#ay%!uG$!>R<1d!sT-QJgO2Q!>Sp'v!sA-O2SJi!sm&0!|'\!/Fv,6TO3SJjO3O!%g{/!$4l&XO3SJk!y_/1!y_,=!s+$A!,yY,>OO!#D:~!#D:vY!#D:3D!#D:A!=AX96!/ul<6Y!#D:~06U!t`:V!t`=X!#D:k!$N9Pp!#8`M!#8[$!#D:+Pp+06!',Z=6!',Z36Xp!v=$!#D:0!',Z$!su&p!#D?&Np!#DN&!#DIF!#D:YdQ;]QJX!#B+->O!-/i;6!$H%':vQIp!#DA6FeQJWQJY!-1m7J!#D/$!-1mD!-1\'J^O2QJ!-1Y-6=!tn>8!tn'!-1Y2J]!#Ca@J_!#CY7[O2SJlO2!#GU$!-1l'J!-1l4J;!-1l3p,7H!,sn$QJ`QJ[!$h&/kO2SJmO1SJn!$h,+Jm!#6P$oQ3BQHt!,~8$Jp!$d|&t!$sZ:BO2SJ!6hZ6SJr!$h60!>'P$mO2!>'M,mO!>'M'Y!sE'SJs!sp'SJt!$i$&!>'U-m!<$'2!<$$/!se,pB1!sC$!$iX<!'FL+O2SJ!/Sn/J!-${I6G!#I9-!$iR\[!#<3+K!sq%!$iR,Jv!$iR-Jv!$iR=!/`H+4!/`H3!$iREJtf<!6q>$Jw!4p_A!9Ur/DO!=|x1C!7A`2!s]140Q9eO3SJx!4qL1O!4qN9!/St/3Q?`!:z5$:!/S{-!sD&6!s6&9gf6!7@w0!/T:C!4mnC!79'D!4q?D!=|Oa9nQ!=yd+e!76fK!/dY@=!4o@+!7AS%7O2!9Wok!75J$!7AI%m!u%L!9X0,!61_\!77p%!;3?'nO3!tX&!$Qc%Jy!t]'!st@JyQ8I!:Cv,K!7Ei+7!77Sh!s+$!7`#'!s%-3vQ4IQ:`!~P%f7O2SJz!;NN$!7j}$Wf9Q1zf:!9&n&bf6!#6[$Bv!#K^'!#3%$f8f9!#Hp'{!#6}$J{QJs!~w3!s+J!4r`C!%%G-P!#?T$<!$u`D!#4r'Q!#J|&!#FCJf!#M=$p!0MH%40p!&9g&Jp!-,,%!%_M$b!$vV1!=~`$=pB2136!$ux,!$v\c36i3!<6A&!7/d$!sC%dQIzQ!#VB-p!-DX1!#VD$Jlp!-DX9!#VSQ!-DX3!#E+%!#Zu$!$F}&JlO2!%3t%J\!w>$Wp+05l!5'R5!>x{%!zu$HQJnQJoQJpQ!#>72!#<m<C!#<m/|!#<m/|!#<m1!#=4%!#<KXY!yg,IO2SJ}!#<N2~!#<N/~!#<N1!#<m%!$~TC!#;sC41Q44!7V:<!5+qD!5+6D!5'lD!#:?D!#;MD!5'VD!5&2-!sH:!t4,!5%tn!wL6BsQ!;5H'6O2SK0Q:_QBt!s9$dQ4Cf9!9h'$Q1WQ=Df9O2Q!5%@r!%+[=MO2SK1!%+[+!9TfP{O1QK1!~h'!&b5$Dp!&bD&Gp+05Z!-?0~!-?09!uc%J!-pC$55!#eR$4fMO]!#Xe7!#ei\Jq!#yg,!#S~$!#ec+SO2QJ!$z/&!#9>O!'{--!#TdU1fX!#Ta'!#]2Z!'zi,6R!#G@$!#f4NJdO4QJj!#dcM!'u5,6S!#dcd!#dC$!#d0l]!#d02!$]6$<gO2SK2O!#d0'Q!#d'5K2!#d'p!'\1%QJ}!tP+3O3Q!#c_LK!sH$uO2Q!#cLe!=t%,6WO3!#cI1!#c<N!0Mj%!-Fi~!-Fi{!~t/!#6['!&nw,K!#fd$!{D$!-8m16fO2SK5!s6,c!-8mg6kO4O3SK6!#3O&!#_EK!'bK/B{QIzO1SK7!&dLK6FfDf0!#3+/E!#r:jl!}>3W!}>-8!#r=Ml!zu-fO3SK9!#4[M!&q4,6eO3SK:!#4^4Q!xa%!sV$!&qF3!#cE$DfDfkf0QK!-2WBK:!-;/+!#5@,E!#r}+?QJaO3SK;!#5M=K8!#4V31!sF2!#4Vo!&kZ%SK<!wu,X!wu-=!#q['2!#q[2K>!#4zK=!#4zEK9!#ph7>!#ph$K?!#4R4!sR,!#4V$!s-&!+\5e!s-$!-Ld\!#q{<4!#q{|Jf!#qQ/F!#qQAX!#oo9!'d9<6[!#qQ~06!%ro:!0]_<6Z!#qQ?3!#qQM!$~kUp!#CuH!#qV$!#qQ+Rp+06!3X]=6!0j$36Zp!v=$!#qQ0E!#9$$!su%p!$C~&Pp!#9<NO@OOf2O7f!-OO~!-OOu!#=`7!&zq,K!w|$Vp+06U!#=`2hO2SKA!s6,e!#=`;K!$G[%!vwL!#='/!#<{NHfF!#<{1G!#<{j!&w5%SKB!#8/+Y!#8/,C!#<~M!&v9,6hO3SKD!#<~M!&|L,6gO3SKE!#<~6!x#$!~:$!&|^3!zr%FfFfmf0QK!,u1BKEO3fm!#<~3GQ1VQ!#<q@C!#<qAC!#<qpo!#D2$F!#Ah-Z!wh-GO3Q!#<ZMG!#<ZFDO3SKH!#<]/!#<P~!#<Pl!#4A~!#4A7!#4STF!#4S>!'&p,KIp+06Wp+06V!-TB16iO2SKJQK!->J:KB!#8L,!#4NF!#4I[IfG!#4I1H!#4I7KG!#3OMo!~j-iO3SKKO3QKD!~o7!vC$Vp+06!'&y3!#:h$GfGfnf0QK!,^p2KH!-F]&!~]-H!~]EG!~]BG!~]p7!&}#%SK!%hL,[!~]-M!~]QM!~]GK!#H91!~Z~!~Zl!#G|=8!$:y~!$:yG_!$:y3J!#HNA!6W-96!'s{<6_!#HN~06[!t`:!0Js<6^!#HN?7!#HNM!$UkFp!#HbW6p+06!3fm+!#3R$!3fm=6!3fm36^p!v=$!#HN0I!#7$$!su%p!#@D&!#\+$p!#7AIO@OOf6!#HN~!#HNG!#:pBH!#:p>!'43,K!uV$Y!v0$!-Z[16kO2SKOQKA!#:p:L!vn%!v_L!#:p[KfI!#:p1J!#H;i7!'0Y%SKP!#7r+\!#7r,Q!#;jL7!'/],6kO3SKR!#H;L7!'5\,6jO3SKS!#<J6!vl$!zz$!'5n3!#>u$IfIfpf0QK!&}nBKSO3fp!#<\3J!#<\DQ!#<\AQ!#<\p2!#bz2]!we-T!#<YPT!#<YFRO3SKU!#<\~!#<\q!#4+~!#4+7!#45KI!#45>!';},KVp!#Y'&Y!-_K16lO2SKWQKJ!#45:!$3J%!#7sK!#45[LfJ!#451K!#H#8T!#3;M2!~V-lO3SKXO3QKR!~[7!vC$Yp+06!'<13!#:<$JfJfqf0QKV!#H#2U!-Qw&!~I-K!~IET!~IBT!~Iq3!#S^$YO2SK!$f1,^!~O-[!~OQ[!~OGX!#H&~!#H&q!#Gz=<!#Gz~!#GzGc!#Gz3N!#GzA!%X,:!+'[<6c!#Gz~06_!t`:!9N[<6b!#Gz?;!#GzM!$YXKp!#H6R:p+06!0#[+!#6j$!3ts=6!0#X36bp!v=$!#Gz0!0#X$!su&p!#Dz'p!#Xv'p!#7ADO@OOf:!#Gz~!#Gz>!#:bBK!#:b>!3??,K\!uz+[!-eg16nO2SK]QKO!#:b:Z!ve%!vQL!#:b[NfL!#:b1M!#Gqj4!#Gq&!1'8+4_!#7a,_!#;\M!'F5,6nO3SK`!#GqM!/g,,6mO3SKa!#<<6!wp%p+06!3AZ3!#>g$LfLfsf0QK\!#GqBaO3fs!#<N3M!#<ND_!#<NA_!#<Np5!#Gq2`!we-b!#<HPb!#<HF`O3SKc!#<K~!#<Ki!#3|~!#3|WL!#3|>!'Nn,K!$`q$p+06\!-jW16oO2SKeQKW!#3|:!72S$!#7TL!#3|[OfM!#3|1N!#G`8b!#3&M!'OD,6oO3SKfO3QK`!~J7!vC$!~O$!'R33!#J8$MfMftf0QK!,IF2Kc!-]<&!~8-N!~8Eb!~8Bb!~8q!3<Y%SKg!~;,a!~;-h!~;Qh!~;Gf!#G]~!#G]i!#GU=@!#GU~!#GUGg!#GU3R!#GUAd!#Es9!+;8<6g!#GU~06c!t`:d!t`=f!#GU??!#GUM!$/fUp!#GiH>p+06!0?q+!#gv$!4&v=6!0?n36fp!v=$!#GU0!0?n$!su&p!#7`'p!#?q&!#XQ$p!#7;?O@OOf>!#GU~!#GU5!#:NBN!#:N>!3NP,Kip+06_!u{$!-pp171O2SKjQK]!#:N:g!#K3,!#K-F!#:N[QfO!#:N1P!#GLj7!#X2$kO2SKl!#7S+b!#7S,m!#;KM!3I~,71O3SKn!#GOM!3P\,70O3SKo!#<'6!wx$!zp$!3Pn3!}8%OfOfvf0QKi!#GOBoO3fv!#<=3P!#<=Dm!#<=Am!#<=p8!#GO2c!we-p!#<:Pp!#<:FnO3SKq!#<=~!#<=a!#3n~!#3nNO!#3n>!3UG,Krp!#6a&_!-uc17!sF$sQKe!-uc9K!6?3$!#78L!#3n[RfP!#3n1Q!#G>8p!~qN!'gc,72O3SKtO3QKn!~97!vC$_p+06!3V03!#In$PfPfwf0QKr!#G>2q!-hY&!~#-Q!}-'Df@QJa!um%!~1;p!~1Bp!~1q!3L0%SKu!~4,d!~4-v!~4Qv!~4Gt!$R>7?!<2p+!~;~!~;M!#GJ=D!#GJ|K6!#Fx/V!#FxAh!#E>9!+JZ<6k!#Fx~06!0}z96h!t`=j!#Fx?C!#FxM!$-8Up!#G4HBp!$p>$!#Fx&bp+06!48f=6!48f36jp!v=$!#Fx0!48f$!su&p+06ap!#7G'p!#?G&!#G4AO@OOfB!#Fx~!#Fx+!#:#BQ!#:#>!'tX,Kw!um+a!-{f174O2SKxQKj!-{f9Ku!vS%!#JCK!#:#[TfR!#:#1S!#Foj!3VA%SK!&zT,e!#6w,z!#:yM!3Y2,74O3SK{!#FlM!'yZ,73O3SK|!#;Y6!wu$!zZ$!'yO3!}#%RfRfyf0QKw!#FlB|O3fy!#;k3S!#;k+B!#;kCz!#;kAz!#;kp;!#Kc$}!#Fy-f!wr-~!#;kP~!#;kF{O3SL0!#;n5A!#;n~!#;nO!#3q~!#3qER!#3q>!3dY,L1p+06cp+06b!/$m175O2SL2QKs!/$m9Ky!#W@,!#3vF!#3q[UfS!#3q1T!#Fr8~!~wN!'|~,75O3SL3O3QK{!~?6!vC%bp+06!3eB3!#<E$SfSfzf0QL!0-g2L0!-st&!~,-T!~,,C!~,D~!~,B~!~,q!3[S%SL4!~,,g!~,,L5!~,PL5!~,FL3!#Fr7B!~&~!~&O!#Fj=H!#Fj}F!#Fj/Z!#FjAl!#E09!+Z8<6o!#Fj~06k!t`:l!t`=n!#Fj?G!#FjM!$,$Up!#F~H!$~,$!#Fj+fp!$mD$!#Fj;!4Fj36np!v=$!#Fj0!4Fj$!su&p+06ep!#Ft&!#7D$p!#F~DO@OOfF!#Fj~!#9nCT!#9n>!3l`,L6!uZ,!/-p177O2SL7QKx!/-p9L!'h~%!#J#K!#9n[WfU!#9n1V!#Faj!0C9%SL8!#6f+h!#6f,9!#:hM!+4I,77O3SL:!#FaM!+7@,76O3SL;!#;H6!wu$!zL$!3n{3!|q%UfUf|f0QL!,7rBL;O3!A6B&!#;Z,V!#;Z+E!#;ZBL9!#;Z@!v[$!#;Zm>!#fY2i!wo-<!#;WP<!#;WF:O3SL=!#;Z5D!#;Z~!#;ZG!#3]~!#3]<U!#3]>!0N:,L>p!#6C&e!/3t178O2SL?QL2!/3t9L!;\=$!#VcL!#3][XfV!#3]1W!#3]7L<!~cN!0EJ,78O3SL@O3QL!%:,6!vC%!}q$!0N93!#;{$VfVf}f0QL>!#FM2=!/#4&!}q-W!}q,F!}qD<!}qB<!}qq?O4O3SLAO2SL!%$j,j!}w-C!}wQC!}wG@!#FP7E!}t~!}tG!#FH=L!#FH}Y!#FH/^!#FH@7!ACA97!+iq<73!#FH~06o!t`:!8a/<72!#FH?K!#FHM!$'sUp!#F\HJp+06!4Tn+!#eY$!4Tn=6!4Tn372p!v=$!#FH0!%Yc$!su&p+06ip!#FR&gp!#7D'p!#F\?O@OOfJ!#FHv!#9`BW!#9`>i!#9`,D!uL,!/9z17:O2SLEQL7!/9z9L!%&v%!#IOK!#9`[ZfX!#9`1Y!#F?j!0LI%SLF!#6U+k!#6U,!%'pM7!+LI,7:O3SLH!#F?M!3}{,79O3SLI!#;:6!wu$!z>$!3~53!|c%XfX!'['$0QLD!#FBB!3iC$1@!#;R3Y!#;R+H!#;RC!%+rAL!%+rqA!#FE2l!wu-J!#;LPJ!#;LFHO3SLK!#;O5G!#;O~!#;O?!#3R~!#3R3X!#3R>!0W5,LLp!#5}'!/?+17;O2SLMQL?!/?+9LF!#3R$!#V$K!#3R[[fY!#3R1Z!#F48J!~XN!+VV,7;O3SLNO3QLH!}x7!vC$hp+06!0W>3!#;b$YfYp!/2g%L!/gS2LKp!/2U+!}f-Z!}f,I!}fDJ!}fBJ!}fq!3zJ%SLO!}i,m!}i-P!}iQP!}iGN!#F77H!}f~!}f?!#F/=P!#F/}k!#F//b!#F/A4!#DM9!+{O<77!#F/~073!t`:4!t`=6!#F/?O!#F/M!$'&Up!#FCH!$dP$!#F/+np+07!4b{=7!4b{376!v=%!#F/0!4b{$!su&p+06mp!#F9&kp!#FH&!#FCAO@OOfN!#F/m!#9RBZ!#9R>!435,LQ!u>,!/E517=O2SLRQLE!/E59LO!#hc,!#h^F!#9R[]f[!#9R1\!#E~jC!#UX$SO2SLT!#6G+n!#6G,U!#:OM!+cS,7=O3SLV!#F%M!45A,7<O3SLW!#;/6!wx$!z3$!45S3!|X%[f[p+01Cf0QL!3o#BL!6@,%C!#;A3\!#;A+K!#;ACU!#;AAU!#;ApD!#F%2o!wu-X!#;>PX!#;>FVO3SLY!#;A5J!#;A~!#;A7!#3D~!#3D&[!#3D>!0`@,LZp!#5a'!/J<17>O2SL[QLM!/J<9L!1eH$!#UKL!#3D[^f\!#3D1]!#Ep8X!~GN!0W|,7>O3SL\O3QLV!}g7!vC$kp+06!0`I3!#;F$\f\p!/>&%LZ!#Ep2Yp!/=p+!}U-]!}U,L!}UDX!}UBX!}Uq!+oY%SL!&TV+50!}X-^!}XQ^!}XG\!#Ep7K!}U~!}U7!#Eh=T!#Eh}}!#Eh/f!#EhA!>Hx97!,7Y<7;!#Eh~07!24{97!8oB<7:!#Eh?S!#EhM!$&$Up!#E|H!$WV$!#Eh'72p!$H0$!#Eh;!4q337:!v=%!#Eh0!38x$!su&p+071p!#Er&op!$+p&!#E|AO@OOfR!#Ehd!#9AB]!#9A>!+}6+SL_!u0,!/P?17@O2SL`QLR!/P?9L!#gz%!#gpK!#9A[`f^!#9A1_!#E_j!0^~%SLa!#63+1!#63,!%#nN!+lA,7@O3SLc!#E\M!8mZ,7?O3SLd!#:s6!wu$!yz$[!#:s3!|G$^f^p!82h%L_!#E\Bd!#E\$F!#;,3_!#;,+N!#;,C!%$pAL!%$pqG!#JY$e!#E_,52!wx-f!#;,Pf!#;,FcO3SLg!#;05M!#;0~!#;0/!#33}^!#33=7!0iK,L!~C$!#5B$!/UF17AO2SLiQL[!/UF9La!#t/,!#38F!#33[af_!#331`!#EN8f!~9N!0a@,7AO3SLjO3QLc!}Y7!uN$np+06!0iT3!#;#$_f_p!/IE%Lh!#EN2gp!/I3+!}G-`!}G,O!}GDf!}GBf!}GqH!#6A&!1uh+53!}G-l!}GQl!}GG!'/q8N!}D~!}D/!#EF=X!#EF|LA!#EF/j!#EFA!>N&97!,K0<7?!#EF~07;!t`:<!t`=>!#EF?W!#EFM!$$~Up!#EZHVp+06!5#C+!#cU$!5#C=7!5#C37>!v=%!#EF0i!#EF$!su%p+075p!#EP&3p!#E_&!#EZAO@OOfV!#EF[!#90B`!#90>2!#90,m!tz,!/[I17CO2SLnQL`!/[I9L!,Ot%!#fyK!#90[cfa!#901b!#E=j!'vh%SLo!#5z+4!#5z,!$}mN!+hl,7CO3SLq!#E=M!+u{,7BO3SLr!#:b6m!yl+!+uA3!|9%afap!8;8%L!/J>BL!/CZ%I!#:t3b!#:t+Q!#:tC!$~eAL!$~eqJ!#cs155!wu-s!#:qPs!#:qFqO3SLt!#:t5P!#:t~13!/`M~!~w93!~w-u!#4x+!/`M17DO2SLvQLi!/`M9L!,S1%!#rwK!~w\dfb!~w2c!#E%8s!}}N!0jY,7DO3SLwO3QLq!}E7u!#6<&6!0r\3!#:]$b!BG&$Jf0QLu!#E%2tp!/TK+!}3-c!}3,R!}3Ds!}3Bs!}3qK!#OJ$xO2SL!$x|+56!}9-z!}9Qz!}9Gw!#E+12r!}+}!#Dr=\!#Dr}S!#Dr/n!#DrA!BV|97!,`@<7C!#Dr~07!<XB97!Bg&<7B!#Dr?[!#DrM!$#iUp!#E-H!$@;$!#Dr+:p+07!55I=7!55I37B!v=%!#Dr0!,2}$!su&p+079p!#D|&7p!#E3&!#E-AO@OOfZ!#DrR!#8pBc!#8p>!4lk,L{!tl,!/fI17FO2SL|QLn!/fI9L!$zj%!#euK!#8p[ffd!#8p1e!#Dij!+jf&L}!#5_+7!#5_,!${dN!0pX,7FO3SM0!#DiM!4qm,7EO3SM1!#:J6{!y^'6!4qb3!|'%dfdp!8CV%L{!#DiAM!8nj%L!#:\3e!#:\+T!#:\C!$|\AL!$|\qM!#Di28!wu,M2!#:VOM2!#:VEM0O3SM!#X_6S!#Di{!~fld!~f?!,==,M!z6$!#4Y$!/kM17GO2SM5QLv!/kM9L}!#5]$!#qbK!~f\gfe!~f2f!~f8M!'n%M7!+:%,7GO3SM6O3QM0!}46!vC%4p+06!0{]3!#:>$efep!/_n%M!&z52M3p!/_\+!|z-!C$,,U!|zC!zo%!|z=M!'/Sp7!+Q<&M7!|},9!|}-8!|}Q8!|}G6!#b[7T!|zz!#DW=`!#DW}e!#DW-52!#DWA!>AP97!,tN<7G!#DW~07C!t`:!>^;<7F!#DW?!>^KM!#~XVp!#DkH!$4$$!#DW+>p!#}@$!#DW;!5CY37F!v=%!#DW/5!5CY$!su&p+07=p!#Da&;p!#Dp&!#DkAO@OOf^!#DWI!#8fBf!#8f>!,N6,M9!t^,!/qP17IO2SM:QL|!/qP9M7!$'Y,!wzG!#8f[ifg!#8f1h!#DNjOO4O3SM;O2SM!'0X+5:!#5[,=!#9cM!+A>,7IO3SM>!#DQM!5+s,7HO3SM?!#:C69!yS'6d!#:C3!{x$gfgp!8LC%M!/8LBM!8YB%O!#:U3h!#:U+W!#:UC=!#:UA=!#:UpP!#DQ2;!wu-@!#:RP@!#:RF>O3SMA!#:U5V!#:Us!~Xcg!~X?!1+_,MBp!#4='!/vW17JO2SMCQM5!/vW9M!'&~$!#pWL!/u}/!~XOjfh!~X2i!#D@8@!}[N!0}/,7JO3SMDO3QM>!|{7!vC$7p+06!+Ks3!#9z$hfhp!/k1%M!/#%2MAp!/jw+!|i-i!|i,X!|iD@!|iB@!|iqQ!#D@&E!|l,<!|l-F!|lQF!|lGD!#D@7W!|ir!#D8=d!#D8}x!#D8/6!#D8AH!#BV9!0mj<7K!#D8~07!>lg97!>lg<7J!#D8?c!#D8M!#}JUp!#DLHbp+06!5S$+!#a6$!5S$=7!5S$37J!v=%!#D80!5S$$!su&p+07Ap!#DB&?p!#DQ&!#DLAO@OOfb!#D8@!#8UBi!#8U>!5;r+SMG!tP,!/|Z17LO2SMHQM:!/|Z9ME!uc%!wlL!/|$/!#8UNlfj!#8U1k!#D/j!1+1%SMI!#5G+=!#5G,!$w`N!1'5,7LO3SMK!#D+MQ!sc-KO3SML!#:/6!wu$9!{<$!#:/3!{g$j!BFm$Rf0QMG!#D+B!-|k%R!#:A3k!#:A+Z!#:AC!$xRAM!$xRqS!#I%$M!#D/->!wx-N!#:APN!#:AF!wW$O!#:D5Y!#:Dk!~GZj!~G?!15j,MPp!#3v'!0%a17MO2SMQQMC!0%a9MI!$5c,!~LG!0%//!~GOmfk!~G2l!#Cv8N!}MN!1-E,7MO3SMRO3QMK!|m7!vC$:p+06!15s3!#9[$k!BE_$Sf0QM!-y,2MOp!/v:+!|[-l!|[,[!|[DN!|[BN!|[qT!#5U&S!|[,?!|[-!&}0PM!&}0FMR!#Cv7Z!|Xj!#Cn=h!#Cn|M;!#Cn/:!#CnA!,,`97!,,`<7O!#Cn~07K!t`:!,K$<7N!#Cn?!,-~M!#|FVp!#D&H!#v3$!#Cn+Fp+07!5d@=7!5d@37Np!v=$!#Cn0!5d@$!su&p+07Ep!#Cx&Cp!#D/&!#D&AO@OOff!#Cn7!#8DBl!#8D>!=m9+SMU!tB,!0/d17OO2SMVQMH!0/d9M!/hB$!w^M!0/2/!#8DNofm!#8D1n!#Cej!+fz&MW!#56+!+fz,M!$uUN!+d^,7OO3SMY!#CeM!B}G,7NO3SMZ!#9v6!wu$<!{-$!#9v3!{Y$mfmp!8]8%M!1\XBM!85d%U!#:03n!#:0+]!#:0C!$vGAM!$vGqV!#`k2A!wu-!'+fPM!'+fFMYO3SM\!#:05\!#:0c!~3Qm!~3?!1>f,M]p!#3T'!04h17PO2SM^QMQ!04h9M!/bw$!#6pL!046/!~3N70fn!~32o!#CQ8[!}9N!+l+,7PO3SM_O3QMY!|Y7!vC$=p+06!1>o3!#99$n!C#&$Vf0QM]!#CQ2\p!0%R+!|G-o!|G,^!|GD[!|GB[!|GqW!#M-$`O2SM!$p^,!+pn+SM!&xkPM!&xkFM_!#CT7]!|Jb!#CL=l!#CL}M!#CL/>!#CLAP!#Aj9!1$v<7S!#CL~07!,=H97!,=H<7R!#CL?k!#CLM!#{;Up!#C`H!#k1$!#CL+Jp!#]5$!#CL;!5t}37Rp!v=$!#CL0!5t}$!su&p+07Ip!#CV&Gp!#Ce&!#C`AO@OOfj!#CL-!#86Bo!#86>!5ia+SMc!t4,!0:n17RO2SMdQMV!0:n9M!$rP$!wPM!0:</!#86N2fp!#861q!#CCj!+BI%SMe!#4}+C!#4},!$sJN!+Aj,7RO3SMg!#CCM!,#U,7QO3SMh!#9h6!wu$?!zx$!#9h3!wS$0fpp!8eZ%Mc!#CCBh!#CC$X!#9z3q!#9z+`!#9zC!$t<AM!$t<qY!#CC2D!wu-i!#9tPi!#9tFgO3SMj!#9w5_!#9w[!}zHp!}z?!1Ge,Mkp!#35'!0?r17SO2SMlQM^!0?r9M!%4b%!#6QK!0?@/!}zO3fq!}z2r!#C28i!}$N!+JS,7SO3SMmO3QMg!|H7!vC$@p+06!1Gn3!#8r$1!C<J$Yf0QMk!#C22jp!04m+!|6-r!|6,a!|6Di!|6Bi!|6q!,1&%SMn!|9,!,1,,Mo!|9Qo!|9Gm!#C/7`!|6Z!#C#=p!#C#}`!#C#/B!#C#A!5p197!12M<7W!#C#~07!,LS97!,LS<7V!#C#?o!#C#M!#z&Up!#C;Hnp+06!6/J+!#^r$!6/J=7!6/J37Vp!v=$!#C#0A!#5X$!su%p+07Mp!#C1&Kp!#C@&!#C;AO@OOfn!#C#$!#7z?r!#7z>!CK5+SMpp!#D;'!0Eu17UO2SMqQMd!0Eu9Mn!$Cq,!wBG!0EC/!#7zN5fs!#7z1t!#Bvj!,=7$MrO2SMs!#4o+!,=:,Mt!#8wM!1Fe,7UO3SMu!#ByM!,<V,7TO3SMv!#9W6!wx$Bp+07!5[l3!{@%3fsp!8m|%M!1@uBMv!#By$[!#9i3t!#9i+c!#9iCt!#9iAt!#9ip\!#By2G!wu-w!#9fPw!#9fFuO3SMx!#9i5b!#9iS!}l?s!}l?!1Pd,Myp!~q+!0J|17VO2SMzQMl!0J|9Ms!}l%!#65K!0JJ/!}lO6ft!}l2u!#Bh8w!|oN!1Ir,7VO3SM{O3QMu!|77!vC$!v2$!1Pm3!#8V$4!?W$$\f0QM!1+J2Mxp!0@0+!{}-u!{},d!{}Dw!{}Bw!{}q!+gb%SM|!|$,!+ge,M}!|$Q}!|$G{!#Bh7c!{}R!#B`=t!#B`}r!#B`/!+VlA7!+Vl97!+Vl<7!+Vl~+07!+Vl97!+Vl<7!+Vl@s!#B`M!#xtUp!#BtH!#V_$!#B`+Rp+07!+Vl=7!+Vl37Zp!v=$!#B`0!$=:%!su%p+07Qp!#Bj&Op!#By&!#BtAO@OOfr!#B`$!#7i6u!#7i>!,A=+SM~p!#Cf'!0Q#17XO2SN0QMq!0Q#9M!5h>$!w4M!0PM/!#7iN8fv!#7i1w!#BWj!+sc%SN!,4w+5I!#4[+N!$o>N!1Or,7XO3SN!,^DM7!+s^,7WO3SN4!#9C6!wu$!{Y$3!#9C3!{/$6!Cg:$^f0QM!:ipBN!:aJ%^!#9U3w!#9U+f!#9UBN2!#9U@N!$p0q_O4O3SN5!#BW-J!wx-6!#9UON6!#9UEN3O3SN7!#9X5e!#9XK!}[6v!}[?!1Yc,N!xH$!#NH$!0V-17YO2SN9QMz!0V-9N1!$Lm,!}`G!0UT/K7!0UTK79fw!}[2x!}[8N6!|aN!1S&,7YO3SN:O3QN3!|%6!vC%Fp+07!1Yl3!#87$7fwp!0K]%N!:To2N7p!0KK+!{o-x!{o,g!{oD6!{oB6!{oq!5/E%SN!4G%+5K!{o-!&kzPN!&kzFN:!#BF7f!{lJ!#B>=x!#B>|N5!#B>/!+P\A7!+P\97!+P\<7!+P\~+07!+P\97!+P\<7!+P\@w!#B>M!#wfUp!#BRH!#Lk$!#B>+Vp!#?[$!#B>;!+P\37^p!v=$!#B>0!$M1%!su%p+07!v0$Tp+07!vU$Rp!#BRDO@OOfv!#B>$!#7X,x!#7X>!60$,N!up$!vY%!0\117[O2SN>QN0!0\19N!2:a$!v~M!0[W/K7!0[WK7;fy!#7X1z!#B5j!1Y~%SN?!#4J+L!#4J,!$m3N!1Y&,7[O3SNA!#B5M`!sc-ZO3SNB!#926!vg$!{K$6!#923!zy$9!CKW$af0QN!3nUBN!:E,%a!#9D3z!#9D+i!#9DC!$m}AN!$m}qb!#]c2M!wu-!&sDPN!&sDFNAO3SND!#9D5h!#9DC!}G,y!}G?!1b_,NEp!#M\'!0a517\O2QN9!0a59N!223$!#5IL!0`[/K7!0`[K7<fzf!,DZ0{!#Av8!+y]M7!1\4,7\O3SNFO3QNA!{j7!uX$Ip+07!1be3!#7j$:fzp+01bf1QN!0q+2ND!sA&!{X2{!{X,j!{XD!+x{42!sF2!{Xpc!#Jg$GO2SNH!{^,N!{^-I!,DVONI!{^GF!#Ay7i!{[B!#Aq=|!#Aq}G!#Aq/!+JSA7!+JS97!+JS<7!+JS~+07!+JS97!+JS<7!+JS@{!#AqM!#vXUp!#B,H:p+07!+JS+!#\V$!+JS=7!+JS37bp!v=$!#Aq0!+JS$!su&p+07Yp!#A{&Wp!#B2&!#B,AO@OOfz!#Aq$NQ!0g;,!#7J7!D,i+p!vK+!0g;17^O2QN>!0g;9NH!sa%!vmL!0fa/K7!0faK7?f}f4!#7G/~!#Aeje!#<k2P!#43,!$uFN!1\$,7_O3SN!$uFN!1bn,7^O3SN!$uF6!x15!1fY,N!{Y,!1cE3!{/%=f}p+01ef4QN!7VOBN!$uc%e!0hp$!#9M,~!#9M+m!#9MC!$uc45!sF2!#9Mof!x:3Q!x:-N!,I:'6!#90,f0O4!#9[K!$utFNKO3SN!$ut6l!#9^B!{b%!0lP17@f~f5!{b/p+01@!#@-8!$rgNf!z1-`O3SNPO3QNK!z6H!1g`,NQp!#6n&!1dL3!~U%>!C@Z$ff5QN!&b+2NO!sA&!y|1!uY%!z#+n!z#D!$s/46!sF2!z#p!=t$$NR!z&/R!z&-S!z&+7!z&[S!z&GP!#@_7m!z#@!#@]<p+01A!#@`}R!#@`/!+C^A7!+C^97!+C^<7!+C^~+07!+C^97!+C^<7!+C^?!~#&!#@cK!#t[Up!#=0H>p+07!+Ca+!#Z{$!+Ca=7!+Ca37fp!v@$!#@c0!+Ca$!su&p+07]p!#@m&[p!#@|&!#@wAO@OOf~!#@c$!0sM3!uD$1Bf8!#5w2C!#>^ji!#9J2T!~F-!+u'N!5Ac,7cO3SNU!#>^M!1cC,7bO3SNV!#7NG!1g-,N!v{$!yT$!1cr3!y&%Ap!Cle&if8QNW!#>aBV!#>a$i!0ue$!#7c0C!#7c+q!#7cC!+vP49!sF2!#7coj!x@3U!x@-X!#7`':!#7`Z!&rnFNUO3SN!&rn6p!#7c@!{b/D!w0$f9!{b3D!#>[8!$x+N!1_R,7dO3SNZO3QNU!z3HS!z3-!~D$Qp+07?!z34Dp!#47%!s]$1jf9QN!3AV2NY!sA&!yy5D!yy,r!yyD!$w]4:!sF2!yyp!,o7$N\!y|/V!y|-]!y|+;!y|[]!y|GZ!#>^7q!yy>!#>\@E!#>\}\!#>\/!+;BA7!+;B97!+;B<7!+;B~+07!+;B97!+;B<7j!#>\BD!#>\M!#pyUp!#>pHBp+07!+;E+!#Wf$!+;E=7!+;E37jp!v@$!#>\0!+;E$!su&p+07ap!#>f&_p!#>u&!#>pAO@OOp+01CO7!1$K,!u8$1Ef;!#5q2F!#>Uj!,x+25!,x++!#6eM!,x%,7fO3SN^!#>RM!,x%,7eO3!#7BGU!#[:/!sm$!,x@3!xr%Ep!-AA&m!1&`67!>@++!#>fB^!#>f$m!1&'$!#7k0G!#7k+u!#7kB!wlVm!wl3!,w{,N!+y_4=!#8b/!+y_qn!tZ3!,hN,N`!#8_'>!#8_Z`!#8_E!yqK!,ht,7gO3O3SNa!#9?5t!#9?>!yj1Hp!}L'Gp+01n!1/:67W!yj;Na!s[&!yX5H!yX,v!#>EC`!xa4>!sF2!xap!,iJ$Nb!xd/!,iJ,Nc!xd+?!xd[c!xdn!,o?,7hO3!#>z7u!xa<!#>x@I!#>x}b!#>x/!+3PA7!+3P97!+3P<7!+3P~+07!+3P97!+3P<7n!#>xBH!#>xM!#n$Up!#?4HFp+07!+3S+!#U{$!+3S=7!+3S37np!v@$!#>x0!+3S$!su&p+07ep!#?&&cp!#?9&!#?4A!#>x&GO!/0Z0!u:%Hp!@|T%20!15T67Y!#;EJ!}3J80!}3-j!u|$+021!15T$!#5H0K!#5H+y!#;zt81!#:F2!,ZY,Nd!#6?3A!#6?/!/%3p8!,WN25!,WN,Ne!#6<'B!#6<Ze!#6<l8!,]@,7k!#;z$f!#6?5x!#6?<!#;5+f!13H$A!xk5L!xk,z!#;5Ce!wt4B!sF2!wtp3!#;5$g!ww/!,Pv,Nh!ww+C!ww[h!wwn!,U|,7l!#;59y!wt:!#;3@M!#;3}g!#;3/!+$;A8!+$;98!+$;<8!+$;~+07!+$;980!t`=2!#;3BL!#;3M!#hPUp!#;GH!#9-$!#;3+jp!yo$!#;3<!+$>382p!v@$!#;30!'?B$!su&p+07ip!#;=&gp!#;L&!#;GA!#;3&KO7!1@}b8!,J%,!u9&+024!1@}$!#4[0O!#4[+}!#:Hu!,HI%SNi!#3v+!,HL,Nj!#5U3E!#5U/j!#5Up6O4SNk!#:N0!,>n,Nl!#5U'F!#5UZl!#5Um!,Cq,7o!#5U9|!#5U;!1F7,!$2{7_!#Vg/!#BZ'!1F7780O2SN!$C],mO2SNn!1F:9Ni!sz%!}kL!1E`/K7!1E`7!#7u?Q!#7u|!yqJ!,57$No!#8J/!'rVA8!'rV98!'rV<8!'rV%SNp!#8My8!'rY98!'rY<86!#8MBP!#8MM!#bAUp!#8aHNp+07!'r\+7n!{@&!#8M:8!'r\386!v@%!#8M0!%Q2%!su%p+07mp!#8W&kp!#8f&!#8aAO@!/>;$i3[3ms!<d^$[!1EU-IzQK!E5e$1QIy!~^&!1EU&!0B$$!s1$K7!1EU6!sd$!1EU'IzQ1D!|`AR!|`~!|`I8O!,JF1!2[B$!|]>!0Ua986!zx=8!#B%j!}F%!{d9Q!{dN!#RvFp!{iXOp+07M!{d,o!{H%!{d=2!{d47!~f%!{d1!1,B$!su&p!#Uf&!{iQO!Ed&'!#:J8!,;%&SNqO2SNrp!v>/!1H1782O2SN!EML+7oO2SNtp!0pS2!1H#1No!#;W&!w+L!1GUB!0+M%!1GUM8!,Ex,80!#CD$7fFp+07nQ!1>I384O2SNu!1>I;!1GU686!w=%5SNvO3O!1?_,N!1<A-!v9&!1GU:86!1GUO!sU$!sS7O!sSF!1GUBNk!1GUO!tZ<Q!tZN!#J[$!s>8k!t'8R!t'F!1GU9!wn$!wp-!xn,7h!seDD!se4!ty-jO!1E877g!s>:f!uQ8T!w'OU!sSMp+07e!uW3p+07c!uC8i!si983O2SNwO1SNx!vH@W!vH-!1GXVNyf2p!'lJ%1`!1GX+Ny!z[$!1GX-7nQNy!1GX&!#7N$Pp!Aa\%28fGQNrQNq!t|-D!um3p+07[!z=-p+07\!s62]!s62^!s62bO!1GX8Nz!1GX$`!/:b%NqQ1!1GX47bO2SN!6I3$SN|!#L`%!1GX/5MO2SN}O!1<1,N}O!1<1%N!>iy/N!6SW:7dO2SN~!1<1\7eO2SO0!$4c&O1O!6i&$!tJ,O2!/Q]H7gO2SO3!sp+4O!/Qc]8!%#C,kO2SO5O!/<>0O6!/<>-O6!/Qf<8=!sq,!+C$$!1G^c7oO2SO7!1G^~QN!8,Q$6W!1G^/NqQNz!#WS-!$+d'!|f$SfI!$+d-f!#@N&!$+ab8!,=K&O!+uh+5!,=K+!$+dL8!,=H,84O3SO9O3SO:!sfL!,=K,83!$+gIc!#T~/ap+07OO7!#[7-f1!#[4'!#Ac$!#[7t!6KY%SO!{@-!,<9,O!+kB4K!t@/O!+kBp8<O!wD$=O2SO>!t`,!,2l,O?O3SO@!#[=%L!#[=YO?!#[=m!,7|,85O3SOAO3SOB!#[C4p!$Lt$!#iuQ!/p/~O=!#No/!$,o$OC!#Nr=9!#Nr9!CO9<8<!#XQ%OD!#XQz!+-|98!+-|<8!+-|,SOE!#On8U!#OnM!#gYFp!#P&WSp+07!=un+83!y~%!#On<!=un38;!vC%!#On0fO2!su,p!#jI%81p!#Xc&op!#P&DO@OOSO!-mo,!t%$!uy,!1A#786O2SOGQNwp!E@-&!1@v6O;O2SOHp!vXO!1@v/Iz!17q3O7i3\3HR5pB113\i3]5Henv!s5%]p+01S!xW'!#:`&Up+01TfJQO!3vq'dQN~!#?7'Ip!xX'!,C/$!#7V-!uh%!#3~+O2!$p^%!0%f-!s>$!#7v31!#6\$!#6|;1!#6|9!#5q42!#5qL2!#5q%SOJ!#5t$1!0#b-2!/XE,0Q!#572!uo-!#Ob0!s^&!uo52!uo-OJ!u_2L!tb2!#9]o=!#9]$KO2SO!-oD+5!,5c,OM!#mq'M!tX'3!vgM3O1QO!-oX'!vd03!vd0!#9jZ!,6A&SON!~Q+!wV,!#9C1!#95s!#`u&OK!#95/!$:@$!#92<!7tC98!9w\<8=!#7M+p!CFO$!#78K!#wuPp!#7BM!#7=$!#78+5p+087!#78=!Ca@38=!v-%!#780!=H>$!su&p+08!#D~$p!#7BN!#`$0!$L6%p!uv&!FN%,J!#75+8O2SO!+Nd+85O2SOPp!/eN3!%]g+QOL!#F4,!v_G!%8]&OOfUQIz!0vH4!%%X%!#3G$G!#3G0!#]K$3!1@a-!sA'5!#3J$D!#3c36!#PB$Q!#6W36!#GOX!+zZ&ORQO5!#3+'SO2SOT!#4i1P!t9/OS!#4ipAO4SOUO3SOVO2SO!&[=,!+wA,O!$db+Q!t['7!#4lL7O1QOX!#4l77!#4lg!+}S,8:!#4i-SOY!#4l~!#4l$7!#4l&V!#4l/l!#4lA>!#4l9!9u\<8A!#Fx&Z!#E>$[p!BFG$!#4rK!#tBPp!#5-MYp+07!CUv+89p+08;O2SO\!#4u;!CUy,SO]!#4x%A!v:%!#4x0!-$%$!s{&p+088p!#5&&6p!#59&!#54AO@SO^OOSO_!#n$>!6KJ,O!uh$!vG+!FTQ,!+i7+8<O2SO!&\?+89O2SObf1!#5E6!#5C&WO2SO!v|$!w3L!%G#&OOfYQIzfUQ34fQ!#m|01000i3^2e!/\q$^!#4r35!#DH75!#4oX?O4SOd!$/r0!,?z,O!$@$4!tV/QO!$@$>O!%&<+!#5S-!#3v@OT!#3f56!#3fg!,1V,89!#AQ11VQOQQOY!#3l1!}R'!z+/!yg?OaQOb!#:&07O!%gE$!y^5!yStf0!y@18!y@89!y@YC!$IY2nO2SOf!y@+g!y@4S!t@/Og!#;8p!+lG25!+lG,O!$F?+T!tR':!#;/L:O1QOhO2SOi!zJ6:!zJh!+r\,8=!zJ/!wu&Oi!vk2T!tl2!vkpE!#Lh$jO2SO!+G8+60O2SOl!vt+m!vt+U!t[';!vtM;O1QOmO!#>}6;!vqh!+k-,8>!vq,!#>v~1O1f!'%9&Oj!#>v-60!#>vAB!#>v9!9~3<8E!#Ld0!'aSM!#ZYLp!#?+R]p+07!B_l+!#L1$!B_l=8!B_l38E!v-%!#>j/60!#>j$!su%p+08<p!#>t&:p!#?'&!#>~A!$,f9O7!#k$,!v-+!032/!#>G'!2`9-8=O2SOn!#8,0;!#8,&J!#824!#>h&!+D<$!w$M!$B#&OOf]QIz!0KV3!#88'!|k+<!#7zXF!#6C16!+a}+!#7t3!Gu4&f=!t:YG!t:32!t:,!#4{oH!t733!#8h,o!#4r'X!uF'>!#4rL>O1QOo!#4r7>!#4rg!+ZR,8A!#4r,!wL+X!tY2!vXpI!#8U$pO2SOq!v^,!+Ik,Or!v^+Y!tX'?!v^M?O1QOr!v^8?!v^h!+JI,8B!v^'!#8P~1O1f?!#8P&p!#8P/4!#8PA!CA+98!:%r<8I!#8P0!'UkM!#[{V!#4bIap+07!2`[+!#Oa$!2`[=8!2`[38I!v-%!#8P04!#8P$!su%p+08@p!#8Z&>p!#8i&!#8dA!$?8A83!#|\-!v8,!BlT$!#8_$!#8M+D!#8Z-!2iE+!{#/p!#_/'!#8\2!#8Z&!7UQ$!w2M!$S]&OOfaQIzf]Q34fY!#8Z1!~z%Z!tY'@!#7HX!+PM265!#7HyL!t73!+8j,Os!#3h'\!uF'B!#3hLBO1QOs!#3h7B!#3hg!+9H,8E!#3h'!v;nM!#7'$tO2SO!-T]+6!+76,Ov!vA+]!uS'C!vAMCO1QOv!vA8C!vAh!+=H,8!%q@$3!#7%~1O1fC!#7%&t!#7%/8!#7%AJ!#7%9!1~t<8M!#7%0!'H~M!#^+V!#31Iep+07!2@j+!#Gx$G!#7%=H!#7%3M!v-%!#7%0!,z#$!su&p+08Dp!#73&Bp!#7B&!#7=A!#7%B!:,6/!v8,!Bd^$!#7-$!#6t+H!#7%-E!#7%2C!#7%&R!#7-:!#7+&!-Pj$!w5M!#oO&OOfeQIzfaQ34f]!#7+1!~`kO!#5u2!+&6+!~W+_!uj'E!~WMF!#8eX!'~v26!'~v,Ow!#3N7F!#3Ng!++E,8I!#3N%Do!xu$p+08Jp!#>4&8p!#;u&!wy,h!t5L!'zw,8JO3SO!&G:6FQOwO4QOxO3SOy!}9'1jp+02Qf`!uZ4Ox!2_H0!th%i!sU$QOx!{n6:O2SOz!$Gj$O{!z^%!uO%!%C>3!~f62Q!sj$Q2wO7SO|!$s@%!~l%!vL%!#?^$!sR%O4SO!+E6$21Q8uQO|QO}p!BT~'O4O4fEfPfL!2_l$!sh&QOxp+06!>lc$!2_l'8K!2_lO8!'l]&!2_l18L!2_lB5fO2SO~O!$Ja,O~O!2_l18;O2SP0!$IJ-P0!$Jn98=O2SP1!$Jn\8!BDE-SP!$Jh/P2!$JhH8@O2SP!$Jh&O!$Je^!,VS+6!'3G$!$Jb-P4!$Jb-P4!$Jb=V!sn,!B,11O!2_vh8HO2SP!CVD&SP6!{T%4!0i?DP5p+!+>0-Bp+07U!2_y~!2_y2!#4&HOy!~|$f`O;!CAM%!#@ZL!&2-&!#7EIQO4O3SP7!#A//<!#A/A!1[X98!1[X<8!1[X'p+01!'F_M!#`GVp!#=2Hip+07!1[G+!#PU$K!#A,=!1[D38Qp!v+$!#A,0!+6g$!su&p!xb'Gp+08Fp!#AF&!#AAA!#A,9P!Gja%P8O2SP!v&$!v4+!Bsh$!#A-$!#@t+L!#A%-I!#A%2G!#A%&V!#A-=!tM'jQ11QP7!#BJ&!w<L!#t`&OOfiQIz!G&}$a!#A4+g05>ip!vl'Op+08Np!/Y3%5g!u;$p!vi'!|H$If!vk$!vuVp!#UOIp!yl\1!yq%fap!#H+%!w]/!w0C!%%?-p!$H4%6>p!%GuH!%_~$fYp!&oI%6bf0fIf!sB$Ap!/}w&4p!0sq&cp!3N\'f>f:f1p$1GO6i3_5Hinv!A$H$_i3`5Hqse!?5E$`!s+$:!@}g&1!@~U>C!@~UBi3a3Hq!:+7$a!sSEb3Hq!$$c$b!A#}C!5Yh%!A6$$D!sU=!#Pg~1O1f2Q!$Qn%!$Pu$!xn$!$0xM!$>gwVp!$s|&!3gg+!{N%!3gg=8!3gg3!|Q%!3gg15g!#<z&!|T'!#QSU!$wnBf!$]:/!v8+!CLH$Mp+01!-L\+87O2SP:QNup!FhJ&Af|fx!&ZQ$!43N'O>!ss%!vlL!&Zv&OOfTQIz!2Yp4!CEf$3\!s+$!0uc$if0!ym$!#II%S!~g$!0=w6!#Fy9!/3c,82O!1kv&N|!u1-NO7!$@?+!-g_$!$@/&X!%'44O!v-$UQ!$S2JOGQNw!@eU$!$Rz0!$Ros!vT$^!#Nm%!yh+!te%!$R5$p!$|-/RQO9QO9p!vu'Tp+02;fJ!#Mo49!#Mo1!$Wt'2;!sj$!$S@2!#MO-!%%L52;!tf$!#MO$P;!#MO/!u-%O2SP<!sU,O4SP!'^@$1[Q8uQP;QP=p!CTh'O4O4f1f:f6!#MR%!sk%!uR%6X!#MR15!#MR-ON!#M&26!#M&CPO2SP>!#M&-P>!#M&&O!#Lu/O!#Lu2O3!$pX]!7v',P?O2SP@!#Lk/@!$pUI!-92,PA!#Lk_>QOf!#La2B!#La/B!#La=@QOl!#LWv!uO$C!#OC'p!|n$!#LTDCp!+&h&jp!'fL%7?!#LT~!#LT3!}iJ!}a$fJO;p!++d%7Vp+01UfKQOA!#49%cp+07Qf2!9k<'KO2Q!Gh{684!wT&4!EEm/PDfLO2Q4wQPDfLfLO3Q!Ghq$MO2!ED7$fMfMO3!ChN;!$f`<!,N\98!,N\<8>!#Lu-X!#>IM!$H4m!#751!#>N$!#>I+6p!$T,$!#>I;!,NK3!#G~$!,NK15i!#ei,8p!#GwX!#>I0P?p!uv/!3=K$!%Qf$QObQOGQ2Xp+01Cf~!3`k+!#L+/!#RsI!8&6-!vuM!'&~&OOfVQIz!2<U3Q3YQ!B7Z'59!B>2$Q5=!B>;&O3SP!0xe$>Q!s/\>!,:?$!s$/!$rG$?Q6[Q2D!@ds$PFg05@IQ2XO1SPGO3SPHdQPH!2rr+P:!2rr/@E!2rr%!A+;$SPIO2SPJO!2rr&!GAc1Pf0Q2D!1XT%FQ6Z!s8$!tO%5CO2SPK!tg$!GJ:<!EN>+88Q2mQ7bO1SP!:>@$PFO3SPMO2SPN!zH&6SPOQ!9Xd387QP!'2W$P!DLU01!GBK8P!sc0!uc&2!t>&P!t~7!tO,!xL$!sl$O!tQ2!sl%SPQ!so&R!wX&!sS&!u^+7Q!uV%SPS!sP&TQPR!GB]'PMQ1!GB]&!GBS-Q!sh,9Q!v@0!Atd%!GB?,PNO2QPP!GB?3OQPQ!ww%!GB:$O!t^%!%4q'On!%8';!%=p7!}_$mO5SPV!$/i$!%5z&OGO1SPWQ!%630!%=s<?!%=sP?O!%=sM!sS2!%=sBOd!%=sP!tZ;Q!tZHOPO1SPX!s7,NuO1SPY!su4R!suF!%=e9!wc$!we-!%:I,!#A9%Z!sh@D!sh4EQNw!ui/NmO1SP!GHs,Nt!v06T!v]OU!sSMp+07n!u~3p!%Ag$!u$-s!s_/Oa!vUBW!uk-!%=3VP\Q7bQ2Y!v]$Qf8Q3!@PV3YO2SP]O2SP^Q1!GA5'Q70Q!sc$O2QP]!G@\%7!1`<$SP_Q!GA'%DQ73Q2YO1SP`!GA%+PS!#3{%DQPQQPS!GA%&!#EJ0QP:O2!#61&5D!#6@,6!2bE%P:!3&$+PIO3SPaO3SPbQ79!sB$8!s<$!3&$$6XQ!G@H$OQPb!ue$KO5SP!&Tk$FQPTO2SPd!G@H+PcQPd!G@H/!#AUL!$Jgc!#A_;!#AZ$!#AU+8p!#vl$!#AU;!46p3!#b_$!46p15k!#wJ+!#bb$!#bXUO@!#F-O=!#F-9!E>J<8@!#F--ZOQ!#Bh&Ap!w1/!sR$!#Yv%!#3J+;O2SPeQOO!#Bu%!#Yt2!z;&ORO2SP!wn$!wiL!'5o&OOfXQIzfTQ34fP!#BI&!3&v9!3Cr7!3DA-!s+$!ENU%Pg!2mZ@O1SPh!2pa%Ph!#AJ$iQ7DQAA!2pd%!@eu-!st$2O3Q;5QPIO4SPj!:&WGEcQ5_!1sV$!EW{67!9w@'P!CMf-7iO2SPl!1u4:7!9vY'PmQ5l!sG6!9u%&!1w?6!3;='O!9$r,!sb-!9M2'PnO4Q<G!tT<!9P['Po!3;i+O!9&^B!G@4&!tR%Pe!tR8!:&|'P!2=6-7h!1x@<7!:%_'PqQ5iQ!GsP$!t4'A!1xC@Pf!1xC1XO2SP!Gww57!9dt'Ps!3?X-!sO5!9h['Pt!3?s-O4!I1f+!2w;3F!zU&u!z`,vO2SPw!|,$QP!2u?-Px!2u?/P!yH$!%fO%!2u?+zO2QPy!2u?2Pi!2u?@!{B$O4O2SP!3&:%!2u?$!s^$PzO3dQ!GF\0P!#9S%OOQPaO3!#8y$!#Fn%!@iy3!y3=!s+$E~!90q&Q7SQP!@=b-7jO2SP!CVe;7!9kR'P|Q5vQPs!{e8!2w1&ObO2Q!yv$!1}e'Pq!1}e-!2#x9!Ch~&OaO2Q!}m$!}`+Pm!2$`+!sL'`!z9AO!zv'QPrQ!}$$!32J'Po!32J+O4O4SP}fY!2x|&zQ7WO3fU!GF2,!#aW$!2rl%PxO2SP~f0Q7YQP~!@ga'FQPM!#L,'PMQPM!3/V&!s5&Q1FeO3g05A\!#=XP!$yL~!$yL&O\QO]QO^!#;|9OZ!#;-$[OQQ!vK$Pw!v@$QPUQP!$^?'f0Q2sQ1?QPGQ1!8$y&!u^M!$d'm!uc2!#@=$!#@8+:p!$yQ$!#@8;!,d@3!#{{$!,d@15!,d@$!su&p!#{tX!#@8Q!,i&98!,i&<8B!#@8-\OQQ!2Q1CP!ERL-7k!#8k=!#8-'5c!|s$!2Q8E8!$Al$!~?$!2Q8'Pm!2Q#MOnO2!#4o$!#4b'P|!2PTD7!-ik+O!3$Oq8!;rT+!#3{,p!2Pv-Pq!2Pe3PwfVQ34Q6ZfR!#WQ+:!#WQ%!AWz$!#rX'!zM%R!Fl@5!#QS,?!#R:=!#W57A!zB%5SQ0!#W51O!#UV3!#W2<A!#W2PA!#W2NA!#W2QU!#W2PA!#W2N!tZ4P!wM,!#ZY+!#W#@A!#W#G!wU$!wW,!%j5AD!sV3!#Xm+G!#Tt-!#W\+!#V`@A!#V`N!sS1P!:uB-@p!#Vf$!sB'!#ZB2p!$C1$!#VVC!uT,!GRR`!GJ728:!GJ7-`Q24f!uI$;f1f<O5Q!GR#08!B<`'!s3$Q!GPy=!#9S$!sQ'<!GPy/Q1eQQ1Q!GPt$U!~V,=!#ck&Q2Q2Yf9Q7iQ!GPX$!%GA$f3!#Xm%P`f>QP!47V&P`!GOj2UQQ2Q7l!#X9$Q!ux%7mQ24fV!w7$f4!#Y^&Yf?QP^QP_!GNj0fV!td,>!#dg&Q!&?N$8>Q7p!sh'O3!GN]5!s@'!w=>@!GNN/Q7q!y^$Q4lQ@EO3SQ4eQQ4Q!GND08B!tX$SQ5O2SQ6!sA2@EO2SQ7O2!FKLIQ5QQ7!Bkhd!#>U$!HV?$!uP$BO2SQ8QPLQ@E!GHDRbQ@E!&2`%@EO2O<SQ9OB!G9}%!yr-!t2$:!yu,B!FL#$Q;!Bnu$Q!z:$VQ!sI1!FL#-Q=Q86QQ:QQ<!sL287O2SQ>!Bpx%9!sJ$:!FL#%Q:O2!FL#%!s=$!FL#EQ;QQ>!w+mQ8!FKu;5O4QQ=!$'H/aO2SQ!Bn0/Q?!$QL36O2SQ!$&A/Q@!$QL:8O2SQA!$QL]!,Vn+O2SQ!Bo%/Q!Bo%7QP9O2SQC!$'E]!/8$+6!Cz11O1SQD!$'O-QD!$'O=Q!sn,A!sn5E!22WK!9IJT!GJ~_!#w;%QF!2?j&!A`AE!GJq0!#3`$G!uR-!A`5&8Qp!&pA$!sg$!9I]rB!GJU%Q6Q!GJU%DQ!GJU08D!#5h%H!GJUE8C!sS&IQ2mQ2DO1SQJO2SQK!#3<%L!sT2!un%!@E+%QN!~q%!~LAKQQN!F^GbQIQQM!#39e!}#$C!#7?+CO2SQO!#7?%Q9OBQQJQ2l!GJURDQ2!G<%&!v7%P!B{?-!GJR/QI!|h,MO2SQQ!#::JI!wK+!sK-@EO1SQR!C#>f!v;'!v-%QR!v-$!B}J%QQ!#9e2DO2SQS!y4%!z4%!#9e$T!yO&U!#9e%!sI0!#9e/VQ86QQSQQU!sL2!#9e$W!#9e+SQQS!#9e&S!#9e+SQQS!#9eFTQQW!v=fD!tl%!yR+DO!GJR@QV!#9o/cO2SQX!#9o/X!#9o&Q!GJ%/QA!$>92z!#9UE!#8^%!sj'C!$=i@P1!$cIZ!#7|%!t6'E!#8l=!,GU+6!D$P1O!Aq`~!GJ[PQF!2Ud&lO2!Bmz1!#8fG!GJ?&QG!v7%2q!#8d6Sp+07X!#8d~!s+$\O4QQL!GJC&PGO2g05C;Q2X!GJ-,!#8<%!sI$Q3O2SQYO1SQ!GLL&SQ[eQQ[!#5#%QHO!GJ&,QH!}]+!#<3$O1Q8mQ8nQ!GIm&8F!#9I%\QQZ!s6%!GID'@EO!GID&!~i$!GI<7Q]f3f2Q!GI7'Q\!t#+!#9t$^!%sM%!&Ri$dQ!t8$O2SQ_!sO+4!x:$SQ`Q!GHy+!s3$Q!GHt'Q\!{-&dQQ^!#7]%a!sg+1dQ@!#@M&SQbQ!GHl32l!#<A%Q!tN$^f1O6Q!GHd$QbQQaQ93!u&'Q2lO3O4O6Q!GH@$!FvP$8F!s_$_QQ]O4eO7Q96Q!vR-Q]!GH6>8;O!&>P/83!#V~,p+084!s625!s626!s62!t1$!GH6?!GH'0O{!GH';8I!xo&c!w]&d!#7p$!sI1!xy$!z1-e!#7kAd!sc/QRO2SQ!G^{/QZO1SQg!#;OcQQcQQf!#8}eI!ty%!#8}'IO2!#<F,QQZQQ!G\o%Q!u,$!{S&ZQQgO3eSQh!GGb4Qe!Fw#18J!w1&iO2SQj!sA2!$;N%Qk!#?HJi!sa+!#?8iJ!st%!uz+J!uz0!FyM%Qk!#?B2KO2SQl!yG%!s6$!#?B%m!yB&n!#?B%!sI04!}x$o!#?E'pQ86QQlQQn!sO2!#?E$q!#?E+lQQl!#?E&l!#?E+lQQl!#?EFmQQq!vJfK!tl%!vJ+!u{$r!GGb?QpQ9HQ!#7c$!#Xd&!}%%t!#?a/kO2SQu!#?a/u!#?a&P3!$U`/3!#RE:BO2SQv!#RE]!2]E/Q!;Fh/Q!;FhI8!+i`,QxO2SQy!t_8Bp+08W!CA,08WO!CA,28Y!CA,\8!1Sz+6!Cum1O1SQz!#AZ/z!#AZ=\!sn,!Ck?3SQ{!#:7%|O2SQ}!tv0!CA$08!2uX+6!2uX4Q!2`0%!C@s'Q{Q!C@s-!t6&O2QQ|O!C9t/!s@$Q!C@d&Q}Q1bQQ|!sT'!C@d38!/Hg+6!;Wa4R!#;}$SR1eQR1!C@g$8`!wn%!C@T,8aQ!C@T08a!C@T/!s5&SR2O!C@T1!s@$Q!C@E0R!s^$bQR2!C@E28b!sn&3eQR3!C@E=8P!zz-!zw%!C@EB8Q!{U/R4Q!C>6-R4!zu&Q1|!s3'SR5!w@1!s>$!C>61R5!uB&!E5j&!C@B@8RO2SR6!u11SR7eQR7!C@E-8S!uM9p+08TO2SR8!u518!u5/!s3%SR9!u528!u569O2SR:!u8$9!u86p+08UO2SR!E7U$SR<eQR<f0Q3NQ?ZQ9`Q!C@3,?\Q9bQ!C?s,?^Q9cQ?_!9~h+!s%5!2gx1=>!s/&9dQJxO!C??T!;Q7+!s6%?af7!2{{0!Fx%97!2|r$!GKrO!C:0W!GIX&2cO1O2SR=!IgD2R!FwYD!2y4[R!Izu&!B'`:9O6O!2zgC!tpE!@q5f!GN'CQ!GLHD!2|a,!GJ#&!2k]h!s+$!HR?$f!{C<!}p$f6!C1O2!&#6%!ETq&!sM&8!sM2JzQK0Q1Wf:!@o,$!%Q7$!%E&&f7!GK+$!#uB$f6!2{q&W!~w$Cf;O2f!G=[%Bu!sL%!s`&Q1df9!%/k$R?!EV2$!G>+&df:!#Om$R?O!#<t1!s+P!C0vN!:0f'9!BGN$!s0$p+08L!2mOQ!C/\$8n!#4h+`O2SR@p!2LW&Ap!0yX%!$L@$Yp!$4:&o!ECO=!I{u$=!#U3,!#U?$!C/DI!w:,!te,VO2SR!I|O%RB!GLZ&8d!wK'!s3$!#Gd$RCQRBO2O2epB213!C,U$1!s+$!B3a$3!s+$4!s+$!C/J}p!3#+'!Bv{&!s+$!G6l09wp+08IQ4lQP8!GLN$RDeQRDQ9yQ24fbQQiQQ3Q2!GM$/8!-'t&SRE!GLD$QPQ9{QQj!#:E&d!s^$ZO2SR!Gj~$SRG!#T`%JQQiQR!#TJ$SRHO2SRI!GL2&RGQRHQ:1QQjQ!s<%O3f1fJQ:!w5$JQ4lQREQ4C!#Ug$f!GL$3fbQ3<QQi!#|C%QRE!GK}58K!#OW$RJ!tq&K!#Sb4K!#Sb2RL!#L0@RK!sc/QRO2SRMQ!#SRfRJQRM!#M2lQr!#SH4!#S-27O4QRL!#S-2L!vU&NO2!s>2!#S'%RO!#S'IRN!sa+!#S'iL!st%!#O_'L!#S'29O4QRO!#S'2MO2SRP!}z,M!#S'$RQ!xc&RO2Q1VQ!sI1!#kG-RSQ86QRPQRR!sL287O2SRT!#S$'RPQRP!#S$%R!BpT$!s1%QRP!#S$ERQQRT!vGfM!tl%!vG+MO!GK/@RSQQsQ!#Rj1mO2SRU!#Rj-RU!#kM'v!#QL/v!#Rj:DO!5<yF!#QS%!st'y!#RBI!3FP]Q!30W/Q!30W2!#N=%!#k;C:LQ!GG`+8]O!C/{}!s+$!GGl;!~V&!uH%QoQQ!&7[$4^O2SRVeQRVeQ!GGg68KQQo!%#v&R!sp%!GGg$Q:RQ!s7/SRXeQRXQ!GG]68L!~H+!%$n-RYfdfdQRNQQ3!sD%Q]f5fGQ:VQRY!sV'!#84-!GGR%RYfdQ6ZfdQ3<QRN!#86%O3Q:WQ24fefe!$5v+M!$7\&RZQQ3fG!GG&&feQ6ZfeQ!s=$!sc$6Zff!s^,N!$6V-Q1F!$fVR!%HT|!$du$m!$MD+Op!#S+%!$MD:RO!$MD2!x#$!7c616B!#@^$!su%p!%KR%!#32$!%KM2p!%KK:!$MDQ!,Y$98!,Y$<8W!$MD,21O!4t87!$JY65!:u/$!FWW&!E27,!$ME+87!$Y?&R[!$Mx,8@O2SR\!$KS7p!#mY%!s\%]!F3#,!sG-3O!$bt<!IU8&!$BP+!<3$$!sl55!t5+^!Dr7?8!3\R&SR_Q!F|-+\QE!3wy%R`!$O,>!IQd38R!t_:6!t6+!B`=-8?O2SR!4~L;8!;do'RcQ:x!IR`/!#7k5AO!$Oz{W!$Oz5!t}54!t}+d!E&]?8!3^x&SRe!5+M,\Q5g!s=&f!$Pi&SRgfoQPwfkQ!+zl-!$lk?!4^d=!4p{328O1SRh!$l_,R!;Ux3!s$3SR!;V0&R!;V0$Rk!C5M/!4p^-R!;V00!C5M-RhO1SRl!sD';6QRlQ!C56$!s<%SRmO4SRn!$m[%!v$$!C-7-2XQ2XO3SR!+dR%!$gT2;>O1SRp!u,,qO2SRr!sS4GQ!$gt,RsO2SRt!B{l1Ru!wG2!4qD1RkO2SRvO!$h%0PwO2QRv!$h%2R!;VkA!uh$O4O2SRwO!$h%,!s^$RwO3d!C5QP!yu,!$pt,\O4Q;HQR!EAd-8AO2SR!Fh2;8!;q<'RyQ:nQRd!#4S6!GHp'!~r+!+fC$!~W$!E#k'Rc!$pD,\QE!I\_%R!$g}?!G1H38S!#G{${QR[O4Q!#6v'R]Q:k!I0h/!#35+Qv!#3'zX!#3'5!#6~$!E3|&R_!$ou,\Q6L!#89'O4O4fpf0flQ!+{n1!$%#$U!{`356O3SR|!%$@&w!C6t+RmO3!C75'Pw!G=@6RuQ;MQRoQPvQRqQRs!C6n%R!HAi%QRqO2!s1's!G=8%R!}4$!C6s'Rof0O3SR}!s3$}!$gIR!%bm}3p+08!<_X+8!#>e$!#A'=!<_X38[p+08!7k316!0^{$!su&p+08Rp!#A5&Pp!%ek-!#A?=!#A'Q!,WK98!,WK<8[!#A'-5!$gI@!zT&f!FuT';QQR]!~p/DO2SR!BvN3R!;h|%S0Q;I!}2$!#@;5JQR{QR_!Dq9?8!<%3'S1!#=x+!~^;<!#?U3V!~^$S2QR!GWS-8CO2SS3!tC<!;|]'S4Q:z!GH%0Q!;MVs8[!~v7e!#Bv-RyQ;UQ!#BJ&O4fsQ!C6r&RrQ!#:+2foQ34f4!$gw-i3c2K3pB113c!C6l'Ro!G4v$S5!Bn/;;d!Gr;$SS6!C636SS7!sO+!#Z+$O2SS8!s}&9!C,5&!sA%f1O3SS:!#tz&!sT$3SS;Q5JQ5K!#M'S!#J\Ap!#3:\7p+08!<7D+!#LP$!D~u=8!<7A38_p+08\!~~2!&+,$!su&p+08Vp!#30&Tp!#3?&!#3:A!~~R!,H398!,H3<8_!~~/9!#M'CR`!Faq'<HQS0!|u/HO2SS!CUz3S!CXw%S=Q:dQR]!~{7!~$5WO2SS>O2QS1!DpB7R!;3p%S?!}i,O4SS@!#319!#>i3!+Cr$S4!u7/GO2SSA!t93!sE+!<+W'SBQ;IQ6!4vE$SC!#?92!#KH'IO2SS!GTA+SSE!vv7!#3Q]!;nY3SFQPrQRy!#6d7R\!sK&G!#6Z&SS!5P1%fwQRrfsQ34f8!#Js+U!I{r$!#9%+!v}/SCQ!uF2SFQ5|!tK+!t%-!#H04!#HU+O2SSI!tH2O7Q!I~^&!#Ga%RrO!I~Y&6?Q6E!;ajSRz!El`&Q<=QS!4|_-!wm%J!vL4!BE5%SKQ;H!uL$!zv6L!ym3XO2SSL!yp'!Dzo'SBQ:n!GMI'SSM!ze:!FaK28!3&F$!|v$!|i+S=Q;WQ7U!sq%N!z=<J!$-}-SO!v:7!z:^!;a=2SSPQ6T!}f%!E2^'S?!#HH&SSQ!x~&xQSIftQ34f9!#FV3!I}Q7S>Q!I|q,!%Y+19f0!IsS19!%Y+%!Ibt-!IXa$2SSRO!%Y9@9!#`V+X!IqD,5AO1SSSO3SSTO2SSU!%Y9'SV!%Y95W!Ic_&!sD&?QSSQ1!Iux69!s^0X!H;z&SW!uK3QSWf!Iux9!t\+!IusG9QSWQ!uA%X!st@!%Z<,8!uT3!tt&Y!so&!5P;&!sS&!va+W!H,4&S[!sP&\QSZ!%Z<'ST!%Z<8:!sh,Y!sh+]!sh$!%Z<3SUO2QSX!%Z<38QSY!vb%!%Z<$8!t^$fG!IDR18\O2SS^O1SS_Q2@QSYf!<7P$!%Pl/S_O2SS`!u\&!%Pi'!st$O2QS`O3eQ!Ijb,Q73QS_O!Ij],S[!sc&DQSYQS[!%PZ&SRQ75!z^%!%Pg3S>O!Ij@0!yn'!%Pg&S>Q77O3SSaQ79QS>Q!Ij$1!%PY%8QSa!uR$RO5SS!;_;$FQS!up$c!%PY+SbQSc!%PYX!#f_Gp!#C%W!w~$!7~++8Xp!#=S$!#B|;!7~+38`p+08!7~+16!7~+$!su&p!#C-&!#C%P!#B|Q]!#B|9!<%\<8`!#B|-:!#B|'!#96-SNQ!#8&1SPQ5|!#7/'!#6v&SSd!#6y6!%O^K!%OX0!sD,GQ!5SU+SS!5A\AO1SS!5S_&S!5S_$SgQ7DQ!IiP'!%Oh-S!5S_&Ih!Ihx$Sh!#?u%!uB$;@!uB$QST!%Hs,Si!#_p/SgO2SSj!#_p1SIO2QSj!#_p2S!5R6A!tM$O4O2SSk!#_p-!s^$Sk!%Hs49!}_'L!IhQ'SR!#5M%!%HsR!#=H'E!Ey/$!F0Z&Q<YQS!5nj-8JO!%=+;8E!#Q'&<B!y8$!#@b5!BtX28Y!#8;$l!#?m$!E=#'S=Q:t!Gi6A!G't'S^O2!#BU$!#BH'SKQ;[!GGw%!#@R;KO2SSm!#`1za!#T925|!#C?%!<9'&SBQ:qQ5!F42%O4fy!xA'!C1B$fu!%J+:SiO2SSn!%J+$SnO1O;fL!$+l/XO!$7e,X!%2h/SoeQSo!%2h%:QS]Q2G!#?k%pfK!%2^+:!wf$fI!#:t2^!#;z$qQ73QSpO1fJ!#:s5!C\c$!I[{'Sq!||$!%37/!tI$7l!sj$SSr!%37,;p+08ZfJ!tH3_!tH%sQ!tw$!tC5s!tC$!I[J2f;!#>1+Z!#BV&S!0Bp$8ZQ7p!t7%Sp!%3^5K!s@+!%3^=\!%3^6]!I[%'SteQSt!%3^2^!HX%$SuO2SSv!sA3UO2SSw!%3^KSuQSw!$0Pe^!tM%!$0P'^O2SSx!IFt,!%2u4!sI$y!z&,^!$3m$Sz!$3m$S{O2Q1VQ!sI1!$3m-S|Q86QSyQS{!sL287O2SS}!$3m'SyQSy!$3m%S!%Xj$!s1%QSy!$3mESzQS}!vCmSx!%2u?S|!$3]-6=O2SS!&]C/S!&]C'R6!$2g-R6!$2g$R:!$3C>!$2|1R!DSZ$ST0!vr$T!Fcu/T1!$3aI!;U0-ST!&6}^!'>4,!;U04T3!$45-T3!$^<=!;U,+6!;U,3ST4!$4^H8LQ!IT:%8mp!$%-$pB!%0J}SvQ!ISy98!IlB$ST5!%0JF_!sS&6Q8RO2ST7!|a%T8!sL3UO2ST9!I>2$T!E,J%!{q@T7QT:!$CCbT6QT9!|^f_!u<%!#3{'_O2ST;!ISq4!IS,;T6!yc,!{k$<!#65IT6!vb+!Hg;h!uB'!u5%!IRu0T!#693`O2ST=Q!#5H'`!#69$T!%A?$ST?!#69$!sI1!#69-T@Q86QT=QT?!sL287O2STA!#69'T=QT=!#69%T=!#69'!s=$!#69ET>QTA!v=f`!tl%!xY+`!%/IAT@!#6C/?O2ST!Hft/T!Hft'R!Cg#/R!Cg#2R!%AxFT!&ky/T2!#65IY!#65/!%AmRT!&kP/T!&kP>!0^x+6_!#5d2!#5aIgQ!IP]%8op!$2e$!#5a|!s+$\O4QT8!%,G&SSO2Q8k!#W;&!zp$QT6!%,E+Sr!#8%$D!$QS&TEeQT!%Kg&T5!%,B-T5!#6T+U!%,B8b!#6A%FQTD!s6%!IO&$!%+l+TF!sQ,UO2STG!%+l1!sb$O2ST!%-X&b!IN}&TI!%+l,!s3$!%+l+TFQ!INb&TG!#7@%J!sg,}O2STK!%+d+9!tW$TG!%+T,TKQTJ!%+T%b!IN5/!%+T/b!s_$H!IMi&Q96Q!ud0O4!$X>%D!tL&c!v1&LQSrQ5ZQT0fK!H}T$Q9{!zD'LO2STM!$XA+TL!u{&!%Bp$STO!tM&c!sA$N!H}M$TPO2ST!Ez0$9{QTOQTPQ:1QTMQ!s<%O3fJfH!$XA%cQ4lQT0!H}C+I!$XA3DQ3<QTL!#H~%!ty$O4!$H[8dQRC!$HQ&TRf|fE!uf&d!uf&SQSr!s6%8tf1!$H^$TR!s8%!Hi2'H!$H^,TRf|Q6ZfE!tS$S!tS&!$H^'}f!EIz+8e!#b%&TTQSr!$H^,}Q6ZfFQ!s=$!$H^&G!s^,f!#KV-Q1FQ:Zp+08gp+08ip!#x'&Wp!#^#&!#^E+!4$q5!&\U9!3s5,8iO3STUp!D<U%1@f0fdp!&hN'f2f1f!%R,/6EO2STV!#6q/VO!%R,2!{D$W!#6:/W!$Rz:\O2STX!#73E!#6l:]O2STY!#6o,Z!tG0Z!#7[I_!$SM\!#79,93!#79+!CxR4T[!#8%/[!#8%<95!sn,!CxUX!&VzCgO2ST!GzT+p+08S!&VzDT\p!%u&&_p!%uH%84!&Vz~!&Vz'!Hfw%!{sI!{;&f0O;!G7u$9!&UQPm!#dn9n!#dn;90!#dn,8!7{316[O2ST]p+08hp+08j!u?+fp+08ep+08!#74$p+08bp+08!vx$`p!#Ds&!$YR$p+08\p!uv'[p!#gw&!v$$Xp!#h%Xp!$8@32!vi$H!&bD$FQIzp!C$E&Ap+02!5A6+8kO!&yu,hO2!G7I$!;xd$1p!'2Q&ip!FzJ&ap!G_L$!#^~S90!&Tb,!uM$!G:t$!&:8,p!G:/&Ep+07Af0f4!G:2$9!#OR$Q!wG%n!H<9$!wOd2Jf1!ue%82!&e|&1!t&&mO!=|R&2h!G:+,Q2hO2O3f=OHfx!#6V/FO2ST^!#6V/^!#6V3!y[$_!#55/_!#551T!Kh-$ST`O2STa!#6OV^O2STb!#6O,c!t@0!By?AR@!#6Ef!2YK+6d!#6E4d!#6E/d!#6E=6!sn,f!#6EX!G<Md8h!zr,!&+K$ap!&+_%85!G<SI!#6Dlui3d5Hinv!$v-$di3e2m!s2%ei3f2W!sg$3fi3g2MU!s2$gi3h2FR!s2$hi3i3dSC!s3$ii3j9diet_hul!D~o$ji3k3dHd!s3$ki3l3d!E#1%li3m3dHa!s3$mi3n3zhT!s3$ni3o4zhS!$y0$oi3p4zhL!$y8$pi3q2CH!s2$qi3r4Hmi!'$H$ri3s2HB!s2$sOBi3t3sfE!s5$tO!s=%t!s+$!$yQ,!s2,013cQ!$?R'6<O3STe!$?R;S6!D-[6STf!sF'8!si&g!D-#%S:Q2gQS;O1STh!DE7+!#{'L!$>|w!#z~$p+08!-Yj+!#8z$!-Yj=8!-Yj3!#5Y$!-Yj16!-Yj$!su&p!#9vX!#{'Q!-^T98!-^T<8^!#{'-8!$K%F!#rX'F!Fcb%!Gpi&<v!#qv$!$<t'SBQ:sQRc!#u@7DQS2!$9f$=!$:@'GQ:bQ5a!#u'?FQSl!#|N$!#vV'F!#tJ'S?Q:e!H^a0P6!#ths^!$I{6]O4Q!H7H'S0Q:hQ5!$a1'fvQRtfrQ34f7!$Ib-!#;9/4O2STi!#;9/i!#;9&SD!#9j-SD!#9j1Sm!#JO]L!#Z=/j!#:{/j!#JLIN!#JLA!%J1$!%EA%T=!%J#2b!%J#]c!#:q+S!#;a4!=wS/T!=wS=8!/Z]+!$5x$!sn1l!%G`$TmO2STn!tv0!%J#1d!sn,T!#<Q7!%I|+TlQ!%I|-!t3&O2QTm!%CS0!s@$!%I|'TnQ1bQTm!%I|<f!tR,V!tR8SToeQTo!%Iy%i!%Iy4jQ!%Iy1j!%Iy0!s5%STp!%Iy3j!%Iy4T!JGe%Tp!%Iy3k!sn&qeQTqQ9QQ!#aV%!%IW;TW!zk-rQ!%G>-T!E8A$!tr$!s3'STs!vi2r!%G>4Ts!tn&s!sg'!%IM7T_!{J1STteQTt!u+$X!u+2TY!ti1Y!t$'T`!t^2Y!t^/Ta!tV$`!tV1Tb!t>&ueQTu!%H^Y!H[LB!%Fsnj!EY}:!%E]92O6!%B~AfSTvp-0QS;!%Ai'f1!}=+!sF$wf0Q4^fQ!#f1/!%=[T4^!%<l~!%<lO!DJq'!#C9;n01126!F2w$01f0!+y,$!sJ&6OBi3u2m!sj%u!s+$f!s+$gi3v3zh!tW$3v!s+$hi3w3zh!t2%wi3x3zhS!s3$xi3y4zhL!t%%y!s+$i!s+$j!s+$k!s+$!#FS$m!s+$ni3z4zhS!va%zi3{4zhL!s4%{!s+$q!s+$r!s+$si3|3zh!#Ey$|!tA'}3zh!vM$3}QPF!y8$<!s5$!#FK'i3~3Eb!s|%~!$Dp$!uU'!t+-_p!2/'%!Gs9Z!#B^M!1uD98!1uD<8!1uD,p+01T!&S_M!'FarUp!'3q'p+07PQ2wQP<!#G,;!1u%3!&lD%!#G,05!/gE$!'57+!'q&V!+^M1Ip!uj/!'/7%p+01GQOPQNsp!'/92!8]4'O8!'8c&!v6J!/2_&OOfRQIzfNQ!F~}1!'F50!+t0$!Gd{'O01f<f3O2i403FR5pB2140i416Hhead!s6%1QK7!$Lp+p+01NfA!'NH$3\i424Hkp5pB0142!'OZC434Hfr!sT%3!EPZF3]!'QQBi444Hfc!sz%4!tPE54E!,Lx%45!t&E62m!sR%6!t$712T!sR-73!tU'7!sSE82F!sR%8!sRE92w!w5$49!sRE:2w!s~%:!sRE;2w4!sR$;!sRE<2w!|[$4<!sRE=2e7!sR$=!sRE>2e!uR%>!sRE?2e!uR%?!sRE@2e!uR%@!sREA2e!uR%A!sREB2e2!sR$B!sREC2e1!sR$C!sRCpB013^!sxED2w!tL%D!sREE2w!tL%E!sREF2w!s2$4F!sR=i4G5Hpost!sO$G!u%$[i4H3s!C;A$4H!s9$>O:i4I3Hk!wE%Ii4J4Hfr!s4%J!t,+0!t,,0!s#$!tY'K5Henv!sU%K!sU'1!sU4O!Lz32!6[V~!6[VL!#<f76JQI]O5STx!'|%%!6n2'!6[s~!6[s_JKO4O3Q!6SX2!6Rl<O9STyp+05fQJOQJ<O7STzeQTz!H40%6J!H40$T{!H40+T{!Dfj$!FOk,6!GVB&!#KG%!sA/J!G-$&!$xu&!sV+2!#`|%!sY$=U!t=,p!=Db$!#B:33qQ<aQT{!w'KTxO7QTy!6[f4!ud+!Gzx7!72h$I!:kb$!sR-O4!#DR&!s-3i4L4Hmi4pB214Li4M5Hi!{t$214Mi4N3FR!s3%Ni4O!#=<$!s6%OQF~!#=<+f}!s2$!#=B&i4P3H!8#d$4Pi4Q4Hkp!|p%Q!}GC!}m21!sL>!}d,!sL:i4R4Hfc!tH%R!szCi4S4E!8,5%4S!t&ET2m!sR%T!#5FDU3!tU'U!sSEV2F!sR%V!sREW2v!#:m$W!sREX2v!#:m$X!sREY2!#5i%Y!sREZ2v!#:m$Z!sRE[2d!#=A$[!sRE\2d!uR%\!sRE]2d!uR%]!sRE^2d!uR%!#;GE_2d!uR%_!sRE`2d!#:7$`!sREa2d!#;s$a!sRCpB013!wxFb2v!tL%b!sREc2v!tL%c!sREd2v!s2$4d!sRA!#=8%WO6i4e3Hk!vU%ei4f4Hfr!s4%f!si+!#<};g5Hen!yf&g!sU'!#<}5!#4~;h4Hmi3pB214hi4i5Hi!su$214ii4j3FR!s3%ji4k!#4~$!s6%kQB|!#4~=l3H!>{K$4li4m4Hkp!tq%m!uHC!un21!sL>!ue,!sL:i4n4Hfc!tH%n!szCi4o4E!?$a%4o!t&Ep2m!sR%p!y'Eq3!tU'q!sSEr2F!sR%r!sREs2u!~R%s!sREt2u!~R%t!sREu2u!~R%u!sREv2u!t~%v!sREw2b!#4~$w!sREx2b!uR%x!sREy2b!uR%y!sREz2b!uR%z!sRE{2b!uR%{!sRCpB013T!sLHU!sLHS!tlE|2u!#4r$|!sRE}2u!#4r$}!sRE~2u!s2$4~!sRA!#4r%RO6i503Hk!t[$50i514Hfr!s4%1!si+!#4r:525Hen!#74$5!#WJ'!#4rC!E/MA!#c`9!sJ%6OBi534Hp!F&A$53i544Hb!s4&4i553HMb!s3$5i563HM!s@%!+$n$!Fq6%!uOC!s+$!~{8!sL41!w-?212ti574Hm!M\]$!:?M$g!+&MF!t1-q!sLHr!sLHs!sLB!HV7-=I!'{W/!8F<D2DQ=K!H>D~!H>Dz!HMy%@p+!H>E|!$$S%W!%8Q;6T!HUn'<\O4Q<]Q!I3{$p+!H>}@012m!E#7FC!wd$Qp+01_!wdY!w_xap!Hy%/<}Q!HxN2!wd%!wZ$Ap!Ga$X!wd@!wI%!HY/=Pr!HY/0=OQ!HXM$ST|p!HXP$!wd$!HXP0Q@DQ!EqN'!sO'!%Z_$Ro!E_,7T}!sl5O7Q@NQ@OQ!EoR:!yi>Pr!yi?!+,u$!yh4!%\Y0R|Q@XQ!Ekr3T}!%\&%!Ekr7!Ekg%!%[r'!%[e1!zd@G!zd$!yN$c!zdY!xe-p!#3Yp!zs$a!$8?'!D#A$E!$8?<2F!#p82!Drc$H!HZr-Ep!G]=X!#3wH!s+;<A!%G@':b!H4w$!%%t'=!GA<&=_O2!GMW&:t!sf1tQ<@!I%G$:nQ<x!$6v<=l!zF$>!%DO-<pQ:xQ<!GZ_7=:!%+f8<rQ5|!I2O'!I2>$!{0%MQ!EhN$LQ34f?!#5s0!EhH%!%XL'S7Q!%WY&QS:QS;Q!IYxEJQ=KQ!H@;~!H@;g=bQ!H?`2!y}%Fp+!H?TxST~!z$,!H=?=Pr!H=?$=jQ=mO4Q=nQ!H;U$SU!ub$P!Hgh%!H;X2SU1!Hnj?I!#|d82!8-u<2LO5O5SU2O5SU3p+01e!x4N!x&s!#3e+dp+01!;DN+!wj%!;DN=2!;DN3!H65%!xa&!sf%p!G^TXO@OOSU4QU1!Hl-%LQ!vJ$!t+ip!{p'!zK$!vq}!#?R$fBp!HlN:Q2XQ=2Q5AQ=!sW$[p!L-/B!tY%!-$b$p+!HlT4f\fAfF!Hl+%!wV0Jp!E|n&!vZc1efB!Hl+%N!Hl+/!t+$IO!Hl+,I!Hl+1IO2O3fROHp+01AQ3BQ=<!$8m$U5!$:n%=<!$h+9!?~I$!$B}3SU6!$D[A=R!$<d+U7!t=&!%&F$OQU7!$DT@=G!$DJ>SU9!$Ce0\!$Vq%!Hl:h!/t[$1kfvfwfxp+01L!$VbI!$7G$!$7_$!$7kA!Hl1\U3!$2W$eQ!}a$!Hl1:IQ=KQU!:EO%!sR,!-P>$!#T94!#T3&Q!$Tr'TfQ!$T;-!$T3-!#8M$!#7j&@Kp!HLD7QU5Q!y=2U8QU9!Hq|%M!&l\02M!&l\32O!$I[N9Qp+02R!$Eo32S!$Eo12S!$Eo/!s5&SU:!$Eo2!s@$!$Eo1U:!$D#$U:!$Eo22T!sn&;eQU;!&hj+>JO!&hP8>PO2SU<!$C|/U<!$Eg,!s3&SU=!$D/0!s>$!$Eg1U=!tf&=!$Eg?!{K+D!$N=2SU>eQU>!&h3-!#Fa$!&h372FO2SU?!u21?!u2/!s3%SU@!u22?!u26!Ffg$QU@!u21>!$t6$SUAeQUAf!G%H&;!K4w/9`QJw!G%>-@!sE1bfA!K5a3G!sI1cfH!K5U'TvQ!$DE&LO!%'P4!$BU$!K$SH!$DE&!$D3~!$D3,O!Egr9!#_EJp!1=p%!#]9$!Hx49i583Hn!uN$!FcT$!Hx3B!tD9!sJ&6OBi595Hinv!u3$59i5:2m!#`H$:!tm$!$B}-!$EM%!s+$w!s+$x!s+$!$E7G!s+$z!s+$!$E#%i5;4Hmi!t_$5!#bn$s!s+$|!t&-}!#q>3!N&Z8!#?A%4~O3fz!#E1L!M4`l{fyfw!#Dw'!#@^$!/zk=1!/zk3!#Ac$!u>%!sh,p+!M4]Rp+01OO@OOQ54O7!{i%!$Jb&5<5Kenv!xO%<i5=4Kin!xE$5=!wM'!FiW+!#hVD>5Hen!#x8$5>!#hV<p!zO$i5?3HK!yU$5?i5@4HinA!s4$@i5A5Hsp4!{9$5Ai5B4Hs!s4&Bi5C3Hc!}-$5Ci5D3HcS!s3$Di5E3HcF!s3$Ei5F4Hlo!uR%Fi5G4Hst!s4%!&m/$Ci5H4Lstk!t}$H!#f6Bi5I3Lmi!sS$I!sS?!$D3&AfB!}s'i5J5Kpath!sd$Ji5K5Hhead!s5$K!w&$hi5L4H!wD$015Li5M!vj$!tK$5Mi5N3Hfc!s3$Ni5O3H!D||$5Oi5P3Hlo!s3$Pi5Q4HsOr!s4$Qi5R3HsA!s3$Ri5S3HE!yx$5Si5T4Hpin!s4$Ti5U5Hple!s5%Ui5V3HA!x3%Vi5W3HA!tT%Wi5X2E!sv%Xi5Y4H!I$_%5Yi5Z3E!N@c$5Zi5[3Hh!u?%[i5\2!u/&\i5]1F!s1$]pB013!#5`$E!s+$!s>$3Gi5^2s!sn%^!s8$!$;z$I!s+$J!s+$!vN%L!s+$M!s+$?pB012m!s2$O!s+$!7'M$Qi5_2ra!st$_i5`2!vF&`i5a2m!uX%!N&n$Vi5b3s!DQJ$5bi5c1s!s1$!G^X%i5d3s!F~|$5di5e3s!G#@$5ei5f2s9!s2$fi5g2s8!s2$gi5h2s7!s2$hi5i2s!xx$5ii5j2!$H'$5ji5k2!$1t$5ki5l2!#|$$5li5m3s!Gb<$5mi5n3s!Lg[$5ni5o3s0!s3%oi5p2t!xt%pi5q2g!s2%qpB013@i5r3ra!sQ%ri5s1j!s1$si5t4pa!$+:$5ti5u4pa!$5O$5ui5v3r!$@M$5vi5w4pa!s4&wi5x3eof!s3$xi5y3how!s3$yi5z4ski!tK%zi5{5star!s]%{i5|4ou!tt&|i5}3in!s3%}i5~3nx!sN%~pB012Ni602O!tZ$60i615Ore!tN%61i621!x[$6!#>e$!s+%ki632!z$%6!#6;$5i641g!s7$4o").
Qed.

(** From 0x1768c (the old message gone): x.have cleared for a fatal error. *)
Lemma ge_tail : forall (g : G) (err : Z) (msg : option (list Z)) (M : Z) (Orest O0 : list (ptr * Z)) (A : Z)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 j : list byte)
    (rao sp gp tp s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s st1 : St) (m m1 : mem) (lo : Z)
    (ra t0 t1 t2 ws a0 a2 a3 a4 a5 a6 a7 s2 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  - 2 ^ 31 <= err < 2 ^ 31 -> A = addr (g_self g) -> 0 < A -> A + 248 < 2 ^ 63 ->
  zlen (snd (g_path g)) < 32 -> In (fst (g_path g), zlen (snd (g_path g)) + 1) Orest ->
  Forall (fun iv => A + 248 <= fst iv \/ snd iv <= A) (fp_of addr Orest) ->
  A + 248 <= lo \/ bv_unsigned sp <= A ->
  Forall (fun iv => snd iv <= lo \/ bv_unsigned sp <= fst iv) (fp_of addr Orest) ->
  lo <= bv_unsigned sp - stack_of FGz_error -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  env c s m O0 sp tp lo ->
  ge_inv A Orest sp tp lo c s m ((g_self g, GZ_STATE_SIZE) :: Orest) st1 m1 ->
  rw_cells usegs m1 (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
  rw_cells usegs m1 A
    [C4 (wz (x_have (g_x g))); CB 4 (firstn 4 (pad0_14 g pad0)); C8 (wz nxt); C8 (wz (x_pos (g_x g))); C4 (wz (g_mode g));
     C4 (wz (g_fd g)); C8 (wz (addr (fst (g_path g)))); C4 (wz (g_size g)); C4 (wz (g_want g)); C8 (wz inp);
     C8 (wz outp); C4 (wz (g_direct g)); CB 4 (firstn 4 (skipn 4 (pad0_14 g pad0))); C4 (wz how);
     CB 4 (firstn 4 (skipn 8 (pad0_14 g pad0))); C8 (wz start); C4 (wz eof); C4 (wz past);
     C4 (wz (g_level g)); C4 (wz (g_strategy g)); C4 (wz rst); CB 4 pad1; C8 (wz skip);
     C4 (wz (g_err g)); CB 4 (firstn 4 (skipn 12 (pad0_14 g pad0))); C8 (wz 0)] ->
  keep (cstr usegs m (addr (fst (g_path g))) (snd (g_path g))) ->
  match msg with
  | None => ws = wz 0
  | Some bs => cstr usegs m M bs /\ ro_bytes usegs M (gz_bytes (bs ++ [0])) /\ zlen bs <= 46 /\ ws = wz M
               /\ (err <> Z_MEM_ERROR ->
                   exists sl, ro_bytes usegs (M + zlen bs + 1) sl
                              /\ (- (M + zlen bs + 1)) mod 8 <= Z.of_nat (length sl)
                              /\ M + zlen bs + 1 + Z.of_nat (length sl) <= 2 ^ 64)
  end ->
  implM usegs (ge_k err msg (set_msg None g)) st1
    (gz_post usegs env frame rao sp gp tp s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] (ge_K A Orest)
       (fun g' => (g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ Orest)
       (ge_R g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1))
    (MS (mkR ra (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 ws (wz A) a0 (wz err) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x17cdc) fc None m1 (seg_rom usegs)).
Proof using Hstk_snprintf Hstk_strlen Hstk_malloc Hstk_free Hcstk Hslack Hsnprintf Hstrlen Hmalloc Hlaws client cstack_of gbind_mbind gret_mret.
  intros g err msg M Orest O0 A nxt inp outp start skip how eof past rst pad0 pad1 j rao sp gp tp s0o s1o s2o s3 s4
         s5 s6 s7 s8 s9 s10 s11 c s st1 m m1 lo ra t0 t1 t2 ws a0 a2 a3 a4 a5 a6 a7 s2 t3 t4 t5 t6 F fc
         Herr EA HA0 HA1 Hplen Hpin HE3 HsA HsOr Hlo Hsp Hfc Henv0 Hinv FR Hhead Kpath Hmsg.
  unfold ge_k.
  eapply ge_tail2; [right; reflexivity| exact (set_have_same g)| exact Herr| exact EA| exact HA0| exact HA1
                   | exact Hplen| exact Hpin| exact HE3| exact HsA| exact HsOr| exact Hlo| exact Hsp| exact Hfc
                   | exact Henv0| exact Hinv| exact FR| exact Hhead| exact Kpath| exact Hmsg].
Qed.

Theorem gz_error_ok2 : gz_error_stmt2 usegs gops gzio_pc_u stack_of addr env frame.
Proof using Hstk_snprintf Hstk_strlen Hstk_malloc Hstk_free Hcstk Hslack Hsnprintf Hstrlen Hfree Hmalloc Hlaws client Halign cstack_of gbind_mbind gret_mret.
  unfold gz_error_stmt2, call_contract.
  intros g err msg M Orest nxt inp outp start skip how eof past rst pad0 pad1 Herr Herr0 HA0 HA1 Hplen Hpin
         HE3 HE4 HE5.
  unfold msg_ok in HE4.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  remember (addr (g_self g)) as A eqn:EA.
  unfold GZ_STATE_SIZE in HA1, HE3. unfold in_int in Herr, Herr0.
  destruct Hpre as (Hhead & Hpath & Ea0 & Ea1 & Hmsg). subst a0 a1. rewrite gzw_wz.
  pose proof Hlaws as (Lmi & Lstk & Lssep & _).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  assert (Hlo0 : 0 <= lo) by (destruct Hst as (? & _); lia).
  pose proof (Lssep _ _ _ _ _ _ _ Henv) as Hssep.
  cbn [fp_of map fst snd] in Hssep. apply Forall_cons_iff in Hssep. destruct Hssep as [HsA Hssep].
  rewrite <- EA in HsA. unfold GZ_STATE_SIZE in HsA. cbn [fst snd] in HsA.
  assert (HsOr : Forall (fun iv => snd iv <= lo \/ bv_unsigned sp <= fst iv) (fp_of addr Orest)).
  { unfold fp_of. rewrite map_app in Hssep. apply Forall_app in Hssep. exact (proj2 Hssep). }
  clear Hssep.
  pose proof (disj_all_cons2 _ _ _ _ (disj_K_stk lo (bv_unsigned sp) A Orest HsA HsOr) (disj_K_head A Orest HE3))
    as HKsh.
  pose proof (Hcstk CFree) as HcF.
  assert (Hs48 : bv_unsigned (wz (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply ge_sp_minus; lia).
  pose proof (keep_intro _ Hpath) as Kpath. clear Hpath.
  pose proof (munch_refl [(lo, bv_unsigned sp); (A, A + 136)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold head_cells, gz_head in Hhead.
  (* UBSan: the state block is the first owned block, so 16-aligned *)
  pose proof (Halign _ _ _ _ _ _ _ Henv) as Hal. cbn [fp_of map] in Hal. apply Forall_inv in Hal.
  cbn [fst] in Hal. rewrite <- EA in Hal.
  unfold gzio_pc_u. rewrite gz_error_split.
  unfold implM. apply impl_from_evt.
  carve_frame 48%nat Hst.
  zstep. zstep. zstep. zstep. zstep. zstep.
  (* UBSan: state is nonnull and 8-aligned *)
  zstep. ubr KN. zstep. zstep. zstep. ubr KA.
  zstep. zstep.
  destruct (g_msg g) as [[p bs]|] eqn:Emsg.
  - (* an old message, its error not Z_MEM_ERROR: freed *)
    pose proof (HE5 p bs eq_refl) as Hp.
    assert (Hge : g_err g <> Z_MEM_ERROR) by (intros E; discriminate (HE4 E)).
    unfold msg_addr in *. rewrite Emsg in *. cbv beta iota in Hhead.
    zstep. br K.
    zstep. rewrite sx32_wz by lia. zstep. zstep. brf K2.
    { exfalso. apply Hge. apply (mod64_inj (g_err g) Z_MEM_ERROR Herr0); [unfold Z_MEM_ERROR; lia| exact K2]. }
    zstep. zstep.
    unfold msg_allocs in Henv. rewrite Emsg in Henv. cbn [app] in Henv.
    assert (HinA : In (A, A + 248) (fp_of addr ((g_self g, GZ_STATE_SIZE) :: (p, zlen bs + 1) :: Orest)))
      by (left; rewrite EA; reflexivity).
    pose proof (ge_inv_init A Orest sp tp lo c s m m0 _ Henv HinA HKsh MU WM Hmi Hlo0 ltac:(lia))
      as (Henv0 & Hfr0 & Hk0).
    clear MU WM.
    ileave. apply implM_gbind. unfold ge_head. rewrite Emsg. cbv iota.
    replace (negb (g_err g =? Z_MEM_ERROR)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact Hge).
    cbv iota.
    apply implM_gbind.
    eapply implM_mono.
    { eapply (Hfree [(g_self g, GZ_STATE_SIZE)] Orest p (zlen bs + 1)).
      - exact Henv0.
      - reflexivity.
      - rewrite Hs48. lia.
      - rewrite Hs48. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
        rewrite Z.mod_add by lia. exact Hsp.
      - exact Hfc. }
    intros [] st1 ms1 Hpost.
    destruct Hpost as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' &
                       F1 & fc1 & m1 & Ems & Hfc1 & Henv1 & Hfr1 & Hkp1 & _).
    subst ms1. cbv beta. apply implM_gret.
    replace (ret_pc (wz 97492)) with (wz 97492) by (apply bv_eq; vm_compute; reflexivity).
    assert (HinA1 : In (A, A + 248) (fp_of addr ([(g_self g, GZ_STATE_SIZE)] ++ Orest)))
      by (left; rewrite EA; reflexivity).
    pose proof (head_carry _ m0 m1 A _ Hkp1 HinA1 Hhead eq_refl) as Hhead1. clear Hhead. rename Hhead1 into Hhead.
    pose proof (fr_carry _ _ _ _ _ _ _ _ Hfr1 FR ltac:(rewrite Hs48; lia)) as FR1. clear FR. rename FR1 into FR.
    pose proof (ge_inv_call A Orest sp tp lo c s m _ _ s st1 m0 m1 _ (conj Henv0 (conj Hfr0 Hk0)) Henv1 Hfr1 Hkp1
                  (ge_K_sub A Orest _ HinA1 (fun x Hx => or_intror Hx)) ltac:(lia)) as Hinv1.
    pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
    clear Hfr0 Hk0 Henv0 Henv1 Hfr1 Hkp1 Hmi Hst.
    pose proof (keep_intro _ Hinv1) as Kinv1. clear Hinv1.
    zh_drop_all_tac.
    pose proof (munch_refl [(A, A + 136)] m1) as MU1. pose proof (wmono_refl usegs m1) as WM1.
    zstep. zstep.
    assert (Eb0 : Z_to_le_bytes 8 0 = le8 (wz 0)) by (vm_compute; reflexivity). rewrite Eb0. mem_after_store.
    apply evt_done. cbv beta.
    unfold keep in Kinv1.
    lazymatch goal with Hm : mem_inv usegs ?m2, MU : munch _ m1 ?m2, WM : wmono usegs m1 ?m2 |- _ =>
      pose proof (ge_inv_write A Orest sp tp lo c s m _ st1 m1 m2 Kinv1 HinA1 (disj_K_head A Orest HE3) MU WM Hm
                    ltac:(lia)) as Hinv2
    end.
    eapply ge_tail; [exact Herr| exact EA| exact HA0| exact HA1| exact Hplen| exact Hpin| exact HE3| exact HsA
                    | exact HsOr| exact Hlo| exact Hsp| exact Hfc1| exact Henv| exact Hinv2| exact FR| exact Hhead
                    | exact Kpath| exact Hmsg].
  - (* no old message *)
    unfold msg_addr in *. rewrite Emsg in *. cbv beta iota in Hhead.
    zstep. br K.
    unfold msg_allocs in Henv. rewrite Emsg in Henv. cbn [app] in Henv.
    assert (HinA : In (A, A + 248) (fp_of addr ((g_self g, GZ_STATE_SIZE) :: Orest)))
      by (left; rewrite EA; reflexivity).
    pose proof (ge_inv_init A Orest sp tp lo c s m m0 _ Henv HinA HKsh MU WM Hmi Hlo0 ltac:(lia)) as Hinv0.
    ileave. apply implM_gbind. unfold ge_head. rewrite Emsg. cbv iota. apply implM_gret.
    apply evt_done. cbv beta.
    replace (ge_k err msg g) with (ge_k err msg (set_msg None g))
      by (f_equal; destruct g as [self x]; cbn in Emsg; subst; reflexivity).
    eapply ge_tail; [exact Herr| exact EA| exact HA0| exact HA1| exact Hplen| exact Hpin| exact HE3| exact HsA
                    | exact HsOr| exact Hlo| exact Hsp| exact Hfc| exact Henv| exact Hinv0| exact FR| exact Hhead
                    | exact Kpath| exact Hmsg].
Qed.

Theorem gz_error_ok : gz_error_stmt usegs gops gzio_pc_u stack_of addr env frame.
Proof using Hstk_snprintf Hstk_strlen Hstk_malloc Hstk_free Hcstk Hslack Hsnprintf Hstrlen Hfree Hmalloc Hlaws client Halign cstack_of gbind_mbind gret_mret. apply gz_error_stmt2_weak. exact gz_error_ok2. Qed.

End GzErr.
