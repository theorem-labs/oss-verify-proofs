(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzFrame GzContracts GzCallees GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzLeaf GzCall.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_GzLibP () := KReplay.lz_vm "#%R_I99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit2Gz6GzDefs4gzst00I47Corelib7Numbers7BinNums1Z!sD/4Init9Datatypes4li!sd%5stdpp9bitvector;definitions2bv00K!t/=N02!sD=8positive!sKI3!ty=prod!uA>6option00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!taG1!tA25Logic2or!t[4!s@&eq!vM@Z01C!xji6x_have!stj3g_xC!uG73not!t2j;Z_MEM_ERROR!u{kg_selfC56Stdlib6ZArith6BinInt1Z2lt!sB<3add!wp@2!sa=pow!u8j4zlenC!{>;3snd!vImpathC4!uJ&5Lists4List2InK!}0A1!tp=fst!{p,!s{%7ListDef6Forall00!wf>!{#d5GzRel5fp_ofC!#4y?;bv_unsigned!xI=subK!tab;GzContracts5gz_fn06!t?<6modulo!u}`3Lib2FP4frm0C:!so_GzP6GzLibP5GzErr6ge_invK!#9:@2!zbj=GZ_STATE_SIZE!v1d4Step8rw_cells!sud5Image5psegs!#3??3I!t9dCells4cell00K!sto5!x9<3nat!#=>-!sE71!tZp1!ymB!t<q2!~|A7Z_to_bvC!#4{:firstn!#4]h7pad0_14!|Fj5x_pos!#8wlmod!#??j4g_f!#:amsize!stmwan!#@kj8g_direct!yV;5skipn!t<j7g_level!suj:g_strategy!#5|`!#95%eaf4keep!tmc!#<7-4cstr!#7jc3Mem8ro_bytes!~&i8gz!su&!#69;app!#?W<o!sC>6of_nat!t$<6length!u?c9GzEnvLaws8env_laws!#LL73and00!t<m;law_mem_inv!s|m7law_stk!sxm=!sx%ack_s!{<e!w4-law_perm!tyrown_write!tysush!wnrpo!vnn?law_frame_local!t$m>!t$,refl!u%xtrans!u%xmono!u%xabove!u%rclient!|wq@!t#-!|#e3Lib4Exec3ev!#>~c!#;&-7gz_post!#O&p4ge_K!tuc!#;2$:msg_allocs!truR!#J,;!#`m&!#^zj7set_msg!suoerr!suj8set_have!v-D2!{,d6MState2MS!sqd5Frame3mk!#`k`6Common8PropExec7seg_rom!#Z3n9gz_callee0<!s~z>!s~z=!wna!}-,;ge_sp_minus!#EV24Znat5Nat2Z9is_nonneg!#ap'9micromega9SatDivModCZ_mod!sP&!sW'!#FT:>pow_po!t#'!#EA74True!#ap=:pow!sf&K!sf72eq!#l'3!|O,:comparison!t2>7!sL%eI!up5:ZM!s1';!s\%!wQ$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!sR66VarMap1t03!sD@!sbA2I!sD?!v@75Tauto8GFormula08I!ugC7!sQ'0C!su;5eKind!#sY<uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!sI8!st13Op2!wg8!sp2!#`Z<!ur%!t[F4!sIE3!v@F5!smE6!x6<8B!sm&!sH6!{C-CZ!sT$Checker_sou!xk?bool!#wO-!sF81!t@A=!t@0!sR6!{[&4find!#v[78eq_ind_r!v>E5!y,I1!#Vf<mul!tS86!tS%!#5\<mod_add!xVF7!#7q75False!w44!#|9+2!s@<1!#t]64incl!#EUp;disj_K_head!#IGn8!s~$all!s{o5keep!#o5d3Mem7!#Ysf!#a+,:keep_intro!#D~i:munch!#S{d!sx,5!sx$!tmkwmono!tmpw!#T\c3Lib8StepFast;sf_evt_stepK!$1aC1!#p3@D!#p3%_obligation_1K!$0B?5Instr5instr07!sRHmsize04K!$1BG4tree02!sSO1!$2D:?!s<2>!sc$!sE+<write_to_mem!}6h2wa!snh3le8!uKZ:fetch_word!#;UA2!t0Z8is_ecallI!y?M!$7/BDecodeC:d!s-$_any!|@m@sf_install_store!{zA6bv_add!$90H4sext!vfK6BvBase=!}'$le!#m|$K!wKY>machine_result01!wSA3Sem4core00K!sOJ!sx<!thB=!th'state!#mua!x74!x/$8!#wB%!#D>;3nat!tHo=sf_addr_zto!$#9-!#D&1!#fpd!#X|29b_add!y{$!uCc4StepD!$5G&_!#8H&add!vFm6!vF$2!swm7sf!#<{h!ut$7zhandle!sti5z!$$Lc3!$-R':cells_!sxh!tl$>!$5>&_boun!xRe3Tac5dfac!zHk!#F%%!~0%_c!#5c%!#\%;1!tEiA!v5+!tF%ok!x/j5c!x|n6c!$$_d!xx6!#p9h!tq%8cell_upd!tsi4ztgt!#Sz5;ZifyClasses;rew_iff_rev!sQB5mkre!#R~88!sh%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!sKB7!uv&!sMB9and_morph!uXCeq_iff!#W0H!#[:E7!#3kdMem:!$/&$_le8!#4cg?!#3g%tx!#R#$K!s{g4ib!#b+$!yw63an!$M84!sA%7f_equa!#ZW<sym!#ZW;9add_assoc!#7shib!#5Tf3Tac9!w%+!#\d<div_mo!$N#=div!sC<=mod_po!#:j%!#LF;!#lu-!#?kd9LiaTuning9zify_done!#^sE6!vqh4z!$%gb!sp'@!#8M'!$'j$s!z;85proj1!sA=2!tZh:zsep!#<h$!vhF3!#:IdFrame6inside!w^jins!sph=!#^H$!#W&$h!v}jin!#@g%!vYj;!#^N$!#>w$!#eyo<!$VH$!t%%!#\aM5!sRG;branch_co!#71$!#TyF6bv_eqb!vWd!#L&'8sf_cong!tNB3Sem2w!#Qcm<sf_!uv&pc!#6n<!ubg7ZBridgeBinr64!$_4'_lit!t&l6zr_lit!#@4C!#{z%!#u9>3Pol!#pa=6eqb_eq!#5[79False!#pg@eqb_neq!up`!#UW26v_addi!#]I@9bv_!$cNA7add_0_r!zJE5alu64!}HHaluop!#NXa!ug38alu!ui$!~rN8!}kuT!tMN6!tMm?!#c2,load!xfA:bv_extract!$b_=N!#j?L!#c$%@!#b{&_to_wor!#d;I9bvmap_set!v/qload!#a%&!w]N3!tTm:sf!#`k$MR!s{m7sf_btg!#YFeExec7evt_cu!$DZq=call_mret_!$FZq>!sZ$!$:d$_pc!u,q8str_hom!#@Bq9str_slack!s~q:path_carry!%#+9x!$&M:ex01!t[q>!uW$_of_owne!#Z}d!$E%%6ret_pc!%,r=N00!#5E@5bv_eq!wArhead!wA%!zArfr!s}w;!#G]%cal!$/Zq8ge_K_sub!#3Hqro_cst!v'y!zi+!$,ve3Mem8!#;<$!$e835Peano2lt!t4h3mrd!$4w69nth_erro!$iNd!#N|$?st!v<%!${9k!$O:$!$d{b!#Cz25!#t5h4StepF!#u86_r!t~p7!#Ez%!#?sM:!tOqv_aui!#OD=6shiftl!#JUDconcat!tkqb!tk%!v<N!#y$m!#yy$!#s4i@!yZ'lit!%8h$!~v13Nat3ad!#N5+5!wM$8PeanoNa!sF5!$SW47inj!$,F$!~o5!#j%&app!#DSh8evt_!$9Fg3Arr5u8a!$]|a!#7y,7fmt_ss!%0fj@!$w|&_b!$Is$!s~j:!s~,!#8[g;!sv+a!#O',!%;?82!sGC!$O%6!$UG:!$Ng+7Sorting;Permutation!s2/03I!sQL0!x}gCall;keeps!$/ye!sz-9!sz%su!x%a!#L81:err!$6E%!s}c!%16&g!$gem5g!$iQf!$l^%!#GT$ell!$l^rer_k!#AJ7app!#uK%!{b:3map".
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
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.

(** Where a C string lives: inside an allocation the gz layer owns (its NUL too), in read-only memory,
    or in the caller's frame, above the callee's stack pointer [sp].  (strlen reads the aligned word
    holding the NUL; the instance shows that word readable.) *)
Definition str_home (sp : word) (O : list (ptr * Z)) (P : Z) (bs : list Z) : Prop :=
  (exists p n, In (p, n) O /\ addr p = P /\ zlen bs + 1 <= n) \/ ro_bytes psegs P (gz_bytes (bs ++ [0]))
  \/ bv_unsigned sp <= P.

(** The readable tail of the aligned 8-byte word holding the NUL, which musl's word-at-a-time strlen reads
    (MuslStr.strlen_spec; the same shape as projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzH/HarnessTop's MKSTEMP slack; D1). *)
Definition str_slack (m : mem) (P : Z) (bs : list Z) : Prop :=
  exists slack : list byte, bytes_at psegs m (P + zlen bs + 1) slack /\ (- (P + zlen bs + 1)) mod 8 <= Z.of_nat (length slack).

(** strlen(P): no effect, the length in a0. *)
Definition strlen_cspec : Prop :=
  forall (O : list (ptr * Z)) (P : Z) (bs : list Z),
  call_contract psegs env frame (gzio_callee_pc CStrlen) (cstack_of CStrlen) O (mret (zlen bs)) []
    (fp_of addr O) (fun _ => O)
    (fun _ _ m sp a0 _ _ _ _ _ _ _ => cstr psegs m P bs /\ str_home sp O P bs /\ str_slack m P bs /\ a0 = wz P)
    (fun r _ _ a0' => a0' = wz r).

(** snprintf(q, n, "%s%s%s", s1, s2, s3) into the owned block [q] of [n] bytes, with room for all of it:
    the count in a0, the text and its NUL at [q], the other owned blocks kept.  The text is at most 80 bytes
    (sink flushes once).  printf's %s reads each string's NUL word whole, as strlen does, so each
    string's [str_slack] is given too. *)
Definition snprintf3_cspec : Prop :=
  forall (O1 O2 : list (ptr * Z)) (q : ptr) (n Fm P1 P2 P3 : Z) (bs1 bs2 bs3 : list Z),
  zlen bs1 + zlen bs2 + zlen bs3 <= 80 -> zlen bs1 + zlen bs2 + zlen bs3 + 1 <= n -> n < 2 ^ 31 ->
  call_contract psegs env frame (gzio_callee_pc CSnprintf) (cstack_of CSnprintf) (O1 ++ (q, n) :: O2)
    (mret (zlen bs1 + zlen bs2 + zlen bs3)) [] (fp_of addr (O1 ++ O2)) (fun _ => O1 ++ (q, n) :: O2)
    (fun _ _ m sp a0 a1 a2 a3 a4 a5 _ _ =>
       a0 = wz (addr q) /\ a1 = wz n /\ 0 < addr q /\ addr q + n < 2 ^ 63
       /\ ro_bytes psegs Fm (gz_bytes (fmt_sss ++ [0])) /\ a2 = wz Fm
       /\ cstr psegs m P1 bs1 /\ str_home sp (O1 ++ O2) P1 bs1 /\ str_slack m P1 bs1 /\ a3 = wz P1
       /\ cstr psegs m P2 bs2 /\ str_home sp (O1 ++ O2) P2 bs2 /\ str_slack m P2 bs2 /\ a4 = wz P2
       /\ cstr psegs m P3 bs3 /\ str_home sp (O1 ++ O2) P3 bs3 /\ str_slack m P3 bs3 /\ a5 = wz P3)
    (fun r _ m' a0' => a0' = wz r /\ u8arr psegs m' (addr q) (gz_bytes (bs1 ++ bs2 ++ bs3 ++ [0]))).

Hypothesis Hlaws : env_laws psegs addr env frame client.
Hypothesis Hmalloc : malloc_spec psegs gops gzio_callee_pc cstack_of addr env frame.
Hypothesis Hfree : free_spec psegs gops gzio_callee_pc cstack_of addr env frame.
Hypothesis Hstrlen : strlen_cspec.
Hypothesis Hsnprintf : snprintf3_cspec.
Hypothesis Hslack : law_owned_slack psegs addr env.
Hypothesis Hcstk : forall cf, 0 <= cstack_of cf.
Hypothesis Hstk_free : 48 + cstack_of CFree <= stack_of FGz_error.
Hypothesis Hstk_malloc : 48 + cstack_of CMalloc <= stack_of FGz_error.
Hypothesis Hstk_strlen : 48 + cstack_of CStrlen <= stack_of FGz_error.
Hypothesis Hstk_snprintf : cstack_of CSnprintf <= stack_of FGz_error.

(** A string filling an owned block: its NUL word's tail is readable ([law_owned_slack]). *)
Lemma slack_of_owned : forall c s m O sp tp lo (p : ptr) bs,
  env c s m O sp tp lo -> In (p, zlen bs + 1) O -> str_slack m (addr p) bs.
Proof.
  intros c s m O sp tp lo p bs He Hin. pose proof (Hslack _ _ _ _ _ _ _ He) as HF.
  rewrite Forall_forall in HF.
  specialize (HF (addr p, addr p + (zlen bs + 1)) (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) _ _ Hin)).
  cbn [snd] in HF. unfold str_slack. replace (addr p + zlen bs + 1) with (addr p + (zlen bs + 1)) by lia. exact HF.
Qed.

(** A literal's NUL word's tail, in rodata. *)
Lemma slack_of_ro : forall m M bs sl, mem_inv psegs m -> 0 <= M ->
  ro_bytes psegs (M + zlen bs + 1) sl -> (- (M + zlen bs + 1)) mod 8 <= Z.of_nat (length sl) ->
  M + zlen bs + 1 + Z.of_nat (length sl) <= 2 ^ 64 -> str_slack m M bs.
Proof.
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

(** 1.4 (O5): a fatal error no longer clears x.have, so the rest is [ge_k2] on the handle as the head left it. *)
Definition ge_k (err : Z) (msg : option (list Z)) (g1 : G) : M St G := ge_k2 err msg g1.

Lemma gz_error_split : forall g err msg, gz_error gops g err msg = gbind gops (ge_head g) (ge_k err msg).
Proof. reflexivity. Qed.

Lemma implM_gbind : forall {A B : Type} (c : M St A) (k : A -> M St B) s Q ms,
  implM psegs c s (fun a s' ms' => implM psegs (k a) s' Q ms') ms -> implM psegs (gbind gops c k) s Q ms.
Proof.
  intros A B c k s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'.
Qed.

Lemma implM_gret : forall {A : Type} (a : A) s Q ms, evt psegs (Q a s) ms -> implM psegs (gret gops a) s Q ms.
Proof. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

(** A callee whose action is a pure return, called from machine code. *)
Lemma call_mret_evt : forall {A : Type} (pc stk : Z) (O : list (ptr * Z)) (v : A) (K : list (Z * Z))
    (O' : A -> list (ptr * Z)) pre (R : A -> St -> mem -> word -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z),
  call_contract psegs env frame pc stk O (mret v) [] K O' pre R ->
  env c s m O sp tp lo -> pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  evt psegs (gz_post psegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] K O' R v s)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz pc) fc None m (seg_rom psegs)).
Proof.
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
    /\ rw_cells psegs m' A (head_cells addr g' nxt inp outp start skip how eof past rst pad0 pad1)
    /\ forall p bs, g_msg g' = Some (p, bs) ->
         u8arr psegs m' (addr p) (gz_bytes (bs ++ [0])) /\ 0 < addr p /\ addr p + zlen bs + 1 < 2 ^ 63
         /\ Forall (fun iv => addr p + zlen bs + 1 <= fst iv \/ snd iv <= addr p)
                   ((A, A + GZ_STATE_SIZE) :: fp_of addr Orest).

(** Inside gz_error's frame: [env] at the lowered stack pointer for what the gz layer owns ([O]), the
    client framed and the kept regions unchanged since the entry ([s], [m]). *)
Definition ge_inv (A : Z) (Orest : list (ptr * Z)) (sp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem)
    (O : list (ptr * Z)) (st : St) (m1 : mem) : Prop :=
  env c st m1 O (wz (bv_unsigned sp + -48)) tp lo /\ frame c s st m m1 sp [] /\ keeps psegs (ge_K A Orest) m m1.

Ltac ileave := lazymatch goal with |- evt _ _ _ => apply evt_done | _ => idtac end;
  lazymatch goal with
  | |- ITree.impl _ _ (?c ?s) (ITree.epost (fun p => ?Q (fst p) (snd p))) ?ms => change (implM psegs c s Q ms)
  | _ => idtac
  end.

(** A C int compared through its 64-bit pattern. *)
Lemma mod64_inj : forall v k, - 2 ^ 31 <= v < 2 ^ 31 -> - 2 ^ 31 <= k < 2 ^ 31 ->
  v mod 18446744073709551616 = k mod 18446744073709551616 -> v = k.
Proof.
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
Proof.
  intros lo hi A W Hin x [H1 H2]. pose proof (outside_mem _ _ _ x Hin H2) as H3.
  cbn [outside]. split; [exact H1|]. split; [lia| exact I].
Qed.

Lemma sub_fp_head1 : forall (lo hi A : Z) (W : list (Z * Z)), In (A, A + 248) W ->
  sub_fp [(A, A + 136)] ((lo, hi) :: W).
Proof.
  intros lo hi A W Hin x [_ H2]. pose proof (outside_mem _ _ _ x Hin H2) as H3.
  cbn [outside]. split; [lia| exact I].
Qed.

Lemma disj_K_stk : forall lo hi A Orest, A + 248 <= lo \/ hi <= A ->
  Forall (fun iv => snd iv <= lo \/ hi <= fst iv) (fp_of addr Orest) -> disj_all [(lo, hi)] (ge_K A Orest).
Proof.
  intros lo hi A Orest H1 H2. unfold disj_all, ge_K. apply Forall_cons.
  - cbn [disjoint_from fst snd]. unfold GZ_OFF_STRM, GZ_STATE_SIZE. split; [lia| exact I].
  - refine (Forall_impl _ _ H2). intros [a b] Hab. cbn [disjoint_from fst snd] in *. split; [lia| exact I].
Qed.

Lemma disj_K_head : forall A Orest, Forall (fun iv => A + 248 <= fst iv \/ snd iv <= A) (fp_of addr Orest) ->
  disj_all [(A, A + 136)] (ge_K A Orest).
Proof.
  intros A Orest H. unfold disj_all, ge_K. apply Forall_cons.
  - cbn [disjoint_from fst snd]. unfold GZ_OFF_STRM, GZ_STATE_SIZE. split; [lia| exact I].
  - refine (Forall_impl _ _ H). intros [a b] Hab. cbn [disjoint_from fst snd] in *. split; [lia| exact I].
Qed.

Lemma ge_K_sub : forall A Orest O, In (A, A + 248) (fp_of addr O) -> incl Orest O ->
  forall x, ~ outside (ge_K A Orest) x -> ~ outside (fp_of addr O) x.
Proof.
  intros A Orest O Hin Hinc. apply not_outside_sub. unfold ge_K. apply Forall_cons.
  - exists (A, A + 248). split; [exact Hin| cbn; unfold GZ_OFF_STRM, GZ_STATE_SIZE; lia].
  - apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
    unfold fp_of in *. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn). apply in_map_iff. exists pn. split; [reflexivity| apply Hinc; exact Hpn].
Qed.

Lemma ge_inv_init : forall A Orest sp tp lo c s m m0 O,
  env c s m O sp tp lo -> In (A, A + 248) (fp_of addr O) ->
  disj_all [(lo, bv_unsigned sp); (A, A + 136)] (ge_K A Orest) ->
  munch [(lo, bv_unsigned sp); (A, A + 136)] m m0 -> wmono psegs m m0 -> mem_inv psegs m0 ->
  0 <= lo -> lo + 48 <= bv_unsigned sp ->
  ge_inv A Orest sp tp lo c s m O s m0.
Proof.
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
  munch [(A, A + 136)] m1 m2 -> wmono psegs m1 m2 -> mem_inv psegs m2 -> 48 <= bv_unsigned sp ->
  ge_inv A Orest sp tp lo c s m O st m2.
Proof.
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
  keeps psegs Kc m1 m2 -> (forall x, ~ outside (ge_K A Orest) x -> ~ outside Kc x) -> 48 <= bv_unsigned sp ->
  ge_inv A Orest sp tp lo c s m O' st' m2.
Proof.
  intros A Orest sp tp lo c s m O O' st st' m1 m2 Kc (He & Hf & Hk) He' Hf' Hk' Hs Hsp.
  pose proof Hlaws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Ltrans & Lmono & _).
  assert (Hs' : bv_unsigned (wz (bv_unsigned sp + -48)) <= bv_unsigned sp) by (rewrite ge_sp_minus by lia; lia).
  split; [exact He'|]. split.
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hf (Lmono _ _ _ _ _ _ _ [] [] Hf' Hs' (fun x H => H))).
  - eapply keeps_trans; [exact Hk|]. eapply keeps_sub; [exact Hk'| exact Hs].
Qed.

(** The state block's head across a call that keeps the state block. *)
Lemma head_carry : forall O m1 m2 A cs, keeps psegs (fp_of addr O) m1 m2 -> In (A, A + 248) (fp_of addr O) ->
  rw_cells psegs m1 A cs -> cells_size cs = 136%nat -> rw_cells psegs m2 A cs.
Proof.
  intros O m1 m2 A cs Hk Hin H Hsz. apply (rw_cells_agree psegs m1 m2 A cs H). rewrite Hsz.
  change (Z.of_nat 136) with 136. eapply keeps_agree_iv; [exact Hk| exact Hin| lia| lia].
Qed.

(** The saved registers (above the callee's stack pointer) across a call. *)
Lemma fr_carry : forall c st st' m1 m2 (sp' : word) a cs, frame c st st' m1 m2 sp' [] ->
  rw_cells psegs m1 a cs -> bv_unsigned sp' <= a -> rw_cells psegs m2 a cs.
Proof.
  intros c st st' m1 m2 sp' a cs Hf H Ha. pose proof Hlaws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Labove & _).
  apply (rw_cells_agree psegs m1 m2 a cs H). intros x Hx. eapply Labove; [exact Hf| lia| exact I].
Qed.

(** The path (in [Orest]) at a later memory. *)
Lemma path_carry : forall A Orest m m1 (pp : ptr) path, keeps psegs (ge_K A Orest) m m1 ->
  In (pp, zlen path + 1) Orest -> cstr psegs m (addr pp) path -> cstr psegs m1 (addr pp) path.
Proof.
  intros A Orest m m1 pp path Hk Hin [Hb Hf]. split; [|exact Hf].
  apply (bytes_at_agree psegs m m1 _ _ Hb).
  eapply keeps_agree_iv; [exact Hk| right; exact (in_fp addr Orest _ Hin)| cbn; lia|].
  cbn [fst snd]. unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia.
Qed.

(** A read-only string at any memory. *)
Lemma ro_cstr_carry : forall m m' P bs, cstr psegs m P bs -> ro_bytes psegs P (gz_bytes (bs ++ [0])) ->
  mem_inv psegs m' -> cstr psegs m' P bs.
Proof.
  intros m m' P bs [Hb Hf] Hro Hmi. split; [|exact Hf]. destruct Hb as (H0 & Hl & _).
  apply ro_bytes_at; assumption.
Qed.

Lemma ro_nz : forall P l, ro_bytes psegs P l -> l <> [] -> P <> 0.
Proof. intros P [|b l] H Hl E; [congruence|]. destruct H as [[_ H] _]. subst P. vm_compute in H. discriminate H. Qed.

Lemma er_k : forall (g : G) err hv e' mg, (hv = 0 \/ hv = x_have (g_x g)) -> (e' = err \/ e' = Z_MEM_ERROR) ->
  err_result g err (set_msg mg (set_err e' (set_have hv (set_msg None g)))).
Proof. intros g err hv e' mg Hh He. exists hv, e', mg. split; [reflexivity| split; [exact He| exact Hh]]. Qed.

Lemma set_have_same : forall g : G, set_msg None g = set_have (x_have (g_x g)) (set_msg None g).
Proof. intros g. destruct g as [self x]. destruct x. reflexivity. Qed.

(** The epilogue at 0x17738: the saved registers back, the frame popped, the return. *)
Lemma ge_exit : forall (g g' : G) (err : Z) (msg : option (list Z)) (A : Z) (Orest : list (ptr * Z))
    (nxt inp outp start skip how eof past rst : Z)
    (pad0 pad1 j : list byte) (O0 : list (ptr * Z))
    (rao sp gp tp s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s st1 : St) (m m1 : mem) (lo : Z)
    (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3' t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  env c s m O0 sp tp lo ->
  ge_inv A Orest sp tp lo c s m ((g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ Orest) st1 m1 ->
  rw_cells psegs m1 (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
  ge_R g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1 g' st1 m1 a0 ->
  frm0 fc -> lo + 48 <= bv_unsigned sp ->
  evt psegs (gz_post psegs env frame rao sp gp tp s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo []
               (ge_K A Orest) (fun g'' => (g_self g'', GZ_STATE_SIZE) :: msg_allocs g'' ++ Orest)
               (ge_R g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1) g' st1)
    (MS (mkR ra (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3' s4 s5 s6 s7 s8
             s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x17914) fc None m1 (seg_rom psegs)).
Proof.
  intros g g' err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1 j O0 rao sp gp tp s0o s1o s2o s3 s4 s5
         s6 s7 s8 s9 s10 s11 c s st1 m m1 lo ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3' t3 t4 t5 t6 F fc
         Henv0 (Henv1 & Hfr1 & Hk1) FR HR Hfc Hlo.
  pose proof Hlaws as (Lmi & Lstk & _ & _ & _ & _ & Lpop & _).
  pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as Hst0.
  assert (Hlo0 : 0 <= lo) by (destruct Hst0 as (? & _); lia). clear Hst0.
  assert (Hs48 : bv_unsigned (wz (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply ge_sp_minus; lia).
  pose proof (stk_of_rw_cells psegs _ _ _ FR) as Hsfr. cbn in Hsfr. change (Z.of_nat 48) with 48 in Hsfr.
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
  rw_cells psegs m' A
    [C4 (wz hv); CB 4 (firstn 4 (pad0_14 g pad0)); C8 (wz nxt); C8 (wz (x_pos (g_x g))); C4 (wz (g_mode g));
     C4 (wz (g_fd g)); C8 (wz (addr (fst (g_path g)))); C4 (wz (g_size g)); C4 (wz (g_want g)); C8 (wz inp);
     C8 (wz outp); C4 (wz (g_direct g)); CB 4 (firstn 4 (skipn 4 (pad0_14 g pad0))); C4 (wz how);
     CB 4 (firstn 4 (skipn 8 (pad0_14 g pad0))); C8 (wz start); C4 (wz eof); C4 (wz past);
     C4 (wz (g_level g)); C4 (wz (g_strategy g)); C4 (wz rst); CB 4 pad1; C8 (wz skip);
     C4 (wz e'); CB 4 (firstn 4 (skipn 12 (pad0_14 g pad0))); C8 (wz 0)] ->
  ge_R g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1 (set_err e' (set_have hv (set_msg None g)))
    st m' a0.
Proof.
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
  rw_cells psegs m5 (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
  rw_cells psegs m5 A
    [C4 (wz hv); CB 4 (firstn 4 (pad0_14 g pad0)); C8 (wz nxt); C8 (wz (x_pos (g_x g))); C4 (wz (g_mode g));
     C4 (wz (g_fd g)); C8 (wz (addr (fst (g_path g)))); C4 (wz (g_size g)); C4 (wz (g_want g)); C8 (wz inp);
     C8 (wz outp); C4 (wz (g_direct g)); CB 4 (firstn 4 (skipn 4 (pad0_14 g pad0))); C4 (wz how);
     CB 4 (firstn 4 (skipn 8 (pad0_14 g pad0))); C8 (wz start); C4 (wz eof); C4 (wz past);
     C4 (wz (g_level g)); C4 (wz (g_strategy g)); C4 (wz rst); CB 4 pad1; C8 (wz skip);
     C4 (wz err); CB 4 (firstn 4 (skipn 12 (pad0_14 g pad0))); C8 (wz 0)] ->
  keep (cstr psegs m (addr (fst (g_path g))) (snd (g_path g))) ->
  cstr psegs m M bs -> ro_bytes psegs M (gz_bytes (bs ++ [0])) -> zlen bs <= 46 ->
  ro_bytes psegs (M + zlen bs + 1) sl -> (- (M + zlen bs + 1)) mod 8 <= Z.of_nat (length sl) ->
  M + zlen bs + 1 + Z.of_nat (length sl) <= 2 ^ 64 ->
  0 < addr q -> addr q + (zlen (snd (g_path g)) + zlen bs + 3) < 2 ^ 63 ->
  Forall (fun iv => addr q + (zlen (snd (g_path g)) + zlen bs + 3) <= fst iv \/ snd iv <= addr q)
         (fp_of addr ((g_self g, GZ_STATE_SIZE) :: Orest)) ->
  evt psegs
    (gz_post psegs env frame rao sp gp tp s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] (ge_K A Orest)
       (fun g' => (g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ Orest)
       (ge_R g err (Some bs) A Orest nxt inp outp start skip how eof past rst pad0 pad1)
       (set_msg (Some (q, snd (g_path g) ++ [58; 32] ++ bs)) (set_err err (set_have hv (set_msg None g)))) st2)
    (MS (mkR (wz 0x178a8) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz M) (wz A) (wz (addr q)) a1 a2 a3 a4 a5 a6
             a7 (wz (zlen (snd (g_path g)))) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x178a8) fc None m5 (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_GzLibP ()) [] "#LG0p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp'2p'3p'4p'5p'6g0000S10p,3ptrp,2DSp,2ISO3S11g001>S12Q12g001\S13Q12O1Q13g002<S14g002_S15g003=S16Q!s%$g003bS17O1O1S18O1S19!s2%:O1S1;Q12!sj%4GS1<!tJ%Q12O2S1=O1S1>Q1>Q12!s?+!s%=;!s%'4Q15Q!tN'Q19O1S1?O1S1@O1S1AO1S1BO1S1CQ!s%Op,2Clp,2St!s'$Q1Cg004gS1DQ!uA%EpB1!v`$FQ1F!t`$!t%Kg005IQ!vX$65S1G!u,$!vP&HO1S1IQ1CO2S1J!uS'!u@$KO1S1Lg006ZS1Mg0074S1NQ12fjg007NS1OO3Q!s8-lg009:S1P!xQ3fkO4O1O3O2g00:ES1Q!s]-:^S1RO3O1!s:&ep,4addrg00<1S1S!ss4m!ss%g00=?S1TQ1OffO2Q1Tg00=[S1Ufgg00>8S1V!wm-G!s%-!ur&WO1S1XO1S1YO1!s$%S1Z!ts$>VS1[Q!sg&!sU&\!s6$GQ1YO1S1]O1S1^O2S1_!tK'?3S1`!{$%@?S1a!yk'!{1%g00@\S1b!uF4pO4O3O2!t+$!w?$c!tQ$AjS1dQ1=g00BAS1e!za+g00BaS1f!t,1Q!t$6qO4S1gO3Q1UQ!th$Q!tc3Q1g!tJ+7O1O2O4fk!vz$C>S1hQ1<!{e%O2S1iQ1iQ!xw$C_S1jQ1UfkQ1ZO2S1kQ1f!sO%f0O3S1lO2Q1jQ1a!s;/mfkO2O2i202ivpB0120g00D;S1n!u0'!xg$flO3O3Q1M!si$kfH!ss$g00EGS1oQ1Bf\O2!sr%Q1jfIg00F1S1pQ!sC%]O2p,8stack_ofg00FNS1q!uR$2!yy%g00GbS1r!sW&^!uv&!}z$sO2Q1O!ux$HBS1tf;O1!tV$OfLO2p,3envfRfQfOfqfaf_fMO7g00IKS1ufqfsfbf`fNfSfRfPg00J`S1vQ1=Q!x--fp!wV$!wY=!x75y!y9'`Q12fv!uA%V!{2/wO2O4Q!t:4Q!|N6yO4g00K@S1xO4fsO3O3fQfOO;g00LUS1yg00MdS1zfP!tt$!vC$!zR%O1S1{!|c-6!tQ/|O1S1}O1S1~O1S20O1S21O2Q1vg00OOS22g00P]S23g00QkS24Q!s%7g00RJS25!s{$26O1S27O1S28O1S29O1S2:O1S2;O1S2<fe!t/$Q!t&$RiS2=f]O1!s8%Q2=f^!s3/_!s3/`!s3/d!}U$T7S2>Q22O1O3!s$-4Q1yQ1zfQfs!t9+TWS2?g00UeS2@Q1BfzO2!sw,3Q28g00VKS2AQ1:!s4&jS2B!wS4{fhO5S2C!xM%!t^&Q!sz%q!sz/!s;&g00X8S2DQ!#6d5{O4!{M$!sZ+?!sZ+YES2E!sW8!sU8ZSS2F!sUC!t`&!}l&Q!#4?F{!{-$!tr:[_S2G!trM\mS2H!trJfp!s;7o!t#9^;S2I!t#C3Q28Q!xL-_KS2J!s4%Q!x<$!x>-!t%&fl!sg<Q!sb&<!sb4!tz'n!tz6fk!s;7j!uL9_iS2K!v|Ma8S2L!sUJfi!uO3fg!u85m!s`7y!v1D!~z/<O1S2MO1S2N!~|%O!vN;Q1OO2S2PO1S2QQ!~4+S2R!~90!s$I4g00bJS2Sg00cWS2TQ1zfS!{^O|O4S2U!#@s$!#8=2!s>$4O1Q!s~%Tfxfz!tA$dhS2VQ1zfyg00f6S2Wg00gES2XQ12f{Q1vQ12Q1OQ2>!sp$O3S2Y!|m$3Q1j!#8z%|!#8x%!#A8'HO1S2ZO1S2[!vb%\O2Q!t6$!#:4$f{!s`&}!#9\'7O1O2f|!s}&rg00gbS2]!sV&|!sV&~!sV1O1!s2$9O1S2^O2g00h?S2_g00h_S2`Q1:!t0$1O!#>h$!#;W$Uf}!st%p+01@!sw1Q2_Q!s^%~!s^'[Q!#Bs%AO1S2aO2S2bO2Q1TQ1O!#?3&z!sQ%TQ1U!s9'{O1!#<pRp+01E!#<s-p+01B!to%w!s,%_O2Q1hQ!#A]&!uL%!tA'}!tAYG!tA3D!tA0!#BE&m!t5-O2O2!#B;$Q!#B61Q!#>\Fp+01FO4Q1xO4!wK%!{j$p,5Hlawsg00i?Q1z!#Ko%!sb&Cl!t1&!#AV$p,5framep,6clientO8g00jRS2cg00jm!sf83envO5S2dQ!sL$lC!sL@e!sL%mU!tW@O5S2f!sP%nm!ss:4S2g!sI$10@!uOKO7S2h!s[%1X!s[CO6S2i!sS%2k!uK@j!sL%4=!sL<!tO+6S2k!sT%5W!#PC&Cl!sE+3S2l!sE%70!sE9m!sE%8J!sE7!sB%9c!sB=;=!vGB!xh'6g01<V!uGD!sW,7O2O2O2S2nO2S2oO2S2pO2S2qO2S2rO2S2sO2S2tO2S2uO2S2vO2S2wg01>1S2xQ1zg01?;S2y!tCDQ11frfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf_f]Q2>Q1iO1S2zg01@OS2{p+01Ap+01CO2Q11!|lHf0!|i&S2|Q2XQ1=g01AbS2}!sP7S2~!~R%3O3i212g'!~7$1g01C3S30p+01Ip+01Gg01DFS31!#3U&!}|%2!tq,f~f}f|f{fzfyfxfwfvfuftO@g01DhS32!tM3Q31Q!#X}+!s{%O2S33!uW-!t9,@!uB$!#5+KIO4O3S34!s\'!#:f$!#:C'6Q1WO1S35O1S36O1S37O1S38!sO'c!#;7,39O3S3:!uf%3O3O4O2g01F7S3;!tI7Gg01GFS3<!sC7HQ!v#5g01HVS3=Q33O1S3>!u6%5!s$%f`OQg01I8S3?g01JCS3@!#?f&!#Vz1!s+2!s>'!#<s$O1S3A!s,%B!s,%C!s,%D!#W>&O2S3E!t%'!#NR&qO2Q21O2O2!{%$\f[fZ!sJ%!yM%2!s3,A!s3+!}]&+01@O1O2fYfXfWfVfUfTfS!t0'`Q12Q34!t%$!{z5RfQfPfOOOfNQ3EfMQ3=Q1CO1S3Ff^g01KNS3GQ1zO1O7O3f0Q2dQ2wQ2cQ2eQ2vQ!}\$Q!}WJ!zg$fs!}_@cfaQ2zQ!}J%E!xV$!}J/!|z'Q!|^%HO3O3!|X%Q!|S%Mp+01KQ!|N1J!|N%!su%p+01Cp+0!vl&!v]$!|b1O@Q!|U9!|B:D!|BQM!|B%H!s\&!{Y%J!{Y'Q!{T9KQ!{O9L!ty8!{B$M!{B+dOQQ3?Q3@Q!z85u!z8,tfsf`f_f^!z',H!z8/E!z86D!z8$]!zp%!z@%!z81H!t%$!x[5!ze&OOfRQ3EfQQ3FfbQ!z'2!yz%cQ2fQ2u!z'Q!#5t/!z3:gfe!z',I!w,$!z'>L!z'4Qp+01O!z'2N!z'%!su%p!z0'Fp!z?'Dp!z?<!z7SH!z7QQ!z7%I!z70N!z7BO!z7:P!z7=Q!z7+h!z7>y!z7,xfw!#=8$!z&,L!z7/I!z76H!z7$a!zo%!z?%!z71I!t%$!xg5!zd&OOfVQ3EfUQ3Fff!z73!z-%cQ2gQ2t!z7Q!#=57!tV2kfi!z7,M!w,$!z7>P!z74Up+01S!z72R!z7%!su%p!z<'Jp!zK'Hp!zKE!z@SL!z@QU!z@%J!z@0R!z@BS!z@:T!z@=U!z@+l!z@>}!z@,|f{!#9y$!z3,P!z@/M!z@6L!z@$!#E2+`f_!z@1J!t%$!xp5!zm&OOfZQ3EfYQ3Ffj!z@3!z7%cQ2hQ2s!z@Pp!#;#C!tb2ofm!zL,Q!w9$!zL>T!zL4Yp+01W!zL2V!zL%!su%p!zQ'Np!z`'Lp!z`E!zLSP!zLQY!zL%K!zL0V!zLBW!zL:X!zL=Y!zL+p!zL=p!#W+$!zO&p!x$,lfkfj!zH,T!zU/Q!zU6P!zU$!#Cm/!zU1K!zU$!xy5!{&&OOf^Q3Ef]Q3Ffn!zU3!zL%cQ2iQ2r!zUT!#;QL!tn2sfq!za,Up+01W!za>X!za4]p+01[!za2Z!w-%!su%p!zf'Rp!zu'Pp!zuE!zaST!zaQ]!za%L!za0Z!zaB[!za:\!za=]!za+t!zaAF!za0!x4%!#:u$!zT,X!za/U!za6T!za$!#D>/!za1L!t/'!x|5!{9&OOfbQ3EfaQ3Ffr!zd3!z[%cQ2jQ2q!zdT!#;~U!tz5wfu!zp,Yp+01[!zp>\!zp4ap+01_!zp2^!v4%!su%p!zu'Vp!{+'Tp!{+E!zpSX!zpQa!zp%M!zp0^!zpB_!zp:`!zp=a!zp+x!zpAJ!zp0!x@%!#;A$!zc,\!zp/Y!zp6X!zp$!#Dw/!zp1M!t/'!y0A!{T&OOffQ3EfeQ3Ffv!z|3!zs%cQ2kQ2p!z|T!#<VU!u-A{fy!{0,]p+0!#j>$!{0:`!{04ep+01c!{02b!vL%!su%p!{5'Zp!{D'Xp!{DE!{0S\!{0Qe!{0%N!{00b!{0Bc!{0:d!{0=e!{0+|!{0AN!{00!xL%!#;h$!z{,`!{0/]!{06\!{0$!#Eg/!{01N!t/'!y<M!{x&OOfjQ3EfiQ3Ffz!{<3!{3%cQ2lQ2o!{<T!#=1Up!u:I@f}!{E,ap+01c!{E>d!{E4ip+01g!{E2f!va%!su%p!{J'^p!{Y'\p!{YE!{ES`!{EQi!{E%O!{E0f!{EBg!{E:h!{E=i!{E'p+01A!{HAR!{H0!xX%!#<@$!{;,d!{H/a!{H6`!{H$!#FZ/!{H1O!t/'!yHL!|8'OOfnQ3EfmQ3Ff~!{H3!{?%cQ2mQ2n!{HT!#=aUp!u:I!{W$B!{K,ep+01g!{K>h!{K4mp+01k!{K2j!vd%!su%p!{P'bp!{_'`p!{_E!{KSd!{KQm!{K%P!{K0j!{KBk!{K:l!{K=m!{K/E!{KAV!{K0!x[,!#<a&!{D,h!{Q/e!{Q6d!{Q$!#GG/!{Q1P!t5'!yQL!|A'OOfrQ3EfqQ3!y[$C!{T3mQ2np,5Hcstkg01LcS3QO!$AW%p,9c!$BU&Q3QO1O2!sQ-N;S3R!sQ9R!sQ2OSS3S!sQ9SO1O2g01Pkp!#=r$1g01R?S3T!$,2$p+01oO2S3U!sf'Q2_Q3U!s]&RdS3V!w[,]O2S3WQ!$C{$!sS$3W!s1+1sO2S3X!s4'r!s],_O2S3Y!sG$O2!$NT$!s+%g01SUS3ZQ1\Q1^O2S3[!$-K$Q1\O2S3\!ss'^O!$-d%Q1_!si'S3]!s/'^!sN'!s\$_g01T=S3`g01TYS3a!t,%f1!}e$000i222Ha!}q$2S3bQ3_Q3`!si'!t{$c!tt+!sI$dQ3VQ!$1w&p+02!$,x+24O!$1}1S3eQ2^!v@,e!s1+2!uY$f!v@,!sy/4!sy,6O2S3g!s|3h!sf$!v_1Q!vZ%2aO2S3iQ!vO+2a!vO+2b!vO,j!s/'k!uj&!v:%2a!v:,!v4'l!v402bO2S3m!v41nf1g01U=S3og01UWS3pg01V=!wP'O2Q3\eS3qO1S3rQ3jf5Q!s3%sQ3]Q1!$V'-vg01V^S3tg01WJS3ug01X6S3vQ12g01X_S3wQ12Q28O2S3xQ!s?$Q!s:&7O2S3y!s:1!vb$z!s:14Q25O1O!s6+5O2S3{O3S3|O3S3}O3O3g01YHS3~O2Q2>Q3tO1O3S40Q13!s3$g01Z4S41Q12Q!s+$g01ZRS42Q12O1f4!s;+[0S43Q12f4O2S44f4Q!sJ&O4O4f1!sN%Q!sI%3O2S45f2!sI,S46O4g01[NS47!s:$g01[lS48g01\PS49!s;'];S4:g01]ZS4;Q4;g01^:S4<g01^ZS4=Q!sQ&Q4:Q!sG$Q!sB$_>S4>!tx%_iS4?!wK$OO2S4@g01`LS4Ag01a3S4B!sA$HO2S4C!tb$aVS4DO7S4EQ3=Q4;O1Q48!t57Q!tL9Q!tG$Q4@Q4AQ!t,&6!$<V$4FO2S4GO4Q!t0%H!t0aGQ!u<$b6S4I!s7$!t;%7O2S4J!s4'!$NN%2S4KO3!tH+L!tH_g01bYS4M!tB$!vy%VQ20O1S4NO2S4OQ4CO3!uu$K!t@+P!t@'g01c<S4Q!tEWc`S4R!tE$JO2!t/$!tM$2!uV$S!t:&!vTBS!s^$@!sS&O7O8!s$%g01dC!s_,<O2S4Tg01def0f2Q!~c$eWS4Ug01f7S4VO2S4WQ1NQ!s9%Wf0f2O2Q4VO3dg01gC!z3%f1O3O4S4Xi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x!$=a$7i284__x!#B}$8i294__x4!s4$9Q!#4#/jQ1Of2O2S4Y!s3&!}g$ZQ1jf5Q1pf!}U$!#7i%UQ4Nf5O2S4[f4O2Q2cQ1jQ2]f4O1!w'$!s5$1!|X$!#7O0!s+2126!s+$7!s+$8!s+$9f0p+01R!#>&3!$Z<,Q1qO1!#<G+fO2S4\f;ftfwp,;Hstk_strlenO8i2:7__arith!vN$:i2;7__sat16!s7$;i2<!s7&3!s7$<i2=!s7&2!s7$=!s='>!s=&4!s7$>i2?!s7&5!s7$?!sv'@!s=&7!s7$@i2A4cstr!s4$A!$d&&!u5%!#Cy5\!#Cy%S4]!w8$4]O3g01gbS4^!s^$UQ3W!sH&_!s7$!su%rf0Q!$\v'i2B1z!xW$BS4`Q!#@v,20O2S4a!#@v-4a!#8]$!#@q,^O2S4b!#@q-4bO2Q!#@f7`O2!#@c5Q3[Q3^Q3bQ!#>v43!#={+5!#>v34c!#>v-4cO2Q!#>k:5!sn,7O2S4d!sq1!#>h7iQ3kQ3lQ3nQ3rQ3jQ!#<u'!#;/%!#;&&!#:4%!w-$eQ!#9v%!#3;A!#5B$Jg01h@S4fQ!#5P+{!$^1,4gO!s>+sO2S4h!#<a%hcS4i!sl+Q4SO3S4j!#4^'TQ4X!~t%!~h%!~_%!~W%!xw-Uf0g01iJS4kQ4g!t1&lO!s@%!yO&mO3!}6%f0!x7,gO2S4nO1!|7'C!{-%5!t=%Ci2D!s7&0!s7$Di2E!s7%49!s7$E!s='F!sN&!sp%Fi2G!s7&!|_%G!sv'H!s=&!u@%H!|/%!u=+Q3WQ!u-$4_!v<$igS4o!sA&4b!sA$S4pQ4`Q!|#&rQ!zq+!v'&f0!{t$S4q!{r%fn!sL$p!sL$g01jC!sp$gQ1s!|20!vB$r!|20r!|2'!#I9%!#FV&Y!{};a!{}H!#FN%!st'h!{T>6!{T,8!|D3!{QO!{N4!#BM$Q!#BA+jdS4s!#?PUhQ4i!#;z,6S4t!zt;!xT's!wg&ug01kHS4v!#Hj%4wf!y|%:!yC%!yq%!y}/!yr%!yg/!y\/O4O6!y?&21O2f0O6i2I1!sD%I!#6{/4_O2O2S4xf0O6!#6L'Q4x!#6M+!wK%!#S/%!#VMH25!$T3122O!$T3&!#@4$keS4y!t>$iQ1e!t$$2!$Sz'!$[d'2!$J:-p+01mf0O4S4zO3O1S4{!u[${!tc-2Q!sB$2O4!s|,+01n!y\%1nQ1ZO2O4S4|O3Q1dQ1iQ4|!$UKZ26O4S4}!$Kc$4~!#9V$3S50!#5$%l?S51!uZF4~!uE$5!~;$52!uE1~!uE&!u$@!tI&O3!~l%!t3'4}O1S53!~p'!w0L!ue:7!$NG&54!u#%5!u#$5!u#0!sB$!wF/f0!#6z$1ZO2S56O4S57O3i2J1ApB012JQ3o!tj/Q5!z0$53!wr&!#Z5$nfwO6!uX$!w|B4zQ!wG%O3!x3$dQ1=f0!zA%3Q!z2&=!yn220f3O4f1!t,&=f1!xrL9!v3+8p+02!tG%!t5+58!s{/!sG&f!tn$i2K2Hx!uy$Ki2L1!s1%Lg01lYS59Q1=p+02!tW6!v,%1!$ti'54!#7\$!tI$S5:eQ5:g01m!uO%!up$ft!zO$nL!sY$!xv-+020!#6`%0!$N>39O1S5;O1S5<!$N0%5=!xI$2zO3!#dQ$!t-&!#U?$!#:>&!#33R9!#33%!#X>$wO2S5>O!#:c&3Q5>O3S5?eQ5?!#:F/6O2S5@!#:F-5@!#:F$!sK%!#8{&S5A!sK0A!#Cw3eO2S5B!#:x-5B!#:x14n!#:nE!#FT:hO2S5C!#cR%O2S5D!t:0D!#<46!sm6j!#d>'S5E!#<O9!#EB0;!#7#+=!#EB35F!#<l-5F!#<l==!sn,?!#<lWf6!#[=$5G!#EF:!#E<,!#VH\J!#SQ&5!#V5+5HO8!#Dm@S5I!zl$jQ1Of0!v0'f1O2S5J!#Nn-S5Kf0!$jr&!v+$CO2O1f:O2!#=E,H!#=ELi2M!#D4%!#M\$Mi2N5cstr!#>=$N!#=e$i2O5heq_n!s5$O!#Ae&gO2S5LeQ5L!}1]:!}1%S5MQ!#J_$!}4$N!}4+4Q5NO3S5OeQ5O!|g+!t+K;!t+'P!}70P!}\/:!}\+Q!sK0Q!}\'4\!#NH/\!|;25C!}O^i!|`+O2S5R!}L0R!}LJk!sj-!}IF<!|Y,>!}I5S!}I0S!}I>>!sn,@!}IXQ!}B%5IQ!{<0!xJK!$pu%O1f;!{d[!{Y%!{P/!{G05MO2S5TeQ5TfpQ1up+023p+025p+01dp!#vA&Pp!#r|/R!#;x722f5!%1cI!zx&!$r,&25O3O3p!#y[&QO;Q2c!#z7%!#z#&!tG?3f6!tGN<!tG-!#@~$!z0+5B!#ud,c!tZ%7!tZ$!$l~%!#{]>eQ2zO7g01oaS5UQ1!#{%%2!t7&2!sT,O4O2!#}&Sgp+01fp!#{'&dp!#{'Xp!$'d4!vy&!#}&&!xk$27O!#}&;28!#}&22=!x@$!#}&02:!uj$!su&p!yq'!s:$!sF$0p+01op+01np!#}n&lp+01kp+01jp+01i!#}&Q24!#}&O2=O4O3S5V!#}&-2:!#}&@2;!#}&82<!#}&;2=!#}&-U!#}&74\!z:-!xQ,!$&K,!#|n'!#7s$W!s6,5!#|~424O1!sr%!#|SA!#};/5V!tP'!ybP!$,z2OOp!#}=$!s5$B!#}M%S!#}M0!~?,!sj$!zI%!~?95f8!~?N>!~?-8!~?14n!w'3S!~?4!$=J;h!~?$Q!~:/!{=$9!su%!$5@%!#i$$!sw/!}/<i!sw58p!|G+!sO&O4!#31S!|N-!u-$p!#3Ek!wp%!#31+9!{v$!#31=<!#313Ap+02?!#311>!#31$!su%!vw+6p!#3E&!x:$!#3EA!#31R8!#31PA!#31$X!#31/>!#31A?!#319@!#31<A!#31-Y!#31-5!|\$!xA,!#9{,!~i,<O2S5Y!s6,9O2S5Z!~|48!~|'!$78A!~|1X!|I'!yUP!#3x2!~|%G!~|&F!~|&W!~|3!|O,!#3~;k!|O5!yT$=!tt%!$7=%4f!vR$^!sq+Z!#3l8;f>!#3lMD!#3l,>!#3l0!#F7'm!$5u/!}M$Yf5O8g0213S5[Q1z!t^$O2g022@S5\!#Bc%=!yS$p!{B'l!uD+!v~,\!u;9<f?!u;NE!u;-?!#Bc&!$\O$O;S5]fzO2Q2SQ5]O1Q5\!#7Y+!x[,]!ty+!}B$m!sc%7S5^f|!sc&^O1g023S!#Xi5?!#H:%?Q!#XG,S5!t$%!v5$4eS5`Q5!t:+1]O3g0262!v[&^!sL$7DS5a!s8'!s=%3g028QS5b!#6;O!#@3Vp!#6cH!vR$^!#6;+Ap!#R=$!#6;;D!#6;3Ip+02G!#6;1!%/y$!su&!wT'2!#?^$p+02<p!{~':p!#6c&8p!#6c0!#6;R!%0&P2IO4S5cO3S5d!#6>/F!#6>AG!#6>9H!#6><I!#6>-aOQ!$@J:22!#[2,ep!x^0!#;A,!#6H+DO2S5!$pc+2AO2S5g!#6X3@O1O2S5!x~$!$UZA!#6[0d!tY%!yd$!yxP!#KI+!#7n$!#6^$O!#6^%N!#6^%_!#6^&g029gS5jQ1KQ1V!%Gg&!%241!s%2G!%2F3!s/-!#cB$S5k!%25'1S5l!s3,!s$9S5mg02:JS5nQ1KQ5mO2O3S5og02;=g02;iS5pQ5jQ1I!tu'8O1S5qO1S5rQ5n!s?&!t8$2O3!sQ,4FO1S5s!sI-k!sI-5Q1}O1S5t!#ec&AO1S5uO1S5vQ5nQ5tQ5v!tZ%wO4S5x!sN$!tI$yQ3?g02<US5zQ1CQ!s+@g02=B!%3G$5{!}h$C!wd%2S5|Q5{O4!s;,VO2S5}!s;2[O2S5~!sy'!si-hO2!sQ$S60!sV-21O2S61!tW1!s\-l!s\+2!s;,ZO2S63!sT6d!sT&O4!t1'Q3EO2S64!uf7!s_-TO2S65!t8&6!sa&5gO2!sR6f!ta+7!uo/]O2S68!t0<j!s\+9!s;,XO2S6:!sT6RO2S6;!uB&S6<!uG%F!x&=!sb-UO2S6=!t;&>!uB'f!uB8g!td+?!w[/0O2S6@!t0<k!s\+A!s;,YO2S6B!sT6SO2S6C!uB+D!wa+5e!tb,!t86Q5i!t6&!s6'h!u:8eO2S6E!t_&F!wY/\O2S6G!u=<iO2S6H!s_&I!s>,WO2S6J!sW6QO2S6K!sW&L!y}%!%NX$!#RD%!#p8,GQ!%>o+S6MO2S6Np!#5/%g02=oS6Op+01_g02?3S6P!#?9%AQ2_Q!%ed9!s%~!s%~!s%~!s%XO!w],Q!#8,36R!s95S!s95T!s93!s$~!s$hS6UO1S6VO2S6WO1g02@;S6XQ5hO1O3S6Y!#L6+S6ZQ3oQ1DQ1LO1S6!$}K$LQ5oO2S6\!#lq$6[g02ADS6]Q1zQ3EO2Q6\O3dQ3oQ4Ug02BFS6^O2S6_!$C+&2BfS6`Q5oO1Q6^!sR&1DQ1<g02CfS6aQ12O2S6bO1S6cQ31Q6bQ1eQ!s?$Q5xQ5yO4O2S6d!tR&cg02DRS6e!s{&dO3dg02EC!tb$!uF%!|r'F^S6fQ1BQ5gg02GCS6gQ5t!s7$wO3O3S6hQ2<g02GnQ2<!#lC%5hO2O2Q6YQ1Fg02HkS6i!t~%J3S6jQ1FO2S6k!ts$j!sJ%J\S6l!#7N<!s+$6LQ6J!#50$6GQ6I!#6y-!ux$m!#4b;mO2S6n!#41%oQ5~Q6FO4O4Q!#;%1!#8G'!#D#'!%^_$!#86/1!wg$pQ6D!#9VE!#>$/!s},E!s}%0O4Q!#=]'62Q63Q66!#<u,!#FG43!#p,-!t@8!s`0!#nANJ!#nA%2!#960!#Fr2AO!tM$Q67O4Q68Q!#<U$!#7w$PQ!yD%!#HR'5yO2S6q!#Pz$OQ3FO5f0O4O!$J3$LQ6ig02KES6rQ6ZO2S6sg02LL!#OC%_!#8%$!%k70p+02H!%k:=B!#KZ7p+026O5S6t!%k15p!#|w%1!s>2Q!%tS7!sv$!%tV9Q!%tQ4!sU'!sS7F!sSF!%tRB5c!%t>9Q!%t94!tZ?H!tZN!#vl%!s>7=!t'8I!t'F!%pJ78Q!wx$!%t94p!#dj$!seB<!se4=Q5Y!to/5Z!s40W!u36K!veOL!sSMp!#q1$!u91p!#lQ%!vx5;!si:G!u|DO!u|,!%sDVS6uQ6UQ2QQ6hQ5hf|!#9y%22O1Q31!tF$QO2O2S6vQ3og02MgS6wQ2<O2S6xg02NFS6yQ6h!#C4'5vO2S6zQ6Wg02O^S6{Q1CQ6h!vd&!#5H&!#Jk%!&+\$!sA%6zO2g02P<S6|Q5gQ5tQ5wO3g02QSS6}!t,,O6g02RnS6~!s:'Q6U!$'a%!tM$70O4O5O<g02T?S71Q6sO1O;g02UQS72Q13!uX%6uO!s3,!sf&=O2S73g02V_S74!sD'p+02Bf0Q2_g02WkS75f0O1O1S76Q5=O5g02Y=!#52%ap+02Cf1f~!s>$ZRS77!$Wd%1Op!#[s&j!vP&C!#F^>6U!#@F378O1S79O2Q2bO2O2O1f0!t+0D!t+/DQ!sQ-S7:eQ7:g02[]!tz&cQ!#H7'EQ6VO2O1S7;!#4I2!s}%!$&X$7<f8g02]8S7=g02]T!sp'!sj$f3!yf%g02^lS7>Q7<!#?Y$AQ!yX$Q6wQ7>Q2Q!st$:O7Q5[Q1zQ!#Ir$cQ7;g02`9S7?!s`$O3!y%$aG!t3&dp+02Ff4!zs&!tu6E!tu'@p+01BQ6vQ6xQ7=O;!&/O$!t8&d!un,F!un&Q7?Q7@O1O3!s<$g02b\S7A!t;%7@O3O4Q!yR-7Af5!tU$!tR5F!tR%!#4J$!sU'3Q!yd1Hf0Q!yS&Q!vh$clp+02IQ5=Q5vO3S7BeQ7B!$3x\R!$J82OO!$J8&S7!zA$NQ12fLQ7CO3S7DeQ7Dg02e7S7E!$/p&!v?$K!v?$S7F!yo&!s>,!|{%G!wj$ebS7H!#g8$!sL$2f!$oE$L!s4%Q12g02fGS7IQ1jf1f0O2O1i2P1y!sM$P!sS%S7J!t/$O!un'OO2S7KQ7FQ7Gg02feS7L!t4'!s%/U!t@0!s19U!sS&!t%$g02gK!tg+gnQ1U!td&4O2i2Q1m!s]$Qi2R1n!s1$RS7M!un$!us%!sl$!s1$O2S7NQ6VQ5vg02hRS7OQ6w!tk,2_Q2_!tc:6w!u`&2_f0O1!#Au&S7PQ6UQ5vQ70O<S7QOBO<g02i7S7R!~M0!tL$S!~P,K!~P$S7T!$sN$7UO2Q2cQ!sI15=!~s-Vg02i^S7WQ7SQ7U!sQ2!tz-5=O1S7XO2S7Y!sd$g02jGS7Z!s_$SQ3op-0Q7S!yr$!s1%Q7SO3eO3Q!y2=7JQ7TQ7YQ!xG_!w`07NQ79Q7XQ!wNN7PQ78Q5=Q73O<S7[OBQ2bQ2b!wd'!vj$\!$Tf%!s@$O3eS7]O<O6f6O4Q7V!$<W/PO2S7^O!$<W,7^O!$G512>O2S7_!$;S-7_O!$[/82@O2S7`!$<q\2A!#J~%S7a!xf%!$eO/7b!$<tH2C!sm+c!sm%d!$<zET!#44+VO2S7eO!$<}07f!$<}-7f!$<}=V!sq,!zH$!$}Q27h!$='N!$GGvg02jmS7i!$GL,7j!$u9+!$H+E!$eq'?Q!#@a%O3S7k!$^0&8!$e{ET!$H1%S7l!#7['f1!#7X%m!v<-126!$Td$Wp!$k+$!$?IcAi2S3HB!$H$$SO4!$?R/!x3%J!#<b$2Q4^Q6wQ2<!}^$j!xT,L!#9j%n!#5n'!%&:%012R!#;Z\S!#;Z2P!#;Z,o!#;Z'MQ7oO3S7peQ7pQ!#;U%UQ!t\$!&=?$7qO2S7r!tc$!u/2!w%%s!%,W$7t!sI%!#5U@rQ7t!#5UaQ7nQ7s!#6BeL!u<%!#:|'LO2S7u!#:|$Q7QOBQ7qQ2^!#6ZQ2<Q2^!#6J&!v7$vO<!#6b'7\O<Q7R!~]'n!~h,sO2S7w!v]A!#>n$7KQ7n!wK+!sK-5vO1S7xO2!v;m!v-%7x!v-$O<f1O4Q7wQ!#=01MO2S7y!y4%!s6$!#=0%z!#9D%{!#=0%!sI0!#=0/|Q7WQ7yQ7{!sL2!#<s$}!yr&Z!sJ$y!#<n&y!#<n+yQ7y!#<nFzQ7}!v=f!s'%!yR,MO2!#<x&!#<?+!#;z%8O4Q7|!#;z/RO2S7~!#;z/~!#;z&!#;A%!y-'`!#;m:BO2S80!#;mE!#:V%!sw'd!#;EIEO!$Q;C7!$p{/7!$p{>X!#48+ZO!$Pj]!#:eu!#9z01ZO2S81O3Q7ig02kTS8!y5$!sD&\O2S83Q15Q1]O1O3S84!$yF&!#;>H!t<$7k!%/i&^O2S85!%1,$!t7%83Q1BO3S86!#;LP56!&F;%!#7h$m!wa%!%<V+!#;H-Yp!$vO$!#;Hd!#;A$i2T4dHa!#;O$T!#;O/UQ7FQ7q!tY&e!{j%Q6X!#PZ3JO1O2S8!y&$g02l7Q!s2$6!sl,!&JX&Q7?Q2=!sE%!#Q6$!#F5%88eQ88!#6{%7nO2Q77!#FG%7nQ7sO3O1Q3=!&>A$89Q1D!s1$g02mG!zf&N!#<}$8:!t<3!t}3M!tI&!#Bj$8;!sc$g02n\Q31Q!#@[%!s1'=O2!tF$2!tN&2O1Q89O5S8<f3f2g02ohS8=!tz&8:!t[+5vO2S8>O3Q2c!$vI&UQ8:Q8;O2S8?!sO,=O2O3S8@Q2cQ3`!s+&3`O2S8AO2S8BO2f1Q8=Q8@Q8BQ6{!sr,!}z%UQ8>!zN&C!s}+1UQ5v!}V&S8Dg030CS8EQ!#64,f0!sF$i2U1t!zO$!tn%>f1O6g030`S8F!uL$DQ8Cg031<S8G!uT'Q2^O3O4O6Q8=Q3`Q8AQ7=!s2&3`Q7=Q7=!#|\&g031_S8H!sb%8:Q8?Q8<O4eO7g032j!v5%!sD&<!#Wj0!#b8+<!#6:%!#b{'p+02:!sI,!$U0$!s62<!s62=!s62AO1Q!&bR6!#_Z24NO2!#Xl,Q7a!#Xj$4NO5!#Cr\Y!#Cr%!#K3$wO2S8I!#Ch'SQ8IO3S8JeQ8J!#?a&!#7<&R!{T&K!{TCQ!{T'S8L!{W%MO2S8N!}-&O!s|2!{b$8M!}N+P!#=+@8N!sc/7xO2S8Q!sM/8MO1S8R!#@hcQ8KQ8Q!#>>eR!ty%!#>>'RO2!#A_,Q8MQ8!#I3&!u,$!~7&MQ8RO3e!#>`/f6O4Q8P!#DD+!u~%S!wa&SO!#\z0S!#gq%S8T!#D[I8S!sa+!#DKi!#K$$!ut,S!ut0O<f8O4Q8T!#DU2TO2S8U!yA%!s6$!#DU$8V!y<&W!#DU$!sI15=O2S8X!#DX&8YQ7WQ8UQ8W!sO27XO2S8Z!#DX'8UQ8U!#DX%8U!#DX'!s=$!#DXE8VQ8Z!vJfT!tl%!vJ+!u{$[!#D[;?O4Q8Y!#D['!}E:T!}E,\O2S8]!#Dy-8]O!$os2ZO2S8!#ZB/8!#ZB4HO2S8!#ZB/8!#ZB;JO2S8!#ZB^K!#E4,S8a!tD0a!#ExIM!sj+S8!yW$c!#Z?E^!#E_+`!#E_2S8d!#FO-8d!#FO=`!sn,!tJ$!#[/28f!#FUAg0349S8g!s|0a!s|,c!#GM7Q!'&S&Q2^!%7Q$8hO1S8i!s<'!ss-b!ss,d!ua5jQ1UQ4kQ2^g034ZS8kQ8j!u&&Q1r!s3'S8lO2O3!u6%g0357S8m!sC%Q3oQ3pg035!sN$n!%Zy&^O2eS8o!#@C%!vi%lO2S8pQ1TQ8l!t3'7=g036DS8q!u,0c!u,,eO2S8r!u}6S8seQ8sQ8g!y4<RO2S8t!y7+uO!#L4$Q1QQ4uO1S8v!#B/&!sg:SO2S8w!sg+xO2S8y!vS&1sQ8kQ8y!z/&!vN$!s3%S8z!vN,Q8m!s>%Q!v<+1s!v<${!v<0zO2!v9$z!sv'7=Q8q!th<TO2S8|!th+}O2S8~!tL%90eQ90!v6+p+02UO2S91!us%!uk1p!#c+%92!uM092!uM-!s3&S93!uM1!s>$Q!u>193!u>%93!u>6p+02W!wK&S94eQ94f0Q3`Q3_f;f0f1O2i2V1!%d/$VQ3_Q3mpB112VS95f<Q3qO1Q3jf3!sZ&B!sZ%!sU-c!sU'6fC!sU&]!#7b3vQ3tQ3u!%_i09O2S97!s:'!%`V'!%`K'zQ3{O3S98O3S99O3S9:O3Q!%_u0!#QF+!%_m+Q44f!s1+2Q12O1f5!%L7%5O2S9;O!%_^%5O4!%-+f!%ZW'9<!%];`B!un$!tr$=!t$$!%]A$!%]6'8O2S9>!%]1'!t;Bg037YS9?!#TL[!%_v'!~c$S9@Q81!#S;$9=!%\-HJ!sS$!%\-+!v=a!td%OQ4KO3S9A!t&$>!v&3!uf^jQ4OO3S9B!u+0!saG9@!#jk&=O2S9!%``&j!%^w3!#VS@!s+$7!s+$8!s+$9i2W4__x!sF%WQ!|f24Y!%]1'1f!%n;%!&v;%f!%Am$f6O2Q1j!%]P-4[f6O2S9D!sR+Q1Uf4!#q+$9EQ4NO!|6$!sn&5!#SO$9E!#<E2!s+2!%]]7!s+$W!#XM$K!%]R2!%uJ3p+02n!#4f+_O2fup!$^q&2p,9Hstk_freeO!%Sr$!#Y;-Ci2X2z!%]v$!w#%!#YM-X!uc/!t1,X!#st&9F!un$p+02g!uq'!s3$!ut&FO2O2ei2Y2H!%]g$Yi2Z2H!%^|$Zi2[2H!%7`$[i2\2H!xD%\i2]2H!xV%]i2^2H!#[B$^i2_2H!%Un$_i2`2H!#Zb$`!s+$I!u,-!%0ARS!s+$Ti2a4dHl!s|%a!s+$Og038=p+02QQ5=Q1UQ8!%XU$Q4NO4S9GeQ9Gg039!$/2%20Q8KQ8LQ2^Q7cf2Q4NQ7vg03:]S9H!#<1&KO2S9IQ2cQ8OQ!#U{$R!s^$!#Uc$S9JO2S9Kf3O3Q9HQ8OQ9Jg03;8Q9IQ!s>%O3f1p+01Og03;!$,0$Q5=Q7cQ4!#WR%f0Q4WO8O>!$01-20Q6PQ8KO1Q8LO3!tr$O4!#T}\[!#T}&!%ER'9LO!#T}&UQ9LO3S9MeQ9M!#T}2T!#PB$9N!#T}BS!#J^'9OO2O1S9PO2S9Q!#rD4T!#Tz$9P!#Tz&9R!#MN@9Q!sc/7xO2S9S!sM/9PO1S9T!#Tzd9NQ9S!#N`l8[!#Tp-9PQ9!#Nt%Q!t{$!#Am$!s=$!#Tp38O4Q9R!#Tp2U!wT&UO!#Tp0U!#Tp&9V!#TpI9!vo'U!#Tpj!st&!#QL'U!#Tp2:O4Q9V!#Tp2!uF$W!#4B+V!#Tp$9!#TM$S9Y!#Tp$!sI1!#rG-9ZQ7WQ9WQ9Y!sL27XO2S9[!#Tm'9!sM$!#Tm$9WO!#Tm&!s=$!#TmE9XQ9[!vGfV!tl%!vG+V!#rG=AO4Q9Z!#TjBV!#g_+S9\!#TB-9\!#Tg3\O2S9]O1S9^!sN-]!sc%_Q3VQ!#T4%S9!&%K&8!#s8;LO!#r#6S9a!#Tc2!#SO%S9b!sz'c!#TAIO!#s;@S9c!t-$!#Rz$S9d!t-'!$/-%8p!sT1e!#rf:p-0Q!#ri@!#B[:!%z_T!#Dj%!$-b'!#sUI9CO3S9fQ4AQ9f!#B\'g03<cS9g!sh7f3O6S9h!%mqBi2b4__p!%yX$b!v$&1M!}_%f0!%P='Uf0!#D3%iQ9iO2O2!#MF$!#AV'bf0Q4vp!#Vj$!t0$!%GVj!#>;%!s+$!#>3%!tp+p!#aw'!#@l-S!ty&jQ9j!yS$4vO2S9keQ9keg03=GQ!%&'4SQ9j!%%y&9l!sm+3eg03>UQ!s9/S9meQ9mg03?_!sp6TQ8X!sp+np!%%H&2Q9NQ9!#cC$Q8<f5fDg03A2Q!sJ%T!$EY$!#>W'7O:Q5`!sC&2!#>\%2Q6PQ9NO1Q9OO3O3g03BB!#@h%3!s'$!sG$UO1S9oQ8\fDO6Q!%'b&23!sl&3Q!sC$O3O!s8'4!$Hg+V!$Hg,!#3x5U!#3x'3Q1Fg03C!s\$Wp!#xX%2Hp+02Fp!%9-&!%%g+6Q!%0B7VfY!%0BM_!%0B,YO3O3S9pp!%&l&5f0fIfXfVf2f1fA!#Al\_!$4_2!&7Q$!#Av$q!#Av'YQ9qO3S9reQ9rQ9^Q9_Q9`Q!#5Z19bQ9cQ9dQ!#40<!#9L2!&6K+!#UW02!u'$f5!s<09;!&68-S9sf5!&6G26!#Ugb!#S9&5qO1S9tO2S9uQ4i!#Oq+!#R`C!&5`D!&4xD!&3xDP!$%oIO!#7'/!#Q|&!#Q~T!s+$WS9v!x03!%\M&4m!'LQ%Of3O2S9!$<^$O!#ZO$xQ1jf6Q1pf3!#RE&!#dw$Nf6!#Qc+!&0^$!#QY=!#Q_CS9yf0Q8~p+02@!&0JD8|fg!%=L$cp+01f!&0E1!#7~$!$'odOOC!%<_%!#3CG!~F&f0O;Q!%9MRJp!$i%&!t/$G!t4+Ep+02Dp!%7b&Bp!%7q&@p!%7qH!#3~$!%9M+Xp!#p0$!%9M;[O!%9M2`p+02^Q3!%9M/]!#Tc$!su%p!#Dj&!#Lw$p!#;;&Rp+02Qp+02Pp+02Op+02Np!$8`&L!%9MRW!%9MP`O4O3S9z!%9J/]O3!%9J?^!%9J9_!%9J<`!%9J,28OQ!$r|<!$rT$?Q!$tH%Q!$to+!$ti+2?O2S9{!$ti$9|!$uJ-HO2S9}!$r]7p!$NA$S9~!s_%:0!$sm+!sJ/;O2S:1!sJ&2!$uh7A!$ti2X!~X$!sr5=O2S:3!sr&4!tw/4O2S:5!tw<AO2S:6!s_&7!s>+1oO2S:8Q6IO4S:9!$vj<!%4R&!tq,[!tq:>O2S::!t8&;!tq/GO2S:<!tq<BO2S:!%2;%:>Q6@Q69O4S:?!$wP=IO!$wPT9zO!$v~CWO1O2S:@!uX8<O2S:A!tw&B!uX/3O2S:C!uX<@O2S:D!s_&E!wK,nO2S:FQ60!$3P&S:Gp+01fQ!%0g$eQ3Ff1!$~u&Q!%>h>!%>k7!sG/!%>h,20O1S:HO1S:IO1O1S:J!s,%K!$ia2!s$3S:LQ!%>d$:LO2O3S:Mg03E0g03E\!%>6%!%>--!sx$!%>Q,O!sA-!tN$N!%>L-GQ1|O1S:OO1S:PQ:NQ5nQ!s/$!t:%QO4S:RQ5yQ3?Q!vH'4UQ1Cg03FNS:SQ1BQ:@Q2PO3S:!%C\'V!vF=GQ!'M/$!uU'UO1S:V!s6,WO2S:X!so4!sc+CO1S:YO1S:Z!s[,[O2S:\n010!s#$20000S:]!x@5O7Q3oQ!%-L':MO2S:^!#E%$6[Q!%-G$6NO2Q:^O3dQ!%-7&Q6`Q:M!%-2-!%,r4!vG$O!~|$_!sx&cQ6e!s^%:_O3dg03G;S:`!~E$iQ6rQ3?!|Z7!~l/0Q:F!|N%:CQ:E!{j/IO2S:a!{j<DO2S:b!{j&cQ6mQ:B!#5j7!#3w3Y!}k$!#3Y05O2S:dQ:?!#4h=o!so3\O2O2S:eQ9|O4Q!#8+'!#7f$6A!%+I68`!%+?za!%+?HX!#4?$fO2Q:4O4Q:5Q!#7U$!%+B$g!&Ls$fQ3Ff2!%ZV,!#z\$P!|+%Q!|#'g03HNO3!%+v%6NQ6gQ:P!sB$Q!#Og$!s?+qO3!{#-101Q:]g03I3Q:TQ6MQ:WQ:[Q5y!}V$Q!#Mt%:WO!&/A&:[O2O9O4Q:TQ4UQ3oQ4U!#V?$!{#$!t`&f!}a$f0O3!tx$!sA-!u~3ZO1O2!sT,!%e_Q!#A@-p!$ht&!#D7h;p+029!#C{+\p+0!$/v$!#C{9_!#C{3dp+02b!xo$!#B_+a!#C{$!su%p!#D$&Yp!#D7&Wp!#D7D!#C{R[!#C{PdO4O3S:g!#C{/a!#C{Ab!#C{9c!#C{<d!#C{-<!%e_$!#4VAAQ61!|e-p!&5Y%:hQ:!%Ni/LO2S:i!~33:<!#4V%jQ:dQ9|!#4V6!sS,8!sS&kQ:eQ:!%MW-28O2S:l!#3:7p!$Wp$S:m!se&nQ:CQ6o!~:%!%:WA6@!s[&!#5:3_!#6'$>!tT/KO2S:p!tT<FO2S:q!sw&rQ!#D{+{!#8;&!#5p,8b!#5`L:g!#56D[!#56$sO2!#9E17O2S:t!t,&!#9#$62O!%Kf,j!#53$f1Q:XQ!#<]2p+01iQ3Ff5!%iC-i2c1KpB112cf1!#3u?Y!#3u'S:uQ4VO3Q7K!$4P&O!#ht&PO2S:vO3S:wdS:xQ:w!&Pp%:!#UZ$!%DS$3JJS:y!#iP-!t7-\O!$6&$:zf0O2S:{!t;$!~}$Bf1!$mX$6!ty'!sk':!&K5%2S:|!tk%!&RN$:z!tE+Q:y!&R2$2S:}!sz/0!tK1g03Jg!s94LC!s91!#^|\e!#^|%8!$Oi':~!#^r'_Q:~O3S;0eQ;0!#n]/bO2S;1!#o&-;1O!$DF2PO2S;!$<'&!sN$;2!#me18t!#mC5!#nT3y!sj/8y!#nQ@91!$:~&;3O!&4tFf!#aq+!%HJ$!$@|-;4!$C_-;4!$C_=h!sn,j!sn3!$CYA!#b><!$9l/g03MSS;5!s1%N!+B:${!$52&;6Q97O3S;7Q!$9\E!#b}%!#c;1!$9r,!#bt&f4Q45O!&rP1!#c$e5;O2S;8Q!&^g+!$7X,5qO2S;9!s4&:OO2S;:O3!$d{&wO2S;;!$9;J!$;GF;9!srn:!srh!#sV&;8O3Q7iQ!$gW5!s}9!$|9-!#uL85H!#uOC7iQ!$go+!#eL]Q1!#e@3!&Y|%f1f!#ko&O3Q4YQ4Z!+0v$f3!$8A$!+M/$!&o&%Q2cQ9xQ1Tf5!$#:%!#e<Xf0fk!}_,nO2!#6-O31!#6-$!#6},hO1f;fffgp!%oq&]!$8%5!#eMZ2O2S;<!#9Y,!#8G11!|%$=!#9\$!w'%!$fo$!#9Y$1f0O2S;>!sF&!wE$2f1O3S;?!vF%S;@!s>&1f0O3S;A!sd,!&jS$;B!sd$S;C!#4g%;C!x7'f2O3S;D!s>%g03N]!t@%f1n20!#>/&12!s-%!$&A$Q!s+$R!tz&;@!w\$Q!s+$R!#;C/^!uT$!tz%E!t?%!sD4O3S;Fg03O=S;G!#K;S!#eiAp!#KO\?p+02=!#K;+`p!#;z$!#K;;c!#K;3hp+02f!#K;1e!#K;$!su%p!#K@&]p!#KO&[p!#KOD!#K;R_!#K;PhO4O3S;!'zG/2e!#K;Af!#K;9g!#K;<h!#K;-@!#K;F:kQ:d!#K;1:O2S;IQ:j!s;/PO2S;J!#Gf2:p!#HQ$;K!sP,9O2S;LQ:0!#KH@C!s`&M!#J+2!$\7$:nO4Q:A!s]4a!s]&NQ!#H7'5{!#MO&S;OO4S;P!#KTE:!%sl%;Q!tN3!$[q$:r!ut/OO2S;R!sj3!sE+J!%q?&;SQ!#MQ+{Q6!#M>%;TO4S;U!#ZI4!#DE'Q!#gBU;HO2S;V!#KtB_!#A?$WO2Q:cO4Q:!%x439!%b1$S;XQ:hQ:o!#Kx-nQ:Xp+01mQ3Ff9!#K_-!#H-/;VQ!$\I$wO2S;Y!#GT'bQ;YO3S;ZeQ;Z!#GT/eO2S;[!#GT/[!#GT&8w!#F[/w!#F[1!$Yv%!$dZO9!$cd';\O2S;]!#HQ/]!#Ge=!$JB$!#GZEi!#<1+k!#GZ4^!#GZ/^!#GZ=!#<y,m!#GZ]!$7|:!#FY4!s+%ef1!#F_,!s2F!$&pf?O2S;_!&vX/!#ECb7iQ;_!$V<3h!#C-I!$8Q&4q!#BE%1O2f3!#A{9!$8B%!|z,kO1f<p+01`!%'=%!#@}g!s-$c!s+$I!s2-!s8+01!#@m+uQ6^O3Q!#U/9Q:{!sF$!#TZ9|!sc%!#TG5}!s]/!#T=1Q!#Bj,;=!si%!#BT1;>!s=&QQ;?O1!#BD&`!s7$AO!#W~&;B!sM$S;a!#B4&a!sH$D!sY'g03O\!#B,C!%U'%!tS&;`!wr$P!s+$LQ;E!sy$FO1!v=$Cg03P=S;bQ;Wg03QQS;cQ5tQ5jQ5t!#r[%!s/$O2O3S;dO2S;eO!+s/$NQ1Cf0!#6o3`!#6o$fO3i2d1b!t[$dS;g!t>%!#4A'!#7I0Q;e!~J$!sM&2!sD2!#JF%!sd&!#F?$hQ;f!wZ'Q3oQ1CQ;!$IR$!s1%Q;WO3e!t851OO2g03R9S;i!#8v11O6!#:;1!sy%!tk&6}!u'76g03RZS;jg03SBS;kQ;WQ!%w}';dO3S;lO3S;mg03SnS;nQ;WQ5t!sA$!'#{%CQ;mQ;WQ1CeO3!$/ES!$+{Fp!#F8W@p+02>!#F3+ap!#>`$!#F3;!'c]32ip!#C;$!#F3/!'c]$!su&p+02_p!#F8S!#F3R!'c]P2iO4S;oO3S;p!#F6/!'c`A2!'c`92!'c`<2!'c`-2AOQS;q!#CB<!s+$:oQ:h!#A+$:1Q;X!#C3-QO2S;r!#Cw3i!#@s%sQ;IQ:cO4O4S;t!#Ew2!#D>4aO2S;u!#DA&:3Q;U!sb%v!#E9B!#H#$S;w!sy3!$y7$:jO4Q!#Gz';KQ;LQ;MO4S;xO4S;y!s\&8uO2S;z!t29!#DD5pO!#i73;fO2S;{!#G{'!#GH$!#Cg$oQ:\!#Co$3Ff:!$'>A!&C17!s;-4FO1S;|O1S;}O1S;~!$#G'<0O1S<!$&w/!s>%2!$&{%<2O2O3S<3g03UDS<4Q;k!&B4+9tO1S<5!$&i+!sq$!$'++!$'G'5s!sm%6Q;dO4S<7!$&Y%!w'&!wz-;yQ!vt;;!$5u$Q!vQ4S<8O4S<9!vW%!w=&!$'1,!$&0+O2S<:!vv5!$%t1<3O2S<;O!$%t0:\O2Q<;!$%t2<3!$%t@!ub$O4O2S<<O!$%t,!s^$<<!$%t$V0S<=Q!,-D$!$%wI;OQ:t!|z&AQ;N!|z/RO2S<>!zT8p!%,'%!{j$<?Q:1!vk$O4S<@!}+4!|14b!|1,::Q;x!s_%A!}%C!~r%S<B!sv3!#<L%XO4Q!~z+!~i%;QO4S<CO4S<D!}%'xO2S<E!t29!sI$f0O2S<!#sp$S<GQ!#N98a!#p7%<H!#3C1!$N~$0Q!y9%oQ3Ff;!$%@3UQ;jQ;kQ;fQ;lO3Q;ff0O5!#;c%;qQ!zE'!y~7!$66<!}s8!&Mx7!+Y4$<!$6,$<J!}q5!$693S<!$6%&<!$6%$<Mg03WCS<NQ5pQ4V!}d'!&MX,<!$6,%S<O!sD7J!~E,5tQ1c!#Bn&c!sZ%PO5S<Q!~B0!xJ&!#8$B!wl%!&-|4;oO3O1S<!{@$S!#8E3Q3FQ<8!#69&!~`3!~c%YO1S<!&?A+2S<U!~h7S<V!~k1MO2S<W!~k2<:O2Q<W!~k4!$5aA!v3$!~k%X!~k0MO1Q<X!~k%WoS<Y!&<S,f:!$/t%;u!#CG+<PO3S<ZO3S<[Q2<Q1;g03YIQ1Bg03Z2!s-&Pf0O1O4i2e2bs!z}$eS<\Q<SQ!#3o%!&<L+Q6lg03[PS<]!xT$CQ<Of0!wl&!~A/<DQ!};;<!&If%<^Q!|k4S<_O4!#?2$0!uF&<:Q!&8B&o!&8B$;!&8B/Q6rQ<VO2S<`g03\@S<aQ1zf!$+K$fIQ6SQ<SQ<[f!'?s$!&-$0=Q<!$ra$2Q6yQ<[!#Tu%a!zc$S<b!s6+2_Q6SO1S<cO2Q!&,w$<[!#H>3uO2!{E%!&,w&<bO2Q6|Q;uQ5t!wU$Q!&,m$!t0%O6Q!&,h$aQ1cQ6!%D8%!sA%4O5O:Q71Q<`O1O;!#KH%;bQ<SQ!#L5>!+|oFp+02jO4S<d!&8=$S<e!#Fx%dS<f!#L[1Q<R!#Jc&!sB&2Q<R!#LE+;hQ!se+!#L;&!}4$!sE%<SQ<S!#L;$!s]$OO2Q;iQ<R!#Kx6!s^$!#Kx'!tH+6!#6M%<SQ;lO3S<gQ;nQ<S!#KP3<g!zu%!#KPV!$QRKp!#KUR!&th%!#KP'bp!#Dw$!#KP;e!#KP3jp!#HU$!#KP/g!#KP$!su%p!#jg&!#KUP!#KPRa!#KP:<dO3!#K3/g!#K3Ah!#K39i!#K3<j!#K3-B!$SU1!#@%=<eO2S<h!#?z3iQ3FQ<_!#=i'U!#=i4!#GtK!s8-9t!#<B&jO1S<!&ce%S<!&ca3S<m!#<c&!&cL$<nQ!#Gd-!$Kb-<!&c50!#<X'5r!s`%o!#G\%p!#<@/!uY%!#7::<^Q<h!#@n9!#GH4!#;^+S<qO2S<r!#A86!#;^0nO2S<s!#;^2UO2Q<s!#;^3n!#;^Ap!#;^'t!#;^/nO1Q<tO3dQ!#GFSTQ:l!#GF%3Q;S!#GF-SO2S<u!#:\2!sE+N!#GF'vQ:A!vc$O4S<w!zC3!#FN1!#7KPkO4S<x!&Hb%2S<y!#G,$9{Q!#Ft$zO4S<{!#H$B!#Ix$S<|!#H$2f!#H$$NO4Q!#J$'!#Ie$;wO4S<}O4S<~!#H$&}O2S=0!t29!#Gk8b!#<J%!tM$=1Q<F!}92!z'%1Q!ya$20Q3Ff<!#Gs;<e!#Gs$<ef0!%`u%C!#CM6!}O-3BO1S=2O1S=3O1S=4O1S=5!{,+=6O2S=7!#:J'=7Q=7O3e!s5&!#?g%rQ6qO3S=8Q=7!#9RY!$d'Pp!#9WM!#^%$!#9R+cp!#qW%=9!#9U;f!#9U3kp!#6w$!#9U/h!#9U$!sx%p!#^1&!#9ZP!#9URb!#9U;x!#9U1h!#9UAi!#9U9j!#9U<k!#9U-C!#9U'!|o/<~Q!{i2=1Q<y!#9P2=:!{@?!#9J3G!#O30G!{3916!sA7!sY'37O1S=;!#9Y2!s$5S=<!s95=!#9~%=!%oe$=>g03]ZS=?!#Zf+17O1!#:,+!sk$!$^K/4FO1S=@O1S=AQ!$][2G!u:1!s%$;}!tT3B!s3/CQ5nQ=AQ=C!ta%DO2S=E!#P>5<!#=}&=7O2S=FQ<z!#OS$=:O4S=!|D$1!#OV8!w19!s%'2Z!to1!s$3S=HO2S=I!xP5O7S=J!#;P/=>O2S=K!#;P2rO2Q=K!#;P2=>!#;P@!u}$O4O2S=L!#;P-!s^$=L!#P0$^FS=M!#;O8!vP,8O2!vM0!vJ%!#5O+gQ=AQ1BQ=DO3O3S=N!ub7O2!t5,!w5'!sPB=JO2!#=DTMQ;L!#=D%:Q;K!#=D-TO2S=O!#:52;R!#9r%PQ:3!}[$O4S=QQ<!#;w0!#;`1!#=:PlO4S=R!#=:'=S!#<?$:DQ<}O4S=T!$-OD!#?i$S=U!#=72g!#=7$SO4Q!#?q'!#?V$<!$bl$!sV%;3!$,QE!#=-,c!#=-,Q=S!#?;/O4S=V!xw%2!x4&1Q3Ff=!#=-5=8Q=7f0O5Q!$em==QQ=FQ!u}'=VO4S=W!t,$!%PS$!t+:PQ=NQ=Ig03_[S=XQ<qQ=H!~n$D!#S,%!}4%YO5O4O5!'Tg-!#;e$Cf<!%1+8bfe!%1+Mk!%1+,eO3O3Q8}p!#=Z&@!'I;2!#t83f<p+02T!'>n-=9!s@&O!'T=U!$|;Vp!#?6H!#Qb$!#?1+dp!#DQ$!#?-;g!#?-3lp!#<P$!#?-/i!#?-$!su%p!#Qg&!#?3P!#?-Rc!#?-:=R!#?-1i!#?-Aj!#?-9k!#?-<l!#?--D!$<z$!{Y&Q!#8|$!{Z43f;!z},!w^$Ef>!z}9dfg!z}Nm!z}-!wv$Q;!w#$!yS$B!z}4!y-3f?p!%&<$!'Fm2!x7$!#DP%Ef?O!'Q43!y~4f@p+02X!sq5gp!y;,Ff@!'Q-T!$h:Vp!|6I!wQ%!{z,hp!$Wu$!{z<k!{z3!|#%n!{z2m!ue%!su%p!vn'!vV$!|6$cp!|6E!{zSg!$#'O30O4S=Z!|<2m!|<Bn!|<:o!|<<30!|</H!$F8F<|Q!%,3%Q:=Q=P!#>F-X!#;P2{Q<u!#<M%[Q:6Q;KO4O4Q=!#=$0:2!#>@G=Z!#=~+\Q<?O4Q:b!t>3;r!t>&]Q9{!s=-!#@I$O!$jO=:!#uR3!$?4$<v!uY/W!uY6>!tA&^Q:D!tA-I!s=&_O4!$EX=Y!$EXN!#?,,g!#?,/\Q;sO4Q9~!v-4!'&G$S=`Q::Q=!#\T%!#4A$6!#5g%5Q3FfA!#5g/!'T8-!#:]3f!u/$Z!#3S4!|[$l!|l%IfCO4g03`mS=a!#3XK2Q=7!vC6!+EU'=bO2S=!}W$!#:D$!wt,nO2S=d!#DtV33O4S=eO3S=fO1S=gO2S=h!w84jO!tP$ip!#57WKfDp+02HQ2z!+5-D!t=$fmO4S=j!#9dJ33!#9d%S=kp!#34$S=lO3S=!s0$n!s_$!t77kfn!#:rL34!#:r,n!#K^$o!+]5$S=pQ12!xP$Q1FQ!#p12f3!#PY$qi2f3a0!,[F$f!+]p'000i2g1r!s=$gS=r!$^J:!wo%sO2S=t!vw$OQ!#:LM!$WFPp!#:[M!|/$H!#:L+!wK&!#:L<n!#:L33p+031!#:L030!|^%!su%p!$:w&hp!#=S&!#:[F!#:LRj!#9n%=s!#9w-30!#9w@31!#9w832!#9w<3!#9w-K!#9wF=_Q!%:~%Q:mQ=^!#7D-[!#7D4!sB+V!#6'&:bQ<v!#9~7!'tz$CQ=hO2S=uQ=`O4Q!%?44=O!#;F'!%3^$!#9I:9!#R9&=dO2Q=]!ty/Z!ty>U!ty'9~Q:!$|@-=c!#8s@=!'Ii'=u!#=2$:!$=h&!#<o$:!${]-29!#8O%8Q3FfD!#8O+g03b;S=!$rE%cWS=w!%Np%!%O%1Q=mQ=tQ=nQ=p!}&&!~\-!s%:2c!,xm%9!#7MQ?O4S=xO3O1S=y!~w6xO3S=zO4Q2cg03e2S={f8!#5J736fy!#5JM?!#5J+39O3O3Q=yQ!t8,fIS=|f9!s;&!$iQ$Cf!#:f&=yO2!%6|&!#5D-!s+Ai2h2a!$Mm$hi2i2sp!s2$i!s+$Q!sP/Q=rQ=7Q!#;[-p!#Jf0Q=dQ=hQ=hp!%3rDQ!#:~U!'bN<!#;:$!#;F$p+02Hp,7H!%T}$!yQ$gQ=sO3f5Q8=!y&&D!s;&4Q2cQ={Q=c!sO,4S=}!s=$|!sM+3S=~!#mV&hQ=hO3S>0O2S>1O2g03gaS>!#6<1JfDQ=fQ=s!#XO%p+01fO9Q8=Q=}Q>1Q51g03i:S>3!xy'!y3$>3!y6$!$Sc$d!yN2f1f0O4S>4!#<P8lfo!z+N5!#<P,oO3O3S>5!&XJ,!|C&f1O1!|NR5O4S>6!-&4,!%&~;!sL$!$^?,f0!z~+12RO2i2j1!zO%jS>7O!%l$$VQ1zQ=gQ!%T~'=sQ!-'K/o!{u$cO2S>8Q=gO2!wj$iTS>9!w''7Q=fQ>9!w1>!ucK4O4S>:O3S>;f0O4Q=o!vb5Q>;O1S><Q><!v0D:O3O2S>=!v3;Q1UQ=t!sD,S>>Q8=!u66=fQ>>O4S>?Q=m!&]j-=gQ=gO3S>@Q1jQ>>Q>>O2S>AO2!+K~+=jQ>?O3S>B!t$&>?Q=l!+LH-=k!sH&C!sH+p!#D<%>!}D$1O3S>EO3Q8=Q>@Q>!%h}&=gO!+JJ0=t!$d?'3!ua$!$h4$>F!#wY%2fmQ>FO3S>GeS>HQ>G!$h7-3!}=$IO1S>J!$h:+>I!v:%K!%0k/^O2S>L!%wU$>!&2v$OQ>LO!%xQ9!+fZ8S>N!&N6Ja!#N2,S>!,%U%>P!tG'OO!%xvHc!%xvA>Q!$hy13!,#/+36!s\%!$hy,>R!%yG$>S!tW'R!$h|<3!+__+3!+__FS>T!&meZ!%+GG!+vJ'!{d'UO3S>VQ4AQ>V!%yj'!+Id?>!&<>$!%xC%!sq-XQ>XO!%xB%S>Yf0!}[&=zO2!+g?&!$fD,!$fnZ!#AO%!|$%=~Q>0g03inS>Z!#:c+fDQ=m!#<Z%!s=$H!#9C%5Q4yQ>BQ1MQ>CQ>DO2Q>EO3O;!$%a%=hO!#BY%!$<t%=b!ud%p+02IQ1pf0!,2g5S>[!#3f%BQ!|p%>JQ>KQ>MQ!{T2>PQ>QQ>SQ!xVA!s%,!%73'}!%6[1S>\Q!$ns13Q12f!|:$]!%6c+4f3!%6DN!&HZD5!,#9aJ!&Hq+9@Q4C!%6Q'S>^!t$`!&FY$4C!$p73!t]K!&Ek+SO3Q!,$[,!%47ZS>_!x<04YQ5JQ1jf2!%r3$5!#50$`Q9DQ1jf4Q1p!&Dj$21!&EZ$O!&DiSS>af0!&Da@RO!+{F+!#hm&Tf}p!%nm&:!+{N2!}qkQ>8foO6f!+/]$OdQ6r!#\]_]!#8#'p!#V+'!#\W+o!$J@'><O!+Ay4kO!+5{$!#VKULfEp!~m$!#[j5=o!$r=$>5!#Im+>=!s\%0ORQ>3!#Mu%!s/~!s/JJQ1J!s/$LQ1L!s/$FQ1F!#@w%6rfCQ!+:<$!wB730!wB+S>b!w5$p+02nfAf@f!'X:+3B!w@2!#DEJGO4S>!'^g%f>f=f<f;f:f9f8!#No&!x9,3>!x9'jp!#YnIf6f5f4f3OOf2g03kKS>dQ=7O1S>ef1Q3Ff0!#e>-!v2$tf1O1!#|1/ap+02_f0!#Qr8>p+01B!#JoMG!#Qu,A!#Jo$fQ!v{%np+02\!#t83!tO%!tT%Xf0Q>b!#fk$2c!#fn%!z\3>fO3fX!-=i$NQ1Cf>!xI'!#Gu9c!#Rq%!#Rw%O2O2i2k2m!#aM$kO2i2l3fc!s5%lO2i2m2F!s4%mO2i2n2t!#5n$nO2i2o2t!#6&$oO2i2p2t!,2n$pO2i2q2t!#_L$qO2i2r2a!#6H$rO2i2s2a!sl%sO2i2t2a!sl%tO2i2u2a!sl%uO2i2v2a!sl%vO2i2w2a!#=,$wO2i2x2a!&9~$x!#=C%hO2i2y2t!s4%yO2i2z2t!sJ%zO2i2{2t!#U2${!#vmS!$P5Up!#41H!#@p$!#cG+n!}E'!#cG931!#cG36!#Fc$!#cG03!|R%!su%p!$$7&kp!|fO!#cGRm!#vmP6O4!#vj033!#cqA4!#cq95!#cq<6!#cq-NOQf2O3f0Q!#7Y~!#7YkE!#7Y>2!#7Y,g!y/$!xY$!#7Y2D!#7YYIO4S>h!#7YI@!#7Y&!y{L!#7Y-Q!#7LN!zX$a!#7L:@p+01D!#7LMI!#7L,C!#7L$iQ!vn%!|D$^!#7L3!tO%!tT%Zf0Q>g!#7LBiO3fZ!#7LMh!#7L4!~N$k!s-&l!s-&m!s-&n!s-&o!s-&p!s-&q!s-&r!s-&s!s-&t!s-&u!s-&vO!#6U'!s-$!#6O,!s-$y!s-&zO2!|:~!|:B!|CLF!|C?3!|C-j!|T$!|H$fB!|C1E!|CZJO4S>k!|CJA!|C'm!|HK!|C\!%t-$!|C;Ap!-b:$!|CLJ!|C-!$Fd$>lQ!vn%1p+02_!|C4!tO%!tT%[f0Q>j!|CClO3f[!|CNkO3S>m!|F~!|F^!#?US!$5#Kp!#?iRQp+02O!#?U'!{f%4!#?U=5!#?U3:p+038!#?U17!{1$!su&p!#6<&!#Jd$p!{JJ!#?UQ31!#?UP:!#?U37!#?UA8!#?U99!#?U<:!#?U-ROQf6!#?U~!#?UG!#6/BH!#6/>5!#6/,n!xK+3fD!#6/0G!#6/YLO4S>o!#6/IC!#6/&!ymL!#6/[fp+02d!#6/:Cp+01G!#6/ML!#6/,F!#6/$pQ!vn%3p+02a!#6/3!tO%!tT%]f0Q>n!#6/BpO3f]!#6/Mo!#?L~!#?LX!|2~!|2bI!|2?6!|2-q!|C$!|7$fEfA!|2/H!|2ZMO4S>r!|2JD!|2&!#6~L!|2\gp+02e!|2;Dp+01H!|2NM!|2-G!|2%sQ!vn%4p+02b!|24!tO%!tT%^f0Q>q!|2CsO3f^!|2Nr!|2~!|2X!#?0S!$9hPp!#?DMUp+02S!#?0+6p!#uk$!#?0;9!#?03>p+03<!#?01;!z~%!su%!xl'!$<S$!#H{$p!{DE!#?0R5!#?0P>!#?03;!#?0A<!#?09=!#?0<>!#?0-VOQf:!#?0~!#?0>!#5sBK!#5s>8!#5s,tp+037!xL$fGfC!#5s-J!#5sYOO4S>u!#5sIF!#5s&!y_L!#5s[!%Wn$!#5s:Fp+01J!#5sMO!#5s,I!#5s$vQ!vn%6p+02d!#5s3!tO%!tT%`f0Q>t!#5sBvO3f`!#5sMu!#5s~!#5sP!{y~!{yYL!{y?9!{y-wp!#5=&7fHfDf@!{y,K!{yZPO4S>x!{yJG!{y'!#6_K!{y\!%<?$!{y;Gp+01K!{yNP!{y-J!{y%yQ!vn%7p+02e!{y4!tO%!tT%af0Q>w!{yCyO3fa!{yNx!{y~!{yP!#>fS!#m4Up!#>zHYp!$j,%!#>f%:p+03<!#>f==!#>f3!{u$@!#>f1?!zv%!su%p!|T+p!#>z&!#HS$p!{A@!#>fR9!#>fPB!#>f3?!#>fA@!#>f9A!#>f<B!#>f-ZOQf>!#>f~!#>f5!#5bBN!#5b>;!#5b,zp!x>'9fJfFfB!#5b+M!#5bYRO4S>{!#5bII!#5b&!yQGp+02m!#5b[!$xD$!#5b:Ip!/0>$!#5bKR!#5b,L!#5b$|Q!vn%9p+02g!#5b3!tO%!tT%cf0Q>z!#5bB|O3fc!#5bM{O3S>}!#5e~!#5eF!{k~!{kPO!{k?<!{k-~p+03;p+03:fKfGf!$o@+3N!{kZSO4S?0!{k&?!{kBJ!{k'!#6CK!{k\mp+02k!{k;Jp+01N!{kNS!{k-M!{k$?1Q!vn%!%@M%!{k3!tO%!tT%df0Q>~!{kB?1O3fd!{k-?!{kA!w<$!{h~!{hE!#>GR!#k~Vp!#>[H]p!$=$$!#>G&>p+03@!#>G=A!#>G3Fp+03D!#>G1C!zn%!su%p!#>L&;!xf'39p!#>[D!#>GR=!#>GPF!#>G3C!#>GAD!#>G9E!#>G<F!#>G-^OQfB!#>G~!#>G+!#5QBQ!#5Q>>!#5Q+?!x5$=p+03<fMfIfE!#5Q+P!#5QYUO4S?3!#5Q%A!#5QAL!#5Q&!#DxK!#5Q[!|o$m!#5Q:Lp+01P!#5QMU!#5Q,O!#5Q$4Q!vn%<p+02j!#5Q3!tO%!tT%ff0Q?2!#5QB4O3ff!#5Q,A!#5QA3!#5Q~!#5Q@!{W~!{WGR!{W??!{W-!yo$!}r$=fNfJfF!{W,Q!{WZVO4S?!$gT$2fBf>!{W@M!{W'!#5yFp+031!{W[!#9M$n!{W;Mp+01Q!{WNV!{W-P!{W%7Q!vn%=p+02k!{W3!tO&!tT%gf0Q?5!{WC7O3fg!{W-B!{WB6O3S?8!{Z~!{Z>!#=}S!#jsUp!#>9H!$KL$!#=}+!{5$D!#=}=E!#=}3Jp+03H!#=}1G!zi%!su%p!#>&&?p!|Q+p!#>9D!#=}RA!#=J%>m!#=S/G!#=SAH!#=S9I!#=S<J!#=S-bOQfF!#=S~!#4qCT!#4q>A!#4q,!w$$!wP%fPfLfH!#4q+S!#4qYXO4S?:!#4q%Df@!#4q?O!#4q&!#CvK!#4q[!t5$0!#4q:Op+01S!#4qMX!#4q,R!#4q$;Q!vn%!$rZ%!#4q2!tO%!tT%if0Q?9!#4qB;O3fi!#4q,D!#4qA:!#=J~!#=J8!{F~!{F>U!{F?!/KV+S?<p!$@o%3@fQfMfI!{F,T!{FZYO4S?=!{F&EfAf=!{F>P!{F'!#LCK!{F\!%9~$!{F;Pp+01T!{FNY!{F-S!{F%>Q!vn%@p+02n!{F4!tO%!tT%jf0Q?<!{FC>O3fj!{F-E!{FB=!{F~!{F8!#=-S!#i;Up!#=BHep!%ZC$!#=-&Fp!$3Z%!#=-:I!#=-3Np+03L!#=-1K!z^%!su%p!#=3&Cp!#=B&!|K%p!#=B?!#=-RE!#T,PN!#T,3K!#=XAL!#=X9M!#=X<N!#=X-fOQfJ!#=Xv!#5/BW!#5/>D!#5/,!wS$!wl%fSfOfK!#5/+V!#5/Y[O4S?@!#5/%GfCf?!#5/=R!#5/&!#CCK!#5/[!|S$3!#5/:Rp!-0I%!#5/J[!#5/,U!#5/$AQ!vn%!v]$0!#5/3!tO%!tT%lf0Q??!#5/BAO!sP$!#5/'G!#5/A@!#5/~!#5/0!{5~!{55X!{5?!+wM+S?!#J5+CfTfPfL!{5,W!{5Z\O4S?C!{5&H!#E`%!{5;S!{5'!#KWK!{5\!$ku$!{5;Sp+01W!{5N\!{5-V!{5%DQ!vn%!~}$1!{54!tO%!tT%mf0Q?B!{5CDO3fm!{5-H!{5BC!{5~!{50!#=6S!#h&Up!#=JH!$6o$!#=6+Jp+03L!#=6=M!#=63Rp+03P!#=61O!zV%!su%p!#=;&Gp!#=J&Ep!#=JD!#=6R!/|Z&>}!#<d/O!#<dAP!#<d9Q!#<d<R!#<d-jOQfN!#<dm!#4LBZ!#4L>G!#4L,E!w4,fVfRfN!#4L+Y!#4LY^O4S?F!#4L%JfFfBf>!#4L;U!#4L&!#BkFp+039!#4L[!{s$6!#4L:Up!-<U$!#4LK^!#4L,X!#4L$GQ!vn%!s'$3!#4L3!tO%!tT%of0Q?E!#4LBGO3fo!#4L,J!#4LAFO3S?H!#4O~2t!#<Vh!{#C[!{#?H!{#-Ip!#3:'fWfSf!-Po+3Z!{#Z_O4S?J!{#&K!#D^'!{#9V!{#'!#JqK!{#\9p+037!{#;Vp+01Z!{#N!+8Q,3!+8Q$?KQ!vn%!~o$4!{#4!tO%!tT%pf0Q?I!{#CKO3fp!{#-K!{#BJ!#<M~01!02YQp!#fJXp!#<YH!$'j$!#<E+Np!#yE%!#<E:Q!#<E3Vp+03T!#<E1S!zN%!su%p!#<J&Kp!#<Y&!xP$!#<YA!#<ER!/sd&?8!#<E/S!#<EAT!#<E9U!#<E<V!#<E-nOQfR!#<Ed!#4;B]!#4;>!/t}+S?L!v~,fYfUfQ!#4;+\!#4;YaO4S?M!#4;%MfI!#_~%!#4;8X!#4;&!#X8K!#4;[!{e$9!#4;:Xp+01\!#4;Ma!#4;,[!#4;$NQ?!#DD+6!#4;3!tO%!tT%rf0Q?L!#4;BNO3fr!#4;,M!#4;AM!#4;|!zk~^!zk?!,'h+S?Op!~p+fZfVfR!zk,]!zkZbO4S?P!zk&N!#D',!zk7Y!zk'!#I^Fp+03=!zk\<p+03:!zk;Yp+01]!zkNb!zk-\!zk%QQ!vn%!~[$7!zk4!tO%!tT%sf0Q?O!zkCQO3fs!zk-N!zkBPO3S?R!zny!#;{S!#e?Up!#<7H1p+02o!#;{+Rp!#oV%!#;{:U!#;{3Zp+03X!#;{1WO!#_Y'3Tp!#<$&!xA$Np!$+6%!#<7B!#;{RQ!#gRPZ!#gR3W!#<MAX!#<M9Y!#<M<Z!#<M,32OQfV!#<M[!#4WB`!#4W>!,8U,?S!wB,f\fXfT!#4W+_!#4WYdO4S?T!#4W%PfL!#_+'!#4W6[!#4W&!#WAK!#4W[!wJ$<!#4W:[p+01_!#4WMd!#4W,^!#4W$UQ!vn%!{,$9!#4W3!tO%!tT%uf0Q?S!#4WBUO3fu!#4W,P!#4WAT!#<Dt!zZua!zZ?!01m+S?Vp!~{+f]fYfU!zZ,`!zZZeO4S?W!zZ&Q!#Cz/!zZ5\!zZ'!#^zK!zZ\?p+03=!zZ;\p!'WU$!zZLe!zZ-_!zZ%XQ!vn%!~J$:!zZ4!tO%!tT%vf0Q?V!zZCXO3fv!zZ-Q!zZBW!zZs!#<$S!#d1Up!#<<H!#rI$!#<$+!w0$X!#<$=Y!#<$3^p+03\!#<$1[O!#V}'3Xp!#<,&!xQ$Rp+03Qp!#<<D!#<$RU!#P}&!'oq/!#JW$!#;V=\!#;V9]!#;V<^!#;V-6OQfZ!#;VR!#3qBc!#3q>P!#3q,Y!vb,f_f[f!//a+3b!#3qYgO4S?!&Q=%!#|Z$!#^+'!#3q4^!#3q&!#VDK!#3q[!{I$?!#3q:^p+01b!#3qMg!#3q,a!#3q$[Q!vn%!zM$<!#3q3!tO%!tT%xf0Q?Y!#3qB[O3fx!#3q,S!#3qAZ!#3ql!zIld!zI?!'sa+S?\p!~2+f`f\fX!zI,c!zIZhO4S?]!zI&T!#Br0!zI4_!zI'!#]lK!zI\!uK$@!zI;_p+01c!zINh!zI-b!zI%^Q!vn%!~9$=!zI4!tO%!tT%yf0Q?\!zIC^O3fy!zI-T!zIB]!zIk!#;4S!#bxUp!#;HH!#hy$!#;4+Zp!#_j%!#;4:]!#;43bp+03`!#;41_!z6%!su%p!#;9&Wp!#;H&Up!#;HD!#;4RY!#;4&R!#;4/_!#;4A`!#;49a!#;4<b!#;4-:OQf^!#;4I!#3`Bf!#3`>S!#3`,_!vT,fbf^!1/[,3e!#3`YjO4S?`!#3`%VfR!#]/-!#3`3a!#3`&!#UGFp+03E!#3`[!{;$B!#3`:ap!0WX$!#3`Kj!#3`,d!#3`$aQ!vn%!z?$?!#3`3!tO%!tT%{f0Q?_!#3`BaO3f{!#3`,V!#3`A`O3S?b!#3cb!z;cg!z;?T!z;-cp!}n+fcf_f!&03+3f!z;ZkO4S?!'R8%!#z>$!#BB+!z;4b!z;'!#\aKf7!z;ZEp+03C!z;;bp+01f!z;N!'$g,3e!z;%eQ!vn%!~'$!'$j3!tO&!tT%|f0Q?c!z;CeO3f|!z;-W!z;Bd!#:ub!#:mS!#ajUp!#;%H=p+03;!#:m+^p!#V_%!#:m:a!#:m3fp+03d!#:m1cO!#Gx'3`p!#:r&[p!#;%&Yp!#;%D!#:mR]!#c}Pf!#c}3c!#;?Ad!#;?9e!#;?<f!#;?->OQfb!#;?@!#3yBi!#3y>!0V-+S?f!vp,fefaf]!#3y+h!#3yYmO4S?g!#3y%YfU!#\2-!#3y3d!#3y&!zzLf9!#3yY!{W$E!#3y:dp+01h!#3yM!',c,3g!#3y$hQ!vn%!z[$!',f3!tO&!tT%~f0Q?f!#3yBhO3f~!#3y,Y!#3yAg!#3y\!z#Zj!z#?W!z#-ip!}v+fffb!1CZ,3i!z#ZnO4S?j!z#&Z!#B90!z#4e!z#'!#[VFp+03If:f6!z#XHp+0!sQ$!z#8ep!0jJ$!z#Ln!z#-h!z#%kQ!vn%!}o$C!z#4!tO%!s''1@f0Q?i!z&Ck!'mn$@!z,-Z!z,BjO3S?l!z0Y!#:{S!#`eUp!#;7H!#Yc$!#:{+bp+03!'ha=3!'ha33jp+03!'ha13!'ha$!su&p!#;$&_p!#;7&]p!#;7D!#:{R!'ha&?b!#:Q/!'hNA3!'hN93!'hN<3!'hN-3BOQff!#:Q7!#3GBl!#3G>!'1C+S?m!v8,fhfdf`!#3G+k!#3GX40O4S?n!#3G%\fX!#[>-!#3G3g!#3G&!zBLf<f8!#3GW!$}<$!#3G:gp+01k!#3GL40!#3G,j!#3G$oQ!vn%!y{$E!#3G3!tO%!s''1Bf0Q?m!#3GBo!#3G$B!#3G,\!#3GAn!#:NT!ytQm!yt?Z!yt-pp!}3+fifefa!yt,l!ytZ1O4S?q!yt&]!#A@0!yt4h!yt'!#5=Kf=f9f5!ytVKp+03I!yt;hp+01l!ytN1!yt-k!yt%rQ!vn%!}d$F!yt4!tO%!s''1Cf0Q?p!ytCr!yt%C!yt-]!ytBq!ytS!#:2S!#_cUp!#:FH!#QU$!#:2+fp!#H`%!#:2:i!#:23np+03l!#:21k!y|%!su%p!#:7&cp!#:F&ap!#:FD!#:2Re!#:2&l!#:2/k!#:2Al!#:29m!#:2<n!#:2-FOQfj!#:2-!#33Bo!#33>\!#33,s!v&,fkfg!1L>&!tP%!#33X3O4S?t!#33%_f[!#ZJ-!#333j!#33&!z4L!#vQ$!#33U!zi$K!#33:jp+01!'@<M43!#33,m!#33$uQ!vn%Zp+03H!#333!tO%!s''1Ef0Q?s!#33Bu!#33$E!#33,_!#33At!#33L!ycHp!yc?!&j/+S?!w,$!|l%flfhfd!yc,o!ycZ4O4S?w!yc&`!#@h0!yc4!&j~&!#4vL!$9_%4!ycT!%$t$!yc;kp+01!'1OM4!'Fy,3!'Fy$?xQ!vn%!}S$I!yc4!tO%!s''1Ff0Q?v!ycCx!yc%F!yc-`!ycBw!ycK!#9hS!#^^Up!#9|HIp+03G!#9h+jp!#A2%!#9h:m!#9h242p+040!#9h1oO!#31'3lp!#9m&gp!#9|&!w_$!#9|A!#9hRi!#`qO42!#`q3o!#::@40!#::841!#::;42!#::-JOQfn!#::$!#3L?r!#3L>_!#3L,yp!#=D'fnfj!1g^,41!#3LY6O4S?z!#3L%bf^!#YY-!#3L3m!#3L&!zPL!$S`%6!#3LS!{,$N!#3L:mp+021!#3LM6!#3L+40!#3L${Q!vn%]p+03K!#3L3!tO%!s''1Hf0Q?y!#3LB{!#3L$H!#3L,b!#3LAzO3S?|!#3OB!yU?s!yU?`!yU-}p!|z+fofk!1^=&!zv%!yUY7O4S?~!yU&c!#@b0!yU4n!yU'!#5+K!$85&OOf3!yUPQp+03O!yU;np+022!yUN7!yU-1!yU$@0Q!vn%!}E$L!yU4!tO%!s''1If0Q?}!yUB@0!yU%I!yU-c!yUB~!#9{B!#9sS!#]VUp!#:/H!#Cl$!#9s+n!}D%!#9s;4!&v&346p+04!&v&14!&v&$!su&p!#9x&kp!#:/&ip!#:/D!#9sR!%W8&?|!#9I-43!#9IA!&uX94!&uX<4!&uX-3NOQfr!#9I$!~i7u!~i?b!~i,@!#a}$p+03`fqfmfi!~i,4!~iZ9O4S@2!~i&efa!#X\-!~i340!~i'!ypL!$Pm&OOf5!~iP!zM$Q!~i:!yF$24!~iN9!~i-!x\$S@3Q@!|H,N!~i4!tO%!s''1Kf0Q@1!~iC3!~i%K!~i-e!~iA@2!~i=!yA6v!yA?!'H3+S@!$>D$p+03afrfn!1xd,45!yAZ:O4S@5!yA&f!#?]0!yA41!yA'!#48K!$66&OOf6Q>ef2!yA;2!yA2Tp+03R!yA;1p!0}b$!yAL:!yA-4!yA%6Q!vn%!}1$O!yA4!tO%!s''1Lf0Q@4!yAC6!yA%L!yA-f!yAB5O3S@7!yD9!#9#S!#\KUp!#9;H!#<3$!#9#'!#KA$4!#9#=!&oT34:p+04!&oT14!&oT$!su&p!#9+&op!#_6&mp!#9;D!#9#Q4!&oT&@7!#9#/!&o&A4!&o&94!&o&<4!&o&-3ROQfv!#9#$!~[-x!~[?e!~[-8p!xO+ftfpfl!~[,7!~[Z<O4S@9!~[&hfd!#Wb-!~[43!~['!ybL!$NO&OOf8Q>ef4!~[;4!~[2!z?$T!~[;3p!1'z&!~[J!0i2,46!~[%:Q!vn%!|:$!0h}3!tO&!s''1Nf0Q@8!~[C:!~[%N!~[-h!~[B9!#8v4!y0,y!y0?f!y0-;p!#A|'fufqfm!y0,8!y0Z=O4S@<!y0&i!#?&0!y04!0dc&!#3qL!$3e&OOf9Q>ef5Q!-'10!y0+5!y02Wp+03U!1/,6!#3G&2!0c{M4=!y0-!~]$S@=Q!vn%!|x$R!y04!tO%!s''1Of1Q@;!y0C=!0'}%!1/C$!y0$i!y0B<!y03!#8ZS!#[=Up!#8nH!uu$!&h~+!#J$$!&h~=4!&h~34>!}N$!#8Z1!&h~$!su&!x>'!~M$4!#>4'!#8nB!#8ZR!&h~P4!&h~34!&h~A4!&h~94!&h~<4!&h~-3VOQfz!#9+$!~t${!~t?h!~t+p!xk+fwfs!1}y&p+04:!~qZ?O4!~n&kfg!#V_-!~n46!~n'!y{L!$LR&OOf;Q>ef7Q3Ff3!~n68!~n2!%&z$f4!~n97p!0{y&!~nJ@!~n-:!~n%>!w,6!1&}+S@?!w0+U!#333!tl%!s''1Rf4Q@!%cwB@>!#33$Rf4!#33'l!#33@!wv9@O4!#3J4!vc$9!vc2!wJ$Yf5!vc98p!0~=&!vcJA!vc-!|+$S@@!vc6!18D,@Ap!#4_&V!vc4!tl%!s''1Sf5Q@A!vcC@!vc%S!1&;$!vc$m!vcWA!vc3!#7,S!#XOUp!|DI!v2$!&aE+!#H-$!&aE=4!&aE34!~o$!&aE14!&aE$!su&!xp'!|Z$!#7A$5p!#7AD!#7,R!&aEP4!&aE34!&aEA4!&aE94!&aE<4!&aE-3ZOQf~!#7,$!3=^$!|O/!${-$!+0:94;p+02!0mvM4!0p3,4>!|O%!'v}53!0p6+S@Cp!y|'Y!|O4^!yM+\p+01Vf8Q@C!|OCB!|O%V!1#&$!|O$p!|OWD!|O5!vW-!{B$]f9!vW9<p+02@!vWN!0qO,!y#%S@D!vW6n!vW-Ep!}Z'Z!vW4!tl%!s''1Wf9Q@!%_%B@D!vW%Wf9!vW+q!vWWE!vW1!#3~R!#SNVp!#4:H!v0$!&V|+!#CR$!&V|=4!&V|34F!y1$!#3~1!&V|$!su&!xn'!|L$!#4:$9p!#4:D!#3~R!&V|P4!&V|34!&V|A4!&V|94!&V|<4!&V|-3^OQp+01CO!11r-!wX%_f;!|F9>p+02!'j?M4!'j?,!ws%!|C540!#E1/!yj$!'jV3!$uY%!s''1Zf<!sp61!sp+!|ZB!uS8?p+02C!uSNH!uS-B!wt$3!tj&!}W+t!}WWH!}W3!v$0c!wm+ap+01[!$_1&!v$02!v$`@p!1&/&!v$J!'_H,!zv&3!tj&!v$+u!v$WI!v$/!#4WS!#OKUp!#4kH!|4%!#4W+!w:$!&MV=4!&MV34J!xX$!#4W1!&MV$!su&p!#4\&?p!#4k&=p!#4kD!#4WRA!#4WPJ!#4W3!&N$A4!&N$94!&N$<4!&N$-3b!#4W$GO!+^;03!{t,cp+01]!&lW+!{o-4!{o`Cp+02!'OkM4!'Ok,4F!{o,^f@!{o+x!{oWL!{o1!u;PDp+02!'HtM4!'Ht,!xK&!u;$_fA!u;+y!u;WM!u;,!~&T!#JHUp!~>I!y]%!~&,Fp+04!&BR=4!&BR34Np+04!&BR14!&BR$!su&p!~/'Cp!~>'Ap!~>E!~&S!&BRP4!&BR34!&BRA4!&BR94!&BR<4!&BR-3f!~&%KO3f0!{&OFp!0it$!{&L!'B',!ww%!{&%afC!{&+|!{&WP!{&-4^!,'^%!#^s9!#^O$!#@h&!#7O+!1As$Fp!2RY$@!sS&!3,,+!#^|PQO4S@!&,{&}fy!#ko$!$]Q/!#_#+H!#_#%!|JM!#kd&OOfMQ>efIQ3FfE!#_#+Q6!%P%S!#HMVp!~?I!~:$!&7G+!#<T$!&7G=4!&7G34Rp+04!&7G14!&7G$!su&p!~0'Gp!~?'Ep!~?E!~'SI!~'QRO4S@G!~-2!&7tA4!&7t94!&7t<4!&7t-3jOQS@Hf0O3i2|3ms!+1x$|!,^&0!#nG9F!#F]%1C!yW&@!'ht>4;!|[0!yO+!3:#,!'0U+4!'9BD@G!|A%S@If0fzfv!$-v$ff!37Q'!|D,!+Ry$@!xl$!zWL!$-n&OOfNQ>efJQ3FfF!#hH-i2}2b!+3t$}g03lZS@KQ14f0O1Q14!$4R%Q1NQ14f2O1!-MQ$!s6$2Q1of3!-R7$of3f1O2O3S@L!-2C%!sI+2f1!sI%!+Xa$!sc%4f3O1!-N^$!+Q8%@MQ@L!sB&4O1!-N0$!-2~'m8f!-Nu%f0!-3$6i2~2b!$,-$~i302b1pB013!uO%RS@NQ!uM4@MpB112~pB1!sO$1!sO$Of0Q1BQ=7Q>e!+XI&6O2!uE+!sC%O!s1'>eO2O3d!-8f%I!#7|$!sd%!-6q%!s4$!yu+!#4NL!#H5Fp!#4SW!$xl%!#4N'Kp!zk&!#4N:N!#4N3!}V'!#4N/P!{|%!su%p+04Ip!#4SS!#4NRJ!#4NPSO4S@PO3S@Q!#4Q/P!#4QAQ!#4Q9R!#4Q<S!#4Q-kO!'-[>4!'=-&S@RO2S@!t%$!xd+!1e9$Hp!3Lx$!#3c&!'=:D@!%~x%!#5X/@QO2S@TO2f{!#v8$!$gX/!#3t+!'=4&!yzM!#v0&OOfOf0fKQ3FfG!#3p-!yW$dg03m\S@U!#BA8Ip+02!'EgM4!'Eg,4L!#B?&df!z%$JQ!0{K34QO!y3$!0{K7!1+@6!#<x$?O5S@VO3O!0|^54!1,;/!#XV&!1+@:4R!1+@O!sU$!sS7F!sSF=Q@I!sa6G!t6OH!t6H!v&+G!s>:F!t'8I!t'F!1't9!wT$!wV-!xQ-C!seD<!se4!ty-E!ty6p+04B!s>:A!uQ8K!w'OL!sSMp!#h[$!uW1p+04>!uC8D!si:P!vBDO!vB6@JO!0HR8!s$JS@Wf2p!,/8&4Q!0}X%5Q@W!{z$9!4+m%!}t&@WO4g03o5S@X!#:`'k!s''1efGQ@SQ@R!u>-<!v%3p!$'7$!s607!s628!s629!s62=!ul9S@Yf7p+01i!+f2%@!,|$$jf0!#8'/=!#8''Z!$F8%!0|v0@!0o6+4!0gh,@[!#?\&p+02NQ@[O3S@\eQ@\!+pW-4PO2S@!0@'/@!0@'%!+pQ+4>O2S@^!-Xk-@^O!+pN84@O2S@_!-Z&T!sg+AO2S@!/9d&S@aO2S@!0r}/@!0r}I4!0r}&O2S@cO!-ZLE4!vj-!-_%$!+pQ-@!0?a/@!0?a=4!0rw+4X!sn3!-{$Q!+pK[j!0,l/!+p,A@!/f$$jQ4mQ4mO!+ov&@ff!2X<+!#:I$!+e,k!w|%@!&LO$2PO6!1/=&fGQ@RQ@YO4g040LS@gp!#Qi&Np!#FY&;p!#S1&!#Eu+kQ!#>T7Kp+02O!#>TMT!#>T,N!}b%hQ@h!#G$'lp+01ffH!#z~4hO3Q8=!#t9+n!sU,Q@!$F-&!~#$!u9+!#s,3!#Uj51f!un$Q2zO7S@i!#\d%!#HM$!v6%!#t#$!sR%O4S@!3+k%WQ8=Q@iQ@jp!21a-4!${9$g041fS@k!sm,!u\%!,>{%!0X?]4TO!/gR04Q!#4I,l!#4I-OQ@lO3S@meQ@m!#4I/QO2S@n!#4I/n!#4I3?O2S@o!~}0o!~}2@!0Lt]4!'0s,@pO2S@q!t:0q!#49I!&{Y,@r!#49GU!vZ,W!#494s!#49/s!#49=W!sn,Y!#49^9vQ9y!~l'!uX6IO2S@!0IC&!{G%5!/e+D@tp!'Yi&_p!$=f&[!/e2{E!/e2$!#3SH!~P&fHO!sF$!s'$o!sF$fI!#3p8L!#4x$!#3pL!'Ro,!#]~$!vw,@^!#[q,<p+03jf=O8!1?J$f!w4$u!-=Q+!s]&!}YOV!}Y%S@vO2S@w!->98!syQWO4S@xO3S@y!{Q%z!#Nv&S@{!->;2@v!-<~&!sB&2Q@!-hc&!->;$!se+!->;&@w!#3@%CQ@wQ@w!->;%@v!->;'@v!->;6!s^$!->;+!tH'!->;&@w!->;$@|Q;nQ@w!->;3@|Q@w!-'gX!#p2Gp!#Z;W!#9S$!#Z#+Op!#63$!#Z#;RO!#Z#2Wp+04U!#Z#1T!z2%!su%p!#Z+&!|A$Kp!#gh&!#Z;A!#Z#R!3O,&@y!#YO/TO3!#YO?U!#YO9V!#YO<W!#YO-o!1|{$!#YL-@_!#7O'}p!w|/!23T$!#YD$!#Ly+RO2S@!3>S&!#YB;!+-e%SA0Q@zp+01@!#Y7-!sd0!v+$!sS%!v8$!y3L!$PD&OOfSQ=7fOQ3FfK!#Y9&!-?TBGQ<0O1SA2!-$Y3A3!-+0%A3O2O3SA4Q!-_n11G!/{I$A5O1SA6!-+9+!st$2O3Q!-_`&A7!-'+5!s+<!-YM&W!-c?/foO2SA8!s8-!wY$O2SA9!,Qe446!-8t&A:!sV-4?O2SA;!,Q_8@zO2SA<!t02!/j%742!t,&!,Ta6!u=2!1w6'A=!t7&A0!sz84!sO+>O4Q5|!su8p!$[]%!sO%!2?d$CfwO2SA@!tH3_!sN+A!,Uh>!s\2!1xX'A!,hK&@~!t~85!sO+C!w%/>O2SAD!u3<9!s\+!/lw%f{O2SAF!tU3c!sN+G!,Vk,@}!,Vk@A1!yK'A<!tK63!s{+H!xR/LO!,XF;47!sY+!1yE%fsO2SA!1yB2f[!y$-O4O4!&>{+!-4h,!->i+O2SAK!}c2!-Fj1A4O2SA!-1F&!-2@&=7O2QAL!-2@2A4!-2@@A!-g7'AMO!-2@,!s^$AM!-FjV!uw2XO!}e0pO2SAN!|[2IO2QAIO4SAO!w$,@O2SAP!su&!-dn&p!4;[$SAQQAH!|tF!2,a'AR!xy&!#7B@!#@X8XO4SAS!#7\$O2Q!{?$6K!t:&!zo+xO2SAT!tP3`!tP+!-\h$AV!}#J!2/6'AW!u10+04SO2SAXO2SAYQA:O4Q!#4j9p!$'9%!sm%Z!t#&|O2SA[!t=3!2/w&SA\!tv%]!tD&@aO2SA^!ty>!#:P3O!vG&!sv%_!sL/!#Dq:ASO3SA`!#JM$SAaQA!/`:-1MO2SA!,v@&!#56'tO2SAc!u@3\!tH+dO4SAe!uE%fO4fTQAKfPQ3FfL!#mc,!#_-$!-It&@z!-It$@zf0O5!#Gz+@~!#G:3AX!#FO'A!/'A3+04!-]f'!sD&2!s;%!#FS-!si+!#FS'~!#FS+~Q@~!/&}%!s_%!#FU$!s3$!#FW7~!/&f/!tP,!#FY'~!#FY$AhQ;nQ@~!#FY3AhQ@~!#FYY!#`=$p!#F^t!#M}%!#FY+Pp!#BI$!#FY;S!#FY3Xp!#D6$!#FY/U!#FY$!su%p!#Oj&!#F^P!#FYR!3fA&A`!#FY/U!#FYAV!#FY9W!#FY<X!#FY,40!0227AOQ!#6`'!|S+A!/F~$Q!#6a/AVO4SAiQ3FQ!|X;!-]XM5uO1SAjO1SAk!#E+$!-]I4A!-]I&A!-]I$A!-]I<A!-]I02^!sA&2^!s`%!-]I%A!-]I0A!-]I,A]Q!#581A_QAY!#43$AbQ!#3K$!un$!#=T2!#=W$4O1SAq!u3,rO2SAs!#3r3!#=_0nO2SAt!#=_1AKO2QAt!#=_3!-]KAA!-]K'Au!#=_/nO1QAu!#=_eY!#=_0qO2SAv!#=_1JO2SAwQA!2,Q-4AO2SAx!s{8!#VUVYO4SAyO3SA!04#4p!46W$SA{!x%$O4SA|!#>`A!,t5&SA}!#:l5!#>`4Ay!#>F+:O4Q6!#<i&!#<N'yO2SA!2FV2fa!t6'B0!tg$B1O4SB2!#>IGm!sb+3!tr0!#TM$O2SB4QAIO4!~+6!wL+;!sj+5!s|&}O2SB6!t:3e!sN+7!tv%!%8U$CQ@pO2SB9!tv>!#>F3P!#>F-B:Q<FQ!#J3/1NO2SB!v_+!#B#&uO2SB!#Hv2f]!so+=O4SB>!}H&UQAs!4P`$M!#=j;AX!#=j$AX!-``=GQ!}w-B?O2SB@!#<z'B@QB@!-`@2As!-`@$BAQB@!#;|Y!wb$!#<%w!#[\$!#;|+Qp!#Dh%BB!#<#;!4Cv34Yp!#9\$!#<#/!4Cv$!sx&p!#[d&!#<+P!#<#R!3ru&A!0G3/4!4CIA4!4CI94!4CI<4Y!#<#-1!#<#'!}b/B8Q!{p2B:QB4!{D%B;Q!z\%SBC!z_9!-`#o!s%$!-_wGBD!s95E!#<T%BEO2O3SBFQ!-_r<!sf$!#<V%!-_b/!tQ%!-_<-BG!-_<%BG!s~%HO2SBI!#[65A!-,O&B@O2SBJQB1!#M7$BCO4SBKfUQ=I!~?4SBL!#<:/BFO2SBM!#<:2sO2QBM!#<:2BF!#<:@!tv$O4O2SBN!#<:-!s^$BNO3dQ!-^0:!uD,AO2!uA0fU!#3<,!-^,&BHO3O3SBO!#4p5!t/,!u{$!sJ?BL!-]|U!#6]1Z!#=u0rO2SBP!#<I1KO2QA!0,e-4BO2SBQ!sx8!#=rVZO4SBRO3SBS!#=r7CO2SBT!|u$O4SBU!-_G2!uJ2!2Y@'BVQ!#:@4!#=r4B!-_E'!#<=$6!~<+!#;z&zO2SBW!t63b!t6+X!tg%Y!#U:In!s_+Z!to0!#Kc$O2SB[!#B'$!#Av9p!$C6%!sj%!&}U$Cf~O2SB]!t:3!2\{'B^O!#^x,!-6eA!#=i2Q!#=i,QB[Q!#dv/1OO2SB_!sj&!#AG'vO2SB`!t^3^!t^+a!#=a$SBbO4fVQBOfRQ3FfN!#=f5BAQB@!-a@BBUQBJQ!wK'BbO4SBcfVf0!s~;PQBOQ=IQ=XQAr!-a5%BHQ!-a&6!#<O$1fM!#xB8Pp+02!+,GM4!+,G,!#Qm$Q@pp!#>G%3!+,D3!#rX3fM!}<$!$l9$!$+7$BB!s@&O4!$s%U!$ejUp!#?{H!#Ty$!#?v+Rp!#F=$!#?s;!'B}34Zp!#=P$!#?s/!'B}$!su&p!#T~&!#?xP!#?sR!$No&BS!#?s/!'BSA4!'BS94!'BS<4!'BS-42!$Nx$BcfVQ=I!{453f4!zg,!sX$3fO!zg9Rp+02!+##M4!+##,!w`%Q@!~o$!z+%!zg4!xp3f!w\$E!zg/!xu%!wy$!#E#%3fP!zs%!sq0!yh3fQp+04F!sq5!$-`$!$fM%fQ!-`oT!$cKVp!{xI!wT%!{d,Vp!$=d$!{d<!'6a34^p+04!'6a14!'6a$!su&p!vn'!wx$!{x$!vJ$!{xB!{dSU!$X6P^O4SBdO3SBe!|<0!'79A4!'7994!'79<4!'79-46!-MyFBaQB`!#9~%fQ!#:Z'!#<O-=!#:G'g!#A1-FO2!#;y=!#A-%Be!#@V7GO2SBhQAEO4O4QB!0%'0!#>J1!#@;;d!#@;'B5O4Q6!0%q3A!2ru$SBiQB]Q!#>5$!#@#C!#C{%SBjQ!#?x1YO2SBkO2SBlQB\!v%/E!v%5A!sm'mQBTQBV!#?Y,!#i+0p!$TX$!$89'!td9!#?s8U!#?s/lQAZ!#C;-!tZ,!0gJ%BnQBWQ!#C&$O4O4fZQ=IfVQ3FfR!#6D/!%&4-!#:y3f!zC$H!#4,4!}5$!$Bl%7fTO4Q!-aDOB!%N854!'gh&SBoO2SBpp!#:['!w^,\O2SBq!yDB!}Q9aO4SB!,M<%SBs!w#4!0^e$B!%6sABrO3SBuO2SBvO2SBwp!#60R9fUp+046Q!-ahI!w2$2!'gkM4!'gk,!#4#$SBxO3SBy!sY$!t17Yp+02!'a1M4!'a1,4!'a1$Bz!-ae%B{Q!-`t&p+04^O2SB|!uo$!-``N!$6/Lp!#:LR!{F$6!#:=+Yp!#9R$!#:=;!4i;34ap+04!4i;14!4i;$!su&p!$8r&Vp!#=D&!#:LF!#:=R!3EX&Bu!#9e/!4hfA4!4hf94!4hf<4a!#9e-9!#9eG0QA!0z~%B}Q6;QBm!#6G-I!#9J:Bw!#5=&AwQB\!#9,6!#5E+!#k\$SB!/G8&BsO2QBnO4Q!3/1+!sS'BQ!s}&{QA}!#8oH!0`T%C0!t,'qO2SC1QBi!uA/HO!$/c<C!#;W3FO2SC2QB3!#8v,Bp!#8\@Bt!sm'C1QBgO4Q5!1#@3Ax!#8k%6Q!#iF$O4O4f]Q=I!5&i$U!#qR,=vQ12Q!-a6;BxQB|QByQB{!}X&!-a6O+04hp+04j!-[6&!%W&:dp+02!&{tM4!&{t,4!//Q$!t:3|!tN0!-`D1!s@$!%GA&O2!-`FL!~\$h!s+$!-`:9B@Q!#:Q-p!3>0&Vp+01RQBqQBsQBqp!%1x0!%1&&QBtQ!#9BL!%1X&!%0m$p!#9P'p+046!-_r,Bxp+04\p!~p%!-_v-U!s?-!-_z&Bp!sW14SC3!vq&!sU/3SC!%5[%!uK$qO3SC5O2SC6O2g043=SC7p+048!s\/p!&BO+;O7Q8=QC3QC6Q4yQ!-_wC!-_e94Zp+02^!ySNc!yS-]O3O3SC8!%l1%!-_h2!u`%!-Ql$!#:j+`O!-^{=!s-$jO!-^s+!ut$!-^u'!sy$!-^w%SC9O3SC:!t-$oQ1B!~^$SC!x4$\O2SC<O2Q51QC:QC<!vU$O3!-Qw$C4QC5g044YSC=!w$24]f;Q2cg0463SC>!tQ&8!tV%C9O4Q1h!v{,7lQ1Tf!4#m&5uO1SC?O1SC@O2O2i311cpB0131SCA!v-/O!v]%2!xA$Q!t5+!#9n$!ue0`!-a^&!yx$!sb+_!%E[$1!1M5%4_!1``+!sd/a!sd'2O!2@S&Q6wg047ASCBf0!sY6b!sY,!#t{$Eg047YSCC!ts&=!1Jv'4aQ2_f1!t,&3g048bSCD!sx3c!sx&f!&DW%1000i321ipB113!t5$!vq$!vA%b!vA/aO2SC!6-P%f0QCE!uk0b!uk9d!uk8Q!uf:e!uf4Q!ua+@!ua,d!ua0Q!u\5f!u\6!uW8eO3f2i333_H0!y3$3i342_H!s2$4i352HM!s2$5!0>T$n201!%2P'!s/&!|6$I!sF+0!sF4!'P419!#zb%Bq!-Ya1B!$e9$jp+047Q!-YI,!$eR-BvQB|O!$dn%C!-cj'p+02\QCFO3SCGeQC!-cj/4^O2SCH!$dn-CHO!$dn2LO2SCI!$cZ-CI!$r9:NO2!$dx]!1\g-SCJ!tA0J!$duI!0R0/!$drD!20,+4!20,4CK!$dr-CK!$dr=d!sn,f!sn3!$drN>_Q!-WOP!#_M&Bp!+T2%!%Ni$h!-WR{C;!#:,$6p+02]fM!-WUO!#Rn7!+3k+p!#Ly'!#@U+!+3bY4bO4SCL!%3h-!#Rb,YO!%3~2!#R_3!sb$!tb&!#N?O:fVp!}`$!#RV5Bz!-XT$C8!#B/+!yO+!'\Z$4:!-X^~!-X^~!xK8^!$o=+CMp+04]p+04\!-H'150!xTY55O4SCN!xT%!,W}B4l!xdFN!xd,!#R5F!'[T0dQB@O1SCO!&SZK!#Rr$M!&Ab:!~/$0!#D%L5!-|k,4!-|k$CPQ!w?%\p+04J!#lC3!tO%!tT%if0QCM!%a:ACP!,&j1!,XN/p+052O!%k]'O!#Di+!+9Mc!s-&!-HC]!s-$!-WZS!$IyVp!#37H!#L=$!#ZA+!#KA%!#ZA<!1:p34dp+04!1:p14!1:p$!#GX,Zp!#ZP&Xp!{AJ!#ZAR!1:pP4d!%_=3!1:mA4!1:m94!1:m<4!1:m-4<!-WZ~!-WZ|!#6U7!&nK,C!wu$_p+04^!#6U22!#6UY7O4SCR!#6UIn!#6UER!#6U+!zDG!#6U/!#6MN!v&$!&nl:4np+03!&nlM5!&nl,5!&nl$CSQ!w7%!|e$!&nl3!tO&!tT%kf0QCQ!#6MBSO3fk!#6M>4!#6M~!#6M^!|J~!|JB!|SLF!|S?!//n+SC!z;$`p+04_!-Wj153!|SZ8O4SCU!|SJo!|SFUO3SC!49c&!#7yG!|V\!%f^$!|V;op+!/Sv%!|VJ8!|V-2!|V%WQ!w:%_p+04M!|V4!tO%!tT%lf0QCT!|VCW!,,@1!|V45!|V~!|V^!#?uS!$+2Kp!#@1R?p!%>C%!#?u%!{v$!1/R=4!1/R3!#h^$!1/R14!1/R$!su&p!#`T'p!#@1&[p!{6E!#?uR!1/RP4h!#?u3!1/OA4!1/O94!1/O<4!1/O-4@!-Wz~!-Wzs!#6?7!&u3,C!w{$!xK$a!-Wz15!&u3Y5:O4SCY!#6?H51!#6?EY!#?l+!z6G!#6<[Tp+04!&uT:51p+!/LT%!#6<I!&uT,5!&uT$CZQ!w7%ap+04!&uT3!tO&!tT%nf0QCX!#6<BZO3fn!#6<>7!#6<~!#6<V!|B~!|BbI!|B?d!|B-!z>$cp+04b!-X2156!|BZ;O4SC\!|BJ2!|BF\!|B,!#7WF!|B\Up+04S!|B;2p+03!4]GM5!4^h,55!|B%]Q!w7%bp+04P!|B4!tO%!tT%of0QC[!|BC]!,0=1!|B48!|B~!|BV!#?PS!$1JPp!#?dMCp+04!01f+!#Wl$!01f=4!01f34lp+04!01f14!0'Q$!su&p!#:0'p!#IS'p!#?dD!#?PRc!#?PPl!#?P3!01}A4!01}94!01}<4!01}-4D!-XB~!-XBj!#6'7!&{m,C!w|$!}`$d!-XB15!&{mY5=O4SC_!#6'I4!#6'E_!#6'+!z$G!#6'[!%Ml$!#6':4p+03!&|6M5!&|6,5!&|6$C`Q!w7%!|X$!&|63!tO&!tT%qf0QC^!#6'B`O3fq!#6'>:!#6'~!#6'N!|1~!|1YL!|1?g!|1-ap!#5M&e!-XR159!|1Z>O4SCb!|1J5!|1Fb!|1,!#78F!|1\!%7D$!|1;5p+039!|1N!4j>,58!|1%cQ!w7%!{w$!4j13!tO&!tT%rf0QCa!|1Cc!,371!|14;!|1~!|1N!#?-S!#n<Up!#?BHGp!$ax%!#?-%!$@]%!#?-<!0@r350p+04!0@r14m!z`%!su%p!|d+p!#5h&!#I'$p!#?B?!#?-R!0@rP50!#?-3!0@oA4!0@o94!0@o<5!0@o-4H!-Xb~!-Xba!#5r7!''o,C!w}$!x>$g!-Xb15;!#5rY@O4SCe!#5rI7!#5rEeO3SCf!#5u&!#F9F!#5u[!$pE$!#5u:7p+03!'0HM5!'0H,5!'0H$CgQ!w:%gp+04!'0'3!tO&!tT%tf0QCd!#5uBgO3ft!#5u>=!#5u~!#5uF!{{~!{{PO!{{?!'1/,C!{v$ip+04h!-Xr15<!{{ZAO4SCi!{{&!-XrA58!{{Fi!#>o+!#6tF!{x\[p+04Y!{x;8p+03!'5]M5!'5],5!'5]$CjQ!w7%!s'$!'5@3!tO&!tT%uf0QCh!{xCj!,5b1?!{x3>!{x~!{xF!#>gS!#m-Up!#>{HKp!$>U$!#>g&lp+04n!#>g=o!#>g3!#tl$!#>g05!&Jd%!su%p!#>l&!|a%p!#5T&!#>{A!#>gRk!#>gP4!#>g2!$$Y$!#>g<52!#>g853!#>g<4!#>g-L!-Y&~!-Y&X!#5a7l!#5a,k!vx$!x0$!-Y&15>!#5aYCO4SCl!#5a%!-Y&A5:!#5aEl!#5a+!#EaF!#5a[!}8$[!#5a::p+03!5'|M5C!#5a,=!#5a$mQ!w7%!|<$X!#5a3!tO%!tT%wf0QCk!#5aBmO3fw!#5a,A!#5a2@!#5a~!#5a>!{g~!{gGR!{g?!'?&,Cnp!#4v&k!-Y:15?!{gZDO4SC!/Pc&!-Y:A5;!{gFoO3SCp!{j'!#NRF!{j\!%0$$!{j;;p+!0LF%!{jJ!'C[,5!'C[$CqQ!w:%!{o$!'C>3!tO&!tT%xf0QC!/Q/BCq!,8b1B!{j3A!{j~!{j>!#>ES!#k{Up!#>YH!$Kt$!#>E'50p!$@t%!#>E953!#>E38p+056!#>E15!zP$!su&p!#>J&mp!|a+p!#>YD!#>ERo!#=j%C!5M`/!#uD$!#=s=6!#=s97!#=s<8!#=s-P!-YJ~!-YJO!#5%7o!#5%,r!wP,!-YJ15A!#5%YFO4SCs!#5%%!-YJA5=!#5%Es!#=j+!#D_F!#4~[!|X$^!#4~:=p+03A!#4~M!7O?,5@!#4~$tQ!w7%!{\$[!#4~3!tO%!tT%zf0QCr!#4~BtO3fz!#4~,D!#4~2C!#4~~!#4~6!{V~!{V>U!{V>5!08?,Cup!$B;%4n!-YZ15!08?Y5GO4SCv!{V&!-YZA5>!{VFv!{V,!#M<F!{V\!%3A$!{V;>p+03!'M:M5!'M:,5!08S$CwQ!w7%np+04!'L{3!tO&!tT%{f0QCu!{VCw!,;51E!{V3D!{V~!{V6!#=NS!#jCUp!#=bHSp!%S$$!#=N&!wN$6!#=N=7!#=N3<p+05:!#=N1!5\5$!su&p!#=S%5!sA$0p!|[+p!#=b?!#=NQ53!#TmP<!#Tm39!#=xA:!#=x9;!#=x<<!#=x-T!-Yj~!-YjF!#5?72!#5?,x!wl,!-Yj15!05}Y5IO4SC!%|v%!-YjB!6&o%!#5?@y!#5?+!#D+F!#5?[!|t$!06F:5@p+03!'U|M5!'U|,5!06F$CzQ!w7%!%V0$!#5?3!tO%!tT%}f0QCx!#5?BzO3f}!#5?,G!#5?2F!#5?~!#5?-!{E~!{E5X!{E?!05#,C{p!#48'!-Yz15!05#Y5JO4SC|!{E&!-YzA!62i%!{EA|!{E,!#LPF!{E\!$n^$!{E;Ap+03!05HM5!05H,5!05H$C}Q!w7%1p+04!05H3!tO&!tT%~f0QC{!{EC}!,=]1H!{E3G!{E~!{E-!#=VS!#i2Up!#=jH!&`U%!#=V'8p!$7X$!#=V;;!#=V3@p+05>!#=V1!5hC$!su&p!#=[&5p!#=j&3p!#=jD!#=VR!+C}&Cf!#=+/=!#=+A>!#=+9?!#=+<@!#=+-X!-Z2~!-Z2=!#4\7!03T,C~!w4,!-Z215!03TY5LO4SD!/S/&!-Z2A5C!#4\DD0O3SD1!#4_&!#Z;F!#4_[!|?$!03x:5Cp+!0\@%!#4_I!'c3,5!03x$D2Q!w:%3p+04!03x3!tO&!s''1Af0QC!/SVBD2!'>X$A!#4e,J!#4e2I!#4e~!-ZH~!-ZH6!{=8!02_,D3p!#3P'!-ZH15!02_Y5MO4SD!+;M&!-ZHA5D!{=F4!#<s+!#KpF!{:\gp+04!03$:5Dp+03!'i2M5!'i2,5!03$$D5Q!w7%4p+04!03$3!tO&!s''1Bf0QD3!{:C5!{:%!,@0-K!{:3J!{:~!-Z^U!#g^Vp!#=,H!$,5$!#<q+<p!#zy%!#<q:?!#<q3Dp+05B!#<q1A!#<q$!su%p!#<v&9p!#=,&7p!#=,D!#<qR;!#<q&!2ZB/!#Z7$!#<q=B!#<q9C!#<q<D!#<q-\!-Z^~!-Z^4!#4Q7!01=,D6!v~,!-Z^15!01=Y5OO4SD7!#4Q%!-Z^A5F!#4QE7!#4Q'!#YMG!#4Q[!|-$!01^:5Fp+!0X<%!#4QI!'nY,5!01^$D8Q!w7%6p+04!01^3!tO&!s''1Df0QD6!#4QB8!#4Q$D!#4Q,M!#4Q2L!#4Qz!{%~^!{%?!00E,D!#3-,!-Zt15!00EY5PO4SD!/K}&!-ZtA5G!{%F:O3SD;!{+'!{1G!{+\jp+04!00i:5Gp+03!00iM5!00i,5!00i$D<Q!w:%7p+04!00i3!tO&!s''1Ef0QD!/LLBD<!{+%!,B^-N!{+3M!{+y!#<OR!#f_Vp!#<cH_p+04]!#<O+@p!#q-%!#<O:C!#<O3Hp+05F!#<O1E!z6%!su%p!#<T&=p!#<c&;p!#<cD!#<OR?!#hrPH!#hr3E!#<yAF!#<y9G!#<y<H!#<y-`!-[2~!-[2'!#4m7!0/P,D=!wB,!-[215!0/PY5RO4SD>!#4m%!-[2A5I!#4mE>!#<p+!#XbF!#4j[!$vO$!#4j:Ip+!0Uq%!#4jI!'i0,5!0/q$D?Q!w7%9!}H$!#4j3!tO%!s''1Gf0QD=!#4jB?!#4j$G!#4j,P!#4j2O!#4jr!zpua!zp?!0-U,D@p!#39'!-[H15!0-UY5SO4SDA!zp&!-[HA5J!zpFA!zp,!#`YF!zp\mp+04!0-v:5Jp+03!0-vM5!0-v,5!0-v$DBQ!w7%:p+04!0-v3!tO&!s''1Hf0QD@!zpC!+YR%!,E1-Q!zp3P!zpq!#<TS!#e]Up!#<hH!#st$!#<T+Dp!#s6$!#<T;G!#<T3L!xL$!#<T1I!z-%!su%p!#<Y&Ap!#<h&?p!#<hD!#<TRC!#;y%D1!#<&/I!#<&AJ!#<&9K!#<&<L!#<&-d!-[^~!#4/7!0,3,DC!vb,!-[^15!0,3Y5UO4SDD!#4/%!-[^A5L!#4/ED!#4/+!#WeF!#4/[!{j$!0,T:!zf$3!'YcM5!'Yc,5!0,T$DEQ!w7%<!|h$!#4/3o!}6+mp+01Jf0QD!+f[BDE!#4/$J!#4/,S!#4/2!-}qk!z_ld!z_?!0+;,D!~\$!~H%!-[t15!0+;Y5VO4SD!+:&%!-[tB5M!z_FG!z_,!#_KF!z_[!$z{%!z_;Mp+03!0+\M5!0+\,5!0+\$DHQ!w7%=p+04!0+\3!tO&!s''1Kf0QDF!z_CH!z_%!,GY-T!z_3S!z_i!#;`S!#dLUp!#;tH!#jB$!#;`+Hp!#a>%!#;`:K!#;`3Pp+05N!#;`1M!y~%!su%p!#;e&Ep!#;t&Cp!#;tD!#;`RG!#;`&;!#;`/M!#;`AN!#;`9O!#;`<P!#;`-h!-\2u!#3v7!0'@,DI!vT,!-\215!0'@Y5XO4SD!/O9&!-\2A5O!#3vEJO3SDK!#3y&!{&G!#3y[!t0$!0'd:5Op+!0P/%!#3yI!0'd,5!0'd$DLQ!w:%?!|]$!#3y3!tO%!s''1Mf0QD!/O`BDL!#3y$M!#3y,V!#3y2U!#3yb!zQcg!zQ?!'xV,DMp!~++!-\H15!0&KY5YO4SD!&/P&!-\HA!7:i%!zQA!&/P+!#^@G!-\i/!zNO3p+05!0&l:5Pp+03!&|KM5!&|K,5!0&l$DOQ!w7%@p+04!&|N3!tO&!s''1Nf0QD!&/KBDO!zN%!,J+-W!zN3V!zNa!#;AS!#c>Up!#;UHkp+04!8bq+!#OH$N!#;A=O!#;A3Tp+05R!#;A1Q!yv%!su%p!#;F&Ip!#;U&Gp!#;UD!#;ARK!#eQPT!#eQ3Q!#;kAR!#;k9S!#;k<T!#;k-l!-\^l!#477!++x,DP!vp,!-\^15!0%SY5[O4SDQ!#47%!-\^A5R!#47EQ!#47+!{CG!-]#/!#47N!{x$3!#47:Rp+!0Md%!#47I!'%s,5!0%t$DRQ!w7%!v~$!'%v3!tO&!s''1Pf0QDP!#47BRO!sS'!#47'Y!#472X!#47Z!z=Zj!z=?!0$[,D!vG$!~4%!-\t15!0$[Y5\O4SD!/HY&!-\tA5S!z=FTO3SDU!z@'!#6bF!-]@/!z@O6p+05!0%#:5Sp+03!0%#M5!0%#,5!0%#$DVQ!w:%!~Q$!0%#3!tO&!s''1Qf0QD!/I$BDV!z@%Q!z@-Z!z@3Y!z@Y!#;IS!#b3Up!#;]G!#Zh%!#;I+!~#$!'gw=5!'gw35Xp+05!'gw15!'gw$!su&p!#;N&Mp!#;]&Kp!#;]D!#;IR!'gw&D!8oA/5!'gwA5!'gw95!'gw<5!'gw-50!-]+c!#3W7!0#f,DW!v8,!-]+15!0#fY5^O4SDX!#3W%!-]+A5U!#3WEX!#:n+!zcG!-]M/!#3TN!%%?$!#3T:Up+!0KA%!#3TI!0$/,5!0$/$DYQ!w7%!zD$!0$/3!tO&!s''1Sf0QDW!#3TBY!#3T$S!#3T,\!#3T2[!#3TR!z+Qm!z+?!/~k,DZp!}C+!-]<15!/~kY5_O4SD[!z+&!-]<A5V!z+F[!z+,!#5nF!-]]/!z+O!$4c$!z+;Vp+03!0#4M5!0#4,5!0#4$D\Q!w7%!~=$!0#435!$64'!s'$1Tf0QDZ!z+C\!z+%T!z+-]!z+3\!z+Q!#:RS!#`}Up!#:fH!#R8$!#:R+Tp!#IN%!#:R:W!#:R3\p+05Z!#:R1Y!yf%!su%p!#:W&Qp!#:f&Op!#:fD!#:RR!'ML&DU!#:R/Y!#:RAZ!#:R9[!#:R<\!#:R-4!-]LZ!#3C7!/}s,D]!v&,!-]L15!/}sY5aO4SD^!#3C%!-]LA5X!#3CE^!#3C+!zUG!-]m/!#3CN!{2$!/~<:5Xp+!0HL%!#3CI!'=O,5!'=O$D_Q!w7%Hp+05!/~<3!tO&!s''1Vf0QD]!#3CB_!#3C$V!#3C,_!#3C2^!#3CJ!ysHp!ys?!/|{,D`p!||+!-]\15!&p?Y5bO4SDa!ys&!-]\A5!&pOE!sr$2!$+D,!yxB!-]}/!ysO!%,/$!ys;Yp+03!'C9M5!'C9,5!'C9$DbQ!w7%!~+$!/}D3!tO&!s''1Wf0QD`!ysCb!ys%W!ys-`!ys3_!ysI!#:0S!#_lUp!#:DH7p+05!5B6+!#M%$!5B6=5!5B635!w0$!5B615!'0V$!su&p!#:5&Up!#:D&!x$$!#:DA!#:0R!5B6P5`!#b#3!5B3A5!5B395!5B3<5!5B3-58!-]lQ!#3\7!/|$,Dcp!#=d'!-]l15!/|$Y5dO4SD!/L?&!-]lA5[!#3\EdO3SDe!#3_&!ztG!-^8/!#3_N!w8$!/|L:5[p+!0FS%!#3_I!/|L,5!/|L$DfQ!w:%Kp+05!/|L3!tO&!s''1Yf0QD!/LfBDf!#3_$Y!#3_,b!#3_2a!#3_B!ye?s!ye?!/{3,Dgp!}2+!-]|15!/{3Y5eO4SD!2G3&!-]|A5\!yeFh!#:C+!#5]F!-^E/!ybO?p+05!/{T:5\p+03!/{TM5!/{T,5!/{T$DiQ!w7%!}v$!/{T3!tO&!s''1Zf0QD!2GWBDi!yb%!2GZ-c!yb3!/ZNA!#:;S!#^^Up!#:OH!#D3$!#:;+\p!#CG$!#:;;!&|\35dp+05!&|\15!&|\$!su&p!#:@&Yp!#:O&Wp!#:OD!#:;R!&|\&D!'j^/5!&|2A5!&|295!&|2<5!&|2-5<!-^4H!~y8!/z;,Djp!#=7'!-^415!/z;Y5gO4SD!2Ii&!-^4A5^!~yFk!~y,!z9G!-^U/!~yO!zn$!/z\:!yg$3!/z\M5!/z\,!x}%SDlQ!w7%!|i$!/z\3!tO&!s''1\f0QD!2J5BDl!~y%\!~y-e!~y3d!~y;!yQ6v!yQ?!/yC,Dmp!#Cg'!-^D15!/yCY5hO4SD!/E/&!-^DA5_!yQFnO3SDo!yT'!#4lF!-^h/CO!-^hK!#5I$!/yg:5_p+03!/ygM5!/yg,5!/yg$DpQ!w:%!}e$!/yg3!tO&!s''1]f0QD!/ESBDp!yT%!2A]-f!yT3e!yT9!#9GS!#]SUp!#9[H!#<B$!#9G+`p!#4n%!#9G:!&v-35hp+05!&v-15!&v-$!su&p!#9L&]p!#9[&[p!#9[D!#9GR!&v-&Do!#9G/!&u\A5!&u\95!&u\<5!&u\-5@!-^T?!~k8!/xN,Dqp!xO+!-^T15!/xNY5jO4SD!2Cl&!-^TA5a!~kFr!#9>+!z'G!-^u/CO!-^uK!%2<%!~h;ap+!0A;%!~hJ!/xo,5!/xo$DsQ!w7%!|[$!/xo3!tO&!s''1_f0QD!2D8BDs!~h%_!~h-h!~h3g!~h3!y@,y!y@?!/wS,Dtp!#BT'!-^d15!/wSY5kO4SD!2;9&!-^dA5b!y@Fu!y@,!#4JF!-_,/CO!-_,K!#5#$C!-_,95bp!/pU$!y@L!/wt,!#36$SDvQ!w7%!}Q$!/wt3!tO&!s''1`f1QD!2;]BDv!y@%`!-_,:p+0!7jP$!y@,!#8zS!#\EUp!#96H!ud$!&oX+!#Jh$!&oX=5!&oX35lp+05!&oX15!&oX$!su&p!#9#&ap!#96&_p!#96D!#8zR!&oXP5!&oX35!&oXA5!&oX95!&oX<5!&oX-5D!-^t9!#3+7!9Mf/!xk&!-^t15!/v[Y5mO4SD!/IQ&!-^wA5d!#3%Ew!#3%+!zGG!-_@/CO!-_@K!%/0%!-_@95ep+03!/o{M5!/o{,5!/o{$Dx!wQ6!/t0,Dyp!wT'!/p@3!tl&!s''1cf4QD!/=iBD!/J7%c!-_@:p+05k!#3F2!v;$!-^p1!vz%G!-^p9!}<$!05u$!v;Jo!v;-!|$$SDz!v;6X!v;-{p!#4[&D!v;4!tl%!s''1df5QD!%czBDz!v;%d!-^p:p!|q$!v;-!#6YS!#XcUp!{LI!ub$!&g'+!#Gz$!&g'=5!&g'360p+05!&g'15m!|v%!su%p!#6^&!w&$dp+05cp!#6mD!#6YR!&g'P6!&g'35!&g'A5!&g'95!&g'<6!&g'-5H!-^H=!$}p%!+-D95ip+!0&f%!|#I62!|#-l!|#%|!|#6[!|#-}p!y|'G!|#4!tl%!s''1gf8QD!/CPBD|!|#%g!-^H:!vZ$!|#1!v/-!zr$K!-]x9!yk$3!/_vM6!/_v,!xW%SD~!v/6!/d',E!{@$!}2$!/`;3!tl&!s''1hf9QE0!v/C~!v/%h!-]x:!yH%!v/+!#3-S!#RJUp!#3BH!u`$!&[J+!#B-$!&[J=5!&[J364!zU$!#3-06!&[J$!su&p!#33&ip!#3B&gp!#3BD!#3-R!&[JP6!&[J36!&[JA6!&[J96!&[J<6!&[J-5L!-]P6!wX%M!-]P9!v`$!/{E$!{vJ!'nm,!ws%!{s6^!#Ce/!yj$!'o+3!$vw%!s''1k!-]P65!/Z_+!|2B!uS8mp+!/v|%!uSJ!/X8,6!97a%!tj&!}/+t!}/33!}//!uX0Q!wE+Op+01l!-]$65`!uX`np+04!'dMM6!'dM,!zN&3!tj&!uX+u!uX3!'cT'!#3_S!#M/Up!#3sH!{<%!#3_'60!|O$!#3_<63!#3_38!x`$!#3_1!&Pd$!su&p!#3d&mp!#3s&kp!#3sD!#3_Ro!#3_P8!#3_3!&Q6A6!&Q696!&Q6<6!&Q6-5P!-\X8!wZ%Q!s''1n!-\X65b!{G_61p+04!'T$M6!'T$,64!{G,o!-\X:!u~$!{G,!tkP2p+!/dL%!tkJ!'LQ,!w{&3p+020!-\0:!wP%!tk$!}2T!#G`Up!}FI!xe%!}2,!uE$!&DH=6!&DH36<!wq$!}22!&DH$!su&!v~'!xp$!#JK$op!}FE!}2R6!&DHP6!&DH36!&DHA6!&DH96!&DH<6!&DH-5T!-[`X!vd$4!'E$M6!'E$,!ww%!zZ%2!-[`:!u;$!zZ&!-[8-!#[77!/;,/!#6/+!-[876!/;6Y6?O4SE1!#[@%!-[8A66!#[@D!sr$!u%&!|CG!-[Y/CO!-[Yf!#FVVp!~8I!~3$!&8n+!#;U$!&8n=6!&8n36@p+06!&8n16!&8n$!su&p!~%'5p!~8'3p!~8E!}|S7!}|Q@O4SE2O3SE!~&1!&9FA6!&9F96!&9F<6!&9F-5XOQSE4f0O3i363ms8pB0136!-[\4p!~d$2O!-[K,E4!|n?i!|n0!yA+!-[K76!'<'DE2!|T%SE5!-[KB6!4%%$E6!|Z0E!|G+!zWG!-[Y/CO!-[Y6372d!+NV$7Q@NQ!-Xb&B@QC!8;Q&B?O!+Lq%!v6%Q!,I/$!s1$COO!-Xb5!sd$!-Xb'B@!w4,!}WM!#D?Fp!}\X!$tJ%!}W+9!x&'!}W;!93K36A!z\&!}W0!93K$!su&!x0$p!}\T!}WS!93KP6AO4SE7O3SE!1ad/6!93NA6!93N96@!}W=!93N-5!93N+!|t8!'<v&SE9O2SE!#pf$p!xd&!-Xb76!'=&DE!&+i%!~^3>O2SE;!-XdB6!'<~4E8O2SE<!}5%!z5G!-XuIQ!-Xp9!yV$4!'EQM6!'EQ,6:!#?O&5fF!y@%!-P%36?!-P%=!-Xp66@!zc%5SE=O!-SY766!sy/!-XpB6@!-XpO!sU$!sS7F!sSF=QE5!sa6G!t6OH!t6H!v&+5!s>:!t'9I!t'F!-Xp9!wT$!-Xp761!seD<!se4!ty-3!ty6p!#dD%!s>65!;US6!-Xp8!w'<L!sSMp!#c{$!uW1p!#r=$!uC62!uC:>!vBDO!vB6E6O!-Xp`E>f2p!-fw&^!-Xp+E>!{z$!-Xp-68QE>O4Q@Xp!#:i&Y!s''26fGQE:QE9!u9-<!u|3p!#}'$!s60e!s62f!s62g!s62k!ug9SE?!-Xk$^!+e<%E!4N4$!-Xk15!9_,&SE@!$@O%!+eN0E<QE;O!+eN%EAO!+eN+4<QEAO3SEBeQEB!+eN-!#7t$CO!+eN,E!&SK$!+eN,5lO2SE!9kX/E!9kX7!yf&SEE!+eQ\5oO2SEF!u`&GO2O2SEH!tJ0HO!+eWG61!#ES'O!+eWE6!#;&,!;R/%!+eW,EI!+eW-EIO!+eW;6D!sn,FO2SEJO!+eZ[@eQ!-W</66O2SEK!-W?sE!9Qi$4>!-W?/E9QE?O4Q@gp!#MJ&!{~$kp!#?F&Wp!#DM/YQ!#<v79p+!/p/%!#<vIB!#<v,<!|1%LQELp!#EX&Zp+027!-W:5EL!-W:0!%#z%!sU$QE!9L|&!|N$!u9+!#lo3!#QK527!un$Q2zO7SEM!#X>%!#F}$!v6%!sx%!sR%O4SE!;<%%WQ8=QEMQENp!-W:5Q@k!sh,!uW%!,5P%!-W5]6B!-W516!9t?%!~u$O!~u/=QEOO3SEPeQEP!~u0?O2SE!9n,/EQ!~u4mO2SE!9m%/E!9m%2EF!~h]60O2SES!~h&!,sP$EU!t=0U!~hJ!sa$V!~kOC!v],E!~k5W!~k0W!~k>E!sn,GO2SEXO!-W;z67O2SEY!#~+'Z!#H7&!-W>CEYp!/#r-!$5d$I!-W>~up!#3WJ!~T&!-W>%4!sK$]!sF$!-W>9!s}$4!'PbM6!'Pb,!#Y`$!vz,ED!#Wd,jp+05Xf=O8Q@ug049@Q1zfJ!sN$R!zd&[!#?&2oO2!#>R?h!s62i!s62j!s62n!#?&:\f2O5g04:WSE]!tg%E[!tj$[Q2_Q75QE\O!,#x$!7g3\6!;h<26!;h<+SE^!#3b-@QE^O3SE_eQE_!#3b/BO2SE`!#3b/`!#3b&ES!~>0S!#3U2V!#3U]!&|E,EaO2SE!-pw/E!-pwI6!&oV,E!-pwG6F!vM,HO2SE!:Jf1SE!:cQ/Ee!#3U=H!sq,JO2SEfO!-p}~!-p};JQ4iQ9B!-p}G!yt$NQ1!::E$Q4mQ4NO!/9f$!:J?06:O2SEg!#@knNQ12QEE!{P&EE!x#$!tN&!#H;%1UQEG!8FH$12Q!|I%MQETf0O!4K;$Bf1QEFf0O6!sD&LQEGQEFO4Q5\!sW-QESO4SEhf0O2Q2SQEhO1Q!9aH&!#ha$!#El$p!#]I&]p!#XR/_!#4~8?p+04!/c,M6!/c,,6BO!#Wl$5`fNO;SEif5!tl&iO!6I5'4!-e&W6!/`;%SEjO2SE!;3K&E!zV$lO!-e56!#3sQJO4SEmO3SEnO2SEoQEX!},%p!#[A&SEq!-e@2E!,=6&ElO2SEr!sX%sQ!sP8EJ!sE%tQEq!,4b%E!-:P%!s1$QEtO3eQEsg04=5SEuQEJQEjO2!-Et4EkO2Q!t=%Q6}!t'$r!-Er,EkQElO3SEvg04>R!s6&2!-Eq'EvQEt!-0sX!#n}Lp!#g>R!zV&!#fi'!{#$!/c~=6!/c~36J!zQ$!#fi1!/c~$!su&p!|,'?p+06>p+06=p!#|z&;p!#>h&9p!#qt&!#g>$!#fiR!/c~&En!#f9/!/cTA6!/cT96!/cT<6!/cT-5b!-eL$B@QEap!wi/1Up!9a%&M!#YB+EO2SE!:|$%!#eq<m!#om&!$+a&EXO2SEyp!9}Y&Af|fx!$i=/!#ep+A!sa%!$O~&EoO2SE{!y7K!$i>&OOfXQB@fTQ3FfP!#el&!-GL<!-GX1!-2G1!sG-=@!-0u'E|!-203E}!s95~!-2C%E~O2O3SF0g04?g!-Gs8!sf$!-Gs+!-f?-!t<$!-f?$O4SF1!-f<GAdQAc!,WJ%b!,VJ4!9ZX'SF2!,VO,62O2SF3!,V78E{!,V~3EO2SF4!t,6!-@]&!,Yh6!-YO'ExO!-cP55!-ey'F5O4Q6=!t\8p!#\g%!sO%6QA[Q!-Y8$!,Z#C!-^E%SF!7V>%QEw!tU8!-]Z'F8!v@/1O2SF9!tb<!-\,'F:QAQQAR!,Z8,Ea!,Z8@Ez!w#0QEp!tg8!-,h'F;!-^O-!sO5!-1>'F<QATQA!5NY'f!7Oj<=3O1SF=O1SF>!{0+F?O2SF!|b3!-Mn1F0O2SF!#`m%!-8Z'B@O2QFA!-8Z2F0!-8Z@!{L$O4O2SFBO!-8Z,!s^$FB!-MnVB=!,_j&QB;QF<!xC/3O2SF!w\:!#?hUKO4SFDO3SF!|/$!6m}$!,_Y$2QF;!{{7!-K%1!#6`:F!&PQ%O2Q!zU$!,`I'F:!,`;-SFG!{l9!,cc'!#8#'!tk%F2O4SFHQ!~Z:p!#YL$!yd&I!,c}+SFJ!vE1!#KW,4!#cm,SFK!w_7!,tP96B!uZ&!t>%LQ<FQ!~k%!-K{&F6QA~QB0O4SFM!{;&YQF@!;n&$Q!#w3,!#h`$!-KY&E{QEyO3QEp!-bE+g04@SSFNQF@g04AhQ;cQ15Q;|O1SFOQ5jQFO!#90&!#8d-!s%>]!#8[2!#8g/FPO1SFQQ5nQFOQFQ!#8l$R!#MI%}O1SFSO2SFT!#F'7!}i4!#:F1!s5&?!tG7!9I4'SFVO2SFW!#F/'FX!#E]2FTQF!#`0$FX!#EZ%F!6hS+FWQFWO3e!sV0!#EH$F!+#n$2QEuQF?QFT!6FH$f!sB%Q6gQ1KQ1Bg04BHQ1KQFOQ5tQFRQ2@!6kW'5O3SFYO3SFZg04C0SF[QF@QFR!#Eq,FZQF!6g~Y!$5uQp!#EvMbp+05`!#Eq+C!#At%!#Eq;F!#Eq3Kp!#CN$!#Eq/H!#Eq$!su%p!$-&&!#EvP!#EqRB!#Eh%FE!#Eq/H!#EqAI!#Eq9J!#Eq<K!#Eq-c!-Oc'!#4u-FJQ!#3K1FL!#4&2FFQE!%<@$2!#37'FMO4SF\!#3%:!-O{6!#D6<FP!|P,]O1SF^!|s5_!#C}%F_!~7%`g04DESFa!#Cb%FS!#Cb+!sf$2O3!{@$SFb!#Cb/!#7k4!#7H-F!-{H%!}L$SFc!#78%QFKQ!ud+!#392GQ!#=l-dO2SFe!#613!#=l0`O2SFf!#=l1F@O2QFf!#=l3`!#=lAb!#=l'g!#=l/`O1QFg!#=lP!-3>$F6!#=^-!t%$h!#9Z=!#=^PLO4SFiO3SFjO2SFk!#=^+Bh!yv$O4SFl!-3OYFi!#=a+2O4SFm!-3R+FI!-3A-SFn!#=d9!-3326G!sv%<O4SFoQ!#@a9p!$g:%!#<L$pQ<F!-300EcO2SF!6q_7!#=G:C!#=G,!}K4!7-u+6I!#>K$rO2SFs!#@S&!-3A'F:!-30+SFt!{'$ZQFe!-334!#=l&FZQFW!-y$,FNQFeQ!#<$BGQ!#;P-uO2SFv!#;P+w!#;P6!,cA$Fw!#;P&v!#;P+vQFv!#;P9e!#;P,d!#;P1eQ!#;#$xQF[!s4$!#:z/xQFv!#:zY!$IvU!#;#I!#Yr$!#:z+Dp!#Do$!#:z;!&u/36Lp!#8W$!#:z/!&u/$!su&p!#Yw&!#;#P!#:zR!&u/&Fj!#:z/!&u/A6!&u/96!&u/<6!&u/-5d!#:z+!~34!}h/FpQFc!}M'FqQFtO4SFy!{w9!#:bBGQ!#:K$z!#:K4{!#:K&{!#:K$|Q!#:F'1VQ:OO1SF}!#:N,z!#:N/~!#W25!#5g-!#5&1!#:N%vO2SG0!-AP/!uP&!#Fa5GQF=O1SG!u+,2SG2!~p4!#:S0|O2SG3!#:S2eO2QG3!#:S3|!#:SA~!#:S&G4!#:S/|O1QG4!#QAVAAQA!7ij$Q5|QF:O4SG5!#:d+5O2SG6!#6w=!#:dPMO4SG7O3SG8O2SG9!#Mp+G:QA9QF8O4O4SG;!-51<!7m'%G<!#:xGG7!#:x+<O4SG=Q!:;J'!#9e$A=O!#ZIG!6#A%G!:%b26H!t+%6O4Q!#>-9p!#{'%!sg%?QFcQA!6AK-!#7T'EK!$&^+!tT8!#;88D!#;8=G9QEfO2SG@O2SGA!#=x%Q6!7nJ&FIQAFQ!/AA$O4SGBO4f[QG2fWQ3FfS!#;-6xQFv!/500FsQ!7://wQ!6v?%w!~$$GCO2SGD!#oV9G@!sN%2SGE!#;@'GF!#;@3rQG!$9&$GFQ!-wf/!sB$!si'G!#;S'GGQGG!#;S/!#;P%sO2!sq'6}!s~+!#nD&Fs!6tD+GCO3SGHO3SGIQ;nQFsQ5t!s<$!#;d'GIQGG!#;dY!$T'U!#;iI!%io%!#;d'Ep!#Bo$!#;d;!<Ry36Mp!#9A$!#;d/!<Ry$!su&p!#Oj&!#;iP!#;dR!<S6&G!$Uf0!<RaA6!<Ra96!<Ra<6M!#;d-e!/5F1!#4B-!#3L1G0!#3L%SGJ!#3O$!|U;!/58B!#OZ:!s8':OO1SGKO1SGLO1SGM!#<43GN!s95!88'$KQG!7DN$GP!/Sw22Z!-x3-!si$2!74d41VQ!t?$2O3QGCO4SGQ!#ln;G5Q!#9,'G!$rK$CQGE!#H5%!#bR$!vK2!#G@4!#<W0R!#4A3!#<W/GPO2SGS!#<W1G2O2QGS!#<W2GP!#<W@G!7$g'GT!#<W-!s^$GT!#<WWUQAT!#7I$6KQFIO4SGU!#<W+6O2SGV!#8>=!#<WPNO4SGWO3SGXO2SGY!#<W,ZQ<FQF2O!#fx5!#nF'!#<CAW!#<C+6O4Q!:NH'G?!{r$R!{r%[!#<CD!#ru$SG\!#<C2I!t+%:O4SG]Q!#?h9p!$@O$!sj&^QFcQAW!#PK-ZO2SG_!tJ9!#<98E!#<9>Y!#PK+K!#9d$`!#?@'!#r{+Fp!#r`+SGaO4SGbO4f\QGRfXQ3FfT!#g9;GAQGHO3QGE!#<N1W!#<N0V!#330!~|'G!75B1SGcO1SGd!#<|%Gd!~]%eO2SGf!#QM=!#44-!s%/!s8%@O1SGg!#3l2!t@'hO2SGi!#=^+j!#=^3VQG!-5K$Gj!#=^%GiO2SGk!#<@&iQGiO3SGl!#=Q4WO2!sd'6}!sq+!#=Q'!7O8,G!%]q$GmQ;nQFW!uv$e!#=N-mQGi!#=NY!$&@,p!#=Sp!#R9$!#=N+Fp!#E7$!#=N;!0^w36Np!#;'$!#=N/!0^w$!su&p!#R>&!#=SP!#=NR!#f#&G!:x^/6!0^MA6!0^M96!0^M<6!0^M-5f!/Kn7GUQ!#6\'GZ!~84`!#Dn%!#GE%!#:>%[O4SGnQ3FQ!}x;Q!/KxD!}_2!s>7Gc!|P/o!|c5p!s95q!#=j&q!~3%r!#=j/!#fV-!sd$!#=e+!sA0o!#=e&eO4SGs!#=e/G!#Uk3!#70-G^!#=k&!}s$t!#6x&G_QGaO4!vM$!#=h2!uo-=2O1SGuO1SGvO1SGw!uR+2SGx!#5~3!#>$0rO2SGy!#>$2RO2QGy!#>$3r!#>$As!#>$'z!#>$/rO1QGz!#g-Q}Q6;QFp!#g--7O2SG{!#9t=!#=oPOO4SG|O3SG}O2SG~!#:L;1UQG~!#:O+LO2O2SH0!{O-<!#>A6!#}+1!#>A;|!#>A+:!-b5-G^QG0!-b#'SH1!#>A8!-aq'!#>0'J!ss%IO4SH2Q!#AA4F9!#=~$H3Q<F!-a]0!#8t0p!%;?$!#~-+H!:kW>!#>@3F!zB$H5!vu7H!628$F6O4SH6!$%$+G?!$%$+SH!s,$f]QGx!-b@3!#>-'GmQGi!#={1v!#={3!#3?1!#<q&:OO1SH8!~q2H9O1SH:!#>'%H:!~v$H;O2SH<!#>':!#=q1!#4r0!#={;H=O2SH>!#={'H?!#={3uQH!%-C$H?!#={%H>O2SH!8-1$CQH>QH>O3SHA!#={4vO2!sd'6}!sq+!#={'v!#={+H!,6i$HBQ;nQFv!un$;!#={,HBQH>!#={Y!$AB2p!#>$k!#TP$!#={+Gp!#Fo$!#={;J!#={3Op!#;X$!#={/L!#={$!su%p!#TU&!#>$P!#={RF!#={&!3{8/6L!#={AM!#={9N!#={<O!#={-g!#={'!#3g4!#3D-H3QGt!#33%SHCQH4Q!}U=!#=cEG!}J46!|M16QH9!|8/!/MF4HE!s95F!#=c%HF!}k%G!#TO235!#TO-!si$!#=h,!#j3,H!/Mw&H;O4SHH!#=h/!vJ/!v'%!s2&!#4y0!#5H$!}f%I!-pC0!#=h2GQ!#=P/HJ!-pb4!#=P-HGO2SH!7,12GxO2QH!7,13HG!#=P@!uS$O4O2SH!7,1/!s^$HL!$<FWXQBW!#TR%CQG!/bb-68O2SHM!#9:=!#=^PPO4SHNO3SHOO2SHP!#=^>HP!#=^+M!#:q$Q!#=^,6!#=^7j!#=^GHNO3O1SHRO2SHS!#<o%Q!;&2'H3QG0!#rY%O4SHT!#U#A!/5_&H!7+N2!#S7$!#AQ$!#AD4F!8v?%HV!}e$Z!t;%W!#=u;9!#=u/X!tZ9!#=u8G!zg%YO2SHZ!tD&[!#={0Q!#@e'SH\!#s;+G^Q<F!#s0'O4f^QHJfZQ3FfV!#=x5HBQH>!#=x0H5!/xO3HY!#<4+]!#<41!#?{0!/w=&!sM&2!sD2!$a8%CQ;h!s{,!/xa&H5!#j4'H5QH5!7|`2!sh%!/xj%!#AA0!/xs5!st$!7|[5!tt,!#=B&H5!/x|$H^Q;nQH5Q!/x|2H^QH5!#=7Y!$WX7p!#=<f!#T9$!#=7+Hp!#Ev$!#=7;!'`i36Pp!#:l$!#=7/!'`i$!su&p!#T>&!#=<P!#=7R!'`i&H!<`H/6!'`iA6!'`i96!'`i<6!'`i-5h!#=7+!#3:,HWQ!}d+!|i2HI!|i$SH_!|l=!#=7H!s+'<j!#<Q-`!#<d4a!#<d&a!#<d$b!/xm;!sd$!#<_+!7x1'<5!s<$;dO4SHc!#<Z0!um:!s8&[QHZ!#MP%JQ!uj-!#<O2!#<R$vO1SHd!#<W-e!#4#3!#<W0bO2SH!$;12HJO2QH!$;13Hb!#<WAc!#<W'!$;1/!s^$Hg!#j'WGQA!8zM%65QG!6nU-69O2SH!$;?lQO4SHiO3SHjO2SHk!#<W?!$8,,N!sO$!#<T+:!#:3$!$;i3!#~O1!#<W;!$;i%SHmO2SHnQFpO4SHoQ!;8B'HVQG0!#~W%O4SHp!#j[B@!u=4p!#I|$SHqO2!#@M$!#@@4FC!#;<%rQGtQG<!t;%s!v+3Eg!#<P,t!tP9!#<P8H!#Un$SH!7-K%HvQ<F!#?>$!#v3'H3QHIQA=O4SHw!{c&_QHef[Q3FfW!#j?;HY!/w,$HY!#<H1!7m@4Hm!#<H+x!#QV2H!05o'!sB&2QH!05m0!se+!#<2'!7lW+HSQH!7lW&H!7lW+H!05i7H!7lW0H!05g1H!7lW%HyQ;nQH!7lW4HyQH!7lWY!$lH=p!#;na!&Wo%!#;i'Ip!#Cj$!#;i;!=L=36Qp!#9F$!#;i/!%7:$!su&p!#R+&!#;nP!#;iR!3fe&H!$<,0!=KqA6!=Kq96!=Kq<6Q!#;i-i!#;i+!~I-HsQ!|}2HvQHu!|N+!|=%SHz!|@9!$#GE!s+$!7kq'H{!#;_4|!#;_&|!#;_$}!#h&0!#P}-{!#;_%!7k[&H!$<56!#63-!#5H1Hn!#5H'Q3FQ!uM&!#;L2GQ!#;D/I0!#3-3!#;D0}O2SI1!#;D2eO2QI1!#;D3}!#;DA!$;z'I2!#;D/}O1QI2!#;DW\QA[!#;D%=QH3!#;D-:O2SI3!#6h=!#;DPRO4SI4O3SI5O2SI6!#;D>I!6jD+6O!#;D/SI7!#ep$I8O4SI9!#;J3\!#;JGI!+p[%O2SI:QG?O4SI;Q!;Q>'HrQ<F!#m^%!#~yD!$&&$SI<!#;G2MO2SI=O2SI>!#?@$!#?34F!86@%I?QGtQF7O4SI@!#gu=;O2SIA!%96$IBO2SICO2SID!ti9!#;]8I!up'!;Od$QIE!#Rl$!$%s'HVQHIQA!wx$FO4SIGO4SIHO4f`QI0f\Q3FfX!#;`<m!#;`%m!#;`1q!#;`3I=!#;`'II!#Q&2+06L!#:M&!sD&!#mV$!#;d/!si+!#;d'q!#;d+qQHq!0JS'6L!0JS,6L!#;h7q!0JS1!tP'!#;j'q!#;j$IJQ;nQHq!#;j3IJQHq!#;jY!%%9Ap!#;o\!#PZ$!#;j+J!ux%!#;j<!1RW36Rp!#9G$!#;j/!1RW$!su&p!#P_&!#;oP!#;jR!1RW&I5!#;j/!1R&A6!1R&96!1R&<6!1R&-5jOQSI!$dX0!#4+-!#3D1I:QAWO4SILO4SIM!#3J$!|P;!$<9HGQA!#PU%SI!$;`4I!$;`&I!$;`$I!$;`31X!#f7-I!$;`&!0J/&IQ!%%8H\QI>!#9#/SIRQI3Q!#76$SQBJQ!uf/SIT!'DM+!$ps3GuO1SIUO1SIV!#<D-W!#3j3!#<D/IPO2SIX!#<D1I0O2QIX!#<D2I!$;gAI!$;g'IY!#<D-!s^$IY!#f;W7Q!8F&%Q5}QHV!#<D-;O2SIZ!s[1!#<D]SO4SI[O3SI\O2SI]!#<D?]!#<D+P!#<D1^!#Ol$I_!#f>4!#{g1!#<A;[!#<A+`!#;5$6!9>O&I?QI`QB!yD$aO4SIb!#<DD!/b8%Ic!#<D2N!t2%d!#@=$!#@04G!9\y%IeQGtQB~O4SIf!#<A=<O2SI!#Pr$SIhO2SIiO2SIj!tf9!#<A8J!up'k!#<A%k!#RS$!$#s'HrQHIQA}O4SIlO4SImO4SInO4faQIW!=\b$Y!#<A;I=!#<A$I=!8KY,IKQ!|k$!|<4!#3V96!#3_3!#3e-!sA1!8VH,I!$1|4I!$1|4I!$1|&I!$1|$IrQ!8KK11!0Ax2I!$2+%SIs!sI'\!sD-o!#^#+!$#j$;}O1SIt!$#<%It!sb%uO5SIv!#4j5!#9;$!}'%!xQ$wQIMO4SIx!#4J+y!#4J5GQ!#4:0z!#4:3SI{!#4=0rO2SI|!#4=2WO2QI|!#4=3!$1|A!uB$!#4=$}!#4=/rO1QI}O3dQ!8Jb0X!$iq%IC!$#t+IuO3O3SI~Q2<Q<\!uy$Q!#4n%!8J7/Q!8J2'Isf0!}F=!s+$B7QId!#5,/SJ0QIZQI_O4SJ1QBJQ!~8'InO4O5fa!tk'WQ6qO3!{N$O5fYO!8J+2I{O2SJ2Q!8J#$XQIBQ!%Xj06=O!%Xj/6!%yV,!s6$!1Jk16!1Jk16!1Jk16<!%Xj9J3Q6T!vP%I~f@Q3!8KG4!se&!#DU$yQI~Q1UQIAQ1{!<`3$J4O2SJ5!s<$BQ2_Q6TO1O!8KJ&I!&^x,IB!{/$SJ6O2SJ!+\b%QJ5!sS8!#Ez$ICO2SJ8!{g%2QJ7Q6|QIC!{z$uO3Q6}!s|'O6Q!:t\%!#4_%O1SJ9QJ6!t}'UQ21!sn&SJ:Q!:tY$J:QJ6Q8GQIA!sE&3O4O6O6g04E1SJ;QIAQJ4Q21Q6!:>c&J4O!33}$:Q71QJ2O1!9v3'IKQ!|u$!|V4!#4TB!#4]1!#4T0C?O1O1SJ!8/|4J=!s95>!#4J%J>O2O3SJ?!#4J2!0dT'1VQ!sg$!sM$@!#4E5J!80Q&<PO5SJA!#4#/!#3a$!|G5I<QHM!#Oh'I@O4SJBQIDQIGO4SJCO4SJD!#A]8GQIUO1SJ!$'1+2SJF!#4A4JG!#4A/J?O2SJH!#4A2zO2QJH!#4A2J?!#4A@!u\$O!{:$I!#4A-!s^$JI!#4A?<ZO3SJJ!#46+8!#46AJ@!#461J1!#7n+=O2SJKQIbO4SJL!#3n6z!#3nAJGO2SJM!#3n-J3Q6S!ti%JJ!~O=8!~O,JJ!~O-?O1SJNO2SJO!~0&!8Vn,JJ!~J01cO2SJPO2SJ!+q0&JO!sS8J8!8W;&JQ!~?,!8W3%!sq'!~?/J9QJP!~70!sf%SJR!~7'RQJP!~7,1c!~7'Q!~2&N!~2$!8Ww&JN!~20M!~21!zn$!zG4!#?`K!~21:!8cs4J!;y44JT!}}'T!}V%UQ!8cn=!sg$!sM$V!}}6:!8cn1VQ1~O1SJW!#?D%JW!sb%XO5SJY!#?D8Iw!s80G\QG{!#C|%8QILO4SJZO4SJ[Q3FQ!~C%\!#?V7!~;1]!~;6^!~;1UO2SJ_!~;2JFO2QJ_!~;4U!~;BY!~;+`!~;0UO1QJ`!#?VHJ!+0F$Ja!~F,7!~FCV!~F+!~$%!#655cQHh!#I\'IfO4SJbQIjQImO4SJc!~X0JF!~XC^O2SJd!~X3R!t{%Ja!~X=7!~X-a!~X-!yH$eO2SJf!#>%,R!#>%,Ja!~]0JWO2SJgO2SJ!'>i&Jf!sS8J8!zA%2QJh!~],JX!~]+!sD$!~]2g!~]0!sf%SJi!~]'iQJg!~],JW!~]3e!~]$!;'@&Je!~]0d!~]2\f`Q!zi4!#=iE!#W{316QAk!~J5j!s95k!~]'k!}R%l!~]3!8zN-!sg$!sM$m!~]6Ak!~]1s!~U&1!8zl$JnO5SJo!~U0!}}%!s2&BQ!#eH:GV!#Q3$Jp!#e,-IFO4O4SJqO4SJr!#X_::UO1SJsO!~k-t!~k6u!~k1lO2SJv!~k3]O2QJv!~k4l!~kBo!~k+w!~k0lO1QJw!~kJ!3Xr$Jx!~k,6!~kCm!#>34J!#_S0C0!#Az'6pQIaO4SJyO4SJzQ3FQ!~k3]!~kCuO2SJ{!~k3Q!t{%Jx!~k=6!~k-x!~k-@O1SJ|O2SJ}!~k-Q!~k/x!#>J0sO2SJ~O2SK!$Q~&J}!sS8J8!%y,%QK0!~k-n!#>J+s!~k5~!#>J0!sf$SK1!~k&K1QJ~!#>J,s!~k3|!~k$!9|c&J|!~k0{!~k2rf`Q!zi4!#>JE!~k1!8{90SK!1MF4K!1MF&K3!}^$K4!~a3!%ex-K!1M9%SK5!~a6<I!~a0!#Ix$!s/$!sZ%6O5SK!1Mj<!#c{$!s2&eQ!#tD%O4QIwQJZ!#Rb$JqO4!#>/8!~B/K8!~B5K9!~B0K4O2SK:!~B3tO2QK:!~B3K!1E|AK!1E|'K;!~B/!s^$K;!~BIK!33V$K<!~B,5!~BBK5!#>/+z!#6J,bQ!#_Q:G!:A+%K=!#_6-IlO4SK>O4SK?!~S1t!~SBK9O2SK@!~S2!#V\$5QK<!~S=5!~S,K<!~S,;}O1SKAO2SK!~4'7q!}y+K<!~N02^O2SKCO2SK!-D>&KB!sS8J8!&&x%QKD!~N,K6!~N+!sD$!~N1KC!~N0!sf%SKE!~N'EQKC!~N,!;JW&!~N+K!s=%<!~N&KA!~N/K@!8zk0IC!$`m/4N!|I&!&%`$SKFO2SKGO!#x8-!#Y$$!#x:&KH!$4t2IBQK!%M<$KH!tu,4N!2?x+!uS%OO!s1%B!&&u'!&3b&Ig!9gn$K!=2Z$!#xm%!#PC$!#xo%SKJ!$5x%IgQ!s2&!#aU$!tx2!#z4'!v,$!#ax&!sH%p!#wO&<!%6O+IgO2g04F!#gu%1O6QKIQ;iQIg!;T3$UQIh!:}g$0O!:zJ$I!x]0!ur&!xL%!s3$!#yg&!}'0FO3SKKO3SKLQ;n!y-'F!#yu,KLp+06;!#ywY!%]?Ap!#y|\!$6h$!#yw+Kp!$%U%KM!#yz;!2@'36!#wW&!#yz/!2@'$!sx&p!$6p&!#z#P!#yzR!2@'&I\!#yz/!2?SA6!2?S96!2?S<6!2?S-5kOQSKN!#6'5!#e]$!s2&pQ!#r+%O4QJKQJyO4SKOQ3FQK?O4faQK8!#n-1!#=A9G!#=D06!s%7!#Tn$I!#=7&P!#=J4!<OS4KR!#=]&R!#37$S!#zJ0!#=<,!sd$!$Ku+!sA0!1;W$3QKFO4SKT!#=A/!uf%!#9X+wQK!13L$KU!&{L&!#HL/!:Gv,KVO2SK!#qI4!#=$0SO2SK!#yx2K8O2QK!#yx3KS!#=$AT!#=$'!#yx/!s^$K!#yxX!$zr&!ua$p!$5]'!#}O$JQHr!#@9$!vL&=Q!#x|4!#y}OTO4SKZO3SK[O!&C6,!2$%+!s/$G!:G1%!#`]&>O2SK\!u/0HU!#UJ'!sM'1_O2SK!1'I&IeQ3!#z+EK!8O['!$_k%O4SK^!#yjA!$d`%SK_QI3!#}N$!|e/GtQB!8h\$K`!10;;HM!sj&aQ!#xy8!9Av$2!#L9$!$b}'I?QHI!$b}%SKbO4O4fbQKWf^Q3FfZ!zE,!#xh2iQKKO3p+06<!#xj,KNQ!{P$!{-4!~I4!~O+!#Hs=G!~^=!s%%X!|J'c!~K3!s$1SKd!s95e!~l'e!~l%f!1;|,!:T;,!sa$!~i&!1;w4!t{2!tW9SKgQ!1<8$Kg!t:%hO2SKi!#3A%!~z:!v>0G!s816QA5!t87!t@,jO2SKk!#3TAfO2SKl!#3T2WO2QKl!#3T3f!#3TAi!#3T'm!#3T/fO1QKmO3d!12M8!|+/K`QJKQ!zE%SKnfbf0!zG;!<T`&KW!1<x+KhO3O3QKkQ=XQKVQK!wx$Kh!#E4&jO2O5O4!'Vo/mp+05kf!&`c9Jp+04!,^QM6!,^Q,!$:'$QIip!#@b%5!,^N3!$P#3fY!|`$!'BJ$!&_f$KM!s@&O4O!'I:S!&?OLp!#B>R!$=7$!#B9+Lp!$/J$!#B6;!,413!#{5$!,4116!,41$!su&p!$=<&!#B;P!#B6R!+w]&K[!#B6/!,3_A6!,3_96!,3_<6!,3_-5!>oR%KnfbQKk!{P53f:!zg,!wE$mf[!zg9Lp+04!,Y1M6!,Y1,6!23n1!$3h'>!'4F-!&][$!,YH3!y24f\p+06?!{%/!y7%!x;$!#G\$5mf\!{5%!sq0!z&3f]p+06@!sq5Op!y?+5nf]!13'T!%mjVp!|:H!wn&!{~,Pp+06!,$f=6!,$f36Xp+06!,$f16!,$f$!su&p!vn'Mp!|:'Kp!|:E!{~S!$oX&!#BlIXO4SKoO3SK!-9]/6!,%>A6!,%>96!,%><6!,%>-60!0xDGV!#Eq2S!#Eq+5~QK=!#DQ-@O2SK!%{;1{QI!${6%Kr!#F7;Kp!#E_-U!#E_0Hr!#E_0BO2SKs!t40K_QJKQIe!#E_-!1IU3{QH!$T-%Kt!#EmHo!#Em+j!$UtGB]!v8%K\QJ!%B+/?O2SK!9F%3I!%#f%KvQGtQHU!u^1AO2SKw!t79Iw!s`&x!#F79!1z#&I?O4Q!#H^'KaQHI!#H2'O4ffQKkfbQ3Ff^!#6A/!'XB-!#:v3f_!wM$!#3h4!|p$!2;=$61f`O4!&k^&!~W%3fa!#7-8Rp+04!,?|M6!,?|,!|6%SKyp!%eJ$!#763!,DW&SKzO2SK!&WS+0p!#4;&!tS$Tf5p+04E!#\d%K!:'$$j!&bd-EO2SK|!#B&%!<Y}\6[!&jI2X!{X+SK!$>G%!s?$4VQK}O3SK~eQK~!&jI/XO2SL0O!&jI,L!<G:$!&w,,6FO2SL1!&iB-L1O!'&|8!%T]$!&j`[IO2SL!%/D,L3!tD03!&j`IKO2SL4!%sT+!&j`D\!vd,!#e]$1!&j],L5!&j]-L5!&j]=!;v++6!;v+3!&jZ~!&jZ-j!;HL1!&jZCjQ4mf0!th$!&jO1PO2!'+9sK{O2SL6p+04XO6!|60!&ib$bf0QK|!&j;'CQ!sS+O?!#Br'!~j,!}j&p!}G+!#N$$1!<>{%L!<:0&!|j%3:O2SL8Q1\!'Yt%wg04GYSL9!{{$!}3L!?#S$L!st$;!sa&!#<f-ZO3SL<O2SL=O2Q6w!#iJ+!<Q,$!y/,!~Y&!=l'Q6^O4SL>O3SL?O2SL@O1SLA!sl+p!~~$2SLBO1SLC!~u'LD!#@}%R!ur%Q!um+3:O2!sa,ZO2SLEO2SLF!u22QL9QL@f!'>]%!u:+!t#-!#4~4L:!#4T-Z!#4T+LG!#4T-XQLGO3SLHeQLHQ7E!tE5!t}$6QLBO2SLIO2SLJO1SLK!tW,SLL!tZ$!sb,1UQLA!s/$\QLCO2SLMO2SLN!sZ/O!sZ%!;Xo+N!w@&!;X/,!s9+Q12Q7IQ;AO!8=<$!::%&LLQLO!;`2bLKQLN!<R`QLJ!sZ$LQ6w!s%&!s`'g04H0SLP!sh&2_Q1Ug04HPSLQ!vm$!8`_&LAO2QLIQLM!sn8Q!si1QLQQ26!vo$7QLBQLC!sm'CO2OBOBO<!v|'!s-+!y+&!#5d'BQLDQL!9Ci&LDO2O<Q3TQL!>+<+!tc$!#:K-!{7$RO1SLS!#:N,!8XL$LT!sQ'!y{$]O2SL!>cS/LU!#:v3JO2SLV!#9X/V!#:v:LO2SLW!#:y]M!%C<-LX!$+:$L!>P|%QLX!#:yI!;[wBLZ!#:y2!<0G+6b!#:y4[!#zC$L!>ai&L[!#:|=!0~@+6d!#:|ESL]!8\OA!:L$8!8\%$2!}#$O4SL^!8b?O!8bE'!s/$83Q9@O3O3Q>UO3!:k<3J!sD$SL_Q;;O3SL`!#;|G!s+$7!|,'!#3p+!'G6%\f1!v<1!sD'!3;C$wO2SLaO3!8Y5-f!>,j/6h!vp%!#8aQk!#D?$O1O!;]4_i385cstr1pB213!1%D$!;]C%!<Px+!#7A1;QLF!#8a1!#:u'L;!uB%LEO!uv'O3eQL=g04I3SLbQ!#;|-O6!#<</L:QL<O3SLcO2Q!sQ%!s9&!#{G%!t7%!#9^$c!w;/!#>r$3SLdeQLdg04IR!#WNK!wK$!$tGUp!#WlC6fdp+063Q!1%$5!#W@%>Q1=O1SLe!#L7K!,QE&SLfp+06!ul$gO3SLhO3SLi!vl'=Q!sz7p+06Vp+04!,KYM6!,KY,6YO3SLj!#Y@%!~U$kQ!97C02cQ=qg04JaSLlQ1zf1!#Pr,YO1Q!;NVQ6b!'yD/!s/%!te$Q2!t\$!+DG$1!$2,'f!s+$k!1HF,gSLnQ!#@3/?O2SLoQL8!#@;-[O2SLpO2SLq!x+$!1VmN!yWy7p!#F{'!#^#+Vp!#O2$!#^#;!1j+36^p+06!1j+16!1j+$!su&p!#gM&!#eG$p!%:T&Pp!#a=&!#^E7!#^#R!,L2&L?!#Gg/!1iTA6!1iT96!1iT<6!1iT-6!1iTG!&211!vg$2SLr!$v//p!>X;%!#YM'J!=Vw$!#Y|-!1ic5Kw!sj-!#]d/LoQLp!#8x'sO2SLtO2QKt!sz1!1Ux3!t$'AQ!tl16CO2QKrO4Q6H!tT4u!tT4!#]`;!#K5$uO1SLvO2SLwO2QI<!#]iGF4!ta2DO2QKx!s8/!1i{5K!;7e$QG!:lv,!%92%!v%1G!v%;Ks!uU;!z9$!#Di$xO2QKvO4Q6E!sf4\!sf%HIQG\!#^-'lQKkfhQ3Ffd!#x,,!1XN+S!1?+2SO1!#7$AUp+!2H%$LyQ!#7b$zO3QLqQLiQLk!#3j%!1Y#G!$:3$!-Jj36!:F$$3!sI,6!{<+4e!s@+!@1z,!s[+!s?'U!s?1!s_&!;$?$2c!91L%Gh!#7t'g04Kl!1QU&L{O3SL|!tM,5QGi!tC%!9=9W6jO4SL}!t&%~!#9/4L}O3SM0!1[t,!wG=!#;'9!+rt,6!+rt$M1QL~Q!s|+|f9!s6&!vu-4!~&&L~!vs'!uV&QH=Q3:!t_-M1!s90|!sI+!st-3QH>!vD1+06ep+06g!sp0!s=4|!sQ0!1]J&2!#4x+!xb$!#Jg$!s$?!1]H3!<hC$u!s+$!@P^$w!s+$!>Wc$!1]f<Lnp!#;Z8!=t+$ep!=Ew%!#;i%QLxQLtQGiQLwQH>QLr!'92+p!#<,S!'9d+fh!#B`$!#Bl$p+063p,9HsnprintfQLeQLgp!}H+QGhQLvQH!s|$YQL?!#:=&!#]O%1\!s+$j!#?2/!#@TI_O4SM!wK$SM3!;PT$!#?^&\O2SM4O2SM5Q1VQ;~O1SM6!#gZ1Ls!#Y5-YQLsO3SM7eSM8QM7QLSQLTQ3VQL!#P8$SM9!#OK&2!#P|1L4!#PZ6M:!#R;ALW!#R1+M;!t3&<!s}&M;!#R1IN!#R1AM=!#R12_!vG,aO!#R12M!<pd%M?!tW'>!#R1=!<[G+6!<[G8!t[3@!;{#J1!9/`-vQ12Q97Q98!<Q~I5f2Q9s!?2B-!#Rn$f6!908/6O2SMAf6!90,-O!<R8g!:wc$|O2SM!'SM&SMC!9/C`!t$%!<|w$\!>iI$!s}$D!;|#e!uI@G!90/,!uO$2ZO2SMEQ!<SYL!;>8F!9:8%cO2SMF!uT+G!;@^fOQMB!<Pi$!<RV'SMH!92~I!#X@083O!#Xc$SMI!wW,M6!wW+!;@D+!;~lZi394__x!sF$3!'x{$!s%19w!93I$2\O!#_b%!{1%JQ1jf7Q1pf8!93`$Q1Tf4!vq$!#6c%4Nf8O2f7O2SMK!#6w'f6Q1\!s=%!u@$!}j/!s+>!<#7=pB11!6jc$!#4V&SO2SMLp+06?!?0kE!#3\&gO2SMM!#8g%M0O2SMN!#zo&!'qv$bp!&L&&i!'iI1<pB!#q1iL8f1!#p{'!#:R-!#9V$!#ZQ/M3QM4!#ZG&!#9h&!#9I-M9Q!#8i1M<QM=QM?Q!#5uC!#a$2!#`kPMI!#`U%AQ!#`9W!#=='Uf0!yG%1!#8A-QLa!#u\&!#_}'MMQMNO2!wPs!tY%Lq!#]F0YO2e!w1OZ!@T8&YO1SMOO2!?I2+!s4$!<iy%[Q1\!s7$SMP!|&'SMQ!s/%!?I:/MO!?I:2!?I7/!se,!v>$2!x[5f4!<g0$MQf9!<g:1!9Cs,!xd/!#5j8!#8bD!#6V-!yP?L`Q7i!=7R,5!vL$O!9AN-!yYPf1!#4d%Tf!%/W$!#M2$Q1U!<_Q$!|F$!vH1!#3s1f0!~},jO2SMR!#DfP!?Y_$M!3Yb$!'e{$l!;3S&i3:!>me%6pB213:!zS-!zqR3:i3!?>&%57!s7$;p!{0/1T!#EM$MPO2eO>f2Q!=5h%!#I2$x!#L5,QLtQBkO3SMT!#Pt6!#T6$MU!#Pw6U!#Pw$Y!#Pw%SMVQ2cQ!#PW$Gl!#M/+dQLvQL?O4SMW!#M-$p+06GQLh!s?,X!#M0%!sR'3SMY!tr-wQLwO3SMZ!s|/!#N`%SM[!s|2!s?+\!s|+!#N|%SM]Q2cQHA!sn-p+06Yp!$1+$SM^!sr1!sC1_!sv'!s=-3SM`!tu'rQLrO3SMaO2SMbO2SMcO2SMdO2SMeO2SMfO2SMgO2SMhO2SMiO2SM!y~$kO2SMlO2SMmO2SMnO2SMoO2SMpO!9Z-$CQLxO!x6$MTQMp!s:&Bk!s:&UQMop+05J!s4$VQMnp+05IQ8=QL|QMmg04M<SMqQ1zQL{QGhQ!?I0+4NTSMr!#Ux%L{O3!?I8$O4Q8=QGlQMlQGk!s~$WQMkQ>!#bg15fdQLuQL?f3p!'|p&Q!9dz$MXQMjQ51!2'|G!#U[S`!#U[,ZO3SMs!#U`$t!yO'!9dT\6`O4SM!,G;$!9aJA!sL$!#:H,!2+W8SMvO!9dO,Lv!#jw+L?!9dO4!z=$O2SMwQL!=uE$!9dL'MvQLu!9dLRM2O3SM!0G|$!w-+LjO3SMy!~k,!9d@'MxO1SMzQMz!ut+M3!uY;Q!#dF$!sD+SM{!9cz8LuQM{O4SM|QLh!tD-!~Q$vO3SM}Q1jQM{QM{O2SM~!9cz-LfQM|O3SN0!t$&M|p!#p_%N1!z6$O3SN!{s%}QM~!#T7&vO2!#AXe>WQ>Yf0QMN!9\YzMYQMiQ>Zp!#t=,QLzp!#Z2&Ep+063!|w&!v6/y!v6$Q1MQN0QN1O2QN2O3O;!s{$ZQMh!#3E&w!#31%[QMgQ8=!21B$!#5q$!zJ+3:!#aK&N3O!22_&CAQ3:O3g04Of!sY+N3fJ!vwf!?C8A!#RnG?Q12QH=O2SN4!#EPA!#Ac%H=O2f0!x7kSN5!v$&!=a+'H=Q2_Q27O1SN6O2SN7!<mf-H=!#mW$N8!<gS$N9!<f@@N7QN8!$4-bH=QH=!{|&H=O2QN6Q1w!=_yR7Q1!=t'&1wO2!=_v2!xy~!xyBMQ12QN4Q;;!#KK$!;lY'!xy<N9!xqg!=TP1!xg&`Q1:QN!$'x%!xS$eQ!#<k$N3QH=!#<k'Q!#<f$!|^$!#<f+SN:O8g04Q7SN;Q!}8&8Q39!}#~!}#+!<g<V@!#YY+38O2SN<!wC+!s^?N<!s^,C@O2SN!=-@&!w}>!#E{&!t8$Q1TQ38!sc$!~0oQ!w=+!@jz+!wB~!wBe!#]j'!sSAMFQ7iQ!w+P!#M]'c!w+tg04QX!w-%O2O6O6!#EH$M\QMf!2IaA!#Cj8QH=!#@>'L8!#BqB!#Bn-!}7&SN>Q1jQMw!#9E%?O2Q51QN>QN?QN:O!2G|%M]QMeQC=!#Jv&Q2WQ1!3pa$VQ=;O1!s4,!$s`$H8O1SN@O1O1SNA!sD-GQGLO1!sW+!sB2!sX%!s901GQ36!$t<$!zW'O!%h~,O1SNBfJQN5!#3u&!$$H&H=!$/f%!#C,'NC!#452NCQNB!#Iu,!#:s/rQ2]QNCO1SND!#l5$NEQ2_Q2:O1SN!>1^%NE!t/$|O1SNGO2SNH!#:xAEQNE!#9F%NEO2QNFQNG!#:3R:QNG!sk'GO2O<SNI!#:'2VQ!u,&!#>A%ND!#n9-NEO2SNJ!#Um-!~<0LYQLZQL\Q!$A-18g!s}+!=JV'NDQ!=J,&Q8k!sF'SNKO!uZ%O!=D%,!sC$Q!=IW&NJQ1TQNE!%>/&!=Cy$!sg+LeQNLQ!=LU06!<1b+6h!#p47Q!=L?66g!s],i!#q^3NM!u81M!t_'1r!s3'SNN!u@2M!u@/!vt&N!#3B$NN!uH1!tW/hQMR!u+6SNOeQNO!=K\=6W!#tK2Q!=KNB6X!$Hx-NPQ!=Hy-NP!#u8%!u\$!s3%SNQ!u\2P!=Hy4NQ!u\&Q!sg'!=K9?6Y!u-3SNReQNR!=K0-6Z!uJ9p!$:W%NS!u21S!u2/!s3%SNT!u22S!u26T!u2&T!u26p!#{4$!st&UeQNUf!=K,&>!=JQ/95f?!=Jt3E!sI16fF!#bT&!<}?&!s%>vQ3tg04R9SNV!#wJ%;5!s+$6!=K0&<O2SNWO3!sE:;O2O3Q3{O3O3Q!sk+!sC&NO2!s71MO2QNW!sR$3uQ3|Q3~!wh&!#x\A!#xP/:QMAO!=Kn,!sC04!#xg%:O2O4f:!#xf-f!<v$8:!#yG/8O2!s\23!s\1!sL$7O2SNX!<vC-!sm29!sm3!#z5G!s=:t!#fgHME!$N],!?sB$h!#x=%GK!wn$!#zs%}O2SNY!#g$,!#wGC!#Ai8!=,+9<O6!#x{F85!#AW+!tNC!s=:!?mzU85!?mz1!#y9I!@+=$!#y?,N4!vm&=@O2SNZ!$S$%O2!wK385!#|b&[!wK%J!w@O!#IP?ZQ4iQ8!#}Wh!tq$A5!u6/MEQ4S!#~^i@Q!=P#/!$$~~2QNY!;{um!$%r,ME!:2p-!$$eh9@O!@420!zOJJ!#Z4+!#D3$[!yk+!s$5!$$TXpB0139i3<4__x!sF$3<i3=4__x!,>?$=i3>4__x!sV$3>i3?5__x10!s5$?!sk$b!#9}D4!$j?%f5!#<]'f:!:5R%!#<H&2cf;!#sx$!#@r%8hQ!?x:&!#BW1QH=f:!#@{1!#BG&f;O!=T}$3!sa/f:!$o5$!s3+Uf8!#>{$3QM!:G8%f9O!$8z%f<Q!?wy$jf;Q1pf<f:!#>S$!$&}&:O2f;!s7$f:!wb$!#u^1!s+S!$''C!s+$<!s+$=!s+$>!s+$?!sJ$bf0QNJQ8k!#?U+dO2SN!?aI%NKQL8!#A|2N\!#Ar,rQ!sR+\p+06P!=W3CQNEf9fAfBfNp!-yD&;p!%$Q&!$PL$!=W9/E!#RK3!#R,$X!#RK,!sJ%XQNHei3@3H10pB213@i3A2H9!s2$Ai3B2H8!s2$B!sU$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$!=V?W!#yT%!#]5/!#Nn%!#]2$B!#I`$]!$$e+!#cC'NCQNFO2SN^!#c;-NC!~+&_!=Jw%!#O>?^QN_!#c8bNCQN!$n>&NC!#P''NI!#bRl1!>:btJ!#;@9!#6qE!#=Z1J!$iQ&N[!#cZ1!>9~G!~p$0!#3F%!$0,+QH=!$0%1NGO!>:<6QL8f=!$0,f!#dQ1NCQN]!#dD&!#xv$HAQMdQH@Q8=QM^QMcQC!$^K$!#|X-p!-RO+J!2~S$M_QMb!#[pW!#M^$!2}H26]O2!#[|M!ti$!2up-6[!#pL'`O3SNaQ1jQMw!#O[%SNb!#\=%aQNb!u?$!#\?'`QMaQC=!ue26ZfJQ2c!2{|'!#4O$YQN`!#qR,!uA/O!s[$!$,S$P!s],7!tj&!tx-]!2|[76\O!2|[/6\Q!2yn66^!2ynFLmO!$p;%!2ya/6:!2ya'6^!2yaA6!2~R$SNc!2ydD6_!u{/^O2SNd!sT%f0QNd!uM0!3#&86a!2|=N6b!2|=<6!2~x+6a!uZCc!2|=I6bO3f!zD$33!s+$4p!2|&d!-3U-!2|&'Lr!2|&&!s$?!$>wk!s%,!$Mk&99!$M`@!:V@2!=xK$!$M2lWO2SNe!#6k%SNf!#GvB!:VsD!:V;a4KQ!:V;8!#IV^Ne!#IV%!s}'SNg!#IYO!:Xt'!:W24!#IOZ!y%34ZQ5JQ>`Q1jf5f6O2QMK!=uu'6f7O2!#FCE!#E}=!:^o5!#Ds@SO1Q!$JI&!$Ib&!$I]%,=!$IX$!$\^%!,43zp+05Xf\!2~pNp!%u_Xp!$tfC7fep+064!${:6MyO3Q1!$z>BWp+!3d0$!$6|$!$b0%!$y[5Q!$yV4Z!$yVUc!$yV0N!7FU$!$yF?!#An%M3!#pP$M!@?[$67!3#H~!3#H}p+06\p!#?I'p+06Y!2oX$p!$=%&W!1}^2p!$=H&Up!$y1I!/|g/>d!tC$O1!-rmK!+Jc%f0!yUBip+!3Hu%!$>3H7!-B',6lO3SN!@}<$!v,'Yp+06!-Aj3!t\&!ta%x!&+E$!2LFB!u-+!t0%!1]%%!#Eb%!1}M,!$h'S72O4O3SNiO2!%$a1!-B_$2O3!|:&!<TY,6i!|:/Ni!$7V,!#?n&o!#?n$!{u+!s$,!{y%!s-&!0{ge!s-$!3#_]!%',K!%_dFp!#5TW!$<Q$!%',+!$IC%!%',<!3Zt36ap+06!3Zt16!3Zt$!#Iy,Wp!}1T!%',R!AE1P6a!-'63!3[FA6!3[F96!3[F<6!3[F-69f2ORf!3#W~!3#Wtp!%0W&]p!#6n'!#6d+!#6t%!#6d5!#6~$p!xcJ!#6d5^!#6dN!+/;$!#6dCkp+04!7$sM74!#6d,nO3SNj!#6d&!v,$!{@$!7$w3!t\&!ta%z!#6d$]!#6dK!t0$!1^g%!#6df4!#6d$k!#6d271!#6d=k!#6d/k!#6d471!#6d~!#6dg!|i~!|iB!|rLF!|r,_p!|w1!3#]$!y{+Z!|r7Yp!|wO!|r6_!|rO!'z2$!|rDlp+05!-O\M7!-O\,6oO3SNl!|r'!%=W$p+06!-OI3!t\&!ta%{!|r%^!|rL!t0$!1`'%!|rg5!|r%m!|r42!|r>l!|r0m!|r62!|r~!|rg!#@PM!%B'<p!#@da<p+06:!#@P+!|M$!AVQ=6!AVQ3!%3H$c!#@P1!AVQ$!su&p!#K,0p!}-J!#@PR!AVQP6e!#@P3!AVNA6!AVN96!AVN<6e!#@P-=f6!#@P~!#@PG!#6SBH!#6S+ap+06`p!#6]'!3#q$p!#6c+!#6S5!xUQ!#6S5a!#6SN!'^c$!#6SCnp+05!-Z&M7!-Z&,71O3SNn!#6S&!v,$^p+06!3?U3!t\&!ta%}!#6S$`!#6SK!t0$!1a?%!#6Sf7!#6S$o!#6S34!#6S=n!#6S/o!#6S54!#6S~!#6S_!|a~!|abI!|a,bp!|f1!3$8$!yj+]!|a7!#ZD2p!|f@!|a6b!|aO!'SZ$!|aDop+05!3?\M7!3?\,72O3SNp!|a'!#R`$p+06!3?`3!t\&!ta%~!|a%a!|aL!t0$!1b[%!|ag8!|a%q!|a45!|a>o!|a0q!|a65!|a~!|a_!#@-M!#QL7p!#@Bf!|D$!=&[+!yC%c!#@-=!=&[36ip+06!=&[16!=&[$!su&p!#J`5p!}'E!#@-R!=&[P6i!#@-3!=&UA6!=&U96!=&U<6!=&U-6Af:!#@-~!#@->!#6BBK!#6B+dp!wz'!#6L$!/7;$p!#6R+!#6B5!xGQ!#6B5d!#6BN!&Lj$!#6BB71p+!3gK%!#6BI!-j`,74O3SNr!#6B&!v,$!{3$!3?f3!t\&!s''1A!#6E$c!#6EK!t3'!1d>%!#6Hf:!#6H$s!#6H37!#6H<71!#6H/s!#6H57!#6H~!#6HW!|V~!|VYL!|V,!y3$!|[-!/S2$!y_+`!|V7!#5|P!|V6e!|VOUp+06S!|VD2p+05!-rKM7!-rK,75O3SNt!|V'!#Af$p+06!3?z3!t\&!s''1B!|V%d!|VL!t3'!1eZ%!|Vg;!|V%u!|V48!|V>2!|V0u!|V68!|V~!|VW!#?pM!#p7Up!#@+H!&>?$!#?p+!%dg%!#?p<!Aw_36mp+06!Aw_16!5qr$!su&p!#:y0p!#T/0p!}-;!#?pR!@]Z&M!4j=/6!Aw2A6!Aw296!Aw2<6!Aw2-6Ef>!#?F~!#?F5!#5eBN!#5e+!wB$fp!#5o'!0cN$p!#5u+!#5e5!wgLp+06X!#5e5g!#5eN!{B$U!#5eC4p+!3fc%!#5eI!-yV,77O3SNv!#5e&!v,$!tw$!3?\3!t\&!s''1D!#5e$f!#5eK!t3'!1fn%!#5ef!A%C$Nw!#5e3:!#5e=4!#5e/w!#5e5:!#5e~!#5eO!|E~!|EPO!|E,hp!|J1!/Xs$!yN+c!3$E2p!#53S!|E6h!|EO!&eH$!|ED5p+05!3?lM7!3?l,78O3SNx!|E'!v,$!|3$!3?p3!t\&!s''1E!|E%g!|EL!t3'!1h/%!|E+?!|E]>!|E%y!|E4;!|E>5!|E0y!|E6;!|E~!|EO!#>|M!#ncUp!#?8HHp+06F!#>|+ip+06k!#>|=l!#>|27!tp$o!#>|1n!#>|$!su%p!#:e5p!#?8D!#>|Rh!x[&!yuJ1!#Wn3n!#?NAo!#?N870!#?N;71!#?N-IfB!#?N~!#?N+!#5~BQ!#5~+jp!wm'!#60$!0h6$p!#66+A!#5~4!x'Gp!$2v+!#5~4j!#5~N!{^$X!#5~C7p+!3fP%!#5~I!-yJ,7:O3SNz!#5~&!#`$$p+06!3?y3!t\&!s''1G!#5~$i!#5~K!t3'!1iC%!#5~'A!#5~\@!#5~${!#5~3=!#5~=7!#5~/{!#5~5=!#5~~!#5~G!|4~!|4GR!|4,kp!|91!0QR$!y=+f!3%/2p!#5>Np+06\!|46k!|4O!$IV$!|4D8p+05!3@1M7!3@1,7;O3SN|!|4'!v,$hp+06!3@53!$K4,Yp!1i}$!sX$!|4L!t3'!1j_%!|4+B!|4]!A>e$N}!|44>!|4>8!|40}!|46>!|4~!|4G!#?+M!#maUp!#?@H!$PO$!#?++mp!$Nn$!#?+:70!#?+35p+073!#?+072!#?+$!su%p!}>6p!#?@D!#?+R!8R/&N!:\t/72!#>Z@73!#>Z94!#>Z<5!#>Z-MfF!#>Z~!#5CCT!#5C+!w5$l!w5,!0lO$!w;,!3%I2p!#CeS!#5C5m!#5CN!$H5$!#5CC:p+!3ek%!#5CI!-n/,7=O3SN~!#5C&!v,$!z7$!3?o3!$Ik,[p!1k9$!sX$!#5CK!t3'!1ks%!#5C'D!#5C\CO4O3SO0!#5C3@!#5C=:!#5C-O0!#5C5@!#5C~!#5C?!{{~!{{>U!{{,np!|$1!0V2$!y++i!3%n2p!#4MIp!#xn+!{{5n!{{O!$G>$!{{D;p+05!3?|M7!3?|,7>O3S!%YJ$p!#g^'p+06!3@$3!$Ht,\p!1lU$!sX$!{{K!t3+!1m7%!{{+E!{{]D!{{%2!{{4A!{{>;!{{02!{{6A!{{~!{{?!#>8M!#l%Up!#>LH!,4`%!#>8&71p+073!#>8=4!#>839p+077!#>81!Ak]$!su&p!#>=&!};3p!#>L?!#>8Q7!#5H&!yeJ9!#V>276!#>bA7!#>b98!#>b<9!#>b-QfJ!#>bv!#5\BW!#5\'70!wQ2!0pe$!wW,!3&32p!#C5S!#5\470!#5\N!$FG$!#5\C=p+!3eU%!#5\I!3@Z,7@O!:8T%!zX,!zS$!3@^3!$G},^p!1n8$!sX$!#5\K!t3'!1nr%!#5\'G!#5\\F!#5\$4!#5\3C!#5\==!#5\/4!#5\5C!#5\~!#5\7!{j~!{j5X!{j,1!{o2!0[<$!xs+l!3&X2p!#K~S!{j61!{jO!$EP$!{jD>p+05!3@nM7!3@n,7AO3SO!A~]&!v,%!~q$!3@r3!$G-,_p!1oT$!sX$!{jL!B#j'N!{j1H!{j]G!{j%6!{j4D!{j>>!{j06!{j6D!{j~!{j7!#>@M!#kEUp!#>TH!'d?%!#>@'5p!$;6$!#>@;!B$337=p+07!B$317!/L#$!su&p!#>E%7!#>T+!#:%2p!#>T5!#>@R!#5/&!#|],!tY%!#=n@!B#^97!B#^<7!B#^-6UfN!#=nm!#4yBZ!#4y+!vq3!0t~$!vw,!3&u2p!#B]Np+06d!#4y53!#4yN!$D/$!#4yC@p+!3dm%!#4yI!3@P,7CO3SO7!#4y&2!ys+!3@T3!$Ee,ap!1p>$!sX$!#4yK!t3'!1px%!#4y'J!#4y\!Cu3$O8!#4y3F!#4y=@!#4y/8!#4y5F!#4y~!#4y/!{Y~!{Y+[!{Y,4!{^2!0_M$!xb+o!3'92p!#K=S!{Y64!{YOdp+06b!{YDAp+05!3@dM7!3@d,7DO3SO9!{Y'!s'$!#gI$!{Y4!t\%!s''1Q!{Y%3!{YL!t3'!1r9%!{Y+K!{Y]J!{Y%:!{Y4G!{Y>A!{Y0:!{Y6G!{Y~!{Y/!#=LM!#ieUp!#=`H!$1e$!#=L+9p!$/~$!#=L;!/~%3!z?$7!/~%17!/~%$!su&p!#=Q&6p!#=`&!}53p!#=`5!#=LR!#4n&N!,yD/7!/}QA7!/}Q97@!#=L<!/}Q-6YfR!#=Ld!#4hB]!#4h+!vc3!07a$!vi,!3'P2p!#A[Ip!$+&+!#4h46!#4hN!$B5$!#4hCCp+!3dZ%!#4hI!3@m,7FO3SO;!#4h&!#s<$p+06!3@q3!$Ck,dp!1rk$!sX$!#4hK!t3'!1sM%!#4h'M!#4h\L!#4h$<!#4h3I!#4h=C!#4h/<!#4h5I!#4h~12s!#=;_!{HC^!{H,!#322!06b$!xQ'7!3'o3p!#J&N!{M$!{H67!{HO!$A8$!{HDDp+05!3@{M7!3@{,7GO3SO=!{H'!v,$4p+06!3A#3!$Bn,ep!1t/$!sX$!{HL!t3'!1ti%!{H+N!{H]!D2V$O>!{H4J!{H>D!{H0>!{H6J!{H~012s!#=&M!#hWUp!#=>H\p+06Z!#=&+=p+07?!#=&=@!#=&3Ep+07C!#=&1B!#=&$!su%p!#=/&:p!#=>&8p!#=>D!#=&R!#4U&!yMJE!#jj3B!#=TAC!#=T9D!#=T<E!#=T-]fV!#=T[!#5%B`!#5%+!w#3!1=}$!w,,!3+'2p!#X7S!#5%59!#5%N!$@;$!#5%CFp+!3dG%!#5%I!3AS,7IO3SO!BE]&!v,%6p+06!3AW3!$Aq,gp!1um$!sX$!#5%K!BFj'V!#5%0P!#5%\O!#5%$@!#5%3L!#5%=F!#5%/@!#5%5L!#5%{!{7ua!{7,!#3=2!6%,'!#3C%!3+J2p!#IkI!{<,!{76:!{7O!$?>$!{7DGp+05!3A^M7!3A^,7JO3SOA!{7'!#z`$p+06!3Ab3!$@t,hp!1w1$!sX$!{7L!t3'!1wk%!{7+Q!{7]P!{7%B!{74M!{7>G!{70B!{76M!{7z!#=2L!#gIVp!#=FH!#wo$!#=2+Ap!#v0$!#=2;!BOI37I!ve$!#=21!BOI$!su&p!#=7&!#gI$p+07<p!#=FD!#=2R!#4<&O!-zy/7!BNqA7!BNq97!BNq<7!BNq-6afZ!#<`R!#4FBc!#4F+!vG3!0P1$!vM,!3+a2p!#W=S!#4F5<!#4FN!$>A$!#4FCIp+!3d'%!#4FI!3A:,7LO3SOC!#4F&!v,$9!{C$!#4F3!$?w+jp!1wp$!sX$!#4FK!t3'!1xR%!#4F'S!#4F\R!#4F$D!#4F3O!#4F=I!#4F/D!#4F5O!#4Fs!z~ld!z~,!~L3!1[X$!x/'78!3,$2p!#_BS!z~6=!z~O!$=D$!z~DJp+05!+auM7!+au,7MO3SOE!z~'!v,$:p+06!+a|3!$>z,kp!1y4$!sX$!z~L!t3'!1yn%!z~+T!z~]S!z~%F!z~4P!z~>J!z~0F!z~6P!z~r!#<>M!#5|Up!#<RH!#mm$!#<>+Ep!#l-$!#<>;!/8937Mp+07!/8917!/89$!su&p!#<C&Bp!#<R&!|z$!#<RA!#<>R!#3{&!#W`,!tY%!#<>@!/8997!/89<7!/89-6ef^!#<>I!#45Bf!#45+!v93!1tV$!v?,!3,?2p!#VCNp+070!#455?!#45N!$;u$!#45CLp+!3ca%!#45I!+gC,7OO3SOG!#45&!v,$<!{5$!#453!$=S+mp!1zH$!sX$!#45K!t3'!1{&%!#45'V!#45\!D\n$OH!#453R!#45=L!#45/H!#455R!#45k!zmcg!zm,!zr3!1^9$!wv'7;!3,[2p!#^7S!:bl0!zm$@!zmN!$:x%!zmDMp+05!3A\M7!3A\,7PO3SOI!zm'!v,$=p+06!3A`3!$<V,np!1{a$!sX$!zmL!t3'!1|C%!zm+W!zm]V!zm%J!zm4S!zm>M!zm0J!zm6S!zmj!#;tM!ytVp!#<0Hhp+!%99$!#;t%Ip+07!-Lf=7!-Lf37Qp+07!-Lf17!-Lf$!su&p!#;y&Fp!#<0&Dp!#<0D!#;tR!Dr-P7Q!#g@3!-M8A7!-M897!-M8<7!-M8-6ifb!#<F@!#4NBi!#4N+!vU3!1wf$!v[,!3,r2p!#UIIp!#~D+9!#4N3B!#4NN!xo$0!#4NCOp+!3cB%!#4NI!3B1,7RO3SOK!#4N&!$+f$!{Q$!#4N3!t\%!s''1_!#4N$A!#4NK!t3'!1~%%!#4N'Y!#4N\X!#4N$L!#4N3U!#4N=O!#4N/L!#4N5U!#4Nc!z\Zj!z\,!~83!29M$!we'7>!3-92p!#]+Np+074!:cv0!z\$C!z\O!yG$1!z\DPp!3;'$!z\L!3B?,7SO3SOM!z\'!v,$@p+06!3BC3!$;-+!s'$1`!z\%B!z\L!t3'1`!z\1Z!z\]!Dr=$ON!z\4V!z\>P!z\0N!z\6V!z\b!#;|M!#cwUp!#<8H!#]y$!#;|+Mp!#\:$!#;|;!E#j37Up+07S!#;|1!E#j$!su&p!#<%&Jp!#<8&Hp!#<8D!#;|R!#3I&O!;IT/7!E#=A7!E#=97!E#=<7U!#;R-mff!#;R7!#3kBl!#3k+!uu3!0P5$p!#3{+!3-M1p!y&T!:dB0d!tC$!#3kN!yf$3!#3kCRp+!3b{%!#3kI!,$u,7UO3SOO!#3k&!v,$!xw$!3Aw3!$:1+!s'$1b!#3k$D!#3kK!t3'1b!#3k0\!#3k\[!#3k$P!#3k3X!#3k=R!#3k/P!#3k5X!#3k[!zKQm!zK,!}G3!1S1$!wT+A!3-l2p!#[yIp!#m~+!:dq/!zK$F!zKO!$7V$!zKDSp+05!3A~M7!3A~,7VO3SOQ!zK'!$2R$p+07!3B&3!$94+!s'$1c!zK%E!zKL!t3'1c!zK1]!zK]\!zK%R!zK4Y!zK>S!zK0R!zK6Y!zKZ!#;0M!#biUp!#;DH!#U,$!#;0+Qp!#SF$!#;0;!7oV37Yp+07!7oV17!6q-$!su&p!#;5&Np!#;D&Lp!#;DD!#;0R!#30&O!DtB/7!7oVA7!7oV97!7oV<7!7oV-71fj!#;0-!#3ZBo!#3Z+!ug3!1K}$p!#3j+!3/'1p!xtT!:e@0d!tC$!#3ZN!$6/$!#3ZCUp+!3bY%!#3ZI!3B+,7XO3SOS!#3Z&!v,$Ep+07!3B03!$7e+!s'$1e!#3Z$G!#3ZK!t3'1e!#3Z0_!#3Z\^!#3Z$T!#3Z3[!#3Z=U!#3Z/T!#3Z5[!#3ZS!z:Hp!z:,!}$3!+Y]'!#;'%!3/J2p!#45S!:eo0!t%$I!z:O!$52$!z:DVp+05!+u_M7!+u_,7YO3SOU!z:'!v,$!}A$!3B>3!$6h+!s'$1f!z:%H!z:L!t3'1f!z:1`!z:]_!z:%V!z:4\!z:>V!z:0V!z:6\!z:R!#:fM!#a[Up!#:zH!x<$2!#:f+Up+07W!#:f=!E@S37]p!}/$!#:f0!'<c$!su&p!#:k&Rp!#:z&Pp!#:zD!#:fR!E@SP7]!#cn3!E@PA7!E@P97!E@P<7]!#;8-5fn!#;8$!#3s?r!#3s+!#>#2!1j?$p!#4'+!3/a1p!y8T!:f>0d!tC$!#3sN!$4_$!#3sCXp+!3b7%!#3sI!3Bj,7[O3SOW!#3s&!v,$Hp+07!3Bn3!$6=+!s'$1h!#3s$J!#3sK!t3'1h!#3s0b!#3s\!E?_$OX!#3s3^!#3s=X!#3s/X!#3s5^!#3sK!z%?s!z%,!}33!1g3$!w2+G!3/}2p!#4@S!:fj0!z%$L!z%O!$3b$!z%DYp+05!3BxM7!3Bx,7\O3SOY!z%'!v,$!}0$!3B|3!$5@+!s'$1i!z%%K!z%L!t3'1i!z%1c!z%]b!z%%Z!z%4_!z%>!,3Z/OZ!z%6_!z%J!#:nM!#`MUp!#;&H!#Fi$!#:n+Yp!#E&$!#:n;!'-F37ap!uk$!#:n0!'-F$!su&p!#:s&Vp!#;&&Tp!#;&D!#:nRX!~_5!tY%!#:D@!',t97!',t<7!',t-79fr!#:D$!#386u!#38+!#=O2!2//$p!#3H+!30<1p!xXT!:g90d!tC$!#38N!uR$<!#38C[p+!3ap%!#38I!3BQ,7^O3SO[!#38&!$;$$p+07!3BU3!$4C+!s'$1k!#38$M!#38K!t3'1k!#380e!#38\!AI6$O\!#383a!#38=[!#38/\!#385a!#38C!yp6v!yp,!#DF2!2+H$!vy+J!30[2p!#3OS!:gh0!yp$OO1!30,K!$1h%!ypD\p+05!3B_M7!3B_,7_O3SO]!yp'!v,$!|w$!3Bc3!$3F+!s'$1l!yp%N!ypL!t3'1l!yp1f!yp]!EQ\$O^!yp4b!yp>\!yp0^!yp6b!ypB!#9zM!#_?Up!#:6H!#>Y$!#9z+]p!#<r$!#9z;!'#p37!xE$!'#p17!'#p$!su&p!#:#&Zp!#:6&Xp!#:6D!#9zR\!wT5!tY%!#9z@!'#F97!'#F<7!'#F-7=fv!#9z$!#3#,x!#3#+!#<M2!,4^$p!#37+!30o1p!xJT!:h40d!tC$O1!30DK!$0A%!#3#C^p+!3aQ%!#3#I!3Be,7aO3SO_!#3#&!v,$!{6$!3Bi3!$1w+!s'$1n!#3#$P!#3#K!t3'1n!#3#0h!#3#\g!#3#$`!#3#3d!#3#=^!#3#/`!#3#5d!#3#;!y_,y!y_,!#C32!2H]$!vh+M!3162p!#30S!:hc0!y_$RO1!30cK!$/D%f!,G;A!~n$5!3BpM7!3Bp,7bO3SOa!y_'!$?^$p+07!3Bt3!$0z+!s'$1of1!sX$!y_L!t3'1of1!y_/i!y_]!A>M$Ob!y_4e!y_2!'^h,7_!y_0b!y_6e!y_:!#9XM!#J,Ap!#9l\!wH$!&yB+!#Ky$!&yB=7!&yB37ip+07!&yB17!&yB$!su&p!#9]&^p!#9l&\p!#9lD!#9XR!&yBP7!&yB37!&yBA7!&yB97!&yB<7!&yB-7Afz!#:&$NQ!32R+p!#<J5!2A:$p!#3S+!31P1p!xiT!:i80d!tC$O1!30}K!$#O%f4!#3CAbp+05!3=1M7!3=1,7eO3SOc!#3C&!v2$!v,$!3=53!$%,,C!2ZT$!sf$T!#3CK!t3'22f4!#3C-l!#3C\k!#3C$d!#3C3h!#3C14!#3C,b!#3C/d!#3C5h!#3C;!wm$!32W1!x[%Df5!wmBcp+!3Y~%!wmJl!wm-fO3SOe!wm'!$;l$p+07A!wm4!t\%!s''23f!{l$U!wmL!t3'23f5!wm/m!wm]l!wm%f!wm4i!wm25!wm-c!wm0f!wm6i!wm8!#80M!#[KUp!~YI!$9f$!#80+!w`$!&qZ=7!&qZ37mp+07!&qZ17!&qZ$!su&p!#85&bp!#8D&`p!#8DD!#80R!Ej;P7m!#803!&r+A7!&r+97!&r+<7!&r+-7Ef~!#80$!34%3!wb%G!,^Q?p+07fp+!3R9%!}QJ!3=3,7iO3SO!8;U&!#<>$!yj$D!}Q4!t\%!s''26!$yK$X!}QL!t3'2!CTi$!}Q+p!}Q]o!}Q%h!}Q4l!}Q28!}Q-f!}Q0h!}Q6l!}Q:!wa-!#rg$f9!waBgp+!3PZ%!waI80!wa-jO3SOi!wa'!$6p$p+07!<%c3!#tE,H!2?x$9!sX$!waL!t3'27f9!wa/q!wa\80!wa%j!wa4m!wa29!wa-g!wa0j!wa6m!wa6!#62M!#W[Up!#6FH!$,]$!#62+ip+07!&hh=7!&hh38!tp$!&hh17n!#62$!su%p!#67&fp!#6F&dp!#6FD!#62R!&hhP81!#623!&hhA7!&hh98!&hh<8!&hh-7Ip+01CORf!37,+!wV%Jf;!}HBip+05!+$2M8!+$2,!wz%!}E%!y`$!y[$!+$/3!#kO,Kp+02:f<p!#]d$!}EI!thK!3Ap,7m!th+2:f<!}z/t!}z]3!}z%!'q+380!}z2<!}z-j!}z0!'q+580!}z8!v`0!#h?+Lp+02;!$ia$]!v`s!'up,!zr&3!t=&!v`/u!v`]!'tf$Ol!v`4!'tf2=!v`-!'tf/Ol!v`6!'tf4!#5ZM!#S]Up!#5nH!}9%!#5Z+mp+07!&_>=8!&_>385!z6$!#5Z082!#5Z$!su%p!#5_&jp!#5n&hp!#5nD!#5ZRl!#5ZP5!#5Z28!&_hA8!&_h98!&_h<85!#5Z-Mp+01G!#5Z$!|G,!#e_+Np+02=f?p!$%|$!|Gq!'ep,8!3@t+2>!@[5$!|G'x!|G]!'df$O!'t;384!|G2@!|G-!'df/O!'t;58!'df4!v3n!'_B,!xl&!v3$?fA!v3/y!v3]!'^8$On!v34!'^82A!v3-!'^8/On!v36!'^82!#3RM!#O#Up!#3fH!{/%!#3R'8!~g$!&TX=8!&TX389!y_$!#3R1!&TX$!su&p!#3W&np!#3f&lp!#3fD!#3RQ80!#3RP!&TX38!&TXA8!&TX98!&TX<8!&TX-7Qp+01KOR!3;H;!{rT!'Xr,8!3DT+2AfC!{r/|!{r]!'N2$O!'pg38!'N22D!{r,82!{r0!'pg58!'N22!tz,}!tz]<!tz%p!tz49!tz2E!tz-3!tz0p!tz69!tz0!}lN!#JaUp!~$I!#eX$!}l,5!z\$!}l>!&H+38=!xL$!}l2!&H+$!su&p!}q&8!~$,0p!~$E!}lS!EI9P8=!}l4!&HVA8!&HV98!&HV<8!&HV-7Up+01O!#m5&!-Ew$@!zd]>O!-sn$!za1!'?c2H!za-6!za/!t4J?!vE0!{3,<!{31!3Fo,p!#728!E>\$Jp!3F^%!{6,!8p$+!3Er$p!{IT!#|c&OOfQ!#o`%jO1fMQ3FfI!#o`+SOq!+ZTK!}-$!#F5Up!}BI!#`F$!}-,9!x%&SOr!}1<!&;i38A!wg$!}12>O2SOs!s{,p!}9'6p!}H'4p!}HE!}4S!3:oP8AO4SOt!}72!&<AA8!&<A98@!}7=!&<A'SOup+07Yf0ORi3C3ms'pB013CQ>9Q!%`<G!s/~!s/'!$gAA!|n+8<!xI+!vW$9p!E>e&\p!E9'%88p!xg&!EIa$Pp!3=$0p!:;f&p!y1T!3<k&OOfc!|}%8<O1f_Q3Ff[!|},!t|=!+NI'!ts&!'[j5!taS!%V438!%kCN!#9r$!6,N7!#Af5!|#Q!;&|P8R!#:53!0WuA8!0Wu98!0Wu<8!0Wu'SOv!#D#%!#3q&!GN93QOv!#DE$!:qq&!x8%9p+07!%mN3!#=[3f0!sX$!#R-1!#5K$J!s|%2!sO&O4!#5,%R!uL&!#5,/!0\N$!sZ&p+08Hp+08Gp+08Fp+08Ep+08Dp+08Cp+08Bp!#5v&!z@$!z'$>QOv!xV&f>O!&eb&!%ywc!s-&!+Oce!s-${p+01N!#4D~!#4DI!#4;K!#460!~2$!Ft~,Wp!#9w-!G4v,Kp!3T9'f~fzfvp!~PO!z'$!3T4&OOfb!~U&;O1!/Il3!tyB!#4;&!ts%!#4;6!tdR!#4;4;!#4;Nk!{w&!#4;u!%SdP8!%Sd38!%SdA8!%Sd98!%Sd<8!%Sd'SOw!#4;Dw!#4;$!%O0&!x;%8p+07f!#4;3!#CF2!#4;$:!#4;7I!s|%2!sO&!#4;'Q!uL&!#4;/!%Xg$!sZ&p!#46Sp+08=QOw!xV&!#4;~!#4;Zp+01J!#43~!#43@!#4&K!~&1!#@~$^p!9<?-!#?0+!ERJ$!#KM0!#KC&p!~?O!yr$!#Ku&OOfa!~D&:O1!/aT5!tyE!#4,$!tv%!#4,6!tgR!#4,4!&;#N!|?%h!#4,wG!#4,PP!#4,3!1ChA8!1Ch98!1Ch<8!1Ch'SOx!#4,D!#^a%J!#4,&!#c:$p+07!&=23!#PH3!#4,$9!#4,7H!s|%2!sO&!#4,'P!uL&!#4,/!1HA$!sZ&p!#4$Sp+08<QOx!xV&!#4,~!#4,R!}M$!#3}~!#3}7!#3tK!}t1!#@_$]p!E`:&Up!#>i-!2}8%p!En}&Ep!2|M+p!#^PS!-jA&OOf`!~3&9O1!0ur5!tyT!#3w6!tjR!#3w4!&P1N!$P+%!#3wwF!#3wPO!#3w3!1frA8!1fr98!1fr<8!1fr'SOy!#3wDy!#3w$!%vX&!xA%6p+07!&R<3!#]<3!#3w$8!#3w7G!s|%2!sO&!#3w'O!uL&!#3w/!#Nc$!sZ&p!#3rSp+08;QOy!xV&!#3w~!#3wJp+01B!#3o~!#3o-!#3fK!}f1!#@C$!#Zp'1Tp!#>J-!#Zp<fsp!#k3S!3p]&OOf_!}z&8O1!1?x5!tyY!#3i4!tmR!#3i48!#3iN!{{$f!#3iw!;j%P8!;j%38!22ZA8!22Z98!22Z<8!22Z'SOz!#3iDz!#3i$H!#3i&!#RQ'7c!#3i3!#iz2!#3i$7!#3i7F!s|%2!sO&!#3i'N!uL&!#3i/!#N9$!sZ&p!#3dSp+08:QOzp!#5N'1P!#3l~!#3l@f}!#3a~!#3XN!#dz5!GXD,!y^$!#>''!#Z59frp!}aO!y<$!4/C&OOf^!}f&7O1!1`m5!tv^!#3X2!tpR!#3X4!&wQN!{j%e!#3Xw!H%BP8M!#3X3!&DIA8!&DI98!&DI<8!&DI'SO{!#3XD{!#3X$!&?d&!xG%4p+07!&y\3!#vO3!#3X$6!#3X7E!s|%2!sO&!#3X'M!uL&!#3X/!#Md$!sZ&p!#3SSp+089QO!$^O$!#3X$O!#3X~!#3X8fy!#3Px!#3GK!#q>5!9nk-p!#=a-!#YR9fqp!}PO!y'$!4E=&OOf]!}U&6O1!2&g5!tvc!#3J0!tsR!#3J4!'4?N!{\%d!#3JwC!#3JP!'2X%|!#3M/!2viA8!2vi98!2vi<8!2vi'SO}!#3MD}!#3M$F!#3M&5!xH'7!'6M3!$&q3!#3M$5!#3M7D!s|%2!sO&!#3M'L!uL&!#3M/!#M:$!sZ&p!#3HSp+088QO}p!#52'1N!#3M~!#3M0fu!#3Eo!#3<K!#p?5!#Vw+1Qp!#=E-!#Xr9fpp!}BO!xr$!#Xr$f`OOf\!}G&5O1!2MO5!tvi!#3?+!tvS!#3?45!#3?N!{N$c!#3?wB!#3?PK!#3?$~!#3?/!3>~A8!3>~98!3>~<8!3>~'SP0!#3?CP0!#3?$!&e[&!xP%!~M$`!#3?3!$7,2!#3?$4!#3?7C!s|%2!sO&!#3?'K!uL&!#3?/!#Lh$!sZ&p!#3:Sp+087QP0p!#4|'1M!#3?~!#3?$fq!#37f!#3-K!}11!#=3$!#V?'1Pp!#=%-!#X:9f!}1Q!xa$!%/S&OOf[!}6&4O1!2pY5!tvk!#3-'!tvR!#3-4!'ZJN!{=%b!#3-w!<NLP8!'Xc$P!7,;/8!3iyA8!3iy98!3iy<8!3iy'SP2!#3-D2!#3-$D!#3-&3!xK'7!'\X3!$C03!#3-$3!#3-7B!s|%2!sO&!#3-'J!uL&!#3-/!#L>$!sZ&p!#3%Sp+086QP!#4B&!z?$!#3-|fm!~~^!~uL!|x1!#<l$!#U_'1Op!#<_-!#WW6f!|uQp+07d!#WW$f^OOfZ!|z&3O1!39~5!tsj!~o&!tsR!~o5!'nnN!z~%a!~ox!FZ8P8!'m/$P!#W_0!'2BA8!'2B98!'2B<8!'2B'SP4!~oE!B$d$8!',T&!xM%0p+07!'p|3!$Nt3!~o%2!~o8A!s|%!#?i$!~o-I!uL&!~o0!#K`$!sZ&p!~jTp+085QP4p!#4T'1K!~oufi!~gU!~^L!|d1!#<D$!#Tv'1Np!#<7-!#Vn6f!|dQp+07c!%SD&OOfY!|i&2O1!3Y35!tsl7!tsV!~^52!~^O!zm$`!~^x!7YeP8H!~^%!1|h/8!7YhA8!7Yh98!7Yh<8!7Yh'SP6!~^E6!~^%!44+&!#>J$op+07]!~^4!$ZO2!~^%1!~^8!yG$!'X7%_!~^-H!uL&!~^0!#K#$!sZ&p!~YTp+084QP6p!#4C'1J!~^mfe!~VL!~ML!|S1!#;w$!#T/'1Mp!#;m-!#V#6f!|SQp+07b!4+}/!|X%1O1!3{H5!ts~!tsE!~M5!+;pN!%~\%!~Mx>!~MQG!#nc3D!~JBE!~J:F!~J=G!~J,7!~JE7!~J%!'Qx&!xJ%np+07!+={3!$en3!~J%0!~J8?!s|%2!sO&!~J+G!uL&!~J0!#JC$!sZ&p!~ETp+083QP7p!#4/'1I!~Jefa!~BC!~9L!|?1!#;R$!$b-0!#;H+!#U26f!|?Qp+07a!%]_&OOfW!|D&0O1fSQ3FfO!~97!ts~!ts?!~93!+OoN!zK%^!~9x!=20P8!=2038CO3SP8!~<%SP9!~?:!=2698!=26<8!=26'SP:!~?E!Bzn$8!'nE$!xP'mp+07!+R$3!$q&3!|Z$7o!~?8!tY$!4ea$7]!~?-F!uL&!~?0!#Ik$!sZ&p!~:Tp+082QP:p!#3|'1H!~?]f]!~7:!~-K!#i^6!$_y1!#;%+!#TC3f!|1Qp+07`!&/e&OOfV!|6%7oO1!;6b3!tp~!tpH!&r~0o!~$O!z4$]!~$x!'u=P8E!#Hb$!7Qf/8!'u@'SP<!~$:!'uC98!'uC<8!'uC'SP=!~$E=!~$%!'qY'!xM$lp+07!=EI3!$|#3!~$%n!~$8=!s|%2!sO&!~$+E!uL&!~$0!#I5$!sZ&p!}{Tp+081QP!%K_$!~$%G!~$UfY!}x1!}oL!#^P5!$]f1!#:_+!#ST3f!{xQp+07_!&#r&OOfU!{}&nO1!;S33!tp~!tpJ!}o/!+t@N!y{%\!}ox;!}oQD!#<q3!8D5A8!8D598!8D5<8!8D5'SP>!}iE>!}i%>!}i'!xG$kp+07!+vK3!%0^4!}i$m!}i8<!s|%2!sO&!}i+D!uL&!}i0!#HT$!sZ&p!}dTp+080QP>p!#3N'1F!}iMfU!}a$!}XL!#]J5!$[J1!#:7+!#Pj3f!{aQp+07^!&9,&OOSP?fT!{i&mO1!;uv5?QP?!|4+!,-KN!&d`%!|4x:!|4QC!|44@!|4BA!|4:B!|4=C!|4,@!|4E@!|4%!+;U'!xm$jp+07!,0V3!%7n3!|4%l!|48;!s|%2!sO&!|4+C!uL&!|40@O2SPA!s],p!|2Tp+07oQP@p!}t+1E!|7EfQ!|/$!{~C!#Y-5!$Wb1!#8F+!#NW3f!{yQp+07]!<H2+SPBfS!{[&lO1!<=W5?Q!sI2!{~L!x8$Z!{~x!=g1P8!=g138!=g1'SPC!|%:!=g498!=g4<8!=g4'SPD!|%ED!|%%<!|%'!xp$ip+07!54h3!%K03!|%%k!|%8!uW$!54e$7Y!|%-B!uL&!|%0?O2SPE!s],p!{|Tp+07nQPDp!}i+1D!|%=fM!{y$!{p:!#Ve5!$Sz1!#8P+!#LD0f!{hQp+07\!&Vu&OOSPFfR!{J&kO1fNQ3FfJ!{m2!sI6!{m7N!{m2!%o~$!{mKOu!$C|Du!yO%!+SK'!vO$hp+07!,NG3!%QT3!yO%!,NG2Or!sC&!yC+!%Fx%!%FfeQ!%DF'!w{$!y15fIQ!0<-$6rQOqQOq!vi+M!vi2!%IP$!52}6!#3Xc!5fNP8@!#3X3!9]J$PG!#<[=!5fK98!5fK<8!5fK'SPH!#3XDH!y/%!5X/&!|S%!|?$UO7SPI!y22!%W[2!&fS$!,]a$SPJ!#3^2!~u$:O2SPK!sU&O4SPL!yG&@!uX&!#3d/=O2SPM!sc,p!yTTp+07lQPH!xh&p+01BODSPNO2SPOO2SPPO2SPQO2Q3o!yX%!01?$!yU&PQfAQ8=QPIQPP!2zv+;Q12!}Y4J!ynHp+08!,Xc&SP!'@Y$=!s`5!uk$!|_$Le!#kE$!}f9!{j$Bp!+fV%!{I,!s}%!%}K9!}>$6;O4SPS!u'L@O4SPT!u-&U!wV$O3SP!7`c$P!/wJ$=QP!5_Y&PS!sI&O3SP!y7$!ye-g04Re!sU&!sO'4g04SP!s;$WQPXO3ef=O:!}t<PU!vY0PS!vG+!z~9e!%Z^+PGO!/E`,p+01SO6QPIe!xX$JQPOp!-H6%!{J3!%`+'2G!{T,p!=w2%;!se$LQPNg04T;Q1zQ!{Q&!sW,1Vg04UOQ!%g9>PVO3SPYO3SPZ!sh%2GfIf5!5J3$!{q&QPYQ!HLPGPUO3O1SP[Q1UQP[!#4P,!sB&2O!HNo/88!/B9$88!HNo&P\O!HIq&P\!u,3!w7+Q!3Uv-QPTO1SP!/?j$!tqER!tq%^!tq$^!tq1!:w<$4Q5!5fU&!HK{3P]!s^$]!HK{-!vD$7BO6O3SP_!y=$!HKT'8;O!HKT8!{_:!5Q'&!HJm18<O3f0!tc&K!s+$LQ!HJ[&!wg$O3eO5O7O7QP_!v_,PZO3Q@U!}X3PRp!~C-2HfJp+08!5\i'!5_<+8!=9q3!5h'A8Ap+07nO5SP`!5bl88!G@$/!5h'B8A!5h'O!sU$!sS7F!sSF!7wT0!0Ga4O!?/F%!t,6G!tZOH!tZN+086!s>:5!t'8I!t'F!5hO9!wx$!5hO782!seD<!se4!ty-!u~7p+!&/o$!s>7!5hg6!5hO8!w'<L!sSMp+07o!uW3p+07m!uC8!5jl98?!vBDO!vB<!#56+8!0%q&!5hb]Paf!FnR%1Q3!5h_&P!1,2$!5h_&!~P&PaO4Q8=g04Va!#4>7p+08@QPDO6!#Lr%12g04X8!sS3Q!#PU$RO3SPb!sN$D!I~V$Pcg04YESPd!sY5@O4Q3>O3SPe!/IY$SPf!t5'D!}-'O1SPgQPEQ3=!s9/hO3SPiQ!s`,j!s`$!uS$Kp+08:g04ZR!uK4!#9'&Dp!#PMXO@O4SPk!~z21NQPcQ!uZ7>O4SPl!#IE9!C>#$O2O3SPmQ2c!%q^%N!tt&!&~<$!%q[%f!&8G%!&i5&!J<x-!/X5%c!0cm'!sg/1`Q!HrB%Pn!#?s-!J<F9!sd-3!sd+2O2!sa1lO!/gV$m!sR-!#M>'!#PO$!F#4/8=!#>%%=Q1x!#>F$!#=s4!#X9$!1-o%!/O[,e!s+$jSPoO2SPpO2SPqO2g04[c!zc,p!#Oq&@QPCp+07F!#@C&2!sF+@!/q8&!sN%1R!D{F&!sC%2O3!/bn$PfQPqQPbQ;GQPe!ss$!G2f$i3D1EpB013D!sN$jQPpQPiQ4oQPgQPAQPg!zy-p-0f0Q3`Q4vi3E1on10113E000!/ZW&i3F1e!sv$FQ7=QPhf0O6Q4vQ;G!yj'l!|1$!1f:$!Ds/&!tL&kQPof0!zI2PmQ8EQPc!s7,c!}C%!z3+0!J4-3!sA,f0i3G1ln200112j!=eI$12j13G!sS3!u\+B!E4U&!sJ;!{U/!y1$2f1f4!I+S$O3i3H2l1!v:%G!ELt$2012V13H!yd$Q!uh$Gi3I3appp?100013I!u;<Q!Jj#4Q3!~/$FfCi3J1gi3K6g_selfi3L3g_xi3M6g_modei3N4g_fdi3O6g_pathi3P6g_sizei3Q6g_wanti3R4g_ini3S5g_outi3T8g_directi3U6g_junki3V5g_howi3W7g_againi3X7g_starti3Y5g_eofi3Z!t;$sti3[7g_leveli3\:g_strategyi3]7g_reseti3^6g_skipi3_!u>$eki3`5g_erri3a5g_msgi3b6!se$mn3000113J0001H013K13L13M13N13O13P13Q13R13S13T13U13V13W13X13Y13Z13[13\13]13^13_13`13a13b!=k^%!y;-L12PQP8O2!{N012j0!=kc$FQP<!#5_:2f1O4!2Rg$!}X$!x9&!#W]$P!6_F$2Q!J:H,p!$%E'3f1O3!{Z%!s{&!{X'!s5%!{V6!s?'!Dyt%!{O2p+08>!u:40!u:'9!u:;3f2!u:$1!u:$!zB&+08=f3O3!s80>f4!#48%!u^15!u^9!$Ma$3!s[$4o!sm,@!tO&!#9/'!#:}&f0!#9/-6!#9/<0!#9/:0!#8I'!CE01!#9+D1!sa+7!#9+C1!#9+AB!#9+%B!#9+%SPr!#9/6!9^8$P!:#b%O2i3c2p!ww%cQ4o!w,33!w,9!9QE$PtO3SPu!sZ,!v{3p+08!,C%-f0!v~<!sQ&!w%8!sm'!vI%0!w+R!{e%1Q!#=i2!w$3!sN&O2SP!%3N&0Q!vG/d3bs!vH%dQ8=!ua&R!sd-!,N?/Pu!ub$SPw!ue;!H9q$Px!uh:@!uh'QPuO2SPy!ulT!vR+!ta'1!x<9G!#?3+!0RJ,Pz!vB9A!zGBA!zG&A!#@M=!>Ds%O2SP{O2!z68!s/&t!&5G%!sG+!yx;!Dee$!#;G$f9QPwg04]6!ss&!sm%!G1_%PxQP{p!'xC%1!GV&&1UQPy!#\n/6D!/zH$1TQPz!y}L!w7/O~!w79H!w79|!w7%!z=2!0ga&!&:I,P!xp$!&9r&!2d%$1wO2SP!2-g-6EQP}O3SP~eQP!2-g/8GO2SQ!2-g/Q!2-g385O2SQ!2-g/Q!sI$!1ro5!&@K$!1rlZ88O2SQ!0Pu,Q!2-g/Q!2-gI8!>76+O!2-dE8K!va,M!wQ1O1SQ!E`A/Q4O!1G[;8M!sn,O!sn3!1G[5!1GXN!1G[3!0N9%:O2!Fs5,!0Nn$!1GnF!0MA/3!0N86NXf7!0Lv,!ISh9!sh&7!s6&9;!s[/!/z6dM!s{$@!1tS'9u!/xSI!1Haa!1DC'9u!E^lQ!/|VEME!srgME!/y}+NY!1I$N!1GFPL_!wD%!u{/!0EZj!s+$!K'Z%!s%4!#73%f!1v;,f6O3!E`f+2f8!#;F'jQ1Of7O2SQ5Q1jf8Q1pf9!#Bf$SQ6QMK!#<G'!/|#$!#</1!/|4C!/|:Cp!0C9,f0p+06Q!#4>+!$H1%k!1GFI!#9'%!#zKIVO4O!#B|9!-$U%!Eb?-8M!EH7%6Up!'JK&Np+07Q!/}I1=!/}Ij!#n80!#l28JO4O1!u-$!Jnq9p+08CO1p!11Q%Q7!#?y8C!#?y=f!I;t&xO2O4g04]TSQ8Q1=!sK$=!#oi>f0O3O1SQ9Q1UQQ9!#oh-!sA$2O4i3e2pn!{7$eSQ:p!$P]&!#n?%Bp!'|n%8!s0$LO6!ua@B!ua%FO2SQ;!#>K3!uN%PrQ!u5+!t?%!>p8$!#>f6O~!#>f-H!#>f+Q<!#>f-FQQ<O3SQ=eQQ=!#>f/HO2SQ>!#>f/>!#>f36O2SQ?!#=H/?!#=H1Q!#>\^!4N`/Q@!t70@!#>YI;!#>YPL!vT,N!#>Y4A!#>Y/A!#>Y=N!sn,P!#>Y~Q12Q;7Q3{!#>FV7!#>F'!#=X&!0e294QNXO!092j!#<Y$K!#=z+!0Z~J!09QD!#<{ENY!#<{fNY!#<{+;:!Cip-!u;D!09+IL_!26c54K!0b}&!097h!#=+M!0Ib-1O3Q9xQQ5Q!#<Y%!sK'!09k$!#<e$5!#<e0O3!#<\l!~<,!$hd%l!#<WwW!#<W<T!#<W'+06!#U`-NO1f=p!-/s%!&~9$R!1]d{!w>%Q;QP|O!376&Q!1TP$!#9b/f1!#<+8E!#U#AE!#4{%E!#U#=!>gn&B!6<0%!#Rx2C!#Rx2|!vp9I!#Rx6!37Z+i3f5HqseppB213fO4i3g3En2!s5$gO4O4f5f0O6f6f1O6i3h2Eb!{>$hi3i2Ep!s2$if0!1E$%I!s0,!s@$D!s+$d!s+$c!0I&'!$GO/!$G=nK!$G=%ei3j6Hhead'!u?$ji3k5HinA!s5%kO4!s$O!&e@M!$leUp+!&oWGWp!'P^%QPK!&e1;!7'P3!$>n&!$>\eO@!$>^&QOqORep+01RfEO6i3l3Hu!0ih$li3m3Hy!#`c$m!0O[&1!0O{$10!0O{1i3n4Hkp!&cG$n!0PQ1!sT6o4Hfr!sT%o!sTEp5Henv!sU%p!sUEq4H!Ckk%3q!sTEr4E!&eP&r!u]C!s+$k!sz712L!sL1l!sLHm!sLCi3s2!1p+%s!sREt2!GCL$3t!sREu2!Iz?$3u!sREv2!Izy$3v!sREw2y!0pP$w!sREx2y!uR%x!sREy2y!uR%y!sREz2y!uR%z!sRE{2y!uR%{!sRE|2y2!sR$|!sRE}2y!#t_$}!sRE~2!|w&~!sRD402!J#[$40!sRE12!J$=$41!sRE22x!s2$42!sR=i435Hpost!sO$!vU%CO6i442EnpB2144i453Hz2!s3$5i466Henv8'!s6$6i473Hk8!sd$7i484Hfr!s4%8!tC+0!tC,0!s#$!to'9!~d$!sU%9!sU'1!sU4OBOBi4:3sfE!tC$:OB!s$,!s8'!s-ai4;5Ki!tZ$214;i4<4Ksfr!s4$<i4=4H!s4'!#V1$I!s2%i4>4Hmi!s\%>i4?5H!sk+?i4@3FR!s3%@i4A!#;;$!s6%AQCO!#>#+f}!s2$+01NfAO6i4B3H!767$4Bi4C4Hkp!vC%C!vrC!w@21!sL>!w7,!sL:i4D4Hfc!tH%D!szCi4E4E!7;d%4E!t&EF2m!sR%F!{/EG3!tU'G!sSEH2F!sR%H!sREI2v6!sR$I!sREJ2v5!sR$J!sREK2v4!sR$K!sREL2v!},$4L!sREM2d7!sR$M!sREN2d!uR%N!sREO2d!uR%O!sREP2d!uR%P!sREQ2d!uR%Q!sRER2d!#5\$R!sRES2d!#5\$S!sRCpB0137!sxET2v!tL%T!sREU2v!tL%U!sREV2v!s2$4V!sRA!#6y%6O6i4W3Hk!xU%Wi4X4Hfr!s4%X!si+!#6P;Y5Henv!sU%Y!sU'!#6P6!#5]:Z4Hmi7!s4$Zi4[5Hi!su$214[i4\3FR!s3%\i4]!#4~$!s6%]Q>e!#4~=^3H!>xj$4^i4_4Hkp!tq%_!uHC!un21!sL>!ue,!sL:i4`4Hfc!tH%`!szCi4a4E!>~B%4a!t&Eb2m!sR%b!y'Ec3!tU'c!sSEd2F!sR%d!sREe2u!~R%e!sREf2u!~R%f!sREg2u!~R%g!sREh2u!~R%h!sREi2b!uR%i!sREj2b!uR%j!sREk2b!uR%!#IPCi4l2b!uR%!#IVCi4m2b!uR%!#I\C!s+$~!sLG30!srH!#EJD4n2u!#4r$n!sREo2u!#4r$o!sREp2u!s2$4p!sRA!#4r$2|O6i4q3Hk!wu%qi4r4Hfr!s4%!#NO'0!#4r;s5Hen!#=-%!#M8'!#4rF!s0'pB!F:oDn0112d01!Fwp$!#Xh'!sJ%dOBi4t5Hi!tU$214ti4u2m0!s2$ui4v2WM!s2$vi4w2MU!s2$wi4x3zh!#DH$xi4y2FR!s2$yi4z3zhD!s3$zi4{3zhS!s3${i4|4zhL!tJ$4|i4}3dSC!s3$}i4~9diet_hull!s9$~i503dHdpB2150i513dH!s@$51i523dHa!s3$2i533zhT!s3$3i544zhS!u1$54i554zhL!s4%5i562CH!s2$6i574Hmi5!s4$7i582H!vl$58i593zh!s3%9!u,&5:3zhL!s9$!wF'v!s+$wi5;5Kenv!t1%;i5<4Kin!sC$5<!t'%!{[$!#;5$4!x|D5=!x|$!~+$5=!x|=p!#^p$5>4Hp!Gi8$5>i5?4Hb!s4&?i5@3HKh!s3$@i5A4Hin!x]$5Ai5B4HinA!s4$!uE$2Ri5C5Hsp48!s;$Ci5D4Hs!s4&Di5E3HcP!s3$Ei5F3Hc!x@$5Fi5G3HcF!s3$Gi5H3_H!u2%Hi5I6Ltrans!s6$I!uqEJ3_H4!sS$J!sSEK3_H!vs$5K!sSEL4Lpop!sT$L!sTEM3_H2!sS$!#EM7!sS1N3_H1!sS$N!sSEO5Lperm!sU$O!sUCp!yN$!sLH4!tIEP3Lmi!tG$P!sS?!#d\'fi5Q3Hq!uQ%Qi5R3Hq!ss$5Ri5S4Hslb!s4$Si5T4Hsl8!s4$Ti5U5Hrosl!s5$Ui5V3Hb!s3%Vi5W3Hro!s3$Wi5X3Hc!v%%Xi5Y5Kpath!s5$Yi5Z5Hhead!s5$ZpB014yi5[4H!|i$015[i5\!|7$!ta%\i5]4Hlo!s4%]i5^3Hfc!s3$^i5_3H!DwN$5_i5`3Hl!tQ%`i5a3HsA!s3$ai5b3HE!yh%bi5c4Hpin!s4$ci5d5Hple!s5%di5e3HA!v7%ei5f3HA!tF%fi5g2E!sv%gi5h3Hne!s3$hi5i3Hh!u1%ii5j2!tk&ji5k1F!s1$kpB012!HtR$!tn$2!Dr$$!JJl$!E0N$!F#0$!2b3@!Hw/$!JT>${i5l2!ud&li5m2m!}R%!Huk&5n3s!DL|$5ni5o1!}`%!sV$31i5p3s1!u]%pi5q3s!1OS$5qi5r2s9!s2$ri5s2!#Rc$5si5t2!#Do$5ti5u2s6!s2$ui5v2s!tH%vi5w2s!~C%wi5x2s!w8%xi5y3s!uo%5yi5z3s1!s3%zi5{3s0!s3%{i5|2t!x:%|i5}2g!s2%}pB012ii5~3ra!sQ%~i601jpB0160i614pa!#MY$61i624pa!#Vn$62i633r!#[U$63i644pa!s4&4i653eof!s3$5i663ho!w0$66i674ski!tK$67i685star!s]%8i694ou!tt%69i6:3in!s3%:i6;3nx!sN%;i6<1!xL$6<!u5$Ji6=2O!te%=i6>5Ore!tY&>i6?1M!s1$?i6@2!|m%6@!s^$ei6A3er!y9$6Ai6B2!z$%6BpB013Jo").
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
  rw_cells psegs m1 (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
  rw_cells psegs m1 A
    [C4 (wz hv); CB 4 (firstn 4 (pad0_14 g pad0)); C8 (wz nxt); C8 (wz (x_pos (g_x g))); C4 (wz (g_mode g));
     C4 (wz (g_fd g)); C8 (wz (addr (fst (g_path g)))); C4 (wz (g_size g)); C4 (wz (g_want g)); C8 (wz inp);
     C8 (wz outp); C4 (wz (g_direct g)); CB 4 (firstn 4 (skipn 4 (pad0_14 g pad0))); C4 (wz how);
     CB 4 (firstn 4 (skipn 8 (pad0_14 g pad0))); C8 (wz start); C4 (wz eof); C4 (wz past);
     C4 (wz (g_level g)); C4 (wz (g_strategy g)); C4 (wz rst); CB 4 pad1; C8 (wz skip);
     C4 (wz (g_err g)); CB 4 (firstn 4 (skipn 12 (pad0_14 g pad0))); C8 (wz 0)] ->
  keep (cstr psegs m (addr (fst (g_path g))) (snd (g_path g))) ->
  match msg with
  | None => ws = wz 0
  | Some bs => cstr psegs m M bs /\ ro_bytes psegs M (gz_bytes (bs ++ [0])) /\ zlen bs <= 46 /\ ws = wz M
               /\ (err <> Z_MEM_ERROR ->
                   exists sl, ro_bytes psegs (M + zlen bs + 1) sl
                              /\ (- (M + zlen bs + 1)) mod 8 <= Z.of_nat (length sl)
                              /\ M + zlen bs + 1 + Z.of_nat (length sl) <= 2 ^ 64)
  end ->
  implM psegs (ge_k2 err msg g2) st1
    (gz_post psegs env frame rao sp gp tp s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] (ge_K A Orest)
       (fun g' => (g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ Orest)
       (ge_R g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1))
    (MS (mkR ra (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 ws (wz A) a0 (wz err) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x17878) fc None m1 (seg_rom psegs)).
Proof.
  intros g g2 hv err msg M Orest O0 A nxt inp outp start skip how eof past rst pad0 pad1 j rao sp gp tp s0o s1o s2o s3
         s4 s5 s6 s7 s8 s9 s10 s11 c s st1 m m1 lo ra t0 t1 t2 ws a0 a2 a3 a4 a5 a6 a7 s2 t3 t4 t5 t6 F fc
         Hhv Eg2 Herr EA HA0 HA1 Hplen Hpin HE3 HsA HsOr Hlo Hsp Hfc Henv0 Hinv FR Hhead Kpath Hmsg.
  subst g2.
  pose proof Hlaws as (Lmi & Lstk & _).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as Hst0.
  assert (Hlo0 : 0 <= lo) by (destruct Hst0 as (? & _); lia). clear Hst0.
  pose proof (Hcstk CFree) as HcF. pose proof (Hcstk CStrlen) as HcS. pose proof (Hcstk CMalloc) as HcM.
  assert (Hs48 : bv_unsigned (wz (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply ge_sp_minus; lia).
  assert (Hsp48 : bv_unsigned (wz (bv_unsigned sp + -48)) mod 16 = 0).
  { rewrite Hs48. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  assert (HinA : In (A, A + 248) (fp_of addr ((g_self g, GZ_STATE_SIZE) :: Orest))) by (left; rewrite EA; reflexivity).
  pose proof (disj_K_head A Orest HE3) as HKh.
  pose proof Hinv as (Henv1 & _ & _). pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1. clear Henv1.
  pose proof (keep_intro _ Hinv) as Kinv. clear Hinv.
  pose proof (keep_intro _ Henv0) as Kenv0. clear Henv0.
  pose proof (munch_refl [(A, A + 136)] m1) as MU. pose proof (wmono_refl psegs m1) as WM.
  unfold implM. apply impl_from_evt.
  zstep. zstep.
  unfold keep in Kinv.
  lazymatch goal with Hm : mem_inv psegs ?m2, MU : munch _ m1 ?m2, WM : wmono psegs m1 ?m2 |- _ =>
    pose proof (ge_inv_write A Orest sp tp lo c s m _ st1 m1 m2 Kinv HinA HKh MU WM Hm ltac:(lia)) as Hinv2;
    clear Kinv MU WM
  end.
  zstep. brf K.
  - (* Z_MEM_ERROR: no message *)
    assert (Ee : err = Z_MEM_ERROR) by (apply (mod64_inj err Z_MEM_ERROR Herr); [unfold Z_MEM_ERROR; lia| exact K]).
    apply evt_done. ileave.
    destruct msg as [bs|]; unfold ge_k2; [rewrite (proj2 (Z.eqb_eq err Z_MEM_ERROR) Ee)|]; cbv zeta iota;
      apply implM_gret;
      (eapply ge_exit; [exact Kenv0| exact Hinv2| exact FR| | exact Hfc| lia]);
      (apply ge_R_nomsg; [exact Hhv| left; reflexivity| exact Hhead]).
  - assert (Hne : err <> Z_MEM_ERROR) by (intros E; apply K; rewrite E; reflexivity).
    destruct msg as [bs|].
    2: { (* no message *)
      subst ws. zstep. br K2.
      apply evt_done. ileave. unfold ge_k2. cbv zeta iota. apply implM_gret.
      eapply ge_exit; [exact Kenv0| exact Hinv2| exact FR| | exact Hfc| lia].
      apply ge_R_nomsg; [exact Hhv| left; reflexivity| exact Hhead]. }
    (* a message: "path: msg" *)
    destruct Hmsg as (Hcm & Hro & Hbl & -> & Hmsl). destruct (Hmsl Hne) as (sl & Hrosl & Hsl8 & Hslb). clear Hmsl.
    assert (HM0 : M <> 0) by (apply (ro_nz M _ Hro); unfold gz_bytes; destruct bs; cbn; discriminate).
    assert (HMb : 0 < M < 2 ^ 64).
    { destruct Hcm as [(Ha & Hl & _) _]. unfold gz_bytes in Hl. rewrite length_map, length_app in Hl.
      cbn [length] in Hl. lia. }
    assert (Hbl0 : 0 <= zlen bs) by (unfold zlen; lia).
    assert (Hpl0 : 0 <= zlen (snd (g_path g))) by (unfold zlen; lia).
    zstep. br K2.
    zstep. zstep.
    (* strlen(path) *)
    destruct Hinv2 as (Henv2 & Hfr2 & Hk2).
    eapply evt_cut.
    { eapply (call_mret_evt (gzio_callee_pc CStrlen) (cstack_of CStrlen) ((g_self g, GZ_STATE_SIZE) :: Orest)
                (zlen (snd (g_path g)))).
      - exact (Hstrlen _ (addr (fst (g_path g))) (snd (g_path g))).
      - exact Henv2.
      - split; [exact (path_carry A Orest m _ _ _ Hk2 Hpin Kpath)|].
        split; [left; exists (fst (g_path g)), (zlen (snd (g_path g)) + 1); split; [right; exact Hpin| split; [reflexivity| lia]]|].
        split; [exact (slack_of_owned _ _ _ _ _ _ _ _ _ Henv2 (or_intror Hpin))|].
        reflexivity.
      - rewrite Hs48. lia.
      - exact Hsp48.
      - exact Hfc. }
    intros ms3 Hpost.
    destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F3 & fc3 & m3 & Ems3 &
                       Hfc3 & Henv3 & Hfr3 & Hkp3 & Hb0).
    subst ms3 b0.
    replace (ret_pc (wz 96400)) with (wz 96400) by (apply bv_eq; vm_compute; reflexivity).
    zh_drop_all_tac.
    pose proof (head_carry _ _ m3 A _ Hkp3 HinA Hhead eq_refl) as Hhead3. clear Hhead. rename Hhead3 into Hhead.
    pose proof (fr_carry _ _ _ _ _ _ _ _ Hfr3 FR ltac:(rewrite Hs48; lia)) as FR3. clear FR. rename FR3 into FR.
    pose proof (ge_inv_call A Orest sp tp lo c s m _ _ st1 st1 _ m3 _ (conj Henv2 (conj Hfr2 Hk2)) Henv3 Hfr3 Hkp3
                  (ge_K_sub A Orest _ HinA (fun x Hx => or_intror Hx)) ltac:(lia)) as Hinv3.
    pose proof (Lmi _ _ _ _ _ _ _ Henv3) as Hmi3.
    clear Henv2 Hfr2 Hk2 Henv3 Hfr3 Hkp3.
    zstep. zstep. zstep.
    (* strlen(msg) *)
    destruct Hinv3 as (Henv3 & Hfr3 & Hk3).
    eapply evt_cut.
    { eapply (call_mret_evt (gzio_callee_pc CStrlen) (cstack_of CStrlen) ((g_self g, GZ_STATE_SIZE) :: Orest)
                (zlen bs)).
      - exact (Hstrlen _ M bs).
      - exact Henv3.
      - split; [exact (ro_cstr_carry m _ M bs Hcm Hro Hmi3)| split; [right; left; exact Hro|]].
        split; [| reflexivity].
        apply (slack_of_ro m3 M bs sl Hmi3); [lia| exact Hrosl| exact Hsl8| exact Hslb].
      - rewrite Hs48. lia.
      - exact Hsp48.
      - exact Hfc3. }
    intros ms4 Hpost.
    destruct Hpost as (v0 & v1 & v2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & v3 & v4 & v5 & v6 & F4 & fc4 & m4 & Ems4 &
                       Hfc4 & Henv4 & Hfr4 & Hkp4 & Hd0).
    subst ms4 d0.
    replace (ret_pc (wz 96412)) with (wz 96412) by (apply bv_eq; vm_compute; reflexivity).
    zh_drop_all_tac.
    pose proof (head_carry _ _ m4 A _ Hkp4 HinA Hhead eq_refl) as Hhead4. clear Hhead. rename Hhead4 into Hhead.
    pose proof (fr_carry _ _ _ _ _ _ _ _ Hfr4 FR ltac:(rewrite Hs48; lia)) as FR4. clear FR. rename FR4 into FR.
    pose proof (ge_inv_call A Orest sp tp lo c s m _ _ st1 st1 _ m4 _ (conj Henv3 (conj Hfr3 Hk3)) Henv4 Hfr4 Hkp4
                  (ge_K_sub A Orest _ HinA (fun x Hx => or_intror Hx)) ltac:(lia)) as Hinv4.
    pose proof (Lmi _ _ _ _ _ _ _ Henv4) as Hmi4.
    clear Henv3 Hfr3 Hk3 Henv4 Hfr4 Hkp4.
    zstep. zstep. zstep.
    (* malloc(strlen(path) + strlen(msg) + 3) *)
    apply evt_done. ileave. unfold ge_k2. cbv zeta.
    rewrite (proj2 (Z.eqb_neq err Z_MEM_ERROR) Hne). cbv iota.
    cbn [g_path set_err set_have set_msg set_x].
    apply implM_gbind.
    destruct Hinv4 as (Henv4 & Hfr4 & Hk4).
    eapply implM_mono.
    { eapply (Hmalloc ((g_self g, GZ_STATE_SIZE) :: Orest) (zlen (snd (g_path g)) + zlen bs + 3)).
      - lia.
      - exact Henv4.
      - reflexivity.
      - rewrite Hs48. lia.
      - exact Hsp48.
      - exact Hfc4. }
    intros r st2 ms5 Hpost.
    destruct Hpost as (w0 & w1 & w2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & F5 & fc5 & m5 & Ems5 &
                       Hfc5 & Henv5 & Hfr5 & Hkp5 & HR5).
    subst ms5.
    replace (ret_pc (wz 96424)) with (wz 96424) by (apply bv_eq; vm_compute; reflexivity).
    zh_drop_all_tac.
    pose proof (head_carry _ _ m5 A _ Hkp5 HinA Hhead eq_refl) as Hhead5. clear Hhead. rename Hhead5 into Hhead.
    pose proof (fr_carry _ _ _ _ _ _ _ _ Hfr5 FR ltac:(rewrite Hs48; lia)) as FR5. clear FR. rename FR5 into FR.
    destruct r as [q|]; cbv beta iota in Henv5, HR5 |- *.
    + (* the new block [q] *)
      destruct HR5 as (-> & Hq0 & Hq1 & _ & _ & Hqsep).
      pose proof (ge_inv_call A Orest sp tp lo c s m _ _ st1 st2 _ m5 _ (conj Henv4 (conj Hfr4 Hk4)) Henv5 Hfr5 Hkp5
                    (ge_K_sub A Orest _ HinA (fun x Hx => or_intror Hx)) ltac:(lia)) as Hinv5.
      clear Henv4 Hfr4 Hk4 Henv5 Hfr5 Hkp5.
      apply implM_gret.
      unfold keep in Kenv0.
      eapply ge_snp; [exact Hhv| exact Hne| exact EA| exact HA0| exact HA1| exact Hplen| exact Hpin| exact HE3
                     | exact HsA| exact Hlo| exact Hsp| exact Hfc5| exact Hlo0| exact Kenv0| exact Hinv5| exact FR| exact Hhead
                     | exact Kpath| exact Hcm| exact Hro| exact Hbl| exact Hrosl| exact Hsl8| exact Hslb| exact Hq0| exact Hq1
                     | exact Hqsep].
    + (* NULL: Z_MEM_ERROR *)
      subst e0.
      pose proof (ge_inv_call A Orest sp tp lo c s m _ _ st1 st2 _ m5 _ (conj Henv4 (conj Hfr4 Hk4)) Henv5 Hfr5 Hkp5
                    (ge_K_sub A Orest _ HinA (fun x Hx => or_intror Hx)) ltac:(lia)) as Hinv5.
      pose proof (Lmi _ _ _ _ _ _ _ Henv5) as Hmi5.
      clear Henv4 Hfr4 Hk4 Henv5 Hfr5 Hkp5.
      pose proof (munch_refl [(A, A + 136)] m5) as MU. pose proof (wmono_refl psegs m5) as WM.
      apply implM_gret.
      assert (Eb0 : Z_to_le_bytes 8 0 = le8 (wz 0)) by (vm_compute; reflexivity).
      zstep. try (rewrite Eb0; mem_after_store).
      zstep. br K3.
      zstep. zstep.
      lazymatch goal with Hm : mem_inv psegs ?m6, MU : munch _ m5 ?m6, WM : wmono psegs m5 ?m6 |- _ =>
        pose proof (ge_inv_write A Orest sp tp lo c s m _ st2 m5 m6 Hinv5 HinA HKh MU WM Hm ltac:(lia)) as Hinv6
      end.
      unfold keep in Kenv0.
      eapply ge_exit; [exact Kenv0| exact Hinv6| exact FR| | exact Hfc5| lia].
      exact (ge_R_nomsg g err _ hv Z_MEM_ERROR A Orest nxt inp outp start skip how eof past rst pad0 pad1 _ _ _ Hhv
               (or_intror eq_refl) Hhead).
Qed.

(** From 0x17774 (the old message gone; 1.4 keeps x.have): ge_tail2 with x.have as it was. *)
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
  rw_cells psegs m1 (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
  rw_cells psegs m1 A
    [C4 (wz (x_have (g_x g))); CB 4 (firstn 4 (pad0_14 g pad0)); C8 (wz nxt); C8 (wz (x_pos (g_x g))); C4 (wz (g_mode g));
     C4 (wz (g_fd g)); C8 (wz (addr (fst (g_path g)))); C4 (wz (g_size g)); C4 (wz (g_want g)); C8 (wz inp);
     C8 (wz outp); C4 (wz (g_direct g)); CB 4 (firstn 4 (skipn 4 (pad0_14 g pad0))); C4 (wz how);
     CB 4 (firstn 4 (skipn 8 (pad0_14 g pad0))); C8 (wz start); C4 (wz eof); C4 (wz past);
     C4 (wz (g_level g)); C4 (wz (g_strategy g)); C4 (wz rst); CB 4 pad1; C8 (wz skip);
     C4 (wz (g_err g)); CB 4 (firstn 4 (skipn 12 (pad0_14 g pad0))); C8 (wz 0)] ->
  keep (cstr psegs m (addr (fst (g_path g))) (snd (g_path g))) ->
  match msg with
  | None => ws = wz 0
  | Some bs => cstr psegs m M bs /\ ro_bytes psegs M (gz_bytes (bs ++ [0])) /\ zlen bs <= 46 /\ ws = wz M
               /\ (err <> Z_MEM_ERROR ->
                   exists sl, ro_bytes psegs (M + zlen bs + 1) sl
                              /\ (- (M + zlen bs + 1)) mod 8 <= Z.of_nat (length sl)
                              /\ M + zlen bs + 1 + Z.of_nat (length sl) <= 2 ^ 64)
  end ->
  implM psegs (ge_k err msg (set_msg None g)) st1
    (gz_post psegs env frame rao sp gp tp s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] (ge_K A Orest)
       (fun g' => (g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ Orest)
       (ge_R g err msg A Orest nxt inp outp start skip how eof past rst pad0 pad1))
    (MS (mkR ra (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 ws (wz A) a0 (wz err) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x17878) fc None m1 (seg_rom psegs)).
Proof.
  intros g err msg M Orest O0 A nxt inp outp start skip how eof past rst pad0 pad1 j rao sp gp tp s0o s1o s2o s3 s4
         s5 s6 s7 s8 s9 s10 s11 c s st1 m m1 lo ra t0 t1 t2 ws a0 a2 a3 a4 a5 a6 a7 s2 t3 t4 t5 t6 F fc
         Herr EA HA0 HA1 Hplen Hpin HE3 HsA HsOr Hlo Hsp Hfc Henv0 Hinv FR Hhead Kpath Hmsg.
  (* 1.4: no x.have clearing; the join point is ge_tail2's 0x17774, with x.have as it was *)
  unfold ge_k.
  eapply ge_tail2; [right; reflexivity| exact (set_have_same g)| exact Herr| exact EA| exact HA0| exact HA1
                   | exact Hplen| exact Hpin| exact HE3| exact HsA| exact HsOr| exact Hlo| exact Hsp| exact Hfc
                   | exact Henv0| exact Hinv| exact FR| exact Hhead| exact Kpath| exact Hmsg].
Qed.

Theorem gz_error_ok2 : gz_error_stmt2 psegs gops gzio_pc stack_of addr env frame.
Proof.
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
  pose proof (munch_refl [(lo, bv_unsigned sp); (A, A + 136)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold head_cells, gz_head in Hhead.
  unfold gzio_pc. rewrite gz_error_split.
  unfold implM. apply impl_from_evt.
  carve_frame 48%nat Hst.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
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
    replace (ret_pc (wz 96368)) with (wz 96368) by (apply bv_eq; vm_compute; reflexivity).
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
    pose proof (munch_refl [(A, A + 136)] m1) as MU1. pose proof (wmono_refl psegs m1) as WM1.
    zstep. zstep.
    assert (Eb0 : Z_to_le_bytes 8 0 = le8 (wz 0)) by (vm_compute; reflexivity). rewrite Eb0. mem_after_store.
    apply evt_done. cbv beta.
    unfold keep in Kinv1.
    lazymatch goal with Hm : mem_inv psegs ?m2, MU : munch _ m1 ?m2, WM : wmono psegs m1 ?m2 |- _ =>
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

Theorem gz_error_ok : gz_error_stmt psegs gops gzio_pc stack_of addr env frame.
Proof. apply gz_error_stmt2_weak. exact gz_error_ok2. Qed.

End GzErr.
