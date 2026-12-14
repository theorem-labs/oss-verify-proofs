(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs D_kit I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzWrite GzRel GzFrame GzContracts GzEnvLaws GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzR Require Import GzRFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB GzKeepB WalkB KitB RtCalleesB GzLibContractsB GzLookKitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzAW Require Import GzCreditA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBW Require Import GzWriteContractsB GzDeflCallsB GzInitKitB PGzinitWB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_PGzinitB () := KReplay.lz_vm "#%xoI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sw:?!s<25State5Model00!s\K3Run6config00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_iface9fdfs!s;$!t/o3Lib5RzCPS:mat_stable!t/s2FP4frm!v8{4ASTAI!xt+4Init5Logic2eq!x3M>!yr$!sE+=machine_state!xE|8entry_stC!}4@7Z_to_bv!tTo2Gz6GzDefs6g_self!t'o4GzBW9PGzinitWB3GZIC;!t,r8!t,&B4Main5Paths9giA_facts!y$83and00C56Stdlib6ZArith6BinInt1Z2lt!#59=Z01!s`<3add!sa@2!sa=pow!t`>e!s_=sub!yMA;bv_unsigned!{#z:USTACK_TOPI!uv?!w;=6modulo!tnz6rt_sp!#7<{!us%WIN!~~{RT_!t2$!#7;oGzA6ImplMA6i!s,$!#8Ar6ImageA5bsegsI!#:OrNodes4nod!#7>q3GzB<GzContractsB4obsF!#3O19Datatypes4prod00I!#7:w4gzst!uUq2Gz7GzWrite7gz_init!#8AoSpec5Monad1M!#8;~!#8;'5giA_QC<!t9~!t9'1Z:giA_zparts!#<t{want!t'r;!{6-5gz_ok!t/r9GzEnvLaws8env_laws!t0|;law_mem_inv!t3|7law_st!vF}=!t/%ack_sep!wU}law_perm!u?~aw_own_write!u?~aw_push!xa~aw_po!wR}?law_frame_local!t7|>!t7,refl!uG~!uG+trans!uG~!uG+mono!uG~!uG+above!uG~aw_client!~]~ws@!t6-!}Vt!#A`35env_A!uCr!#:Z/owne!#My,!#Bj16option01!u\~sB4TP_!#Vi,5Lists7ListDef6Forall00C4!#LX%!sF%4List2InK!#Dv@1C!sF;3fst!sC=sn!#OAz7rt_live!uF74incl!#G@;3nat!#^H|rt!}_%!#U93Peano2le00!vM<6length!sF23Nat3ad!vg|call!#BXq3Lib5Frame3!#@:q3Lib3Mem7!#BG%K!~3~gz_fn0C!t1~9gz_callee0;!t5~!t5-<!t5~!t5-1!w^~!w^&6!#\i<mulK!~\@2!sEA1!#Nt~!#Nt,=giA_owned_out!#gL8or!#Sns!#O9%=GZ_STATE_SIZE!t2r5GzRel5fp_of!t%x8gz!vY%C!vU76eq_sym!#4$r6MStateC!#ig%_!#cHy!t9-<!t-'_li!#f}@3K!yV8eq01!#;j'9micromega;ZifyClasses7rew_iff!#d3<of_nat!smB5mkrel!sk34Znat5Nat2Z6inj_le!smB6mkapp!#h`+5!sm$8PeanoNa!#;T+!t6=7inj_!#;w|:FRAMES_MAX!uAB9and_morph!ujCeq!wG7!uJ-9is_nonneg!sq69SatDivModCZ_mod!sP&!sW'!xE;>pow_po!t#'!#4-74True!#j>=:pow!sf9!#6R+:comparison!sp>7!sL%e!#E`<list02I!uv5:ZM!vt,!s|$!x\$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!ulB1I!sFA!u`76VarMap1t03!sD@1!sD@!w67!sD,!tF75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!w@8!sI22!sIE1!tbD3Op2!t;G4K!v`A1!#QzC2!tZI5!w1F5!t~E7!y#<8B!sm&!sH6!|t-CZ!sT$Checker_sou!y\?bool!$2g-!sF81!t@A=!t@0!sR6!|L&4fin!#@K<!{S5!sB%5False!tr4!#7S-1!s{89!s_$_!tB;7f_equal!sC88!t_%_r!#<@n!#G>0<giA_mc_small!#67M!{ZF5!#>Fy5mcostC!$6EM9cfg_model!#[Or5WalkB8asta_pin!t,y3!t$|:!#~#$_ev!#Lt9ex00I!#4IB0!#HRy2MS!#XkymkR!|at!$4F+6GZI_M!#bSo1A6Shadow3SHB!#JN<shiftr!}-z8e_m!sF$!t-o6Common8PropExec7seg_ro!#PPs4Step8rw_cells!xk~8gi!#bg$!t2o!#T+'7gz_head!t'r!$#S&x_ha!#oLs!t'&3g_x!t$y5x_po!$&^|mod!v1z4g_f!x9{g_path!t'y8g_direct!t,y7g_level!t+y:g_strategy!wA|seek!{Rzg_err!#3bw8msg_add!t+y7pad0_14!t'yzs!#5ms!#>m+5munch!t&zw!$$Or3Lib4Exec3ev!$<yp!#;/05gi_w1!$=%~!$=%'6giA_A8!uCo!#@f,@af!$%I&cons!$<xp1B6D_defs;ASTA_unpack!t/rZA_kit<ART_of_!zkt!t0,w!vE-!#il8or!$&Kp!wm-=!$/E&tatic!t3z7in!$$l$!t,y9in_f!#DLs!{2/!t/+_shadow!xwx;!xw'nil!u?z3ART!#^0H1!#7?x<!|V$_weaken!t1y7outside!#[B73not!|r83and!$[z=7div_mod!#}<<div!sC<=mod_pos_boun!$5o<!#mp-2!v;s9LiaTuning9zify_done!#c\E7!wky6sub_fp!#x39x!z={B!#Qa&!$A@$port!$X@sCells4cell00K!t'~5!#w+A;!#{N%_rev!sQB8or!#x#&!#d^6!sk%fl!slB3inj!sI68ZifyInst7Inj_Z_Z!#|gDapp!zYF6!sJF3!y^y=disjoint_f!#YLu!xT%:!zg%size!$17~!$17,<giA_pm_!#Hgw3Arr5u8a!#M}zgz_bytes!$B\<ap!$I8r!#PL+ms!$$X+!$BY,;!$E>$_impl!x3~!x3/6!x3%!u`o!$ad,5mbind!x0uOps7g!#d6t!t'+5g!u-|6gfresh!#>X<eqb!z6y6set_inK!{;zzbuf!$'1=3sum!$<{s!vq%8gd_init2!vVy7set_out!u2x4gre!#`Py9set_xnex!t-z8set_n!v7u!t,/a!t,|6g!#;r$!u2}!t,}5set_z!~#y4gz_z02!#6Uyfree!~bzz_error!w8y;Z_MEM_ERROR!t0yAmsg_out_of_memor!%7tp!$#T'<!$#T%bindK!#U3C!$<|%5!sOK7!$Oc~!$Oc8le!$&vs:RtCalleesB@call_c!$SE%_Au!t:p!$Z-%5wr_at!t$w8bytes!t'r!#[h-!${zq!#`5-unwind_!#dvq!$'J'ac!#cFz9rng_clas!v9{7rt_ce!#a,{9rt_credi!yL{8LIVE_MAX!#6Iq!$^#-7gz_pos!u9{:rt_after_fC!%DuX6ms_mem!tnz6rt_v!$|Fp!$pB39live_ke!$uAp!%9y,;!#:J%!#wDr!vF-<!#3l%ok!#3or!|^-ALLOC_RA!$;Po!#;d0;giA_site_m!$KM,!$tu81!#hH@neg!#hH$!$\4+!#`$$PreOmega1Z;div_0_r_ext!sL>mod!sL'!#?#J4!$Ei=3Pol!$xUt!#AM$=pin_!%SOx!t2+>pin_!%SS|!$BO%6ret_pc!#6Y}5keeps!u5z;!u5%_ev!#C^p1B5D_kitA!#lB'!sP$_nw!t4w8!t'%o!#Eqs7GzKeepB>!u=+!wS%!#HE~!#HE+>giA_self!$mT%!yzq!#eq$<!$AT%!#SF$!$GL;to_nat!tPx;ZSTREAM_PU!$Hu<3max!#n}>@!$le$_!tv%_eq!sp<8max_spec!vmy!$6T%!#m0~!#m0:!zY~!zY4=giA_gzo!zXu!#q~+3iv!$[&,!#<K03map!#lB6:!%,m$_ma!#mey4z!#R`vGzLookKitB>gk!#p9$_rang!}H=8eqb!{,$!#g%;7reflect00!y&~!y&/8giA_comp!#=fy!#>n'_true!t3y?!#>o+!t4t!#3'+ivs_!#zC&!t0x5gz!$'G/!#Ep82!y/~!y//;giA_want_!$_{p!#uQ,4mret!%W#~!%W#2!$O3%!#6l~!#6l1!t@%_in".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

(** gz_init's malloc and free call sites are allocation sites the unwinder knows. *)
Lemma giA_site_m1 : In GZI_M1 ALLOC_RAS.
Proof. unfold GZI_M1, ALLOC_RAS. repeat (first [left; reflexivity | right]). Qed.
Lemma giA_site_m2 : In GZI_M2 ALLOC_RAS.
Proof. unfold GZI_M2, ALLOC_RAS. repeat (first [left; reflexivity | right]). Qed.
Lemma giA_site_f1 : In GZI_F1 ALLOC_RAS.
Proof. unfold GZI_F1, ALLOC_RAS. repeat (first [left; reflexivity | right]). Qed.
Lemma giA_site_f2 : In GZI_F2 ALLOC_RAS.
Proof. unfold GZI_F2, ALLOC_RAS. repeat (first [left; reflexivity | right]). Qed.

(** A small malloc's charge (RT_iface's flat 2^27 up to 64512 bytes). *)
Lemma giA_mc_small : forall n, n <= 64512 -> mcost n = 134217728.
Proof. intros n Hn. unfold mcost. destruct (Z.leb_spec n 64512); [reflexivity| lia]. Qed.

(** "out of memory" in .rodata, as gz_error reads it (Z_MEM_ERROR: it reads only that it is one). *)
Lemma giA_oom_ro : ro_bytes bsegs GZI_OOM (gz_bytes (msg_out_of_memory ++ [0])).
Proof. unfold GZI_OOM. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.

Lemma giA_oom_cstr : forall m, mem_inv bsegs m -> GzContracts.cstr bsegs m GZI_OOM msg_out_of_memory.
Proof.
  intros m Hmi. split.
  - unfold GZI_OOM. apply ro_bytes_at; [exact Hmi| lia| cbn; lia|]. apply ro_bytes_b_sound. vm_compute. reflexivity.
  - unfold msg_out_of_memory. repeat (apply Forall_cons; [lia|]). apply Forall_nil.
Qed.

Section Main.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Variables (pc_of stack_of : gz_fn -> Z).
Variables (cpc_of cstack_of : gz_callee -> Z) (cfk_of : gz_callee -> nat).
Hypothesis Hpc : pc_of FGz_init = GZI.
Hypothesis Hpce : pc_of FGz_error = GZ_ERROR_P.
Hypothesis Hcpcm : cpc_of CMalloc = e_malloc.
Hypothesis Hcpcf : cpc_of CFree = e_free.
Hypothesis Hcpcd : cpc_of CDeflateInit2_ = DEFLATEINIT2_P.
Hypothesis Hstk : 96 + RT_STACK <= stack_of FGz_init /\ 96 + cstack_of CMalloc <= stack_of FGz_init
                  /\ 96 + cstack_of CFree <= stack_of FGz_init /\ 96 + cstack_of CDeflateInit2_ <= stack_of FGz_init
                  /\ 96 + stack_of FGz_error <= stack_of FGz_init.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Hypothesis Hlaws : env_laws bsegs addr env frame client.
Hypothesis Hzrd : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis Hzrd_weak : zrd_weak_law zrd.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
(** The credit terms gz_init_stmtA names, and deflateInit2_'s charge. *)
Variables (phi : DS -> Z) (PHI0 CRD : Z).
Hypothesis HPHI0 : 0 <= PHI0.
(** gz_init takes no fake frame; its credits and live chunks are its two mallocs', deflateInit2_'s (five blocks) and
    gz_error's. *)
Hypothesis Hres : (cfk_of CDeflateInit2_ <= fk_of FGz_init)%nat /\ (fk_of FGz_error <= fk_of FGz_init)%nat
                  /\ 0 <= CRD /\ 0 <= cr_of FGz_error
                  /\ 2 * 134217728 + CRD + cr_of FGz_error <= cr_of FGz_init
                  /\ (7 + lv_of FGz_error <= lv_of FGz_init)%nat.
(** The instance laws, as in GzB/PGzlookOkB: [law_A_keep] (the memset), the owned blocks below the stack, and
    16-aligned owned blocks (deflateInit2_'s stream: [GzEnvLaws.law_owned_align]). *)
Hypothesis HlawA : law_A_keep addr env frame cl_live cl_frames RT.
Hypothesis Halign : law_owned_align addr env.
Hypothesis Hheap : law_heap_below addr env.
(** The callees. *)
Hypothesis MALLOCA : malloc_specA gops addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
Hypothesis FREEA : free_specA gops addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
Hypothesis FRESHA : gfresh_specA gops nstep.
Hypothesis MSETA : memset_icontract RT e_asan_memset.
Hypothesis DINITA : dinit2_cspecA gops addr zrd d_tin d_tout dblocks env frame cl_live cl_frames RT nstep cpc_of cstack_of
                      cfk_of phi CRD PHI0.
Hypothesis ERRA : gz_error_stmtA gops pc_of stack_of addr env frame cl_live cl_frames RT nstep fk_of cr_of lv_of.

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzh := (gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation res_w := (GzContracts.res_w bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation envA := (env_A addr env cl_live cl_frames RT).
Local Notation implMA := (implMA bsegs node nstep obsF).

(** gz_init_stmtA's result relation, at the handle [g] in state block [A]. *)
Definition giA_R (g : G) (A : Z) (r : G * Z) (s' : St) (m' : mem) (a0' : word) : Prop :=
  res_w A r s' m' a0' /\ ((snd r = 0 /\ 8 <= g_size (fst r)) \/ (snd r = -1 /\ g_size (fst r) = g_size g))
  /\ g_fd (fst r) = g_fd g /\ g_mode (fst r) = g_mode g
  /\ s_ain (g_strm (fst r)) = s_ain (g_strm g)
  /\ x_pos (g_x (fst r)) = x_pos (g_x g) /\ g_seek (fst r) = g_seek g
  /\ g_skip (fst r) = g_skip g /\ s_src (g_strm (fst r)) = s_src (g_strm g)
  /\ g_direct (fst r) = g_direct g /\ gz_phi phi (fst r) <= PHI0.

Section Paths.
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (lo : Z) (sE : St) (mE : mem) (g : G).
Variable Σ : rts RT.
Local Notation A := (addr (g_self g)).
Hypothesis HenvE : envA Σ c sE mE (owned (Some g)) sp tp lo.
Hypothesis HartE : ART RT Σ mE.
Hypothesis HcallE : call_ok RT Σ mE sp lo.
Hypothesis HceilE : bv_unsigned sp <= rt_ceil RT Σ.
Hypothesis HlenE : lo <= bv_unsigned sp - stack_of FGz_init.
Hypothesis HfkE : (length (rt_frames RT Σ) + fk_of FGz_init <= FRAMES_MAX)%nat.
Hypothesis HcrE : cr_of FGz_init <= rt_credit RT Σ.
Hypothesis HlvE : Z.of_nat (length (rt_live RT Σ)) + Z.of_nat (lv_of FGz_init) <= LIVE_MAX.
Hypothesis HgfE : gzh sE mE A (Some g).
Hypothesis Hs0 : g_size g = 0.
Hypothesis Hmode : g_mode g = GZ_WRITE.
Hypothesis Hain : s_ain (g_strm g) = 0.
Hypothesis Hz0 : s_z (g_strm g) = ZNone.
Hypothesis Hout0 : g_direct g <> 0 -> b_ptr (g_out g) = None.
Hypothesis Hmsgok : msg_ok g.
Hypothesis HA16 : A mod 16 = 0.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.

Lemma giA_A8 : A mod 8 = 0.
Proof using HA16. clear - HA16. Z.div_mod_to_equations. lia. Qed.

(** gz_init's contract's post at this call. *)
Definition giA_Q (r : G * Z) (s' : St) (cf' : config) : Prop :=
  exists Σ' : rts RT,
    ASTA RT Σ' (fun _ => True)
      (fun ms' => gz_post bsegs (envA Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    c sE mE lo [] [] (fun r => owned (Some (fst r))) (giA_R g A) r s' ms'
                  /\ rt_after_f RT Σ' (bv_unsigned sp) lo mE (ms_mem ms')) cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr_of FGz_init <= rt_credit RT Σ'
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv_of FGz_init)%nat
    /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned (Some g)) (owned (Some (fst r))).

Lemma giA_facts : 0 < A /\ A + 248 < 2 ^ 47 /\ 0x7fff7f800000 <= lo /\ lo <= bv_unsigned sp - 96
                  /\ bv_unsigned sp + 16 <= USTACK_TOP /\ bv_unsigned sp mod 16 = 0
                  /\ rt_sp0 RT Σ - STACK_WIN <= lo /\ lo + RT_STACK <= bv_unsigned sp - 96.
Proof using HAlo HgfE HfkE HlenE HcallE HartE mE sE Hres CRD lv_of cr_of fk_of AF iblocks dblocks i_tout i_tin d_tout d_tin zri zrd Hstk cfk_of cstack_of stack_of St.
  pose proof HgfE as [_ Hok]. destruct (Hok g eq_refl) as (_ & HA0 & _). pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  pose proof HcallE as (_ & LOW & _ & USPH & USP16).
  pose proof (af_sp0_win RT AF Σ mE HartE) as SPW. pose proof (af_sp0_range RT AF Σ mE HartE) as SP0R.
  pose proof Hstk as (S1 & _ & _ & _).
  split; [exact HA0|]. split; [ul|]. split; [ul|]. split; [ul|]. split; [exact USPH|]. split; [exact USP16|].
  split; [exact LOW| lia].
Qed.

(* ------------------------------------------------------------------------- *)
(* what the handle is at the entry                                           *)
(* ------------------------------------------------------------------------- *)

Section Z.
Variables (nxt inp outp start skip ni no ti to how eof past rst ao : Z) (pad0 pad1 p1 p2 jz : list byte).
Local Notation hd nxt' size inp' outp' :=
  (gz_head (x_have (g_x g)) nxt' (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) size (g_want g) inp' outp'
           (g_direct g) how start eof past (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g)
           (pad0_14 g pad0) pad1).
Hypothesis Hhead : rw_cells bsegs mE A (hd nxt 0 inp outp).
Hypothesis Hzs : rw_cells bsegs mE (A + 136) (zs_head ni 0 ti no ao to p1 p2).
Hypothesis Hfields : gz_fields addr g inp outp nxt start skip ni no how eof past rst ao.
Hypothesis Hpath : u8arr bsegs mE (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0])).
Hypothesis Hmsg : forall p bs, g_msg g = Some (p, bs) -> u8arr bsegs mE (addr p) (gz_bytes (bs ++ [0])).
Hypothesis Hzz : rw_cells bsegs mE (A + 184) [CB 64 jz].
Hypothesis Hdisj : ivs_disjoint (gz_fp addr dblocks iblocks g).
Hypothesis Hrng : Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g).

Lemma giA_zparts : 0 < g_want g < 2 ^ 30 /\ g_want g <= 32256 /\ gz_ok g.
Proof using HgfE HfkE Σ mE sE Hres CRD lv_of cr_of fk_of RT iblocks dblocks i_tout i_tin d_tout d_tin zri zrd addr cfk_of St.
  pose proof HgfE as [_ Hok]. destruct (Hok g eq_refl) as [Hgok _].
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & Hw & _).
  split; [lia|]. split; [lia| exact Hgok].
Qed.

(** At size 0 the handle owns at most three blocks (its state, the path, the message). *)
Lemma giA_owned_len : (length (owned (Some g)) <= 3)%nat.
Proof using Hmsg Hz0 Hs0 HfkE Σ mE Hres CRD lv_of cr_of fk_of RT addr cfk_of.
  unfold GzContracts.owned, gz_allocs, gz_owned, z_allocs. rewrite Hs0, Hz0.
  destruct (g_msg g) as [[p bs]|]; cbn; lia.
Qed.

(** What the handle owns besides its block lies below the stack and outside the block. *)
Lemma giA_owned_out : Forall (fun iv => snd iv <= lo /\ (A + GZ_STATE_SIZE <= fst iv \/ snd iv <= A))
                             (fp_of addr (gz_owned dblocks iblocks g)).
Proof using Hdisj HfkE HenvE Σ mE sE c tp sp Hheap Hres CRD lv_of cr_of fk_of RT cl_frames cl_live env cfk_of Cl St.
  pose proof Hdisj as H. change (gz_fp addr dblocks iblocks g)
    with ((A, A + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g)) in H.
  cbn [ivs_disjoint fst snd] in H. destruct H as [H _].
  pose proof HenvE as (HenvE0 & _).
  pose proof (Hheap _ _ _ _ _ _ _ HenvE0) as Hb.
  change (Forall (fun iv => snd iv <= lo) ((A, A + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))) in Hb.
  inversion Hb as [|? ? _ Hb']; subst. rewrite Forall_forall in H, Hb' |- *. intros iv Hiv.
  pose proof (H iv Hiv). pose proof (Hb' iv Hiv). cbv beta in *. lia.
Qed.

(** The path and the message, unchanged (GzB/PGzlookOkB's [glA_pm]). *)
Definition giA_pm (m : mem) : Prop :=
  u8arr bsegs m (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0]))
  /\ (forall p bs, g_msg g = Some (p, bs) -> u8arr bsegs m (addr p) (gz_bytes (bs ++ [0]))).

Lemma giA_pm_gen : forall (P : mem -> mem -> Z -> Z -> Prop) m m',
  (forall p n bs, In (addr p, addr p + n) (fp_of addr (gz_owned dblocks iblocks g)) -> n = Z.of_nat (length bs) ->
     P m m' (addr p) n -> u8arr bsegs m (addr p) bs -> u8arr bsegs m' (addr p) bs) ->
  (forall iv, In iv (fp_of addr (gz_owned dblocks iblocks g)) -> P m m' (fst iv) (snd iv - fst iv)) ->
  giA_pm m -> giA_pm m'.
Proof using HfkE Σ Hres CRD lv_of cr_of fk_of RT cfk_of.
  intros P m m' T HP [Hp Hm]. split.
  - apply (T (fst (g_path g)) (zlen (snd (g_path g)) + 1)).
    + apply (in_fp addr _ (fst (g_path g), zlen (snd (g_path g)) + 1)). apply in_owned_path.
    + unfold gz_bytes. rewrite length_map, length_app. cbn [length]. unfold zlen. lia.
    + pose proof (HP _ (in_fp addr _ (fst (g_path g), zlen (snd (g_path g)) + 1) (in_owned_path dblocks iblocks g))) as H.
      cbn [fst snd] in H. replace (addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1) - addr (fst (g_path g)))
        with (zlen (snd (g_path g)) + 1) in H by lia. exact H.
    + exact Hp.
  - intros p bs E. apply (T p (zlen bs + 1)).
    + apply (in_fp addr _ (p, zlen bs + 1)). apply (in_owned_msg dblocks iblocks g p bs E).
    + unfold gz_bytes. rewrite length_map, length_app. cbn [length]. unfold zlen. lia.
    + pose proof (HP _ (in_fp addr _ (p, zlen bs + 1) (in_owned_msg dblocks iblocks g p bs E))) as H.
      cbn [fst snd] in H. replace (addr p + (zlen bs + 1) - addr p) with (zlen bs + 1) in H by lia. exact H.
    + exact (Hm p bs E).
Qed.

Lemma giA_pm_munch : forall m m' W, giA_pm m -> munch W m m' -> wmono bsegs m m' ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (gz_owned dblocks iblocks g)) -> giA_pm m'.
Proof using HfkE Σ Hres CRD lv_of cr_of fk_of RT cfk_of.
  intros m m' W H MU WM HW. rewrite Forall_forall in HW.
  apply (giA_pm_gen (fun _ _ a n => disjoint_from W a n) m m'); [| exact HW| exact H].
  intros p n bs _ En D Hu. apply (gk_u8_munch W m m' (addr p) bs Hu MU WM). rewrite <- En. exact D.
Qed.

Lemma giA_pm_keeps : forall m m' K, giA_pm m -> keeps bsegs K m m' ->
  (forall iv, In iv (fp_of addr (gz_owned dblocks iblocks g)) -> In iv K) -> giA_pm m'.
Proof using HfkE Σ Hres CRD lv_of cr_of fk_of RT cfk_of.
  intros m m' K H HK HKi.
  apply (giA_pm_gen (fun _ _ a n => In (a, a + n) K) m m'); [| | exact H].
  - intros p n bs _ En Hin Hu. exact (u8arr_keeps K m m' (addr p) n bs HK Hin ltac:(lia) Hu).
  - intros [x y] Hiv. cbn [fst snd]. replace (x + (y - x)) with y by lia. exact (HKi _ Hiv).
Qed.

Lemma giA_pm_pres : forall (live : list (Z * Z)) (frames : list (Z * nat)) sp' d n m m', giA_pm m ->
  rt_pres_ex live frames sp' d n m m' ->
  (forall iv, In iv (fp_of addr (gz_owned dblocks iblocks g)) ->
     forall x, fst iv <= x < snd iv -> aclient live frames sp' x /\ ~ (d <= x < d + n)) ->
  giA_pm m'.
Proof using HfkE Σ Hres CRD lv_of cr_of fk_of RT cfk_of.
  intros live frames sp' d n m m' H HP HX.
  apply (giA_pm_gen (fun _ _ a k => forall x, a <= x < a + k -> aclient live frames sp' x /\ ~ (d <= x < d + n)) m m');
    [| | exact H].
  - intros p k bs _ Ek HXk Hu. apply (gk_pres_u8 live frames sp' d n m m' (addr p) bs HP); [| exact Hu].
    intros x Hx. apply HXk. lia.
  - intros [x y] Hiv z Hz. cbn [fst snd] in Hz. apply (HX _ Hiv). cbn [fst snd]. lia.
Qed.

(** The allocations along the way: the entry's, then [in], then [out]. *)
Definition giO1 (pi : ptr) : list (ptr * Z) := (pi, g_want g * 2) :: owned (Some g).
Definition giO2 (pi po : ptr) : list (ptr * Z) := (po, g_want g) :: giO1 pi.

Lemma giA_in_O1 : forall pi iv, In iv (fp_of addr (owned (Some g))) -> In iv (fp_of addr (giO1 pi)).
Proof using. intros pi iv H. unfold giO1, fp_of in *. cbn [map In]. right. exact H. Qed.
Lemma giA_in_O2 : forall pi po iv, In iv (fp_of addr (owned (Some g))) -> In iv (fp_of addr (giO2 pi po)).
Proof using. intros pi po iv H. unfold giO2. unfold fp_of at 1. cbn [map In]. right. apply giA_in_O1. exact H. Qed.
(** Before deflateInit2_ the handle owns its state block, the path and at most a message. *)
Lemma giA_len_O2 : forall pi po, (length (giO2 pi po) <= 5)%nat.
Proof using Hmsg Hz0 Hs0 HfkE Σ mE Hres CRD lv_of cr_of fk_of RT addr cfk_of.
  intros pi po. unfold giO2, giO1, GzContracts.owned, gz_allocs, gz_owned, z_allocs. rewrite Hs0, Hz0.
  destruct (g_msg g) as [[? ?]|]; cbn; lia.
Qed.
Lemma giA_self_owned : In (A, A + GZ_STATE_SIZE) (fp_of addr (owned (Some g))).
Proof using. exact (in_gzfp_self addr dblocks iblocks g). Qed.
Lemma giA_gzo_owned : forall iv, In iv (fp_of addr (gz_owned dblocks iblocks g)) -> In iv (fp_of addr (owned (Some g))).
Proof using. intros iv H. exact (in_gzfp_owned addr dblocks iblocks g iv H). Qed.

(** The handle a direct write returns. *)
Definition giA_gd (pi : ptr) (bsi : list byte) : G :=
  set_size (g_want g) (set_in {| b_ptr := Some pi; b_data := map bv_unsigned bsi |} g).

Lemma giA_perm_d : forall pi bsi, Z.of_nat (length bsi) = g_want g * 2 -> g_direct g <> 0 ->
  Permutation (giO1 pi) (owned (Some (giA_gd pi bsi))).
Proof using Hout0 Hs0 HgfE HfkE Σ mE sE Hres CRD lv_of cr_of fk_of RT i_tout i_tin d_tout d_tin zri zrd addr cfk_of St.
  intros pi bsi Hl Hd. pose proof giA_zparts as (Hw & _).
  unfold giO1, giA_gd, GzContracts.owned, gz_allocs.
  rewrite (gz_owned_in dblocks iblocks g pi (map bv_unsigned bsi) (g_want g) Hs0 (Hout0 Hd) ltac:(lia)).
  assert (E : zlen (map bv_unsigned bsi) = g_want g * 2) by (unfold zlen; rewrite length_map; lia). rewrite E.
  cbn [set_size set_in g_self]. apply perm_swap.
Qed.

(** A direct write: from malloc's return with [in], the head stores and the return. *)
Lemma giA_direct : forall (pb : list byte) (Σ1 : rts RT) (PMb : Model -> Prop) (mob : Model) (pi : ptr) (bsi : list byte) (s : St)
    (m : mem) (F : bvmap 5 word) (fc : bv 32) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (cf : config),
  fdfs_only PMb -> mat_stable PMb -> Z.of_nat (length bsi) = g_want g * 2 ->
  ASTA RT Σ1 (pin PMb mob) (eq (MS (mkR (wz GZI_M1) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz A) (wz (A + 44))
                                      (wz (addr pi)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (wz SHB)
                                      (wz ((A + 44) ≫ 3 + SHB)) s8 s9 s10 s11 t3 t4 t5 t6)
                                   F (wz GZI_M1) fc None m (seg_rom bsegs))) cf ->
  rw_cells bsegs m (bv_unsigned sp + -96) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  envA Σ1 c s m (giO1 pi) (wz (bv_unsigned sp + -96)) tp lo -> ART RT Σ1 m ->
  frame c sE s mE m sp [] ->
  rw_cells bsegs m A (hd nxt 0 inp outp) -> rw_cells bsegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) ->
  rw_cells bsegs m (A + 184) [CB 64 jz] ->
  giA_pm m -> u8arr bsegs m (addr pi) bsi ->
  ivs_disjoint (fp_of addr (giO1 pi)) -> Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr (giO1 pi)) ->
  frm0 fc ->
  rt_frames RT Σ1 = rt_frames RT Σ -> rt_sp0 RT Σ1 = rt_sp0 RT Σ -> rt_vsh RT Σ1 = rt_vsh RT Σ ->
  rt_credit RT Σ - cr_of FGz_init <= rt_credit RT Σ1 ->
  (length (rt_live RT Σ1) <= length (rt_live RT Σ) + lv_of FGz_init)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ1) (owned (Some g)) (giO1 pi) ->
  g_direct g <> 0 ->
  implMA (mret (giA_gd pi bsi, 0)) s giA_Q cf.
Proof using Hrng Hdisj Hfields HAlo HA16 Hmsgok Hout0 Hz0 Hain Hmode Hs0 HgfE HfkE HlenE HcallE HartE HenvE Hheap Hres HPHI0 CRD fk_of AF Hlaws client Hstk cfk_of cstack_of stack_of.
  intros pb Σ1 PMb mob pi bsi s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 cf Hfd Hms Hli HA FR Henv HART Hfr GH ZS ZQ
         PM Bi Hd Hr Hfc FRS1 SP1 VS1 CR1 LV1 LK1 Hdir.
  pose proof giA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof giA_zparts as (Hwant & Hw32 & Hgok).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof HenvE as (HenvE0 & HtpE & HliveE & HclE & HcfE & HbdE).
  pose proof HgfE as [_ HokE]. destruct (HokE g eq_refl) as (_ & HA0' & HA63).
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (ESP1 : bv_unsigned (wz (usp + -96)) = usp + -96) by (apply unsigned_lit; ul).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof giA_owned_out as Hout. pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  pose proof Hr as Hr'. unfold giO1 in Hr'. unfold fp_of in Hr'. cbn [map] in Hr'.
  inversion Hr' as [|? ? Hpi_r _]; subst. cbn [fst snd] in Hpi_r.
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as HHB. unfold giO1, fp_of in HHB. cbn [map] in HHB.
  inversion HHB as [|? ? Hpi_lo _]; subst. cbn [fst snd] in Hpi_lo.
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & Hdr & _). unfold in_int in Hdr.
  assert (Dpi : addr pi + g_want g * 2 <= A \/ A + GZ_STATE_SIZE <= addr pi).
  { pose proof Hd as Hd'. unfold giO1 in Hd'. unfold fp_of in Hd'. cbn [map ivs_disjoint fst snd] in Hd'.
    destruct Hd' as [Hd1 _]. rewrite Forall_forall in Hd1. pose proof (Hd1 _ giA_self_owned) as H.
    cbv beta in H. cbn [fst snd] in H. lia. }
  assert (INA : In (A, 248) (rt_live RT Σ1)).
  { rewrite Forall_forall in Hlive. apply (Hlive (g_self g, GZ_STATE_SIZE)). unfold giO1. right. left. reflexivity. }
  (* in = it; size = want; return 0 *)
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ1 PMb mob _ _ cf Hms HA).
  { intros ms <-. eapply (gi_w2d RT AF);
      first [ exact HA0 | exact giA_A8 | exact HAh | exact HART | rewrite SP1; exact LOW | exact INA | exact FR | exact STK
            | exact USPH | exact LOS | exact HAlo' | exact GH | exact ZS | exact MI | exact Hdir | lia | ul ]. }
  intros c1 HA1. exists Σ1.
  destruct (asta_unpin RT Σ1 PMb mob _ c1 HA1) as [HA1' _].
  pose proof (giA_perm_d pi bsi Hli Hdir) as P1.
  split; [| split; [exact FRS1| split; [lia| split; [exact SP1| split; [exact VS1| split; [lia|]]]]]].
  2: { exact (live_keep_perm_r _ _ _ _ _ _ P1 LK1). }
  apply (asta_mono RT Σ1 (fun _ => True) _ _ c1 (asta_true RT Σ1 PMb _ c1 HA1')).
  intros ms (m' & u0 & u1 & u2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & u3 & u4 & u5 & u6 & -> & STK' & GH' & ZS' & MU' & WM'
             & MI').
  destruct (stk_split bsegs m' lo (usp + -96) usp STK' ltac:(lia)) as [_ STKf].
  assert (MUo : munch ((lo, bv_unsigned (wz (usp + -96))) :: fp_of addr (giO1 pi)) m m').
  { eapply munch_weaken; [|exact MU']. intros xq Hxq. destruct Hxq as [_ Hxq].
    pose proof (outside_in _ _ _ _ Hxq (giA_in_O1 pi _ giA_self_owned)) as Hn. unfold GZ_STATE_SIZE in Hn.
    cbn [outside]. split; [lia| exact I]. }
  destruct (Lown c s m m' (giO1 pi) _ tp lo Henv0 MUo WM' MI') as [Henv1a Hfr1].
  pose proof (Lpop c s m' (giO1 pi) sp (wz (usp + -96)) tp lo sE mE (owned (Some g)) Henv1a HenvE0
                ltac:(rewrite ESP1; lia) ltac:(rewrite ESP1; exact STKf)) as Henv2.
  pose proof (Lmono c s s m m' sp (wz (usp + -96)) [] [] Hfr1 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr1.
  assert (ART' : ART RT Σ1 m').
  { apply (ART_of_munch RT AF Σ1 m m' _ lo HART ltac:(rewrite SP1; exact LOW) MU' WM').
    apply wclient_cons; [| apply wclient_nil]. intros y0 Hy0. right; right; left. exists A, 248.
    split; [exact INA| lia]. }
  assert (ZQ' : rw_cells bsegs m' (A + 184) [CB 64 jz]).
  { eapply rw_cells_transport; [exact ZQ| exact MU'| exact WM'|]. cbn [disjoint_from cells_size csize].
    split; [lia| exact I]. }
  assert (PM' : giA_pm m').
  { apply (giA_pm_munch m m' _ PM MU' WM'). eapply Forall_impl; [|exact Hout].
    intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from]. unfold GZ_STATE_SIZE in Hxy. split; [lia| exact I]. }
  assert (Bi' : u8arr bsegs m' (addr pi) bsi).
  { apply (gk_u8_munch _ m m' _ bsi Bi MU' WM'). cbn [disjoint_from]. unfold GZ_STATE_SIZE in Dpi.
    rewrite Hli. split; [lia| exact I]. }
  (* the handle's relation *)
  assert (Hsep : Forall (fun iv => addr pi + g_want g * 2 <= fst iv \/ snd iv <= addr pi) (gz_fp addr dblocks iblocks g)).
  { pose proof Hd as Hd'. unfold giO1 in Hd'. unfold fp_of in Hd'. cbn [map ivs_disjoint fst snd] in Hd'.
    destruct Hd' as [Hd1 _]. exact Hd1. }
  assert (Hf0 : gz_fields addr g inp outp nxt start skip 0 no how eof past rst ao).
  { unfold gz_fields in Hfields |- *.
    destruct Hfields as (f1 & f2 & f3 & f4 & f5 & f6 & f7 & f8 & f9).
    refine (conj f1 (conj f2 (conj f3 (conj f4 (conj f5 (conj f6 (conj _ (conj f8 _)))))))).
    - intros Hq; exfalso; apply Hq; exact Hain.
    - intros Hw. split; [intros Hq; exfalso; exact (Hq Hs0)| exact (proj2 (f9 Hw))]. }
  destruct (init_direct_rel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' g pi bsi nxt inp outp start skip 0 no
              ti to how eof past rst ao pad0 pad1 p1 p2 Hf0 Hdisj Hrng Hgok Hs0 Hain Hz0 Hmode (Hout0 Hdir) Hdir Hli
              ltac:(lia) ltac:(lia) Hsep GH' ltac:(rewrite Hain; exact ZS')
              ltac:(exists jz; replace (A + GZ_OFF_STRM + ZSTREAM_PUB) with (A + 184) by (unfold GZ_OFF_STRM, ZSTREAM_PUB; lia);
                    exact ZQ') Bi' (proj1 PM')
              (proj2 PM') eq_refl) as [Hrel' Hok'].
  split.
  - unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
    split.
    { split; [exact (Lperm _ _ _ _ _ _ _ _ P1 Henv2)|]. split; [exact Htp|].
      split; [exact (gk_forall_perm _ _ _ P1 Hlive)|]. split; [exact Hcl|]. split; [exact Hcf|].
      rewrite <- (Permutation_length P1). exact Hbd. }
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr1)|]. split; [apply keeps_nil|].
    unfold giA_R. cbn [fst snd].
    split.
    { split; [split; [rewrite gzw_wz; reflexivity|]|].
      - split; [split; [reflexivity| exact Hrel']|]. intros g0 E. injection E as <-.
        split; [exact Hok'| split; [exact HA0'| exact HA63]].
      - unfold giA_gd, fresh_ok, msg_ok, out_ok, comp_live. cbn [set_size set_in g_size g_direct g_out g_strm g_err g_msg].
        split; [split; [intros E; exfalso; cbn in E; lia| intros _; split; [exact (Hout0 Hdir)| exact Hz0]]|].
        split; [exact Hmsgok| intros (_ & _ & E); exfalso; exact (Hdir E)]. }
    unfold giA_gd. cbn [set_size set_in g_size g_fd g_mode g_strm g_x g_seek g_skip g_direct].
    split; [left; split; [reflexivity| pose proof Hgok as (_ & _ & _ & _ & _ & _ & Hw8 & _); lia]|].
    do 8 (split; [reflexivity|]). unfold gz_phi. cbn [set_size set_in g_strm]. rewrite Hz0. exact HPHI0.
  - cbn [ms_mem]. split; [exact ART'| split; [exact MI'| exact STK']].
Qed.

(** The handle with both buffers set (size still 0): what gz_error sees on deflateInit2_'s failure. *)
Definition giA_g2 (pi po : ptr) (bsi bso : list byte) : G :=
  set_out {| b_ptr := Some po; b_data := map bv_unsigned bso |}
          (set_in {| b_ptr := Some pi; b_data := map bv_unsigned bsi |} g).

Lemma giA_perm_ok : forall (pi po : ptr) (bsi bso : list byte) (d : DS),
  Z.of_nat (length bsi) = g_want g * 2 -> Z.of_nat (length bso) = g_want g ->
  Permutation (giO2 pi po ++ dblocks d)
              (owned (Some (init_ok_handle g pi (map bv_unsigned bsi) po (map bv_unsigned bso) d))).
Proof using Hz0 Hs0 HgfE HfkE Σ mE sE Hres CRD lv_of cr_of fk_of RT i_tout i_tin d_tout d_tin zri zrd addr cfk_of St.
  intros pi po bsi bso d Hli Hlo. pose proof giA_zparts as (Hw & _).
  assert (E1 : zlen (map bv_unsigned bsi) = g_want g * 2) by (unfold zlen; rewrite length_map; lia).
  assert (E2 : zlen (map bv_unsigned bso) = g_want g) by (unfold zlen; rewrite length_map; lia).
  unfold giO2, giO1. rewrite (owned_size0 dblocks iblocks g Hs0 Hz0).
  change (owned (Some (init_ok_handle g pi (map bv_unsigned bsi) po (map bv_unsigned bso) d)))
    with (gz_allocs dblocks iblocks (init_ok_handle g pi (map bv_unsigned bsi) po (map bv_unsigned bso) d)).
  unfold gz_allocs. rewrite (gz_owned_ok dblocks iblocks g pi _ po _ d ltac:(lia)). rewrite E1, E2.
  cbn [app init_ok_handle set_xnext set_nout set_aout set_size set_z set_out set_in set_x set_strm g_self].
  eapply perm_trans; [apply perm_swap|]. eapply perm_trans; [apply perm_skip; apply perm_swap|]. apply perm_swap.
Qed.

(** deflateInit2_ returned Z_OK: the head and stream stores, the return. *)
Lemma giA_okfin : forall (pb : list byte) (Σ3 : rts RT) (PMb : Model -> Prop) (mob : Model) (pi po : ptr) (bsi bso : list byte) (d : DS)
    (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (p1' p2' : list byte) (cf : config),
  fdfs_only PMb -> mat_stable PMb ->
  Z.of_nat (length bsi) = g_want g * 2 -> Z.of_nat (length bso) = g_want g ->
  ASTA RT Σ3 (pin PMb mob) (eq (MS (mkR (wz GZI_DI) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz A) (wz (A + 44))
                                      (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz (A + 64)) (wz (A + 48)) (wz (A + 136))
                                      (wz (A + 56)) (wz SHB) (wz ((A + 44) ≫ 3 + SHB)) (wz ((A + 64) ≫ 3 + SHB))
                                      (wz ((A + 48) ≫ 3 + SHB)) (wz ((A + 56) ≫ 3 + SHB)) s11 t3 t4 t5 t6)
                                   F (wz GZI_DI) fc None m (seg_rom bsegs))) cf ->
  rw_cells bsegs m (bv_unsigned sp + -96) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  envA Σ3 c s m (giO2 pi po ++ dblocks d) (wz (bv_unsigned sp + -96)) tp lo -> ART RT Σ3 m ->
  frame c sE s mE m sp [] ->
  rw_cells bsegs m A (hd nxt 0 (addr pi) (addr po)) ->
  rw_cells bsegs m (A + 136) (zs_head ni 0 0 no ao 0 p1' p2') ->
  zrd true m (A + 136) d -> d_tin d = 0 -> d_tout d = 0 -> phi d <= PHI0 ->
  giA_pm m -> u8arr bsegs m (addr pi) bsi -> u8arr bsegs m (addr po) bso ->
  ivs_disjoint (fp_of addr (giO2 pi po)) -> Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr (giO2 pi po)) ->
  ivs_disjoint (fp_of addr (dblocks d)) -> Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr (dblocks d)) ->
  Forall (fun iv => Forall (fun jv => snd iv <= fst jv \/ snd jv <= fst iv) (fp_of addr (giO2 pi po)))
         (fp_of addr (dblocks d)) ->
  frm0 fc ->
  rt_frames RT Σ3 = rt_frames RT Σ -> rt_sp0 RT Σ3 = rt_sp0 RT Σ -> rt_vsh RT Σ3 = rt_vsh RT Σ ->
  rt_credit RT Σ - cr_of FGz_init <= rt_credit RT Σ3 ->
  (length (rt_live RT Σ3) <= length (rt_live RT Σ) + lv_of FGz_init)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ3) (owned (Some g)) (giO2 pi po ++ dblocks d) ->
  g_direct g = 0 ->
  implMA (mret (init_ok_handle g pi (map bv_unsigned bsi) po (map bv_unsigned bso) d, 0)) s giA_Q cf.
Proof using Hrng Hdisj Hfields outp inp HAlo HA16 Hmsgok Hz0 Hain Hmode Hs0 HgfE HfkE HlenE HcallE HartE HenvE Hheap Hres CRD fk_of AF Hzrd_weak Hzrd Hlaws client Hstk cfk_of cstack_of stack_of.
  intros pb Σ3 PMb mob pi po bsi bso d s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 p1' p2' cf Hfd Hms Hli Hlo HA FR
         Henv HART Hfr GH ZS Hzd Hti Hto Hph PM Bi Bo Hd Hr Hdd Hdr Hdf Hfc FRS3 SP3 VS3 CR3 LV3 LK3 Hdir.
  pose proof giA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof giA_zparts as (Hwant & Hw32 & Hgok).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof HenvE as (HenvE0 & HtpE & HliveE & HclE & HcfE & HbdE).
  pose proof HgfE as [_ HokE]. destruct (HokE g eq_refl) as (_ & HA0' & HA63).
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (ESP1 : bv_unsigned (wz (usp + -96)) = usp + -96) by (apply unsigned_lit; ul).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof giA_owned_out as Hout. pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  pose proof Hr as Hr'. unfold giO2, giO1 in Hr'. unfold fp_of in Hr'. cbn [map] in Hr'.
  inversion Hr' as [|? ? Hpo_r Hr'']; subst. inversion Hr'' as [|? ? Hpi_r _]; subst. cbn [fst snd] in Hpo_r, Hpi_r.
  pose proof Hd as Hd'. unfold giO2, giO1 in Hd'. unfold fp_of in Hd'. cbn [map ivs_disjoint fst snd] in Hd'.
  destruct Hd' as (Hposep & Hpisep & _).
  assert (Dpo : addr po + g_want g <= A \/ A + GZ_STATE_SIZE <= addr po).
  { rewrite Forall_forall in Hposep. pose proof (Hposep _ (giA_in_O1 pi _ giA_self_owned)) as H.
    cbv beta in H. cbn [fst snd] in H. lia. }
  assert (INA : In (A, 248) (rt_live RT Σ3)).
  { rewrite Forall_forall in Hlive. apply (Hlive (g_self g, GZ_STATE_SIZE)).
    apply in_or_app. left. unfold giO2, giO1. right. right. left. reflexivity. }
  assert (HinAO : In (A, A + GZ_STATE_SIZE) (fp_of addr (giO2 pi po ++ dblocks d))).
  { unfold fp_of. rewrite map_app. apply in_or_app. left. exact (giA_in_O2 pi po _ giA_self_owned). }
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ3 PMb mob _ _ cf Hms HA).
  { intros ms <-. eapply (gi_w5s RT AF);
      first [ exact HA0 | exact giA_A8 | exact HAh | exact HART | rewrite SP3; exact LOW | exact INA | exact FR | exact STK
            | exact USPH | exact LOS | exact HAlo' | exact GH | exact ZS | exact MI | exact Hdir | lia | ul ]. }
  intros c1 HA1. exists Σ3.
  destruct (asta_unpin RT Σ3 PMb mob _ c1 HA1) as [HA1' _].
  pose proof (giA_perm_ok pi po bsi bso d Hli Hlo) as P1.
  split; [| split; [exact FRS3| split; [lia| split; [exact SP3| split; [exact VS3| split; [lia|]]]]]].
  2: { exact (live_keep_perm_r _ _ _ _ _ _ P1 LK3). }
  apply (asta_mono RT Σ3 (fun _ => True) _ _ c1 (asta_true RT Σ3 PMb _ c1 HA1')).
  intros ms (m' & u0 & u1 & u2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & u3 & u4 & u5 & u6 & -> & STK' & GH' & ZS' & MU' & WM'
             & MI').
  destruct (stk_split bsegs m' lo (usp + -96) usp STK' ltac:(lia)) as [_ STKf].
  assert (MUo : munch ((lo, bv_unsigned (wz (usp + -96))) :: fp_of addr (giO2 pi po ++ dblocks d)) m m').
  { eapply munch_weaken; [|exact MU']. intros xq Hxq. destruct Hxq as [_ Hxq].
    pose proof (outside_in _ _ _ _ Hxq HinAO) as Hn. unfold GZ_STATE_SIZE in Hn.
    cbn [outside]. split; [lia| exact I]. }
  destruct (Lown c s m m' _ _ tp lo Henv0 MUo WM' MI') as [Henv1a Hfr1].
  pose proof (Lpop c s m' _ sp (wz (usp + -96)) tp lo sE mE (owned (Some g)) Henv1a HenvE0
                ltac:(rewrite ESP1; lia) ltac:(rewrite ESP1; exact STKf)) as Henv2.
  pose proof (Lmono c s s m m' sp (wz (usp + -96)) [] [] Hfr1 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr1.
  assert (ART' : ART RT Σ3 m').
  { apply (ART_of_munch RT AF Σ3 m m' _ lo HART ltac:(rewrite SP3; exact LOW) MU' WM').
    apply wclient_cons; [| apply wclient_nil]. intros y0 Hy0. right; right; left. exists A, 248.
    split; [exact INA| lia]. }
  assert (PM' : giA_pm m').
  { apply (giA_pm_munch m m' _ PM MU' WM'). eapply Forall_impl; [|exact Hout].
    intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from]. unfold GZ_STATE_SIZE in Hxy. split; [lia| exact I]. }
  assert (Bi' : u8arr bsegs m' (addr pi) bsi).
  { apply (gk_u8_munch _ m m' _ bsi Bi MU' WM'). cbn [disjoint_from]. rewrite Forall_forall in Hpisep.
    pose proof (Hpisep _ giA_self_owned) as H. cbv beta in H. cbn [fst snd] in H. unfold GZ_STATE_SIZE in H.
    rewrite Hli. split; [lia| exact I]. }
  assert (Bo' : u8arr bsegs m' (addr po) bso).
  { apply (gk_u8_munch _ m m' _ bso Bo MU' WM'). cbn [disjoint_from]. unfold GZ_STATE_SIZE in Dpo.
    rewrite Hlo. split; [lia| exact I]. }
  (* the stream's state across the stores (they miss its private part and its blocks) *)
  assert (Hzd' : zrd true m' (A + 136) d).
  { apply (Hzrd true m m' (A + 136) d Hzd). apply (disj_all_keeps bsegs _ _ m m' MU' WM').
    unfold disj_all. apply Forall_cons; [cbn [disjoint_from fst snd]; unfold ZSTREAM_PUB, ZSTREAM_SIZE; split; [lia| exact I]|].
    rewrite Forall_forall. intros [x y] Hxy. rewrite Forall_forall in Hdf. pose proof (Hdf _ Hxy) as Hxy'.
    rewrite Forall_forall in Hxy'. pose proof (Hxy' _ (giA_in_O2 pi po _ giA_self_owned)) as H.
    cbv beta in H. cbn [fst snd] in H |- *. cbn [disjoint_from]. unfold GZ_STATE_SIZE in H. split; [lia| exact I]. }
  destruct (init_ok_rel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_weak m' g pi bsi po bso d nxt inp
              outp start skip ni no how eof past rst ao pad0 pad1 p1' p2' Hfields Hdisj Hrng Hgok Hs0 Hain Hz0 Hmode Hdir
              Hli ltac:(lia) ltac:(lia) Hpisep Hlo ltac:(lia) ltac:(lia) Hposep Hdd Hdr Hdf Hti Hto GH'
              ltac:(rewrite Hain; exact ZS') Hzd' Bi' Bo' (proj1 PM') (proj2 PM')) as [Hrel' Hok'].
  split.
  - unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
    split.
    { split; [exact (Lperm _ _ _ _ _ _ _ _ P1 Henv2)|]. split; [exact Htp|].
      split; [exact (gk_forall_perm _ _ _ P1 Hlive)|]. split; [exact Hcl|]. split; [exact Hcf|].
      rewrite <- (Permutation_length P1). exact Hbd. }
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr1)|]. split; [apply keeps_nil|].
    unfold giA_R. cbn [fst snd].
    split.
    { split; [split; [rewrite gzw_wz; reflexivity|]|].
      - split; [split; [reflexivity| exact Hrel']|]. intros g0 E. injection E as <-.
        split; [exact Hok'| split; [exact HA0'| exact HA63]].
      - unfold init_ok_handle, fresh_ok, msg_ok, out_ok, comp_live.
        cbn [set_xnext set_nout set_aout set_size set_z set_out set_in set_x set_strm g_size g_direct g_out g_strm g_err
             g_msg g_x x_next s_nout s_aout s_ain s_z b_ptr].
        split; [split; [intros E; exfalso; cbn in E; lia| intros E; exfalso; exact (E Hdir)]|].
        split; [exact Hmsgok| intros _; cbn; lia]. }
    unfold init_ok_handle.
    cbn [set_xnext set_nout set_aout set_size set_z set_out set_in set_x set_strm g_size g_fd g_mode g_strm g_x g_seek
         g_skip g_direct s_ain x_pos s_src].
    split; [left; split; [reflexivity| pose proof Hgok as (_ & _ & _ & _ & _ & _ & Hw8 & _); lia]|].
    do 8 (split; [reflexivity|]). unfold gz_phi. cbn. exact Hph.
  - cbn [ms_mem]. split; [exact ART'| split; [exact MI'| exact STK']].
Qed.

(** The path block, the only other block gz_error's [Orest] holds here. *)
Local Notation giP := (fst (g_path g), zlen (snd (g_path g)) + 1).

Lemma giA_sbb : forall pi po bsi bso, same_but_bufs (giA_g2 pi po bsi bso) g.
Proof using. intros pi po bsi bso. repeat split. Qed.

(** gz_error returned: return -1. *)
Lemma giA_errfin : forall (pb : list byte) (Σ5 : rts RT) (PMb : Model -> Prop) (mob : Model) (pi po : ptr) (bsi bso : list byte) (g' : G)
    (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 t3 t4 t5 t6 : word) (jz' : list byte)
    (cf : config),
  fdfs_only PMb -> mat_stable PMb ->
  ASTA RT Σ5 (pin PMb mob) (eq (MS (mkR (wz GZI_GE) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5
                                      a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 s11 t3 t4 t5 t6)
                                   F (wz GZI_GE) fc None m (seg_rom bsegs))) cf ->
  rw_cells bsegs m (bv_unsigned sp + -96) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  envA Σ5 c s m ((g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ [giP]) (wz (bv_unsigned sp + -96)) tp lo ->
  ART RT Σ5 m -> frame c sE s mE m sp [] ->
  err_result (giA_g2 pi po bsi bso) Z_MEM_ERROR g' -> msg_ok g' ->
  rw_cells bsegs m A (head_cells addr g' nxt (addr pi) (addr po) start skip how eof past rst pad0 pad1) ->
  (forall p bs, g_msg g' = Some (p, bs) ->
     u8arr bsegs m (addr p) (gz_bytes (bs ++ [0])) /\ 0 < addr p /\ addr p + zlen bs + 1 < 2 ^ 63
     /\ Forall (fun iv => addr p + zlen bs + 1 <= fst iv \/ snd iv <= addr p) ((A, A + GZ_STATE_SIZE) :: fp_of addr [giP])) ->
  rw_cells bsegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) -> rw_cells bsegs m (A + 184) [CB 64 jz'] ->
  u8arr bsegs m (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0])) ->
  frm0 fc ->
  rt_frames RT Σ5 = rt_frames RT Σ -> rt_sp0 RT Σ5 = rt_sp0 RT Σ -> rt_vsh RT Σ5 = rt_vsh RT Σ ->
  rt_credit RT Σ - cr_of FGz_init <= rt_credit RT Σ5 ->
  (length (rt_live RT Σ5) <= length (rt_live RT Σ) + lv_of FGz_init)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ5) (owned (Some g)) ((g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ [giP]) ->
  g_direct g = 0 ->
  implMA (mret (g', -1)) s giA_Q cf.
Proof using Hrng Hdisj Hfields outp inp HAlo Hz0 Hain Hmode Hs0 HgfE HfkE HlenE HcallE HartE HenvE Hres HPHI0 CRD fk_of AF Hlaws client Hstk cfk_of cstack_of stack_of.
  intros pb Σ5 PMb mob pi po bsi bso g' s m F fc t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 t3 t4
         t5 t6 jz' cf Hfd Hms HA FR Henv HART Hfr Her Hmok GH Hmsg' ZS ZQ Hp Hfc FRS5 SP5 VS5 CR5 LV5 LK5 Hdir.
  pose proof giA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof giA_zparts as (Hwant & Hw32 & Hgok).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof HenvE as (HenvE0 & HtpE & HliveE & HclE & HcfE & HbdE).
  pose proof HgfE as [_ HokE]. destruct (HokE g eq_refl) as (_ & HA0' & HA63).
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (ESP1 : bv_unsigned (wz (usp + -96)) = usp + -96) by (apply unsigned_lit; ul).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof Her as Her0. destruct Her0 as (h' & e' & mg' & Eg' & He' & Hh').
  assert (Hg' : g_size g' = 0 /\ s_z (g_strm g') = ZNone /\ g_path g' = g_path g /\ g_self g' = g_self g).
  { rewrite Eg'. unfold giA_g2. cbn. repeat split; assumption. }
  destruct Hg' as (Hs0' & Hz0' & Epath' & Eself').
  assert (P1 : Permutation ((g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ [giP]) (owned (Some g'))).
  { rewrite (owned_size0 dblocks iblocks g' Hs0' Hz0'). rewrite Epath'. apply perm_skip.
    apply Permutation_sym. apply Permutation_cons_append. }
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ5 PMb mob _ _ cf Hms HA).
  { intros ms <-. eapply gi_w8f.
    all: first [exact (addr (g_self g)) | exact FR | exact STK | exact MI | exact LOS | exact USPH | lia | ul]. }
  intros c1 HA1. exists Σ5.
  destruct (asta_unpin RT Σ5 PMb mob _ c1 HA1) as [HA1' _].
  split; [| split; [exact FRS5| split; [lia| split; [exact SP5| split; [exact VS5| split; [lia|]]]]]].
  2: { exact (live_keep_perm_r _ _ _ _ _ _ P1 LK5). }
  apply (asta_mono RT Σ5 (fun _ => True) _ _ c1 (asta_true RT Σ5 PMb _ c1 HA1')).
  intros ms (u0 & u1 & u2 & u3 & u4 & u5 & u6 & -> & STK').
  destruct (stk_split bsegs m lo (usp + -96) usp STK' ltac:(lia)) as [_ STKf].
  pose proof (Lpop c s m _ sp (wz (usp + -96)) tp lo sE mE (owned (Some g)) Henv0 HenvE0
                ltac:(rewrite ESP1; lia) ltac:(rewrite ESP1; exact STKf)) as Henv2.
  destruct (init_fail_rel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m g (giA_g2 pi po bsi bso) g' Z_MEM_ERROR
              nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 (addr pi) (addr po)
              ltac:(rewrite Hain; exact ZS)
              ltac:(exists jz'; replace (A + GZ_OFF_STRM + ZSTREAM_PUB) with (A + 184) by (unfold GZ_OFF_STRM, ZSTREAM_PUB; lia);
                    exact ZQ)
              Hp Hfields Hdisj Hrng Hgok Hs0 Hain Hz0 Hmode (giA_sbb pi po bsi bso) Her
              ltac:(unfold in_int, Z_MEM_ERROR; lia) GH Hmsg') as [Hrel' Hok'].
  split.
  - unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
    split.
    { split; [exact (Lperm _ _ _ _ _ _ _ _ P1 Henv2)|]. split; [exact Htp|].
      split; [exact (gk_forall_perm _ _ _ P1 Hlive)|]. split; [exact Hcl|]. split; [exact Hcf|].
      rewrite <- (Permutation_length P1). exact Hbd. }
    split; [exact Hfr|]. split; [apply keeps_nil|].
    unfold giA_R. cbn [fst snd].
    split.
    { split; [split; [rewrite gzw_wz; reflexivity|]|].
      - split; [split; [rewrite Eself'; reflexivity| exact Hrel']|]. intros g0 E. injection E as <-.
        split; [exact Hok'| split; [exact HA0'| exact HA63]].
      - split; [| split; [exact Hmok|]].
        + unfold fresh_ok. rewrite Eg'. unfold giA_g2. cbn.
          split; [intros _; split; [exact Hain| exact Hz0]| intros E; exfalso; exact (E Hdir)].
        + unfold out_ok, comp_live. rewrite Eg'. unfold giA_g2. cbn. intros (E & _). exfalso. exact (E Hs0). }
    rewrite Eg'. unfold giA_g2. cbn.
    split; [right; split; reflexivity|].
    do 8 (split; [reflexivity|]). unfold gz_phi. cbn. rewrite Hz0. exact HPHI0.
  - cbn [ms_mem]. split; [exact HART| split; [exact MI| exact STK']].
Qed.

(** The message block's address (GzBS/GzLeafB's [msg_addr_pos]). *)
Lemma giA_msg_pos : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63.
Proof using Hrng HfkE Σ Hres CRD lv_of cr_of fk_of RT iblocks dblocks cfk_of.
  intros p bs E. pose proof Hrng as H. rewrite Forall_forall in H.
  assert (Hin : In (addr p, addr p + (zlen bs + 1)) (gz_fp addr dblocks iblocks g)).
  { unfold gz_fp, gz_allocs. cbn [fp_of map]. right.
    exact (in_fp addr (gz_owned dblocks iblocks g) (p, zlen bs + 1) (in_owned_msg dblocks iblocks g p bs E)). }
  specialize (H _ Hin). cbn in H. assert (0 <= zlen bs) by (unfold zlen; lia). lia.
Qed.

(** The path block lies apart from the state block. *)
Lemma giA_path_sep : Forall (fun iv => A + GZ_STATE_SIZE <= fst iv \/ snd iv <= A) (fp_of addr [giP]).
Proof using Hdisj HfkE HenvE Σ mE sE lo c tp sp Hheap Hres CRD lv_of cr_of fk_of RT cl_frames cl_live env iblocks dblocks cfk_of Cl St.
  pose proof giA_owned_out as H. rewrite Forall_forall in H. apply Forall_cons; [| apply Forall_nil].
  pose proof (H _ (in_fp addr _ giP (in_owned_path dblocks iblocks g))) as Hp. cbv beta in Hp. cbn [fst snd] in Hp |- *.
  lia.
Qed.

Lemma giA_perm_err : Permutation (owned (Some g)) ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ [giP]).
Proof using Hz0 Hs0.
  rewrite (owned_size0 dblocks iblocks g Hs0 Hz0). apply perm_skip. apply Permutation_cons_append.
Qed.

(** free(in) returned: to gz_error(state, Z_MEM_ERROR, "out of memory"), its return, then [giA_errfin]. *)
Lemma giA_err : forall (pb : list byte) (Σ4 : rts RT) (PMb : Model -> Prop) (mob : Model) (pi po : ptr) (bsi bso : list byte) (s : St)
    (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 t3 t4 t5 t6 : word) (jz' : list byte) (cf : config),
  fdfs_only PMb -> mat_stable PMb ->
  ASTA RT Σ4 (pin PMb mob) (eq (MS (mkR (wz GZI_F2) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz A) x1 a0 a1 a2 a3
                                      a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 s11 t3 t4 t5 t6)
                                   F (wz GZI_F2) fc None m (seg_rom bsegs))) cf ->
  rw_cells bsegs m (bv_unsigned sp + -96) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  envA Σ4 c s m (owned (Some g)) (wz (bv_unsigned sp + -96)) tp lo -> ART RT Σ4 m ->
  frame c sE s mE m sp [] ->
  rw_cells bsegs m A (hd nxt 0 (addr pi) (addr po)) -> rw_cells bsegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) ->
  rw_cells bsegs m (A + 184) [CB 64 jz'] -> giA_pm m ->
  frm0 fc ->
  rt_frames RT Σ4 = rt_frames RT Σ -> rt_sp0 RT Σ4 = rt_sp0 RT Σ -> rt_vsh RT Σ4 = rt_vsh RT Σ ->
  rt_credit RT Σ - (2 * 134217728 + CRD) <= rt_credit RT Σ4 ->
  (length (rt_live RT Σ4) <= length (rt_live RT Σ) + 7)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ4) (owned (Some g)) (owned (Some g)) ->
  g_direct g = 0 ->
  implMA (gbind gops (gz_error gops (giA_g2 pi po bsi bso) Z_MEM_ERROR (Some msg_out_of_memory))
            (fun g' => gret gops (g', -1))) s giA_Q cf.
Proof using Hrng Hdisj Hfields outp inp HAlo Hmsgok Hz0 Hain Hmode Hs0 HgfE HlvE HcrE HfkE HlenE HceilE HcallE HartE HenvE ERRA Hheap Hres HPHI0 fk_of Hnobs AF Hlaws client Hstk Hpce cfk_of cstack_of stack_of pc_of gbind_mbind gret_mret.
  intros pb Σ4 PMb mob pi po bsi bso s m F fc t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 t3 t4 t5 t6 jz'
         cf Hfd Hms HA FR Henv HART Hfr GH ZS ZQ PM Hfc FRS4 SP4 VS4 CR4 LV4 LK4 Hdir.
  pose proof giA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof giA_zparts as (Hwant & Hw32 & Hgok).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof HgfE as [_ HokE]. destruct (HokE g eq_refl) as (_ & HA0' & HA63).
  pose proof Hstk as (_ & _ & _ & _ & Hs5). pose proof Hres as (_ & Hfk2 & HCRD & Hcre & Hcr & Hlv).
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Herrg & _ & _ & _ & _ & _
                      & Hpch & Hpl).
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (ESP1 : bv_unsigned (wz (usp + -96)) = usp + -96) by (apply unsigned_lit; ul).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  (* to gz_error *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ4 PMb mob _ _ cf Hms HA).
  { intros ms <-. eapply gi_w7f. all: first [exact (addr (g_self g)) | exact MI]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ4 _ _ c1 HA1x) as (ms1 & (u0 & u1 & u2 & u3 & u4 & u5 & u6 & ->) & HA1). clear HA1x.
  rewrite gbind_mbind. apply (implMA_bindK nstep Hnobs).
  pose proof (ERRA (giA_g2 pi po bsi bso) Z_MEM_ERROR (Some msg_out_of_memory) GZI_OOM [giP] nxt (addr pi) (addr po)
                start skip how eof past rst pad0 pad1 ltac:(unfold in_int, Z_MEM_ERROR; lia) Herrg HA0' HA63 (proj1 Hpl)
                (or_introl eq_refl) ltac:(cbn; lia) giA_path_sep Hmsgok giA_msg_pos) as EC.
  cbv zeta in EC. unfold call_contract_A in EC. rewrite Hpce in EC.
  assert (GHe : rw_cells bsegs m A (head_cells addr (giA_g2 pi po bsi bso) nxt (addr pi) (addr po) start skip how eof past
                                     rst pad0 pad1)).
  { change (head_cells addr (giA_g2 pi po bsi bso) nxt (addr pi) (addr po) start skip how eof past rst pad0 pad1)
      with (hd nxt (g_size g) (addr pi) (addr po)). rewrite Hs0. exact GH. }
  pose proof giA_perm_err as PE.
  eapply implMA_mono.
  { eapply EC. 15: exact HA1.
    - split; [exact (Lperm _ _ _ _ _ _ _ _ PE Henv0)|]. split; [exact Htp|].
      split; [exact (gk_forall_perm _ _ _ PE Hlive)|]. split; [exact Hcl|]. split; [exact Hcf|].
      rewrite <- (Permutation_length PE). exact Hbd.
    - cbv beta. split; [exact GHe|]. split; [exact (conj (proj1 (proj1 PM)) Hpch)|].
      split; [reflexivity|]. split; [rewrite gzw_wz; reflexivity|].
      split; [exact (giA_oom_cstr m MI)|]. split; [exact giA_oom_ro|].
      split; [unfold msg_out_of_memory, zlen; cbn; lia|].
      split; [reflexivity|]. split; [unfold GZI_OOM; lia|].
      split; [unfold msg_out_of_memory, zlen, GZI_OOM, SEGTOP_A; cbn; lia|].
      split; intros E; exfalso; exact (E eq_refl).
    - constructor.
    - rewrite ESP1. lia.
    - rewrite ESP1. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PMb mob Hfd).
    - exact (pin_mat_stable PMb mob Hms).
    - exact HART.
    - unfold call_ok. rewrite ESP1. split; [exact STK|]. split; [rewrite SP4; exact LOW|]. split; [lia|].
      split; [lia|]. clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite ESP1, (rt_ceil_vsh RT Σ Σ4 VS4). lia.
    - rewrite FRS4. lia.
    - lia.
    - lia. }
  intros g' s' cf' (Σ5 & HC & FRS5 & CR5 & SP5 & VS5 & LV5 & LK5). cbv beta.
  destruct (ASTA_unpack RT Σ5 _ _ cf' HC) as (ms' & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
  destruct Hres2 as (Her' & Hmok' & _ & GH2 & Hmsg2).
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite ESP1 in STK2.
  rewrite ret_pc_even in HC' by (unfold GZI_GE; lia).
  assert (FR2 : rw_cells bsegs m2 (usp + -96) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
  { apply (rw_cells_agree_nw bsegs m m2 _ _ FR). intros yq Hyq.
    apply (Labove c s s' m m2 (wz (usp + -96)) [] yq Hfr2); [rewrite ESP1; lia| exact I]. }
  assert (HinK : In (A + GZ_OFF_STRM, A + GZ_STATE_SIZE) ((A + GZ_OFF_STRM, A + GZ_STATE_SIZE) :: fp_of addr [giP]))
    by (left; reflexivity).
  assert (ZS2 : rw_cells bsegs m2 (A + 136) (zs_head ni 0 ti no ao to p1 p2)).
  { apply (rw_cells_keeps _ m m2 _ _ (A + GZ_OFF_STRM) (A + GZ_STATE_SIZE) Hk2 HinK);
      [unfold GZ_OFF_STRM; lia| rewrite zs_head_size; unfold ZSTREAM_PUB, GZ_OFF_STRM, GZ_STATE_SIZE; lia| exact ZS]. }
  assert (ZQ2 : rw_cells bsegs m2 (A + 184) [CB 64 jz']).
  { apply (rw_cells_keeps _ m m2 _ _ (A + GZ_OFF_STRM) (A + GZ_STATE_SIZE) Hk2 HinK);
      [unfold GZ_OFF_STRM; lia| cbn [cells_size csize]; unfold GZ_OFF_STRM, GZ_STATE_SIZE; lia| exact ZQ]. }
  assert (Hp2 : u8arr bsegs m2 (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0]))).
  { apply (u8arr_keeps _ m m2 _ (zlen (snd (g_path g)) + 1) _ Hk2); [right; left; reflexivity| |exact (proj1 PM)].
    unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
  pose proof (Lmono c s s' m m2 sp (wz (usp + -96)) [] [] Hfr2 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr2.
  rewrite gret_mret.
  eapply (giA_errfin pb Σ5 (fun _ => True) (cfg_model cf') pi po bsi bso g' s' m2 F2 fc2);
    [ exact fdfs_only_true | exact mat_stable_true | exact (asta_pin RT Σ5 _ _ cf' HC') | exact FR2 | exact Henv2
    | exact ART2 | exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr2) | exact Her' | exact Hmok' | exact GH2 | exact Hmsg2
    | exact ZS2 | exact ZQ2 | exact Hp2 | exact Hfc2 | rewrite FRS5; exact FRS4 | rewrite SP5; exact SP4
    | rewrite VS5; exact VS4 | lia | lia | | exact Hdir ].
  exact (live_keep_trans _ _ _ _ _ _ _ (live_keep_perm_r _ _ _ _ _ _ PE LK4) LK5).
Qed.

(** free(out) returned: in's check; free(in), its return, then [giA_err]. *)
Lemma giA_free2 : forall (pb : list byte) (Σ4 : rts RT) (PMb : Model -> Prop) (mob : Model) (pi po : ptr) (bsi bso : list byte) (s : St)
    (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x5 x6 x8 x9 t3 t4 t5 t6 : word) (jz' : list byte) (cf : config),
  fdfs_only PMb -> mat_stable PMb ->
  ASTA RT Σ4 (pin PMb mob) (eq (MS (mkR (wz GZI_F1) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz A) (wz (A + 44)) a0
                                      a1 a2 a3 a4 a5 a6 a7 x2 (wz (A + 48)) x4 x5 (wz SHB) x6 x8
                                      (wz ((A + 48) ≫ 3 + SHB)) x9 s11 t3 t4 t5 t6)
                                   F (wz GZI_F1) fc None m (seg_rom bsegs))) cf ->
  rw_cells bsegs m (bv_unsigned sp + -96) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  envA Σ4 c s m (giO1 pi) (wz (bv_unsigned sp + -96)) tp lo -> ART RT Σ4 m ->
  frame c sE s mE m sp [] ->
  rw_cells bsegs m A (hd nxt 0 (addr pi) (addr po)) -> rw_cells bsegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) ->
  rw_cells bsegs m (A + 184) [CB 64 jz'] -> giA_pm m ->
  frm0 fc ->
  rt_frames RT Σ4 = rt_frames RT Σ -> rt_sp0 RT Σ4 = rt_sp0 RT Σ -> rt_vsh RT Σ4 = rt_vsh RT Σ ->
  rt_credit RT Σ - (2 * 134217728 + CRD) <= rt_credit RT Σ4 ->
  (length (rt_live RT Σ4) <= length (rt_live RT Σ) + 7)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ4) (owned (Some g)) (giO1 pi) ->
  g_direct g = 0 ->
  implMA (gbind gops (gfree gops (Some pi)) (fun _ =>
            gbind gops (gz_error gops (giA_g2 pi po bsi bso) Z_MEM_ERROR (Some msg_out_of_memory))
              (fun g' => gret gops (g', -1)))) s giA_Q cf.
Proof using Hrng Hdisj Hfields outp inp HAlo HA16 Hmsgok Hz0 Hain Hmode Hs0 HgfE HlvE HcrE HfkE HlenE HceilE HcallE HartE HenvE ERRA FREEA Hheap Hres HPHI0 fk_of Hnobs AF Hlaws client Hstk Hcpcf Hpce cfk_of cstack_of cpc_of stack_of pc_of gbind_mbind gret_mret.
  intros pb Σ4 PMb mob pi po bsi bso s m F fc t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x5 x6 x8 x9 t3 t4 t5 t6 jz' cf Hfd Hms
         HA FR Henv HART Hfr GH ZS ZQ PM Hfc FRS4 SP4 VS4 CR4 LV4 LK4 Hdir.
  pose proof giA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hstk as (_ & _ & Hs3 & _ & _). pose proof Hres as (_ & _ & HCRD & Hcre & Hcr & Hlv).
  set (usp := bv_unsigned sp) in *.
  assert (ESP1 : bv_unsigned (wz (usp + -96)) = usp + -96) by (apply unsigned_lit; ul).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  assert (INA : In (A, 248) (rt_live RT Σ4)).
  { rewrite Forall_forall in Hlive. apply (Hlive (g_self g, GZ_STATE_SIZE)). unfold giO1. right. left. reflexivity. }
  (* in's check; to free(in) *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ4 PMb mob _ _ cf Hms HA).
  { intros ms <-. eapply (gi_w6f RT AF).
    all: first [exact (addr (g_self g)) | exact HA0 | exact giA_A8 | exact HAh | exact HART | rewrite SP4; exact LOW
               | exact INA | exact GH | exact MI | lia]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ4 _ _ c1 HA1x) as (ms1 & (u0 & u1 & u2 & u3 & u4 & u5 & u6 & ->) & HA1). clear HA1x.
  rewrite gbind_mbind. apply (implMA_bindK nstep Hnobs).
  pose proof (FREEA [] (owned (Some g)) pi (g_want g * 2)) as FC. unfold call_contract_Au in FC. rewrite Hcpcf in FC.
  eapply implMA_mono.
  { eapply FC. 16: exact HA1.
    - apply unwind_ok_ch. split; [rewrite unsigned_lit by (unfold GZI_F2; lia); exact giA_site_f2|].
      left. rewrite !unsigned_lit by ul. lia.
    - exact Henv.
    - reflexivity.
    - constructor.
    - rewrite ESP1. lia.
    - rewrite ESP1. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PMb mob Hfd).
    - exact (pin_mat_stable PMb mob Hms).
    - exact HART.
    - unfold call_ok. rewrite ESP1. split; [exact STK|]. split; [rewrite SP4; exact LOW|]. split; [lia|].
      split; [lia|]. clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite ESP1, (rt_ceil_vsh RT Σ Σ4 VS4). lia.
    - rewrite FRS4. lia.
    - lia.
    - lia. }
  intros r s' cf' (Σ5 & HC & FRS5 & CR5 & SP5 & VS5 & LV5 & LK5). cbv beta.
  destruct (ASTA_unpack RT Σ5 _ _ cf' HC) as (ms' & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & _).
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite ESP1 in STK2.
  rewrite ret_pc_even in HC' by (unfold GZI_F2; lia).
  assert (FR2 : rw_cells bsegs m2 (usp + -96) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
  { apply (rw_cells_agree_nw bsegs m m2 _ _ FR). intros yq Hyq.
    apply (Labove c s s' m m2 (wz (usp + -96)) [] yq Hfr2); [rewrite ESP1; lia| exact I]. }
  assert (GH2 : rw_cells bsegs m2 A (hd nxt 0 (addr pi) (addr po))).
  { apply (rw_cells_keeps _ m m2 A _ A (A + GZ_STATE_SIZE) Hk2 giA_self_owned);
      [lia| rewrite gz_head_size; unfold GZ_STATE_SIZE; lia| exact GH]. }
  assert (ZS2 : rw_cells bsegs m2 (A + 136) (zs_head ni 0 ti no ao to p1 p2)).
  { apply (rw_cells_keeps _ m m2 _ _ A (A + GZ_STATE_SIZE) Hk2 giA_self_owned);
      [lia| rewrite zs_head_size; unfold ZSTREAM_PUB, GZ_STATE_SIZE; lia| exact ZS]. }
  assert (ZQ2 : rw_cells bsegs m2 (A + 184) [CB 64 jz']).
  { apply (rw_cells_keeps _ m m2 _ _ A (A + GZ_STATE_SIZE) Hk2 giA_self_owned);
      [lia| cbn [cells_size csize]; unfold GZ_STATE_SIZE; lia| exact ZQ]. }
  assert (PM2 : giA_pm m2) by (apply (giA_pm_keeps m m2 _ PM Hk2); exact giA_gzo_owned).
  pose proof (Lmono c s s' m m2 sp (wz (usp + -96)) [] [] Hfr2 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr2.
  eapply (giA_err pb Σ5 (fun _ => True) (cfg_model cf') pi po bsi bso s' m2 F2 fc2);
    [ exact fdfs_only_true | exact mat_stable_true | exact (asta_pin RT Σ5 _ _ cf' HC') | exact FR2 | exact Henv2
    | exact ART2 | exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr2) | exact GH2 | exact ZS2 | exact ZQ2 | exact PM2 | exact Hfc2
    | rewrite FRS5; exact FRS4 | rewrite SP5; exact SP4 | rewrite VS5; exact VS4 | lia | lia
    | exact (live_keep_trans _ _ _ _ _ _ _ LK4 LK5) | exact Hdir ].
Qed.

(** deflateInit2_ failed: out's check; free(out), its return, then [giA_free2]. *)
Lemma giA_fail : forall (pb : list byte) (Σ3 : rts RT) (PMb : Model -> Prop) (mob : Model) (pi po : ptr) (bsi bso : list byte) (r : Z)
    (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (jz' : list byte) (cf : config),
  fdfs_only PMb -> mat_stable PMb ->
  ASTA RT Σ3 (pin PMb mob) (eq (MS (mkR (wz GZI_DI) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz A) (wz (A + 44))
                                      (wz r) a1 a2 a3 a4 a5 a6 a7 (wz (A + 64)) (wz (A + 48)) (wz (A + 136))
                                      (wz (A + 56)) (wz SHB) (wz ((A + 44) ≫ 3 + SHB)) (wz ((A + 64) ≫ 3 + SHB))
                                      (wz ((A + 48) ≫ 3 + SHB)) (wz ((A + 56) ≫ 3 + SHB)) s11 t3 t4 t5 t6)
                                   F (wz GZI_DI) fc None m (seg_rom bsegs))) cf ->
  0 < r < 2 ^ 64 ->
  rw_cells bsegs m (bv_unsigned sp + -96) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  envA Σ3 c s m (giO2 pi po) (wz (bv_unsigned sp + -96)) tp lo -> ART RT Σ3 m ->
  frame c sE s mE m sp [] ->
  rw_cells bsegs m A (hd nxt 0 (addr pi) (addr po)) -> rw_cells bsegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) ->
  rw_cells bsegs m (A + 184) [CB 64 jz'] -> giA_pm m ->
  frm0 fc ->
  rt_frames RT Σ3 = rt_frames RT Σ -> rt_sp0 RT Σ3 = rt_sp0 RT Σ -> rt_vsh RT Σ3 = rt_vsh RT Σ ->
  rt_credit RT Σ - (2 * 134217728 + CRD) <= rt_credit RT Σ3 ->
  (length (rt_live RT Σ3) <= length (rt_live RT Σ) + 7)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ3) (owned (Some g)) (giO2 pi po) ->
  g_direct g = 0 ->
  implMA (gbind gops (gfree gops (Some po)) (fun _ => gbind gops (gfree gops (Some pi)) (fun _ =>
            gbind gops (gz_error gops (giA_g2 pi po bsi bso) Z_MEM_ERROR (Some msg_out_of_memory))
              (fun g' => gret gops (g', -1))))) s giA_Q cf.
Proof using Hrng Hdisj Hfields outp inp HAlo HA16 Hmsgok Hz0 Hain Hmode Hs0 HgfE HlvE HcrE HfkE HlenE HceilE HcallE HartE HenvE ERRA FREEA Hheap Hres HPHI0 fk_of Hnobs AF Hlaws client Hstk Hcpcf Hpce cfk_of cstack_of cpc_of stack_of pc_of gbind_mbind gret_mret.
  intros pb Σ3 PMb mob pi po bsi bso r s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 jz' cf Hfd Hms HA Hr FR Henv HART
         Hfr GH ZS ZQ PM Hfc FRS3 SP3 VS3 CR3 LV3 LK3 Hdir.
  pose proof giA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hstk as (_ & _ & Hs3 & _ & _). pose proof Hres as (_ & _ & HCRD & Hcre & Hcr & Hlv).
  set (usp := bv_unsigned sp) in *.
  assert (ESP1 : bv_unsigned (wz (usp + -96)) = usp + -96) by (apply unsigned_lit; ul).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  assert (INA : In (A, 248) (rt_live RT Σ3)).
  { rewrite Forall_forall in Hlive. apply (Hlive (g_self g, GZ_STATE_SIZE)). unfold giO2, giO1. right. right. left.
    reflexivity. }
  (* out's check; to free(out) *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ3 PMb mob _ _ cf Hms HA).
  { intros ms <-. eapply (gi_w5f RT AF).
    all: first [exact (addr (g_self g)) | exact HA0 | exact giA_A8 | exact HAh | exact HART | rewrite SP3; exact LOW
               | exact INA | exact GH | exact Hr | exact MI | lia]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ3 _ _ c1 HA1x) as (ms1 & (u1 & u0 & u2 & u3 & u4 & u5 & u6 & u7 & ->) & HA1). clear HA1x.
  rewrite gbind_mbind. apply (implMA_bindK nstep Hnobs).
  pose proof (FREEA [] (giO1 pi) po (g_want g)) as FC. unfold call_contract_Au in FC. rewrite Hcpcf in FC.
  eapply implMA_mono.
  { eapply FC. 16: exact HA1.
    - apply unwind_ok_ch. split; [rewrite unsigned_lit by (unfold GZI_F1; lia); exact giA_site_f1|].
      left. rewrite !unsigned_lit by ul. lia.
    - exact Henv.
    - reflexivity.
    - constructor.
    - rewrite ESP1. lia.
    - rewrite ESP1. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PMb mob Hfd).
    - exact (pin_mat_stable PMb mob Hms).
    - exact HART.
    - unfold call_ok. rewrite ESP1. split; [exact STK|]. split; [rewrite SP3; exact LOW|]. split; [lia|].
      split; [lia|]. clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite ESP1, (rt_ceil_vsh RT Σ Σ3 VS3). lia.
    - rewrite FRS3. lia.
    - lia.
    - lia. }
  intros r' s' cf' (Σ4 & HC & FRS4 & CR4 & SP4 & VS4 & LV4 & LK4). cbv beta.
  destruct (ASTA_unpack RT Σ4 _ _ cf' HC) as (ms' & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & _).
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite ESP1 in STK2.
  rewrite ret_pc_even in HC' by (unfold GZI_F1; lia).
  pose proof (giA_in_O1 pi _ giA_self_owned) as HinA1.
  assert (FR2 : rw_cells bsegs m2 (usp + -96) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
  { apply (rw_cells_agree_nw bsegs m m2 _ _ FR). intros yq Hyq.
    apply (Labove c s s' m m2 (wz (usp + -96)) [] yq Hfr2); [rewrite ESP1; lia| exact I]. }
  assert (GH2 : rw_cells bsegs m2 A (hd nxt 0 (addr pi) (addr po))).
  { apply (rw_cells_keeps _ m m2 A _ A (A + GZ_STATE_SIZE) Hk2 HinA1);
      [lia| rewrite gz_head_size; unfold GZ_STATE_SIZE; lia| exact GH]. }
  assert (ZS2 : rw_cells bsegs m2 (A + 136) (zs_head ni 0 ti no ao to p1 p2)).
  { apply (rw_cells_keeps _ m m2 _ _ A (A + GZ_STATE_SIZE) Hk2 HinA1);
      [lia| rewrite zs_head_size; unfold ZSTREAM_PUB, GZ_STATE_SIZE; lia| exact ZS]. }
  assert (ZQ2 : rw_cells bsegs m2 (A + 184) [CB 64 jz']).
  { apply (rw_cells_keeps _ m m2 _ _ A (A + GZ_STATE_SIZE) Hk2 HinA1);
      [lia| cbn [cells_size csize]; unfold GZ_STATE_SIZE; lia| exact ZQ]. }
  assert (PM2 : giA_pm m2).
  { apply (giA_pm_keeps m m2 _ PM Hk2). intros iv Hiv. apply giA_in_O1. exact (giA_gzo_owned iv Hiv). }
  pose proof (Lmono c s s' m m2 sp (wz (usp + -96)) [] [] Hfr2 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr2.
  eapply (giA_free2 pb Σ4 (fun _ => True) (cfg_model cf') pi po bsi bso s' m2 F2 fc2);
    [ exact fdfs_only_true | exact mat_stable_true | exact (asta_pin RT Σ4 _ _ cf' HC') | exact FR2 | exact Henv2
    | exact ART2 | exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr2) | exact GH2 | exact ZS2 | exact ZQ2 | exact PM2 | exact Hfc2
    | rewrite FRS4; exact FRS3 | rewrite SP4; exact SP3 | rewrite VS4; exact VS3 | lia | lia
    | exact (live_keep_trans _ _ _ _ _ _ _ LK3 LK4) | exact Hdir ].
Qed.

(** From __asan_memset's return: deflateInit2_(strm, level, 8, 31, 8, strategy, "1.3.1", 112), then [giA_okfin] on
    its success, [giA_fail] on its failure. *)
Lemma giA_dinit : forall (pb : list byte) (Σ3 : rts RT) (PMb : Model -> Prop) (mob : Model) (pi po : ptr) (bsi bso : list byte)
    (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (jm jst : word) (jr : list byte) (cf : config),
  fdfs_only PMb -> mat_stable PMb ->
  Z.of_nat (length bsi) = g_want g * 2 -> Z.of_nat (length bso) = g_want g ->
  ASTA RT Σ3 (pin PMb mob) (eq (MS (mkR (wz GZI_M2) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz A) (wz (A + 44))
                                      a0 a1 a2 a3 a4 a5 a6 a7 (wz (A + 64)) (wz (A + 48)) (wz (A + 136))
                                      (wz (A + 56)) (wz SHB) (wz ((A + 44) ≫ 3 + SHB)) (wz ((A + 64) ≫ 3 + SHB))
                                      (wz ((A + 48) ≫ 3 + SHB)) (wz ((A + 56) ≫ 3 + SHB)) s11 t3 t4 t5 t6)
                                   F (wz GZI_MS) fc None m (seg_rom bsegs))) cf ->
  rw_cells bsegs m (bv_unsigned sp + -96) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  envA Σ3 c s m (giO2 pi po) (wz (bv_unsigned sp + -96)) tp lo -> ART RT Σ3 m ->
  frame c sE s mE m sp [] ->
  rw_cells bsegs m A (hd nxt 0 (addr pi) (addr po)) -> rw_cells bsegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) ->
  rw_cells bsegs m (A + 184) [C8 jm; C8 jst; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jr] ->
  giA_pm m -> u8arr bsegs m (addr pi) bsi -> u8arr bsegs m (addr po) bso ->
  ivs_disjoint (fp_of addr (giO2 pi po)) -> Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr (giO2 pi po)) ->
  frm0 fc ->
  rt_frames RT Σ3 = rt_frames RT Σ -> rt_sp0 RT Σ3 = rt_sp0 RT Σ -> rt_vsh RT Σ3 = rt_vsh RT Σ ->
  rt_credit RT Σ - 2 * 134217728 <= rt_credit RT Σ3 ->
  (length (rt_live RT Σ3) <= length (rt_live RT Σ) + 2)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ3) (owned (Some g)) (giO2 pi po) ->
  g_direct g = 0 ->
  implMA (gbind gops (gd_init2 gops (g_level g) (g_strategy g)) (fun r =>
            match r with
            | inr _ =>
                gbind gops (gfree gops (Some po)) (fun _ => gbind gops (gfree gops (Some pi)) (fun _ =>
                  gbind gops (gz_error gops (giA_g2 pi po bsi bso) Z_MEM_ERROR (Some msg_out_of_memory))
                    (fun g' => gret gops (g', -1))))
            | inl d => gret gops (init_ok_handle g pi (map bv_unsigned bsi) po (map bv_unsigned bso) d, 0)
            end)) s giA_Q cf.
Proof using Hrng Hdisj Hmsg Hfields outp inp HAlo HA16 Hmsgok Hz0 Hain Hmode Hs0 HgfE HlvE HcrE HfkE HlenE HceilE HcallE HartE HenvE ERRA DINITA FREEA Hheap Hres HPHI0 CRD fk_of Hnobs AF Hzrd_weak Hzrd Hlaws client Hstk Hcpcd Hcpcf Hpce cfk_of cstack_of cpc_of stack_of pc_of gbind_mbind gret_mret.
  intros pb Σ3 PMb mob pi po bsi bso s m F fc t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 jm jst jr cf Hfd Hms Hli Hlo HA
         FR Henv HART Hfr GH ZS ZQ PM Bi Bo Hd Hr Hfc FRS3 SP3 VS3 CR3 LV3 LK3 Hdir.
  pose proof giA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof giA_zparts as (Hwant & Hw32 & Hgok).
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hlev & Hstr & _).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hstk as (_ & _ & _ & Hs4 & _). pose proof Hres as (Hfkd & _ & HCRD & Hcre & Hcr & Hlv).
  set (usp := bv_unsigned sp) in *.
  assert (ESP1 : bv_unsigned (wz (usp + -96)) = usp + -96) by (apply unsigned_lit; ul).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof giA_owned_out as Hout. pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  pose proof Hd as Hd'. unfold giO2, giO1 in Hd'. unfold fp_of in Hd'. cbn [map ivs_disjoint fst snd] in Hd'.
  destruct Hd' as (Hposep & Hpisep & _).
  assert (Dpo : addr po + g_want g <= A \/ A + GZ_STATE_SIZE <= addr po).
  { rewrite Forall_forall in Hposep. pose proof (Hposep _ (giA_in_O1 pi _ giA_self_owned)) as H.
    cbv beta in H. cbn [fst snd] in H. lia. }
  assert (Dpi : addr pi + g_want g * 2 <= A \/ A + GZ_STATE_SIZE <= addr pi).
  { rewrite Forall_forall in Hpisep. pose proof (Hpisep _ giA_self_owned) as H.
    cbv beta in H. cbn [fst snd] in H. lia. }
  assert (INA : In (A, 248) (rt_live RT Σ3)).
  { rewrite Forall_forall in Hlive. apply (Hlive (g_self g, GZ_STATE_SIZE)). unfold giO2, giO1. right. right. left.
    reflexivity. }
  (* to deflateInit2_ *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ3 PMb mob _ _ cf Hms HA).
  { intros ms <-. eapply (gi_w4 RT AF).
    all: first [exact (addr (g_self g)) | exact HA0 | exact giA_A8 | exact HAh | exact HART | rewrite SP3; exact LOW
               | exact INA | exact GH | exact ZS | exact MI | unfold in_int in *; lia]. }
  intros c1 HA1x.
  destruct (ASTA_unpack RT Σ3 _ _ c1 HA1x) as (ms1 & (u0 & u1 & u2 & u3 & u4 & u5 & u6 & ->) & HA1). clear HA1x.
  rewrite gbind_mbind. apply (implMA_bindK nstep Hnobs).
  (* deflateInit2_: it keeps the head, the buffers and what the handle owns *)
  set (Kx := (A, A + 136) :: fp_of addr ((po, g_want g) :: (pi, g_want g * 2) :: gz_owned dblocks iblocks g)).
  assert (HKx : disj_all [(A + 136, A + 136 + ZSTREAM_SIZE)] Kx).
  { unfold disj_all, Kx. apply Forall_cons; [cbn [fst snd disjoint_from]; split; [left; lia| exact I]|].
    unfold fp_of at 1. cbn [map].
    apply Forall_cons; [cbn [fst snd disjoint_from]; unfold ZSTREAM_SIZE, GZ_STATE_SIZE in *; split; [lia| exact I]|].
    apply Forall_cons; [cbn [fst snd disjoint_from]; unfold ZSTREAM_SIZE, GZ_STATE_SIZE in *; split; [lia| exact I]|].
    eapply Forall_impl; [|exact Hout]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
    unfold ZSTREAM_SIZE, GZ_STATE_SIZE in *. split; [lia| exact I]. }
  assert (HOS : owned_in addr (giO2 pi po) [(A + 136, A + 136 + ZSTREAM_SIZE)]).
  { apply Forall_cons; [| apply Forall_nil]. exists A, (A + GZ_STATE_SIZE).
    split; [exact (giA_in_O2 pi po _ giA_self_owned)|]. cbn [fst snd]. unfold ZSTREAM_SIZE, GZ_STATE_SIZE. lia. }
  assert (HKO : forall sp', kx_off addr (giO2 pi po) sp' Kx).
  { intros sp'. unfold kx_off, Kx. apply Forall_cons.
    - left. apply Forall_cons; [| apply Forall_nil]. exists A, (A + GZ_STATE_SIZE).
      split; [exact (giA_in_O2 pi po _ giA_self_owned)|]. cbn [fst snd]. unfold GZ_STATE_SIZE. lia.
    - apply Forall_forall. intros [x y] Hxy. left. apply Forall_cons; [| apply Forall_nil]. exists x, y.
      split; [| cbn [fst snd]; lia].
      unfold giO2, giO1. unfold fp_of in Hxy |- *. cbn [map In fst snd] in Hxy |- *.
      destruct Hxy as [E|[E|Hxy]]; [left; exact E| right; left; exact E| right; right].
      apply (giA_gzo_owned (x, y)). exact Hxy. }
  (* the stream's home: the state block, an owned entry; and at most five owned entries before the five mallocs *)
  assert (HHOME : exists q n, In (q, n) (giO2 pi po) /\ addr q <= A + 136 /\ A + 136 + ZSTREAM_SIZE <= addr q + n
                              /\ addr q mod 8 = 0 /\ n mod 8 = 0).
  { exists (g_self g), GZ_STATE_SIZE. split; [unfold giO2, giO1; right; right; left; reflexivity|].
    unfold ZSTREAM_SIZE, GZ_STATE_SIZE. split; [lia|]. split; [lia|]. split; [exact giA_A8| reflexivity]. }
  pose proof (giA_len_O2 pi po) as HLEN.
  pose proof (DINITA (giO2 pi po) (A + 136) ni 0 ti no ao to (g_level g) (g_strategy g) p1 p2 jm jst jr Kx Hlev Hstr
                ltac:(lia) ltac:(clear - HA16; Z.div_mod_to_equations; lia) HKx HOS HHOME ltac:(lia)) as IC.
  unfold call_contract_A in IC. rewrite Hcpcd in IC.
  assert (ZP1 : rw_cells bsegs m (A + 136)
                  (zs_head ni 0 ti no ao to p1 p2 ++ [C8 jm; C8 jst; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jr])).
  { apply gk_rw_cells_app; [exact ZS|]. rewrite zs_head_size. unfold ZSTREAM_PUB.
    replace (A + 136 + Z.of_nat (Z.to_nat 48)) with (A + 184) by lia. exact ZQ. }
  eapply implMA_mono.
  { eapply IC. 15: exact HA1.
    - exact Henv.
    - cbv beta. split; [exact ZP1|]. split; [reflexivity|]. split; [rewrite gzw_wz; reflexivity|].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [rewrite gzw_wz; reflexivity|].
      split; [reflexivity|]. split; [reflexivity| exact (HKO _)].
    - constructor.
    - rewrite ESP1. lia.
    - rewrite ESP1. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PMb mob Hfd).
    - exact (pin_mat_stable PMb mob Hms).
    - exact HART.
    - unfold call_ok. rewrite ESP1. split; [exact STK|]. split; [rewrite SP3; exact LOW|]. split; [lia|].
      split; [lia|]. clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite ESP1, (rt_ceil_vsh RT Σ Σ3 VS3). lia.
    - rewrite FRS3. lia.
    - lia.
    - lia. }
  intros r s' cf' (Σ4 & HC & FRS4 & CR4 & SP4 & VS4 & LV4 & LK4).
  destruct (ASTA_unpack RT Σ4 _ _ cf' HC) as (ms' & (Hpost & Haft) & HC'). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres2).
  cbn [ms_mem] in Haft. destruct Haft as (ART2 & MI2 & STK2). rewrite ESP1 in STK2.
  rewrite ret_pc_even in HC' by (unfold GZI_DI; lia).
  assert (FR2 : rw_cells bsegs m2 (usp + -96) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
  { apply (rw_cells_agree_nw bsegs m m2 _ _ FR). intros yq Hyq.
    apply (Labove c s s' m m2 (wz (usp + -96)) [] yq Hfr2); [rewrite ESP1; lia| exact I]. }
  assert (GH2 : rw_cells bsegs m2 A (hd nxt 0 (addr pi) (addr po))).
  { apply (rw_cells_keeps Kx m m2 A _ A (A + 136) Hk2); [left; reflexivity| lia| rewrite gz_head_size; lia| exact GH]. }
  assert (PM2 : giA_pm m2).
  { apply (giA_pm_keeps m m2 Kx PM Hk2). intros iv Hiv. unfold Kx. right.
    unfold fp_of at 1. cbn [map In]. right. right. exact Hiv. }
  assert (Bi2 : u8arr bsegs m2 (addr pi) bsi).
  { apply (u8arr_keeps Kx m m2 (addr pi) (g_want g * 2) bsi Hk2); [| lia| exact Bi].
    unfold Kx. right. unfold fp_of. cbn [map In fst snd]. right. left. reflexivity. }
  assert (Bo2 : u8arr bsegs m2 (addr po) bso).
  { apply (u8arr_keeps Kx m m2 (addr po) (g_want g) bso Hk2); [| lia| exact Bo].
    unfold Kx. right. unfold fp_of. cbn [map In fst snd]. left. reflexivity. }
  pose proof (Lmono c s s' m m2 sp (wz (usp + -96)) [] [] Hfr2 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr2.
  destruct r as [d|rc]; cbv beta iota in Hres2, Henv2, LK4 |- *.
  - destruct Hres2 as (Ee0 & Hti & Hto & (p1' & p2' & ZS2) & Hz2 & Hdi & Hri & Hxi & Hph).
    rewrite gzw_wz in Ee0. unfold Z_OK in Ee0. subst e0.
    rewrite gret_mret.
    eapply (giA_okfin pb Σ4 (fun _ => True) (cfg_model cf') pi po bsi bso d s' m2 F2 fc2);
      [ exact fdfs_only_true | exact mat_stable_true | exact Hli | exact Hlo | exact (asta_pin RT Σ4 _ _ cf' HC')
      | exact FR2 | exact Henv2 | exact ART2 | exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr2) | exact GH2 | exact ZS2
      | exact Hz2 | exact Hti | exact Hto | exact Hph | exact PM2 | exact Bi2 | exact Bo2 | exact Hd | exact Hr
      | exact Hdi | exact Hri | exact Hxi | exact Hfc2 | rewrite FRS4; exact FRS3 | rewrite SP4; exact SP3
      | rewrite VS4; exact VS3 | lia | lia | exact (live_keep_trans _ _ _ _ _ _ _ LK3 LK4) | exact Hdir ].
  - destruct Hres2 as (Ee0 & Hrc & Hirc & ZS2 & (j & ZQ2)).
    unfold gzw in Ee0. subst e0.
    assert (Hr64 : 0 < rc mod 2 ^ 64 < 2 ^ 64).
    { unfold in_int, Z_OK in *. clear - Hrc Hirc. Z.div_mod_to_equations. lia. }
    replace (A + 136 + ZSTREAM_PUB) with (A + 184) in ZQ2 by (unfold ZSTREAM_PUB; lia).
    eapply (giA_fail pb Σ4 (fun _ => True) (cfg_model cf') pi po bsi bso (rc mod 2 ^ 64) s' m2 F2 fc2);
      [ exact fdfs_only_true | exact mat_stable_true | exact (asta_pin RT Σ4 _ _ cf' HC') | exact Hr64 | exact FR2
      | exact Henv2 | exact ART2 | exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr2) | exact GH2 | exact ZS2 | exact ZQ2
      | exact PM2 | exact Hfc2 | rewrite FRS4; exact FRS3 | rewrite SP4; exact SP3 | rewrite VS4; exact VS3 | lia | lia
      | exact (live_keep_trans _ _ _ _ _ _ _ LK3 LK4) | exact Hdir ].
Qed.

(** gz_init's model from [out]'s allocation on (its [g2] read through: level, strategy and want are [g]'s). *)
Definition giA_mout (pi : ptr) (bsi : list byte) (po : ptr) : @M St (G * Z)%type :=
  gbind gops (gfresh gops po (g_want g)) (fun outb =>
    gbind gops (gd_init2 gops (g_level g) (g_strategy g)) (fun r =>
      match r with
      | inr _ =>
          gbind gops (gfree gops (Some po)) (fun _ => gbind gops (gfree gops (Some pi)) (fun _ =>
            gbind gops (gz_error gops (set_out {| b_ptr := Some po; b_data := outb |}
                                         (set_in {| b_ptr := Some pi; b_data := map bv_unsigned bsi |} g))
                          Z_MEM_ERROR (Some msg_out_of_memory))
              (fun g' => gret gops (g', -1))))
      | inl d => gret gops (init_ok_handle g pi (map bv_unsigned bsi) po outb d, 0)
      end)).

(** malloc(want) returned [out]: the model learns its bytes; out = it; __asan_memset(strm + 64, 0, 24) clears
    zalloc / zfree / opaque, then [giA_dinit]. *)
Lemma giA_out : forall (pb : list byte) (Σ2 : rts RT) (PMb : Model -> Prop) (mob : Model) (pi po : ptr) (bsi bso : list byte)
    (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x2 x6 : word) (cf : config),
  fdfs_only PMb -> mat_stable PMb ->
  Z.of_nat (length bsi) = g_want g * 2 -> Z.of_nat (length bso) = g_want g ->
  ASTA RT Σ2 (pin PMb mob) (eq (MS (mkR (wz GZI_M2) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz A) (wz (A + 44))
                                      (wz (addr po)) a1 a2 a3 a4 a5 a6 a7 (wz (A + 64)) (wz (A + 48)) (wz (A + 136)) x2 (wz SHB)
                                      (wz ((A + 44) ≫ 3 + SHB)) (wz ((A + 64) ≫ 3 + SHB)) (wz ((A + 48) ≫ 3 + SHB)) x6 s11
                                      t3 t4 t5 t6)
                                   F (wz GZI_M2) fc None m (seg_rom bsegs))) cf ->
  rw_cells bsegs m (bv_unsigned sp + -96) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  envA Σ2 c s m (giO2 pi po) (wz (bv_unsigned sp + -96)) tp lo -> ART RT Σ2 m ->
  frame c sE s mE m sp [] ->
  rw_cells bsegs m A (hd nxt 0 (addr pi) outp) -> rw_cells bsegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) ->
  rw_cells bsegs m (A + 184) [CB 64 jz] ->
  giA_pm m -> u8arr bsegs m (addr pi) bsi -> u8arr bsegs m (addr po) bso ->
  ivs_disjoint (fp_of addr (giO2 pi po)) -> Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr (giO2 pi po)) ->
  frm0 fc ->
  rt_frames RT Σ2 = rt_frames RT Σ -> rt_sp0 RT Σ2 = rt_sp0 RT Σ -> rt_vsh RT Σ2 = rt_vsh RT Σ ->
  rt_credit RT Σ - 2 * 134217728 <= rt_credit RT Σ2 ->
  (length (rt_live RT Σ2) <= length (rt_live RT Σ) + 2)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ2) (owned (Some g)) (giO2 pi po) ->
  g_direct g = 0 ->
  implMA (giA_mout pi bsi po) s giA_Q cf.
Proof using Hrng Hdisj Hmsg Hfields inp HAlo HA16 Hmsgok Hz0 Hain Hmode Hs0 HgfE HlvE HcrE HfkE HlenE HceilE HcallE HartE HenvE ERRA DINITA FRESHA FREEA Hheap HlawA Hres HPHI0 CRD fk_of Hnobs AF Hzrd_weak Hzrd Hlaws client Hstk Hcpcd Hcpcf Hpce cfk_of cstack_of cpc_of stack_of pc_of gbind_mbind gret_mret.
  intros pb Σ2 PMb mob pi po bsi bso s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x2 x6 cf Hfd Hms Hli Hlo HA FR
         Henv HART Hfr GH ZS ZQ PM Bi Bo Hd Hr Hfc FRS2 SP2 VS2 CR2 LV2 LK2 Hdir.
  pose proof giA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof giA_zparts as (Hwant & Hw32 & Hgok).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  set (usp := bv_unsigned sp) in *.
  assert (ESP1 : bv_unsigned (wz (usp + -96)) = usp + -96) by (apply unsigned_lit; ul).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof giA_owned_out as Hout. pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as HHB.
  unfold giO2, giO1 in HHB. unfold fp_of in HHB. cbn [map] in HHB.
  inversion HHB as [|? ? Hpo_lo HHB']; subst. cbn [fst snd] in Hpo_lo.
  pose proof Hr as Hr'. unfold giO2, giO1 in Hr'. unfold fp_of in Hr'. cbn [map] in Hr'.
  inversion Hr' as [|? ? Hpo_r _]; subst. cbn [fst snd] in Hpo_r.
  pose proof Hd as Hd'. unfold giO2, giO1 in Hd'. unfold fp_of in Hd'. cbn [map ivs_disjoint fst snd] in Hd'.
  destruct Hd' as (Hposep & Hpisep & _).
  assert (Dpo : addr po + g_want g <= A \/ A + GZ_STATE_SIZE <= addr po).
  { rewrite Forall_forall in Hposep. pose proof (Hposep _ (giA_in_O1 pi _ giA_self_owned)) as H.
    cbv beta in H. cbn [fst snd] in H. lia. }
  assert (Dpi : addr pi + g_want g * 2 <= A \/ A + GZ_STATE_SIZE <= addr pi).
  { rewrite Forall_forall in Hpisep. pose proof (Hpisep _ giA_self_owned) as H.
    cbv beta in H. cbn [fst snd] in H. lia. }
  assert (INA : In (A, 248) (rt_live RT Σ2)).
  { rewrite Forall_forall in Hlive. apply (Hlive (g_self g, GZ_STATE_SIZE)). unfold giO2, giO1. right. right. left.
    reflexivity. }
  (* the model learns out's bytes *)
  unfold giA_mout. rewrite gbind_mbind. apply (implMA_bindK nstep Hnobs).
  apply (FRESHA po (g_want g) s _ cf (map bv_unsigned bso));
    [unfold zlen; rewrite length_map; exact Hlo| apply gk_bytes_range|]. cbv beta.
  (* B: out = it; zalloc, zfree, opaque cleared by three checked stores in gz_init itself (A called
     __asan_memset(strm + 64, 0, 24)): the 64 bytes at A + 184 split first, for the walk *)
  destruct (gk_split64 m (A + 184) jz ZQ) as (zm & zst & za & zf & zo & zr & ZQ').
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 PMb mob _ _ cf Hms HA).
  { intros ms <-. eapply (gi_w3 RT AF);
      first [ exact HA0 | exact giA_A8 | exact HAh | exact HART | rewrite SP2; exact LOW | exact INA | exact FR | exact STK
            | exact USPH | exact LOS | exact HAlo' | exact GH | exact ZS | exact ZQ' | exact MI | lia | ul
            | exact (addr (g_self g)) | exact (wz 0) ]. }
  intros c5 HA5x.
  destruct (ASTA_unpack RT Σ2 _ _ c5 HA5x) as (ms5 & (m5 & u0 & u1 & u2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & u3 & u4
                                                    & u5 & u6 & -> & FR5 & STK5 & GH5 & ZS5 & ZQ5 & MU5 & WM5 & MI5) & HA5).
  clear HA5x.
  (* what the head writes keep *)
  assert (MU5' : munch ((lo, bv_unsigned (wz (usp + -96))) :: fp_of addr (giO2 pi po)) m m5).
  { eapply munch_weaken; [|exact MU5]. intros xq Hxq. destruct Hxq as [_ Hxq].
    pose proof (outside_in _ _ _ _ Hxq (giA_in_O2 pi po _ giA_self_owned)) as Hn. unfold GZ_STATE_SIZE in Hn.
    cbn [outside]. split; [lia| exact I]. }
  destruct (Lown c s m m5 _ _ tp lo Henv0 MU5' WM5 MI5) as [Henv5a Hfr5].
  assert (Henv5 : envA Σ2 c s m5 (giO2 pi po) (wz (usp + -96)) tp lo)
    by exact (conj Henv5a (conj Htp (conj Hlive (conj Hcl (conj Hcf Hbd))))).
  assert (ART5 : ART RT Σ2 m5).
  { apply (ART_of_munch RT AF Σ2 m m5 _ lo HART ltac:(rewrite SP2; exact LOW) MU5 WM5).
    apply wclient_cons; [| apply wclient_nil]. intros y0 Hy0. right; right; left. exists A, 248.
    split; [exact INA| lia]. }

  assert (PM5 : giA_pm m5).
  { apply (giA_pm_munch m m5 _ PM MU5 WM5). eapply Forall_impl; [|exact Hout].
    intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from]. unfold GZ_STATE_SIZE in Hxy. split; [lia| exact I]. }
  assert (Bi5 : u8arr bsegs m5 (addr pi) bsi).
  { apply (gk_u8_munch _ m m5 _ bsi Bi MU5 WM5). cbn [disjoint_from]. unfold GZ_STATE_SIZE in Dpi.
    split; [lia| exact I]. }
  assert (Bo5 : u8arr bsegs m5 (addr po) bso).
  { apply (gk_u8_munch _ m m5 _ bso Bo MU5 WM5). cbn [disjoint_from]. unfold GZ_STATE_SIZE in Dpo.
    split; [lia| exact I]. }
  pose proof (Lmono c s s m m5 sp (wz (usp + -96)) [] [] Hfr5 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr5.
  (* B: no memset; on to deflateInit2_ at GZI_MS *)
  eapply (giA_dinit pb Σ2 PMb mob pi po bsi bso s m5 F fc);
    [ exact Hfd | exact Hms | exact Hli | exact Hlo | exact HA5 | exact FR5 | exact Henv5 | exact ART5
    | exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr5) | exact GH5 | exact ZS5 | exact ZQ5 | exact PM5 | exact Bi5 | exact Bo5
    | exact Hd | exact Hr | exact Hfc | exact FRS2 | exact SP2 | exact VS2 | exact CR2 | exact LV2 | exact LK2
    | exact Hdir ].
Qed.


(** malloc(want * 2) returned [in], a compressing write: in = it, the direct test, malloc(want), then [giA_out]. *)
Lemma giA_comp : forall (pb : list byte) (Σ1 : rts RT) (PMb : Model -> Prop) (mob : Model) (pi : ptr) (bsi : list byte) (s : St)
    (m : mem) (F : bvmap 5 word) (fc : bv 32) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (cf : config),
  fdfs_only PMb -> mat_stable PMb -> Z.of_nat (length bsi) = g_want g * 2 ->
  ASTA RT Σ1 (pin PMb mob) (eq (MS (mkR (wz GZI_M1) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz A) (wz (A + 44))
                                      (wz (addr pi)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (wz SHB)
                                      (wz ((A + 44) ≫ 3 + SHB)) s8 s9 s10 s11 t3 t4 t5 t6)
                                   F (wz GZI_M1) fc None m (seg_rom bsegs))) cf ->
  rw_cells bsegs m (bv_unsigned sp + -96) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  envA Σ1 c s m (giO1 pi) (wz (bv_unsigned sp + -96)) tp lo -> ART RT Σ1 m ->
  frame c sE s mE m sp [] ->
  rw_cells bsegs m A (hd nxt 0 inp outp) -> rw_cells bsegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) ->
  rw_cells bsegs m (A + 184) [CB 64 jz] ->
  giA_pm m -> u8arr bsegs m (addr pi) bsi ->
  ivs_disjoint (fp_of addr (giO1 pi)) -> Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr (giO1 pi)) ->
  frm0 fc ->
  rt_frames RT Σ1 = rt_frames RT Σ -> rt_sp0 RT Σ1 = rt_sp0 RT Σ -> rt_vsh RT Σ1 = rt_vsh RT Σ ->
  rt_credit RT Σ - 134217728 <= rt_credit RT Σ1 ->
  (length (rt_live RT Σ1) <= length (rt_live RT Σ) + 1)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ1) (owned (Some g)) (giO1 pi) ->
  g_direct g = 0 ->
  implMA (gbind gops (gmalloc gops (g_want g)) (fun pout =>
            match pout with
            | None => gbind gops (gfree gops (Some pi)) (fun _ =>
                        gbind gops (gz_error gops (set_in {| b_ptr := Some pi; b_data := map bv_unsigned bsi |} g)
                                      Z_MEM_ERROR (Some msg_out_of_memory)) (fun g' => gret gops (g', -1)))
            | Some po => giA_mout pi bsi po
            end)) s giA_Q cf.
Proof using Hrng Hdisj Hmsg Hfields HAlo HA16 Hmsgok Hz0 Hain Hmode Hs0 HgfE HlvE HcrE HfkE HlenE HceilE HcallE HartE HenvE ERRA DINITA FRESHA FREEA MALLOCA Hheap HlawA Hres HPHI0 CRD fk_of Hnobs AF Hzrd_weak Hzrd Hlaws client Hstk Hcpcd Hcpcf Hcpcm Hpce cfk_of cstack_of cpc_of stack_of pc_of gbind_mbind gret_mret.
  intros pb Σ1 PMb mob pi bsi s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 cf Hfd Hms Hli HA FR Henv HART Hfr GH ZS ZQ
         PM Bi Hd Hr Hfc FRS1 SP1 VS1 CR1 LV1 LK1 Hdir.
  pose proof giA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof giA_zparts as (Hwant & Hw32 & Hgok).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hstk as (_ & Hs2 & _ & _ & _). pose proof Hres as (_ & _ & HCRD & Hcre & Hcr & Hlv).
  set (usp := bv_unsigned sp) in *.
  assert (ESP1 : bv_unsigned (wz (usp + -96)) = usp + -96) by (apply unsigned_lit; ul).
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as STK. rewrite ESP1 in STK.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof giA_owned_out as Hout. pose proof HAlo as HAlo'. unfold GZ_STATE_SIZE in HAlo'.
  pose proof Hr as Hr'. unfold giO1 in Hr'. unfold fp_of in Hr'. cbn [map] in Hr'.
  inversion Hr' as [|? ? Hpi_r _]; subst. cbn [fst snd] in Hpi_r.
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as HHB. unfold giO1, fp_of in HHB. cbn [map] in HHB.
  inversion HHB as [|? ? Hpi_lo _]; subst. cbn [fst snd] in Hpi_lo.
  assert (Dpi : addr pi + g_want g * 2 <= A \/ A + GZ_STATE_SIZE <= addr pi).
  { pose proof Hd as Hd'. unfold giO1 in Hd'. unfold fp_of in Hd'. cbn [map ivs_disjoint fst snd] in Hd'.
    destruct Hd' as [Hd1 _]. rewrite Forall_forall in Hd1. pose proof (Hd1 _ giA_self_owned) as H.
    cbv beta in H. cbn [fst snd] in H. lia. }
  assert (INA : In (A, 248) (rt_live RT Σ1)).
  { rewrite Forall_forall in Hlive. apply (Hlive (g_self g, GZ_STATE_SIZE)). unfold giO1. right. left. reflexivity. }
  assert (Mw : mcost (g_want g) = 134217728) by (apply giA_mc_small; lia).
  (* in = it; the direct test; to malloc(want) *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 PMb mob _ _ cf Hms HA).
  { intros ms <-. eapply (gi_w2c RT AF);
      first [ exact HA0 | exact giA_A8 | exact HAh | exact HART | rewrite SP1; exact LOW | exact INA | exact FR | exact STK
            | exact USPH | exact LOS | exact HAlo' | exact GH | exact ZS | exact MI | exact Hdir | lia | ul
            | exact (addr (g_self g)) ]. }
  intros c3 HA3x.
  destruct (ASTA_unpack RT Σ1 _ _ c3 HA3x) as (ms3 & (m3 & w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 &
                                                    w5 & w6 & -> & FR3 & STK3 & GH3 & ZP3 & MU3 & WM3 & MI3) & HA3).
  clear HA3x.
  assert (MU3' : munch ((lo, bv_unsigned (wz (usp + -96))) :: fp_of addr (giO1 pi)) m m3).
  { eapply munch_weaken; [|exact MU3]. intros xq Hxq. destruct Hxq as [_ Hxq].
    pose proof (outside_in _ _ _ _ Hxq (giA_in_O1 pi _ giA_self_owned)) as Hn. unfold GZ_STATE_SIZE in Hn.
    cbn [outside]. split; [lia| exact I]. }
  destruct (Lown c s m m3 (giO1 pi) _ tp lo Henv0 MU3' WM3 MI3) as [Henv3a Hfr3].
  assert (ART3 : ART RT Σ1 m3).
  { apply (ART_of_munch RT AF Σ1 m m3 _ lo HART ltac:(rewrite SP1; exact LOW) MU3 WM3).
    apply wclient_cons; [| apply wclient_nil]. intros y0 Hy0. right; right; left. exists A, 248.
    split; [exact INA| lia]. }
  assert (ZQ3 : rw_cells bsegs m3 (A + 184) [CB 64 jz]).
  { eapply rw_cells_transport; [exact ZQ| exact MU3| exact WM3|]. cbn [disjoint_from cells_size csize].
    split; [lia| exact I]. }
  assert (PM3 : giA_pm m3).
  { apply (giA_pm_munch m m3 _ PM MU3 WM3). eapply Forall_impl; [|exact Hout].
    intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from]. unfold GZ_STATE_SIZE in Hxy. split; [lia| exact I]. }
  assert (Bi3 : u8arr bsegs m3 (addr pi) bsi).
  { apply (gk_u8_munch _ m m3 _ bsi Bi MU3 WM3). cbn [disjoint_from]. unfold GZ_STATE_SIZE in Dpi.
    split; [lia| exact I]. }
  pose proof (Lmono c s s m m3 sp (wz (usp + -96)) [] [] Hfr3 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr3.
  (* malloc(want) *)
  rewrite gbind_mbind. apply (implMA_bindK nstep Hnobs).
  pose proof (MALLOCA (giO1 pi) (g_want g) ltac:(lia)
                       ltac:(unfold giO1; cbn [length]; pose proof giA_owned_len; lia)) as MC.
  unfold call_contract_Au in MC. rewrite Hcpcm in MC.
  eapply implMA_mono.
  { eapply MC. 16: exact HA3.
    - apply unwind_ok_ch. split; [rewrite unsigned_lit by (unfold GZI_M2; lia); exact giA_site_m2|].
      left. rewrite !unsigned_lit by ul. lia.
    - exact (conj Henv3a (conj Htp (conj Hlive (conj Hcl (conj Hcf Hbd))))).
    - reflexivity.
    - constructor.
    - rewrite ESP1. lia.
    - rewrite ESP1. clear - USP16. Z.div_mod_to_equations. lia.
    - exact Hfc.
    - exact (pin_fdfs_only PMb mob Hfd).
    - exact (pin_mat_stable PMb mob Hms).
    - exact ART3.
    - unfold call_ok. rewrite ESP1. split; [exact STK3|]. split; [rewrite SP1; exact LOW|]. split; [lia|].
      split; [lia|]. clear - USP16. Z.div_mod_to_equations. lia.
    - rewrite ESP1, (rt_ceil_vsh RT Σ Σ1 VS1). lia.
    - rewrite FRS1. lia.
    - rewrite Mw. lia.
    - lia. }
  intros rout s' cf4 (Σ2 & HC & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2). cbv beta.
  destruct (ASTA_unpack RT Σ2 _ _ cf4 HC) as (ms4 & (Hpost & Haft) & HC4). clear HC.
  unfold gz_post in Hpost.
  destruct Hpost as (x0 & x1 & x2 & f0 & f1 & f2 & f3 & f4 & f5 & f6 & f7 & x3 & x4 & x5 & x6 & F4 & fc4 & m4 &
                     -> & Hfc4 & Henv4 & Hfr4 & Hk4 & Hres2).
  destruct Hres2 as (po & -> & Ef0 & Hpo0 & Hpo1 & Hwo & (bso & Hlo & Hbo) & Dpo). subst f0.
  cbv beta iota in Henv4, LK2 |- *.
  cbn [ms_mem] in Haft. destruct Haft as (ART4 & MI4 & STK4). rewrite ESP1 in STK4.
  rewrite ret_pc_even in HC4 by (unfold GZI_M2; lia).
  rewrite Mw in CR2.
  assert (FR4 : rw_cells bsegs m4 (usp + -96) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
  { apply (rw_cells_agree_nw bsegs m3 m4 _ _ FR3). intros yq Hyq.
    apply (Labove c s s' m3 m4 (wz (usp + -96)) [] yq Hfr4); [rewrite ESP1; lia| exact I]. }
  pose proof (giA_in_O1 pi _ giA_self_owned) as HinA1.
  assert (GH4 : rw_cells bsegs m4 A (hd nxt 0 (addr pi) outp)).
  { apply (rw_cells_keeps _ m3 m4 A _ A (A + GZ_STATE_SIZE) Hk4 HinA1);
      [lia| rewrite gz_head_size; unfold GZ_STATE_SIZE; lia| exact GH3]. }
  assert (ZP4 : rw_cells bsegs m4 (A + 136) (zs_head ni 0 ti no ao to p1 p2)).
  { apply (rw_cells_keeps _ m3 m4 _ _ A (A + GZ_STATE_SIZE) Hk4 HinA1);
      [lia| rewrite zs_head_size; unfold ZSTREAM_PUB, GZ_STATE_SIZE; lia| exact ZP3]. }
  assert (ZQ4 : rw_cells bsegs m4 (A + 184) [CB 64 jz]).
  { apply (rw_cells_keeps _ m3 m4 _ _ A (A + GZ_STATE_SIZE) Hk4 HinA1);
      [lia| cbn [cells_size csize]; unfold GZ_STATE_SIZE; lia| exact ZQ3]. }
  assert (PM4 : giA_pm m4).
  { apply (giA_pm_keeps m3 m4 _ PM3 Hk4). intros iv Hiv. apply giA_in_O1. exact (giA_gzo_owned iv Hiv). }
  assert (Bi4 : u8arr bsegs m4 (addr pi) bsi).
  { apply (u8arr_keeps _ m3 m4 (addr pi) (g_want g * 2) bsi Hk4); [| lia| exact Bi3].
    unfold giO1, fp_of. cbn [map In fst snd]. left. reflexivity. }
  assert (Bo4 : u8arr bsegs m4 (addr po) bso) by (split; [exact Hbo| rewrite Hlo; exact Hwo]).
  pose proof (Lmono c s s' m3 m4 sp (wz (usp + -96)) [] [] Hfr4 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr4.
  eapply (giA_out pb Σ2 (fun _ => True) (cfg_model cf4) pi po bsi bso s' m4 F4 fc4);
    [ exact fdfs_only_true | exact mat_stable_true | exact Hli | exact Hlo | exact (asta_pin RT Σ2 _ _ cf4 HC4)
    | exact FR4 | exact Henv4 | exact ART4
    | exact (Ltrans _ _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr3) Fr4)
    | exact GH4 | exact ZP4 | exact ZQ4 | exact PM4 | exact Bi4 | exact Bo4
    | exact (conj Dpo Hd)
    | apply Forall_cons; [exact (conj Hpo0 Hpo1)| exact Hr]
    | exact Hfc4 | rewrite FRS2; exact FRS1 | rewrite SP2; exact SP1 | rewrite VS2; exact VS1 | lia | lia
    | exact (live_keep_trans _ _ _ _ _ _ _ LK1 LK2) | exact Hdir ].
Qed.

Lemma giA_direct_in : forall b, g_direct (set_in b g) = g_direct g.
Proof using. reflexivity. Qed.
Lemma giA_want_in : forall b, g_want (set_in b g) = g_want g.
Proof using. reflexivity. Qed.

(** The entry: the frame, malloc(want * 2), the model learning [in]'s bytes, then the direct test: [giA_direct] or
    [giA_comp]. *)
Lemma giA_entry : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (cf : config),
  fdfs_only PMc -> mat_stable PMc -> frm0 fc ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc GZI mE)) cf ->
  implMA (gz_init gops g) sE giA_Q cf.
Proof using Hrng Hdisj Hzz Hmsg Hpath Hfields Hzs Hhead jz p2 p1 pad1 pad0 ao rst past eof how to ti no ni skip start outp inp nxt HAlo HA16 Hmsgok Hout0 Hz0 Hain Hmode Hs0 HgfE HlvE HcrE HfkE HlenE HceilE HcallE HartE HenvE ERRA DINITA FRESHA FREEA MALLOCA Hheap HlawA Hres HPHI0 CRD fk_of Hnobs AF Hzrd_weak Hzrd Hlaws client Hstk Hcpcd Hcpcf Hcpcm Hpce cfk_of cstack_of cpc_of stack_of pc_of gbind_mbind gret_mret.
  ltac2:(KReplay.run1z (kr_t_PGzinitB ()) [] "#=06p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2p'3p'4p'5g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%Ig002;Q!tA$2gS1;!t8$!t0&<O1Q1:O2S1=Q10Q11Q17!s@%>g003LS1?p-0pB1000g004BS1@g0057S1Af1O1g006XS1Bf2!s2$89S1Cf4!s2$9QS1Dp,2RTp,2Σf4g00:mS1Eg00;GS1Fg00<NS1Gp,2rap,2spp,2gpp,2tpfDfCfBp,2s0p,2s1g00=nS1HQ19p,4addrg00>Tp,3ptrp,2DSp,2ISp,1gO4S1IO1S1JO2S1KfAf@f?f>f=f<f;p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1f:f9f8f7f6f5g00@1S1Lp,2mEOSO2f3O5g00APg00C?S1Mg00CZS1Ng00D6S1OQ!tV%PQ1MQ!s<%TS1QQ1Jg00E1S1R!xm-;!s%-!wg&SO1S1TO1S1UO1!s$%S1VO2S1Wg00EOS1XQ!sj&!sX&Y!s6$!sn+<O1S1ZO1S1[O1S1\O1S1]O2S1^O2S1_Q!u$$ElS1`Q!tZ0!s%_;!s%:!sA>!s%%UO1S1a!u_'!s$oS1bp,2loO2S1c!wR$`!s6$g00FHS1dg00FeS1e!yw$2spO2S1f!v07!wa,gO1S1hO1S1iO1S1jO1S1kO1S1lO2S1mO2S1n!t8%Q1QQ!st&!~#$oO2g00GOS1!t6$q!sL$Eg00I1S1rg00IOS1s!sY$oO2Q1OO3S1t!sr'dg00IoS1u!|k,O2S1vg00KMO2!u]+w!tH%!u]'LnS1xO2S1yQ!tk%zO2S1{O2S1|O2S1}O2S1~O2S20O2S21O2!t?$PQ21g00NNS22g00OlS23g00QIS24p,5nstepg00RfS25p,2Stg00THS26g00Th!}W3O3S27Q1rO2S28g00VEg00WdS29!sb$O1!~054gops!~7$6S2:p,2sEg00Y=S2;f6O:f0!tr%!t{$_Q20Q22Q23Q!tl,Q!tg&Q28Q!sg&Q2;f:!sb%!sY$1MQ1cQ1~!sbK>!sb%!sY$1MQ1nQ1}!sbKB!sb%!sY$1MQ1qQ1|!sbKF!sb%!sY$1MQ1tQ1{!sbKJ!sb%!sY$1MQ1wQ1z!sbKN!sb%wQ1zg00Zh!sg$MQ1NQ1Og00\ZS2<!#7292=O2Q1NQ2=Q1XQ!#4L%2Q1TO1S2>O1S2?O2S2@O2S2AO2S2B!{N&2=!#4?B!#3/5S2CO1S2DO2S2Eg00^7!te;FO2S2G!{K%2BQ2G!v&KSO:S2Hf0!s\&1MQ2EQ2F!seKWO:S2If0!s\%p,5Hlawsg00_XQ23!sX$!u%+Cl!#;3%p,3envp,5framep,6clientO8!#7e$a:!sa83envO5S2J!sL%b_!sL@K!sL%d@!tR@O5S2L!sP%eg!ss:4S2M!sI%gI!uJKO7S2N!s[%i0!s[CO6S2O!sS%jR!uK@P!sL%l3!sL<!tO+6S2Q!sT%m\!sQ&!sK$!sE&3S2R!sE%oD!sE9S!sE$10m!sE9T!sE%2U!sE9U!sE%4>!vMB!xi'6S2Vg015f!uPD!sZ,7S2WO2S2XO2S2YO2S2ZO2S2[O2S2\O2S2]O2S2^O2S2_O2S2`O2S2aO2S2bO2S2c!{JK\O:f0Q2JQ2c!|-$KQ2b!sbK`!sb%!sY$1MQ2LQ2a!sbKd!sb%!sY$1MQ2MQ2`!sbKh!sb%!sY$1MQ2NQ2_!sbKl!sb%!sY$1MQ2OQ2^!sbKp!sb%!sY$1MQ2PQ2]!sbKt!sb%!sY$1MQ2QQ2\!sbKx!sb%!sY$1MQ2RQ2[!sbK|!sb%!sY$1MQ2SQ2Z!sbJp+01A!se%!s\$1MQ2TQ2Y!seNE!se%!s\$1MQ2UQ2X!seNI!se%!s\$1MQ2VQ2W!seNM!se%VQ2Wp,5HenvEg017PS2d!}pB7cl_livep,9cl_!}Q$s!#CI+p,1c!t6$p,2mEg0193!#:Y47dblocksp,7i!s0%g01:TS2eQ27p,1gO2O6S2fp!#Md%tp!#D<$@Q1M!tU'!t5/Q!sQ57S2gQ1MQ1EQ1:!s>$Q1HQ19g01;6O2O3S2h!#4Y$<XS2iQ26!tu%!#C[%jQ2jg01=9S2kQ26Q1!s?'lg01=PS2m!s9%!#O+'1>0S2n!sj+f0O3O1g01>MS2o!s=14g01>jS2p!#Fw/2qO3i202pnpB0120S2rQ2fO3S2s!tv%@IS2tQ2l!wH/1cO1Q2qO3S2u!xt$t!t{%g01@bS2vO2S2w!wo11c!tf$AAS2x!tO1yO3S2zg01BbS2{g01C<S2|Q2lQ2qO2S2}g01C\S2~Q!s<$!tV3O2S30!sA$jQ2fO2S3!s9$2O2S33O2S34O2S35O2S36O2S37!zlNR!zl%gQ37!u]$hQ36!seNV!se%!s\$1MQ2sQ35!seNZ!se%!s\$1MQ2uQ34!seN^!se%!s\$1MQ2zQ33!seNb!se%zQ33p,6HcallEg01D3S38!}-/2mE!{k'loO5!yK%ERS39!#<I$!sE$loQ1fO4S3:Q!#Gc%!#NK$yQ1!wy$;Q!#IB%tO2S3<O2S3=O2S3>!u#Ng!u#$3:Q3>!t3&3=!seNk!se$!s\%1MQ3;Q3<!seNo!tL%!s\$!uB'!seM23!tL%qQ1tp+01H!#3oBfRO8g01FlS3?!w-'O2p,4Hstk!v|'QQ1lQ1xO2p,8stack_ofg01HHS3@!|G%A!sQ/p,9c!sM-IkS3BO1!sd0Q!s_'C!s_>KR!s\;D!s\>M9S3E!s_;F!s\-!uA/N`S3G!s[;HO2S3IO2S3JO2S3K!#Kt$3AQ3K!w`N9!xG%!s\$1MQ3CQ3J!seN=!se%!s\$1MQ3DQ3I!seN!#>'$!s\%1MQ3FQ3H!seN!#>'$!s\$p,4Hres!~i${p,6cf!vK%EO1p,5f!vX0L!sL'!s>'G!sK6M!x;'Op,3CRDO2S3N!s:-5cr!sb'O2S3O!xj-Qg01PCS3P!#R0,!s%_8O!#]J63Q!s=7O1S3RO1S3SO2S3T!u2'!t~2!s5,!ud&UQ2{Q2~g01P`S3VQ!s%4g01Q?S3W!t0%XO1S3YO1S3ZO1S3[O1S3\O1S3]p,5lv!v7/^!s8,!t:&_O2S3`O2S3aO2S3bO2S3cO2S3d!xr$LQ3c!xrN!#W`$!s\%1MQ3MQ3b!seN!#Wc$!s\%1MQ3NQ3a!seN!#<1$!s\%1MQ3OQ3`!seN!#<1$!s\%1MQ3UQ3_!seN!#<1$!s\$g01Q^Q2iQ2lQ2l!zK&2o!#B-$f0O3S3e!#a3%g01SSS3f!zm'Jg01SmS3gO2S3hQ2n!s[/iO2Q1`Q3eQ1JO2O2O2S3ji212ivpB0121S3kg01UQS3l!#Ei&!#CC&Vl!#E{F!#`L%3mO3S3nO3p,4HAlo!tD$h!u%&Q1f!#B^$XJQ1:!#EJ$f0O2S3op,2spg01X!#9:$O1O4!#Eu'spQ3oO3g01ZQS3pQ1Qf1g01\5S3qQ1kO1S3rO2S3sg01\SS3t!up$fO2S3u!sk$rf1Q1fO3S3veQ3vg01\mS3wQ3_!v['RQ1SO1S3xg01]TS3y!{g11S3zO2S3{Q!s@/@!s@%|O2S3}g01^4S3~Q2vQ1rQ2{Q3yQ1`g01^YS40Q3^Q3{g01_;S41Q2v!s%&!wj$!v3%_aS42Q3y!s%&1Qg01`AS43Q3]Q3xQ!uN%3x!~V$!tk,Q3z!sA'zO2OB!tn0Q3|!sC'|O2S44O<S45f5O4Q3}Q3wQ33!wh$yQ2}O1S46Q1Q!tN$0O1S47!s1$1O1S48O2S49O2S4:Q!u[4Q40Q2}Q46!t:&46O2S4;Q32Q49Q!ue7Q!u`1Q43Q30Q47!sg'7O2Q31Q48!s7'!tN$<OBO<S4=fnO4Q4:Q3w!#5F$Q2|Q2wQ2yO2S4>!#8R24?g01`dS4@!{k%!uX%4>O1S4A!x?%!sV-1S4BO2S4C!sK$!sh&D!uj94?Q4C!uVK4>Q4A!uE'AO2S4E!tH0Q4B!sD'!tO$FOBQ4@!tT'!x4'!tb,GO<p,4HfkEO4S4HQ4D!x>$d!#3;%3y!#<,0O1S4I!t%&J!sJ-!#<',O1S4K!sI&L!#6E%!#5d$!#5'%}O2S4MO2S4NO2S4OO2S4PO2S4Qg01bFS4R!#7h%4JQ4P!vR8!tc1Q4I!uj'I!{=$!v,14FO<Q4R!#7~%4LQ4O!s{:!u<-Q4K!sz'K!sz?NQ3aQ3NQ4Ng01boS4S!s:$NQ3tp-0Q3NO2Q1E!s1%Q3NO3eO3!s_$OQ3`Q3OQ4MQ4S!s5$O!sZ'O!sZ,OQ3O!sZ,UQ3_!va%!sZ$U!s%$!sZ%U!sZ,UQ3U!sZ&5O6!s$'!#AJ%O4S4TQ!w1$cUS4U!}O&V!#@X$!|0&WQ4U!yF%!s<%!yF-X!sA$!{\$Y!sZ'!zE$ZQ4U!#5'24[!sg'|O2S4\!sI%!|51]!sl'!yG$^!sl0!yd&_!sl'zO2S4`Q4U!#3`%a!sb'7O2S4b!t,0!sb&c!sI'KO2S4dQ4U!#4R%e!s?'6O2S4f!sb$!{P3g!sJ'IO2S4hg01d:S4iQ1JQ1oO2S4j!sG&1JO2S4k!s4'!sB$l!s4's!sV,mO2S4n!$%[$!s+%S4og01dkS4pQ1YQ1]O2S4q!#p>$Q1YO2S4r!so']!#p-$1OQ1^O2!sf's!s/'t!sN'!s\$ug01eSS4vg01eoS4w!t,%f1O3pB0000i222HapB0122S4xQ4uQ4v!si'^O2S4y!tw+!sI$zQ4ifC!#y_%`Q1OfCO2Q!u^-fE!sC$!ti'!s+%Q!uO&RQ18O1S4{O2S4|Q!uL+4{!uL,XQ1Y!s7$S4}!uW,~!s/&50!tr&!uB%4{!uB,!u<&51!u<0!sk,!u9&52!t\&2?O2S53!tT,2?!tT+2@!tI+54!s/'5!tI02?!tI56!tI02@O2S57!tL18f1Q3tg01fSS59g01g9S5:!wy'O2Q4reS5;O1S5<Q54f4Q!s3%=Q4~f8!s3&>Q4sQ!#>-,gZS5?g01h:S5@g01hfS5Ag01iRS5B!sI%j;S5CQ1rQ3ZO2S5DQ!s?$Q!s:&XO2S5E!s4'WO2S5FO3O3g01jdS5GO2g01kPS5HQ5@O1!s?$l0S5I!s5$g01lPS5J!t8%lnS5KQ1rO1f1Q!s;$Q!s6'3!s6'!sQ&mLS5LQ1rf2O2S5Mf3!sP'O4!sR,!sb,!sQ$3O2S5NO4!s$%g01mjS5O!sJ$g01nHS5Pg01nlS5Q!s;'oWS5Rg0206S5SQ5Sg020VS5Tg0216S5UQ!sQ&Q5RQ!sG$Q!sB%ZS5V!tw$22ES5W!s1&hS5X!w@$!$,[$4O1S5YO1S5!vw$[g023KS5\!sI$RQ3QO1S5]O2S5^O3g023nS5_g024US5`!uW$!st%!uN$aQ!s_&lO2S5bO3S5cO4g0258S5dO7g025XS5eQ5SO1Q5P!u07Q!uG9Q!uB$Q!u=$Q!t7,oO2S5fO3S5gQ5_!s<'!#QY`3RO1!s$KS5hO2S5iO4Q5dO7Q!uR`!u3%bO2S5j!uD$[!s}nOO2S5kg026:S5l!w}'UO2!t22g026aS5m!t7Vk!u'$!wh13rO2S5nO3S5o!t8+!sl@oQ5lg027ES5p!u6-YO2S5qQ19O3S5r!sq&O7O8!s$%g027h!s},TO2S5sg028Jf0f2Q3tg029<S5!s-$\S5uO2Q1EQ!s6$:<f0f2O2Q5uO3dg02:h!vQ%f1O3O4S5vi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x2!s4$7i284__x3!s4$8S5wQ!#GQ'1`Q1Qf1Q!|~%xQ1df0!|Z$!#H}&f1!#:Y$5h!s8&b!#3V$y!#8F$f5!#^r$!#:k%Qf4!wE&z!#8h$5zQ4}!#:{2!s+2126!s+$7!s+$8S5{f0Q1J!#cL$Lp+02[p+02dp+02lp+034O7i297__arith!uv$9i2:8__sat103!s8$:i2;!s8'0!s8$;i2<7!s8$98!s7$<i2=!s7&7!s7$=!s='>!s=&9!s7$>!se'?!sw'1!s8$?i2@!s8'2!s8$@!tI'A!s>'4!s8$Ai2B5cstr!tG%Bi2C!s5$!tE%Ci2D!s5$6!s5$Di2E!s5$5!s5$Ei2F!s5$!sq%Fi2G!s5$!u]%Gi2H!s5$!tO%Hi2I!s5$!tp%Ii2J!s5$!ux%Ji2K4cstr!s4$Ki2L5Hres!sC%Li2M5HfkE!s5%Mi2N5Hbd!s5&Ni2O4Hlv!s4%Oi2P7heq_us!zM%P!xs,3s!xi%3s!xi&e!{^%1rQ1eQ19!#Vy$!sM$O2Q3sO3Q2iQ2jQ2r!|,$IQ2jO1S5|f1Q2fO3Q2kQ2lQ!#u/&Q1JQ1VO4!#sd$5}!y]%fv!sb$|Q5H!se&~!#tS$60Q60g02;GS61!sG$~!s+$IQ2jp-0f0Q4vg02;cS62i2Q1ln10112Q0002!s%$!s#$i2R1e!|M$Rg02<@S63Q2ff0O6Q62g02<\Q5}f0O2i2S2H!vB%Si2T1H!s[$Tf0O!}P%TQ2jQ5|!uJ2!#[6%Q!#wN-1O3O1S64Q!#wL-1O3S65!us'66!vX+!s@%7!u{'?Q2jf3f2O3!va%!s=/4f3!s=&g02=;S68!sB$|!v5+Q5|f0f5f0i2U1p!v-212U12Q!v%%!sw&5f4O!v,+!t8$f4Q3mO3Q!t%%!uh%!t%%2jf0f7f1!s|E6f5!s|%1!s|%2jf6Q2m!v&+Q1IQ3gO4S69!uW%2jf7Q69O3f0!s5&8!s5$g02=XS6:Q2jQ69Q2j!tr&9!tr$S6;Q!vf/;O3Q!yk$12S!s+$T!#4V&012U!sa&8!sa$f0Q6;Q6:Q5|Q3m!xDH!t_$O1!xB/!s9%!x@'<Q67!tN4012QQ6<!|5,!tL$1i2V2H!#81$Vi2W2H!yy%Wf:f0O!#3Q$V!s8$Sf9!s8+S!zO/2!s00!sd&0f2!#Hv%12W!sf%!sZ%!tW%i2X1x!s1$Xf3f2f1f0O4n2002!x>%0102014112X!s7&00Q5|!vX&0!zN%!}m'!uR&2fO1f0Q3t!vc$fO2!ta'Q5}g02>6Q3PQ2=!#=$$6=Q!#b9'3!#b9$6>eQ6>Q!#b4$3}Q45f7!#_L-4:Q4=fp!#]O$!#ZM$4TQ4QQ4VQ!#Te,4XQ4YQ4ZQ4[Q4\Q4]Q4^Q4_Q4`Q4aQ4bQ4cQ4dQ4eQ4fQ4gQ4hQ4jQ4oQ4qQ4tQ4xQ!#OT$E!#OT-E!#OT1G!#OT653Q55Q56Q58Q!#L4$5!#L#$6?!#L#-Q1rQ5?Q5@g02?]S6@Q5FQ5A!#K`&F!#KU&[O2S6AO3Q5GO2O2Q!#KK'Q!#KF%!#JH11!#K+-!s+1LQ1rf4O2S6Bf4!#K3,!s2-S6Cf4!sV'N!s@1D!sQ%!sx/M!sn;O4O4S6EQ!#Kb%!#EPXa!#Hb+2D!#E@'S6F!#FO`!#L-'2!$T`$6!#qQ$6H!t=$!#K\$[Q5bO3S6I!tC+J!tCajQ5_Q6H!su+K!suakQ!#HS+;Q16O1!v>-L!t&,!sk>g02@IS6M!w1'qO3S6N!#Lu22CO1O1S6O!t-+!#GY&Q5sQ5v!~:$!#@M$!#@b$5!~f$6!s+$7!s+$8i2Y4__x4!s4$YQ!{h/1`f0!xK$S6PQ1`f3Q1df2!#Oh$6QO2S6R!#F$%!zv$S!#F$%6!}I%3Pf4Q1YO2Q6O!#EmN!s+$Y!#Ep,KQ2=p+02Rp+02gp+02kp+033O!#Cj$!#Di$?!s+$<!s+$=!s2-!#E%%!sJ-!#Di$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!#B^&g02@lQ6=O1S6TQ3SO3g02BIS6Up+02dO1Q1?g02C?S6V!$17,+02f!sg$FQ!$aC8p+036p+035p+034p!$aL'Q1K!v1$p+032p+031p+030p+02op+02np+02mp!$a&U!#J&&!w:$2jp+02ip+02h!wS$Q!$a7,S6Wp+02ep+02aO6Q!$cz-g02D^S6X!uY%!u}%eO1O2Q!s[&O5Q61!#u_'1:!sd0Q!s_%hf2!w#&!v>+f0!v;18p+037!vE%!v;3!vR&!vE<!v;Z!vy&!vE6!v;/!vL$O5i2Z2sp!|y$Zf0!#xj%6O2S6Yf5!vR2!ul&gf1!ul3Q6Y!um1!uh&!u[$!um3!uh>!u4$!umZ!uh8p+02h!um3fO5g02F!$9`'AF!#~k&p,5Hnobs!#~p6!{w'hf!us3!vS%7O2!xi~!xioQ1Fg02GYS6ZQ5I!$ms&5O1S6[O1S6\O1S6]Q6]Q6ZQ1:g02H3S6^Q6\O1!#f^%6_Q6_!sE%Q1:!s/~!s/>1!$G0$Ff@g02HUS6`g02IoS6!wX&g02KIS6bO2S6c!#Q1%1QfH!#WM$6d!wv/!$nA$Q1K!sN+Q1J!#`i,ZO1S6eO1S6f!#><$gO2S6h!sT&6=O2S6i!$nL-f4!x27!tg+LkS6jO2S6k!t?+g02NDQ6g!$m:&!$iA$6lO2Q6jO2O2S6m!xh9!#H['Op+03;!t3+NdS6nO2S6op+03:Q5eQ1:O1S6pf>g02PDS6qQ23O1O7O3Q1Mg02QhS6rQ23f>Q6dg02SFS6sf?!z~,!zXX,2raO>S6tO4Q1MQ39!t0$!$CA$6d!s;%!tE'1Jg02Tjg02VGg02Wd!$/+41gO4S6uO1S6vp,3nxtg02Y>Q!s9%wg02ZZ!s\;xg02\!$bX:6y!#Nw35IQ1rO1g02]R!s\;z!#T^${Q1OQ2=p,3inpp,4outpg02^oS6|!sa;}p,3howp,5startp,3eofp,4pastg02`NS6~!sb:70g02alS71!sG;2p,3rstp,4skipg02cM!sQ;3g02dj!sD;4g02fF!sD5!$SJ%1gO5S75g02g!wt8!uF$d0O5S76!s2%1OHS77O4S78!xj0!}+2!$r2$5!{o$79!#iz%7:O2S7;g02iAp,2niQ1Op,2tip,2nop,2aop,2top,2p1p,2p2O8S7<O4S7=!{K%j^S7>Q5?!#\J0dfHQ1lO2fHO4Q5HQ2lO1S7?O!$F~$f>!|1'l:S7@!$G=&!s=$3?!u5$!}Z$7A!$7N$!s$%i2[3t6'pB012[O2i2\3t5!s5%\O2i2]3t4!s5%]O2i2^3t3!s5%^O2i2_3a7!s5%_O2i2`3a!sq&`O2i2a3a!sq&aO2i2b3a!sq&bO2i2c3a!sq&cO2i2d3a2!s5%dO2i2e3a1!s5%eO2i2f3t!sD&fO2i2g3t!sD&gO2i2h3t0!s5%hO2i2i2m!s4%iO2i2j2pb!s4$jO2i2k3ms!sC%kp!#GA&ef0Q1F!#;y78!#;y29!#;~,!#;y26!#;~A!#;yYo!#;~;!#;y+f0O3Q61!u759!u73:!u<-!u737!u<B!u7Y!#Gz4!u<+!u7,!#>0$mVQ23Q1FQ6ZQ!#=v'!#=`~!#=`TQ6`Q6aQ!#=F-K!#=F$7B!#=F86hQ!#<hG6kQ!#<-H>Q!#;v$=Q6pf>Q!#;i0!#4Y'7BQ!#:m77B!s;%!#5/$7=!s+$!#3s6K!#3s$KO4Q!#3k0!#3H0!|[$[!s-&\!s-&]!s-&^!s-&_!s-&`!s-&a!s-&b!s-&c!s-&d!s-&e!s-&f!s-&g!s-&h!s-&i!s-&jO2S7C!s1$kS7Df0O3i2l2ms!s9$lg0!#6o$!#Gk%Q1JQ6vQ6wQ6xQ6yQ6{Q2=Q!#;%?Q70Q!#:E1Q73Q74Q75Q!#8{'!#8/,!#7}-p+02ag030Pp+02]!%49$9!wM$!#>T$!#<x/p,2n!#8q0ra!}rF!}o~!}o=!$]p%5HartEp+02If6fp!#d&+9!#d&$7EeS7FQ7E!#d,/=O4S7G!#d02vO4S7H!#d3~!#d3+K!$%`$7I!#d6%K!#d61M!#d65S7J!#d94Q!#d2-!#cP%!#cN2Mf1!#bT,7K!#azf!$,A-!%6|%2S7L!#`s$7M!#^x&7N!#^x'7N!#]xHS7O!#]a-1df1!#|b+f1Q6QO2S7P!#\x4S7Qf0f!%2P$!yD$O!t2%!#\Z~!#\ZQp+02Qp+02Yf:g032<!#Sf-!$fM+!{<%O5p,5Hheadp,3HzsQ!{/%!zw%!zg~!zg,7IQ!z2A!z/4L!#w-$2S7R!y|Dm!#e|[a!yu+S!zkElQ!$-5%qQ11Q2>O1O3!$-+'S7T!z_,T!z_C!zS$!%2W%f0O2S7UQ1Nf0Q2@!z^%!sB'!ux$VQ1Nf1!sB&!zm/f0!#dK%\O!$#~$!z`~!z`Sfbp$1Ef1!#ui$!#u/'lQ1@!#^#6if3O2!#Af~!#AfwI!#Af%W!#Af~!#Af,<!#Af%;!#Af@W!#Af9W!#AfII!#Af$I!#Af~!#Afe!s-$kf0O5g033dS7X!ym4jf4!ym~!ym{J!ym&Y!ym~!ym/=!ym&<!ymAY!ym:Y!ymJJ!ym%J!ym~!ymn1!$3>$ZQ1F!s%$MQ7Df0O1!#4l6k!$<O$!x?$0O2S7Zf2O5!sq&lO2!sm1C!si7lf6O2Q7Zf3!s_,!$j?If!$yk%!t+$!{O~!{OuM!{O&[!{O~!{O/@!{O&?!{OA[!{O:[!{OJM!{O%M!{O~!{Og!zE7nf8!zE%5O!$Db%!yg~!ygaA!yg6N!yg&\!yg~!yg/A!yg&@!ygA\!yg:\!ygJN!yg%N!yg~!yg{of9!#5q'1O2S7]f6O!%5TJf7O:f0!zA~!zAbC!zA6P!zA&^!zA~!zA/C!zA&B!zAA^!zA:^!zAJP!zA%P!zA~!zAh!yB~!yBaD!yB6Q!yB&_!yB~!yB/D!yB&C!yBA_!yB:_!yBJQ!yB%Q!yB~!yBe!#4[533f=!#4['5O2S7`f:!#4[L;O:!$RE%0!z?~!z?\F!z?6S!z?&a!z?~!z?/F!z?&E!z?Aa!z?:a!z?JS!z?%S!z?~!z?_!y1~!y1YG!y16T!y1&b!y1~!y1/G!y1&F!y1AbQ6sf@p!$/Kf!yx7b!yxJT!yx%T!yx~!yx]!#5167fA!#51'9O2f>!#5-L?!#5--!zr~!zrQI!zr6V!zr&c!zr~!zr/I!zr&H!zrAcQ6s!&&e-p!zrqc!zrJV!zr%V!zr~!zrW!yg~!ygPJ!yg6W!yg&d!yg~!yg/J!yg&IQ6pf?!yg9?Q7dQ6sfC!ygt?!yg&!$=}/?Q1JQ77!s917;Q7<!z5&!z%7W!z%%W!z%0?!u<%!$78,?!$78'?!z@/!zD~!zD:!#606;fE!#60'=O2fB!#60LC!#60,!{>~!{>IL!{>6Y!{>&e!{>~!{>/L!{>&KQ6pfA!{>9AQ7eQ6sfEp!{>sA!{>&e!{'/A!{>5A!{>DY!{>%Y!{>0A!{>4A!{>+A!{>~!{>@!z3~!z3GM!z36Z!z3&f!z30>!z3|M!z3&LQ6pfB!z39BQ7fQ6sfF!z3tB!z3&f!yx/B!z35B!z3DZ!z3%Z!z30B!z34B!z3+B!z3~!z3>!#6C6?fI!#6C'AO2fF!#6CLG!#6C~!#6C@!{,+O!{,6\!{,&g!{,0@!{,|O!{,&NQ6pfD!{,9DQ7gQ6sfHp!{,sD!{,&g!zr/D!{,5D!{,D\!{,%\!{,0D!{,4D!{,+D!{,~!{,8!yz~!yz>P!yz6]!yz&h!yz0Af=!yzzP!yz&OQ6pfE!yz9EQ7hQ6sfI!yzt!%xh%7h!yg/E!yz5E!yzD]!yz%]!yz0E!yz4E!yz+E!yz~!yz6!#5y6CfM!#5y'EO2fJ!#5yLK!#5y~!#5y7!zt+R!zt6_!zt&i!zt0Cf?!ztzR!zt&QQ6pfG!zt9GQ7iQ6sfKp!ztsG!zt&i!za/G!zt5G!ztD_!zt%_!zt0G!zt4G!zt+G!zt~!zt0!yi~!yi5S!yi6`!yi&j!yi0Df@f<!yixS!yi&RQ6pfH!yi9HQ7jQ6sfL!yitH!yi&j!yV/H!yi5H!yiD`!yi%`!yi0H!yi4H!yi+H!yi~!yi-!#5W6GfQ!#5W'IO2fN!#5WLO!#5W~!#5W-!zc+U!zc6b!zc&k!zc0FfBf>!zcxU!zc&TQ6pfJ!zc9JQ7kQ6sfNp!zcs!%0#$Q7k!zP/J!zc5J!zcDb!zc%b!zc0J!zc4J!zc+J!zc~!zc$!yX~!yX+V!yX6c!yX&l!yX0GfCf?!yX,;!yXmV!yX&UQ6pfK!yX9KQ7lQ6sfO!yXtK!yX&l!yE/K!yX5K!yXDc!yX%c!yX0K!yX4K!yX+K!yX~12d!#556KfU!#55'MO2fRO5Q2H!#4e~!z&,X!z&6e!z&&m!z&0IfEfA!z&,=!z&mX!z&&WQ6pfM!z&9MQ7mQ6sfQ!z&tM!z&&m!yo/M!z&5M!z&De!z&%e!z&0M!z&4M!z&+M!z&{!yG~Y!yG6f!yG&n!yG0JfFfB!yG,>f:!yGkY!yG&XQ6pfN!yG9NQ7nQ6sfR!yGtN!yG&n!y4/N!yG5N!yGDf!yG%f!yG0N!yG4N!yG+N!yGy!#4C6OfY!#4C'QO2fVO5Q2I!#4Cv!yq+[!yq6h!yq&o!yq0LfHfD!yq,@f<!yqk[!yq&ZQ6pfP!yq9PQ7oQ6sfT!yqtP!yq&o!y^/P!yq5P!yqDh!yq%h!yq0P!yq4P!yq+P!yqs!y6u\!y66i!y6&p!y60MfIfE!y6,Af=f9!y6i\!y6&[Q6pfQ!y69QQ7pQ6sfU!y6t!$s9$Q7p!x{/Q!y65Q!y6Di!y6%i!y60Q!y64Q!y6+Q!y6q!#3y6Sf]!#3y'UO2fZ!#OML[!#OMo!z0+^!z06k!z0&q!z00OfKfG!z0,Cf?f;!z0i^!z0&]Q6pfS!z09SQ7qQ6sfWp!z0sS!z0&q!yu/S!z05S!z0Dk!z0%k!z00S!z04S!z0+S!z0k!x}l_!x}6l!x}&r!x}0PfLfH!x},D!#:A%!x}f_!x}&^Q6pfT!x}9TQ7rQ6sfX!x}tT!x}&r!xj/T!x}5T!x}Dl!x}%l!x}0T!x}4T!x}+T!x}i!#4#6Wfa!#4#'YO2f^!#4#L_!#4#f!yw+a!yw6n!yw&s!yw0RfNfJ!yw,FfBf>f:!ywga!yw&`Q6pfV!yw9VQ7sQ6sfZp!ywsV!yw&s!yd/V!yw5V!ywDn!yw%n!yw0V!yw4V!yw+V!ywc!xlcb!xl6o!xl&t!xl0SfOfK!xl,G!#9f'!xldb!xl&aQ6pfW!xl9WQ7tQ6sf[!xltW!xl&t!xY/W!xl5W!xlDo!xl%o!xl0W!xl4W!xl+W!xla!#3]6[f!&-q&Ff]O2fb!#3]Lc!#3]]!yf+d!yf6q!yf&u!yf0UfQfM!yf,IfE!#GZ%!yfdd!yf&cQ6pfY!yf9YQ7uQ6sf]p!yfsY!yf&u!yS/Y!yf5Y!yfDq!yf%q!yf0Y!yf4Y!yf+Y!yf[!x[Ze!x[6!&@R%7v!x[0VfRfN!x[,J!#93,!x[be!x[&dQ6pfZ!x[9ZQ7vQ6sf^!x[tZ!x[&v!xH/Z!x[5Z!x[D!&I}$fr!x[0Z!x[4Z!x[+Z!x[Y!#3;6_fi!#3;'aO2ff!#3;Lg!#3;T!yU+g!yU6t!yU&w!yU0XfTfP!yU,LfH!#F]'!yUbg!yU&fQ6pf\!yU9\Q7wQ6sf`p!yUs\!yU&w!yB/\!yU5\!yUDt!yU%t!yU0\!yU4\!yU+\!yUS!xJQh!xJ6u!xJ&x!xJ0YfUfQ!xJ,M!#8X-!xJah!xJ&gQ6pf]!xJ9]Q7xQ6sfa!xJt]!xJ&x!x7/]!xJ5]!xJDu!xJ%u!xJ0]!xJ4]!xJ+]!xJQ!~q7cfm!~q+eO2fj!~qMk!~qL!yD+j!yD6w!yD&y!yD0[fWfS!yD,OfK!#E`+p!yD`j!yD&iQ6pf_!yD9_Q7yQ6sfcp!yDs_!yD&y!y1/_!yD5_!yDDw!yD%w!yD0_!yD4_!yD+_!yDK!x9Hk!x96x!x9&z!x90\fXfT!x9,P!#7}-!x9T4!x9/k!x9&jQ6pf`!x99`Q7zQ6sfd!x9t!'f{$Q7z!w~/`!x95`!x9Dx!x9%x!x90`!x94`!x9+`!x9I!~O7gfq!~O+iO2fn!~OMo!~OC!y3+m!y36z!y3&{!y30^fZfV!y3,RfN!#Dc+p!y3S6!y3/m!y3&lQ6pfb!y39bQ7{Q6sffp!y3s!'m@$Q7{!xx/b!y35b!y3Dz!y3%z!y30b!y34b!y3+b!y3C!x$?n!x$6{!x$&|!x$0_f[fW!x$,S!#7J-!x$T7f3!x$,n!x$&mQ6pfc!x$9cQ7|Q6sfg!x$tc!x$&|!wm/c!x$5c!x$D{!x$%{!x$0c!x$4c!x$+c!x$A!~,7kfu!~,+mO2fr!~,Ms!~,:!xz+p!xz6}!xz&}!xz0af]fY!xz,UfQ!#Cf+p!xzS9f5!xz+40!xz&oQ6pfe!xz9eQ7}Q6sfip!xzs!';R$Q7}!xg/e!xz5e!xzD}!xz%}!xz0e!xz4e!xz+e!xz;!wo6q!wo6~!wo&~!wo0bf^fZ!wo,V!#6o-!woT:f6f2!wo'1!wo%40Q6pff!wo9fQ7~Q6sfj!wotf!wo&~!w\/f!wo5f!woD~!wo%~!wo0f!wo4f!wo+f!wo9!}c7ofy!}c+qO2fv!}cMw!}c1!xi+s!xi5p+01A!xl%80!xl0df`f\!xl,XfT!#Bl+p!xlS<f8f4!xl'3!xl&2Q6pfh!xl9hQ80Q6sflp!xls!'D-$Q80!xY/h!xl5h!xlC!vY%1lO2!'h2$!xr/h!xr4h!xr+h!xr3!wg,t!wg9B!wg&1!wg0efaf]!wg,Y!#6H-!wgT!#e:$1!wg%4!wg&3Q6pfi!wg9iQ81Q6sfm!wgti!wg&1!wT/i!wg5i!wgGB!wg+B!wg0i!wg4i!wg+i!we3!}S443f}!}S+uO2fz!}SM{!}S/!sg$v!xd9D!xd$!xa0gfcf_!xa,[fW!#B%+p!xaS!#q_$3!xa%6!xa&5Q6pfk!xa06:Q1F!tq9E!zW&!tt1hfdf`!tt,\!#3B-!ttT!#`_%!tt%7!tt&6Q6pfl!tt,!%fP&!y-$m!tk&F!tk&3Q6sfqp!zeiS8!zh-m!zh&3!zU/m!zh5m!zhGF!zh+F!zh0m!zh4m!zh+m!zf/S85!zk97!{e%2S86Q7]f~!zjLp+01@O:S8!'9x+000i2m3ms!&qR$m!u[,lQ82Q6sfpp!~osl!w,&2!vr/l!w,5l!w,GE!w,+E!w,0l!w,4l!w,+l!~o3MQ84Q85!w3186!~-%!|99G!~+5jfffb!|6,^fZ!#BB+p!|6S!#pH%!|6%9!|6&8Q6pfn!~+-2!xl$!x>'f0!vX&o!ts&!&VD$Q6sfs!x4tp!x4%!t7%!%~M$!x'/p!x>5p!x>GI!x>+!%|s0p!x>4p!x>+p!x<3!tp%q!tp/J!tp4q!tp5q!tpGJ!tp+!%wv0q!tp4q!tp+qO!#9u?!}P$F!#9x&!z/9K!z/5nfjff!z/,b!z1/!z/T!#Yn%!z/%!%{^%4<Q6pfr!z//p+01C!#3xOD!#;g,!w_%s!w_/L!w_4t!w_5t!w_GM!w_+!%t-0t!w_4t!w_+t!yO1!t<%u!tO5u!tOGN!tO+!%nn0u!tO4u!tO+u!y-??!y|%!y-@O!y-5rfnfj!y-,f!y0/!y-T!#P/%!y-%!%rT%4@Q6pfv!y-3G!y-PH!%Sc-!w'$w!w>5x!w>GQ!w>+!%eO0x!w>4x!w>+x!xe5y!t:GR!t:+R!t:0y!t:4y!t:+y!xP=C!yD%!xP@S!xP5vfrfn!xP,j!xR/!xPT!#U[%!xP%E!xP&DQ6pfz!xP3K!xPPL!xP4{!w%GU!w%+U!w%0|!w%4|!w%+|!x;,!s};V!s}+!%U^0}!s}4}!s}+}!w~;G!xp%!w~@W!w~5zfvfr!w~,n!x$/!w~T!#?A%!w~%!%Z/%4HQ6pf~!w~3O!w~PP!w~-!vl;X!vl+X!vl/p+01@!vo3p+01!%J7'!s3%!wr'!sJ0B!sJ/B!w?9K!x/%!w?@[!w?5~fzfv!w?,r!wA/!w?T!#<Q%!w?%!%H:%4LQ6pp+01C!wB3S!wBPT!wB/!v<0D!v</E!v<9Np+01Y!v<A^!v<4!w5$f}fy!v?,ufqfmfi!#W;$!v?T!#Wb%!v?%!%<P%4O!v?&F!v?3VO5g035E!uD'!&NH/+01G!z@9!%3B$S88!s3$!zC,lo!&W;,3nf6f2g036gQ!sP&Q7?Q2qQ2y!#?l%!&Jo$`!s|&!%,U$S89f0O2Q1Nf0!s<$O2O2g038IS8!#_g$!#xO$f1O2S8;!&K,$1pO2O2S8<Q3fg038cf1O1!s2%:HQ2qf1O2!s5%;gQ2yf1!sy$=H!s2&!#4p%!&Y6&p+01a!&Y9$8=eS8>Q8=!&Y9-p+01eO4S8?!&Y<1p+02^O4S8@!&Y?~!&Y?'p+023!&YB$8A!&Y5$!s9$!&YE0p+025!&YH68B!&YHA!s%%5?Q5@!'>I+6A!'c40YO2S8CQ5FO3S8D!'>W%!s[3!sR&\O2S8E!s:'D!s[&F!s[+!'?2&!'?44!s+-!'>Q$!'=|'2!s2-!'?c2!'>]&6D!'>K2!&TNv6IQ5_Q7L!'[_G7LQ5l!'^R+!'^Tb!']='^O3Q5_Q!'>h'!s}g[Q5f!s}%!'aQi!'aF$!&Wo'8G!'?dl7!'?_+8H!s},!&YeVa!x=0S8I!x@H!v@'!'@$+!'@&N!s+$!'?z1MQ1`Q6Q!'5l$Nf1f!#BN%`Q!'_<$3!#66%JO!'_?&4!'_?,!'_5'7O2S8K!su%f5!'@B$Nf6!sL$O!'@<>!'@BC+029fI!#7<$H!#C%&4Pp+04Xp+04`O!&[&$!&[0~!&[0QQ8<eO3i2n2H!'Q$$!+PP$Xg03?0!#:B,O3O8O<g03@QS8L!#>3+p+01GO3p+03M!+Fm0p+01H!+Fr&!#></!%E,%8MO2S8N!#>=$,!&f,%lQ6:Q1rQ8M!xa+!vn%0!xC$f0!+4g$8OO2i2o1z!t|$o!#:P/`!#:P%PeQ8P!#:M2d!'Qj3p+02]!'Qm~!'Qm,p+022!'Qp,!s6$!#:D44!'QvG!#:A2!&lf>NO4S8Q!&la_7Lg03AlS8R!'LO,3O1O2S8S!#5dI!&lw,!#48\!#73$7LQ5nO3S8T!#9]G8TQ5_Q!tw+!#4C$!#4=L!#44,!+;v$f2O3Q7!'ei%f2Q1Qf3!{=&U!xL%8Uf4!#3W5!#3E1!{7$p+028!{M%Gp+04SO!'he$!#3-~!#3-R!'g~$8N!#GV$^O6g03BS!#G=289!#F%$!#G0$S8V!sG2!#Fn%fO4Q!+B#1!'gq$8WO3S8X!#3G,1rg03D6S8YQ8X!~d%Mg03ETS8ZQ1MQ!#Fx'!$%>$1Q8YQ8W!#8r$MQ!sJ%!#H$'!%@@$S8[!'Jn$Nf!uC$!$4e$1Q4vO2f0!sZ+!wW%3!sO%3!t/34O2g03EmS8\!t43!%4%$S8]!&\G$Nf5!s<$!t4+!#4\/f!#4\%^eS8_Q8^!#4_2jO4S8`!#4b5cO4S8a!#4e~!#4e/8!#H-%b!#4h+8!#4h4:!#H-7c!#4k-g03FHS8dp+02;!#5b$8Z!v-%Q1o!,'o$8eO1S8f!vD+2<Q1QQ3PQ1og03FiS8g!s<&!t<$!tK&!s5%S8hO2O3!tJ%g03GFS8i!sE'Q3tQ59g03GmO2S8j!+1V&!s^$keS8!#qj%!uJ%8h!x-$Q8h!t7'63g03HSS8mp+02=!s_&neQ8nQ8dQ!+5e&8oQ!u4'!s:$!u2&Q8g!sI'O2Q4m!tv,S8pQ8!+6}%Q8lO3S8qQ1MQ4nQ1NQ4m!sZ&S8rQ63Q8m!t8,seS8tQ8sf0Q4vQ4uf8f0f1O2i2p1!+5Z$pS8uQ4uQ5!#3y$pS8vf9!'d%$8wQ54f3!s`&>!s`%!s['!+67$y!s['yf?!s[&z!#M021!#M99!#L\%]O2S8{!s:&8EQ!+1<$!#M67!#M'/!sd%VQ3W!#9\$|!s]-!#M8G!#Lm&7!'eF55O2S8}f7!'%J,8~!sP,!sJ$6O2S90!sJ091O4!#N':!#N`4B!sb12!s513!tg3!t}&!+2s&7O2S94O4!s\/!s43!#=iC!s=8g03J7S95!#<qUfQ8RQ5k!#<6&6S96!'c]GQ5a!s`$W!v7$!'cd$f!'fs0;Q1gO1S97O1O1O2O3!',1,2Q5YO1S98!xy$99!&}T+8!#MJ`!td%!t6$6fO2S9:!#@ZI!v\;!#S7VH!#S7S!tu+O7O6!ux`99!x@0S9;!su`!'ku%c!vdJ!'k7D!'jU,!w9n5c!#WJTa!w9-!#R2+!#R6Vi2q4__x!sF%qi2r4__x!sN%ri2s4__x!sV%!#6f98eQ6!+CQ&9<!#Ej&!#9^'!#3@$=f5O2S9>!#9Z&!#F9'6!#;&&f4!#@m'f7!#:~$2!sR07Q1OO3Q1`f6Q1df4!#@g$9?!#L-%b!t7%@!#S_%9O2S9!+nK'df7!sU$f8!t1%8!t12!s+P!#S{7!s+$q!s+$r!s+$sf0Q!#>X$H!#M{%f!#>Y%!s6'!'mn%W!s:$f<fQfSp+04[p+04cp+04gp+04oO!#H&$!#HN-;i2t2z!+4x$!+7v$!#H`-t!#D212!$Bd$fP!ur%P!s9$!#D/$ei2u2H!y7%ui2v2H!yI%!yU%V!s+$W!s+$S!s+$T!t5-!#Io~!#Io:63O4i2w2_!+06$wi2x3Hxq!s3$xf1f0O2n2001!+#m$12!s/&Q8Y!#jR8!%hF$S9B!s3$!#JH&9Cf1O2!+1v$xi2y2!t0&yg03J[Q8VQ8XO2ef7O6f3f2O>!,'Q2!#Vl%Q!#VO-O7p+03F!#W>4I!#W;$7?!tb&a!tb&Df8f4g03L8S9!+1E$|!$\[0!u>%!,+v7f2!s{$!v0$7!'?\&p+01d!t'&FO2O2i2z2lo!uQ$zO2i2{2t!'m'${O2i2|1O!s3$|Q2fQ9E!tGI!#YZ&!tH/8[O!$O0&z!s-&{!v6$!s|$!ssF!#ta$!sv+9B!sv,!$;A%\Q2g!#M<&Q9DO2p+02mQ!#m;$!#m$$!#lm~!#lm'8AQ!#l/=7OQ7Qf0p+02!'Kx%+04T!'CZ~!'CZX!+Oa&O:!,?Y+!w^,!zy7O7g03LRQ23Q9C!sE+J!'`j6[!+K^'9GO2S9HQ5?g03N;S9Ig03OXQ!+ub6!s%~!s%`]O1S9J!uE%KO1!s$~!s$2S9Lp,2jz!#KF$9IO1O3S9Mp,3Hzzf9f5Q8\Q!+sw'9HQ3yQ2~Q9L!+V{$9NO1S9OO2S9P!|_$Q1`!#5g$9H!#Ow$!#Up0b!#Up$9QeQ9Qg03Q5S9R!t-&9P!~A$S9S!sk&c!sk$S9TO2!tQ01QQ4{!+OM$9UO2S9V!s_&WQ9TO2g03Q`Q9SQ9TQ!s9$Q3~!~~'`Q1rf!+8M$X!s4%!#Z'$RHS9XQ1`!#8J$O1i2}1y!sM$}!sS%S9YQ9PQ9VQ41Q!#@K41Q!t#0!s19Q!sS&3t!tC&f!tN+SIQ1Q!tK&4O2i2~1m!s]$~i301npB0130S9ZQ9H!wK$tQ1r!v<$Q9OQ9Ug03SmS9[!+nM/!+nG%!tZ82v!+ms'f0O!#S#&XS9\Q9NQ9U!+oGJ9LQ4{!+kA&{O2Q3WQ1O!s7&!wh%]OBO<OBS9^Q8[Q8[!sC&8[O2O<Q9XQ9TO1O6!#[j2f!#iK7_!#iK~!#iK14!#iK14!#[a46!#iKMp-0!vh,!#VS2DQ!#|M,!#U^&S9_!#io7!#Se8!s6%N!+`%-!+`'$!s4,S9`!'X0`!+]%1VO2S9aO3S9b!+9%09c!#N-e!'Xz+9d!#N1d7S!sH'g03TRS9e!uv\!u|19GO2O3S9f!s?'!s<$!{s$5kO3O3S9g!uE0g03U6S9h!t77f5O6S9i!+:XW314__p1pB0131!z+01`Q1Qf0!ww&jf2O2S9kQ6RQ!+:D'3O2S9l!#6e+1Qf4!uQ$Q9UO2Q1df5!#Cy%mO2f7O!+:`Q31f0!#7|$2:Q9HO2!#us':!#y[%;p+04Up+04Yp+04a!+:m~!+:mRO!w;%!#JV$g03UZS9nQ9C!#;V$g03W>S9oQ9M!#<@$pO3eO:!$B9$!#@N$9HQ9M!sa$X_!#@e'K!#n#3[p+01!&,Q&Q8\g03ZSS9q!$9e&Q6{g03[mS9rg03]KS9sQ1r!+O<+!+#V%Q6zO3Q5?!s}$OQ5H!~_%3S9tO3O1O4!sU21EQ6^!,No+!s=&O2S9u!|<$]h!'}r8Q2eQ9u!+R{+!s_&f1f0O4O2O3Q!u1,!#ox%f2O1Q9rQ!u/$f1Q!t`+!yR$i322bs!yF$2!yR$Up,5Hpathp,4HmsgO4f:f6g03_DQ2lQ3kQ2lQ9n!vg39Fp!#{]%!vg$3iQ1dQ3eQ3i!#hl$0121!sW$!,Q>%Q3j!sl68]!#9~&!sl$!,5s'!vh$vQ1d!,6c+1O3Q9v!#iq+f!}3+MQ!,73,!t&+!vA%S9wO3S9x!#O>$!#@r&!,7-,Q9wO3!#9y$9x!,7+'!#Bp-f!}Q$1!~0%y!}_$p+01!%qd$S9z!#Bo'i!$,/%!#Bn1i!#Bn%{eQ9{!#<q2m!#<q7f!#<q~!#<q1;!#<q1;!#<q4=!#<qB!#qL$>!#qL%!#q6,?!#o&-!s7&!#q1-!s5%S9|!xF,Q!#q+$?!#o8&!#pe+9|!#pe$9|!#pe+Q!#p`$@!sn&}eQ9}Q8oQ8pQ8qQ8rQ!#oK,8uQ8vQ!#nz,8xQ8yQ8z!#>x$!#7u0!s%-!#n&4!#?/5!#me8!#>y%2!s<0!#mF$!#l>+~!#l>94Q!#l44!#mN4!#nj191!t'0:0!#@/2!#lhXQ!#kuJ8S!#ku<2Q1;Q!#km4;Q!#ke%:1!#keN!#f<U7LQ5_!#k|&eO2S:!+t^'!#>j99O6S:3!$=]h!tE$79O2S:4Q9a!$=h$:2!#ihI!t0@:1!#kS/!sra2!'vb+8S!'vR$:5!t$g!$?^$!uh+S:!#n@`!$?^$:4!su+!tl,!#EP]a!uq&7LQ5a!#xw$_Q!uv,!y>::O6S:8!$?Z-!#lNV!s+$!#cG$r!s+$s!#E@$i334__p2!s4$3!#4Z>!#lD'3Q1QQ9=f6!#6X,!$3;%f4!#j|&`Q1Qf6Q1VO2!'bk'rf8!$&'$:9Q1`f7Q1df6Q1lO2O2S::!s[$bf8O2S:;!#FW%:O2S:<!#;w+!sZ$!#k~&1df9!se&f?O!#l3P!#l,I!#F|$!s+$3!#G&'Kf!#Wz+3h!s3$1`fS!#=y%!#:,%!+%@$!#:'%K!#l[/!sj%SfTf<fRp+02Lp+04^p+04fp+04jp+052O!#G3$!#l`/!s+$!#lZ6!v?+MQ1dfL!&DZ$!#lg%D!vB&!u4&D!sC%e!s`$u!s+$!#lW~!#lWb!#DO6zp+01!&4;&S:=f2Q9yO3eQ9nQ:=!#B_+!#C7'2f1O4S:>O3S:?!#D&-Q:>O3Q:?O2O3ei343Hxy!{q$!+ay$!#\,%!#mj,12U01012112o12!#jU$pQ3np+01eO6O7g03_dS:@p+01KO1Q6:Q!-4u%Q2!{A$Ag03aRS:B!s;%6^!#HN$O1Q28g03boS:CQ!-5PBQ6=O6S:D!se/!s1'Q:Af0g03dLS:E!spE!#Jf&!tL$egS:F!sZDf0Q6=O7!sa+5tQ!uM$gCS:GQ!+Ky4g03g`S:H!s>6i=S:I!u-&2e!s/%f1O2S:Jf0O3S:K!+JC%:LO4Q1OO2Q!uKG!vt0Q!voG!-4Y4Q:LO4S:MO6!w+<Q!w#QQ!vzI!tY7!vZ4Q!vU53O2S:Nf2O3S:O!vU'PO4!wp-!t~Fg03j[S:Q!s?$Q1rO2S:R!y4%k:S:S!wCF!+Q-3g03lXS:!-Hh3Q:K!uQI4O2S:Uf3O3!uN%O5S:VO4Q!+Qx4Q:V!uh$:RQ!u:,!{y'n6S:W!xzF8Q2mQ27!#f\$oPS:X!t541Og0410S:Y!sA92OS:!+VI3g043nS:[!s>65KS:\!sq4!xy7!vd6O!vdI6O2f5!va/]O4g046jS:^!ta68F!s5,!}C%_Q:]!s`%`O4Q:`O5O5O5Q1O!w9%!{sGS!ya$49cS:a!sUE:NO6S:bQ5S!t+MQ!t#G!v2+7O2O6!t-K27!u4%;>S:c!u4FT!w[F5O2f4O3S:d!x3I8O2f7!x3,g04<\S:eQ2e!+\`+4>>O2S:fO8Q27Q!{YRf0Q3q!$Rg$4O7i352g'pB0135S:gO9!,Ma$!s-,i361ri371d!#;g$3600021113711!#;i%36O9i384outb!s6$8O9!x?{2!x?TQ!x:HPQ:eQ!vq$!u|/i394pouti3:2pon101139!uw':0!#fN$9O9!wKSQ!~k6:MQ:L!|}+n!$-_&20101i3;3in!v{%;O9S:h!uvqp,1g!uw0S:ii3<3pini3=2pi!uq%<!uq'=!uq&<S:jO5Q:A!$wT>f0p!$wS,]O:pB012~g04?fS:k!sX'!+pq0!#=y1DQ:j!sl/\p,7MALLOCAQ2fQ!,1v,p!$/$$fO3S:leQ:l!#^x2h!#^x7a!#^x~!#^x16!#^x16!#^x48!#tkZ!#\e'!,2#48EO!,1t+!#]1/g04AI!s-%B2!sl$YO2Q5DO3Q5!$rC?!,0hD!,03E!#Z-87S!#S9:6O6!$C-EJ!#tEd!,/#-!+I,[6N!$C9G!,/X%^!$C9+!#Uc_!#sk2rQ6PQ1MQ7V!#T^$`f4Q!$n6'b!s:$!$my%NQ1OQ3Pf5!,;`$:m!sK%:mQ5]O!$n-[!#sn'2A!#S--<!+J1$4Bp+04Fp+04W!$@m+O:!u^$!$5K~!$5KQg04B[Q2{Q31!$|-$:n!#3~/e!#3~%oeQ:oQ9R!sQ&9K!vb%48Q1RQ6GO1S:pO2!,t28!,u|$4<Q9KQ:p!$&o%:pO2O<Q3wQ:n!sp&6lO2S:q!skB3YQ6l!sk&6lO2O<f1O4Q:qQ!$`2$!$_w~!$_w'8bQ!$_90!+SWB!+SME!}/@!,=G,!uk$!#ba2!scK!w=$!#g~+!+S'C`f0!t?$!+ZQ$:pO!+R_248fGO!+R\~!+R\VS!#|1&!s+$TO4g04DPp,!-]+G!-LO=!#>G%!#=`+p,6cpc_ofQ3BO1!-<8-!s7$Q3WQ6TQ3!$_#$Q2fQ:DQ7?Q8W!#TP75|f0Q5?Q2j!,O%-!#Wc$4!$kd$:rQ2f!#@I$!#F5$012U00S:!#dM$6S:!-Z2&2StQ6_!%rF&!s%8EQ1:f7Q6i!,n-,!s+Di3>2a0!t<$>!sP<!tQ37?!sQ;!vk0!sW,6!#QA'!u|%M!#~u$!sQ'f4!#Gf+0O2S:!%M3%!uI%1!${2$!#~C&0!#p`$v!sI&NQ1O!sA2w!s?'Q!s?-Q6=O2!-fl,aO1S:xO2S:yO2S:zQ1Mg04F<S:{Q23f2!sa2!%KE$!+5d&!tj&rQ3yQ2|Q6\!$=O$Q6=O3S:|g04GVS:}Q23f3!so'1O!$$i%!w3$2O2!-64+!#dm&!sQ-!,0h$:~Q!-5`+!sD-O!$JZ&1Q8WO3S;0O!%8y%S;!sC,UO2i3?3a!+{J$3?!s;$i!wu+136S;2OHQ61Q1r!{b1Q1r!z&@!s%e=Q1>Q6_!yr-1rg04I3S;3!}V$O1Q!-}~,Q1@g04JNf6fWfPfVO4S;4Q!-X,\f3f6f5f7Q2ffWfUf4O@S;5!z0&P!|S$S;6!wi,!$'t&!,^}$7!-dG$4KoS;7Q23f=!#fb$g04MHS;8!t1%9!s;%!#6c&i3@1B!#fD%X00012013@130i3A3pat!wY$A!#g{$;!#na'!$xv$fZO2!#4>3!x^%!~X%rQ1s!sQ&[O!%%H&OO3S;;Q1Cf=O1Q1Af8O1Q1Bf9O1Q!%,J%f;f!t>$<Q!-Q6%f<f@f`f=O5S;=!zU$!s{$aO2g04NiS;>!sM%=!tL%?!-5#0!-W'$!,,$$Q3WO2Q4@O2S;@Q1`Q6Tg04PHS;A!sL%?!si%B!{c%!|Z&2lQ!-YB%f!s`$CO2S;DO1Q3y!#6x&O1S;E!t^$QiS;FO2S;G!%Fw&fAf@!v/$FQ1Gfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfgf!/&0$?!%I#>!#8L,:DfD!#5[31@Q6ZQ!{>,!{H-M!u/+0Q1?Q4v!#6F%1F!yx%SIS;H!$4v$!{N0!{a_1O9S;I!#;i&!#7--lfkfjfi!vT$!vD7JfIfKfH!#;;%:tQ;2f4f3f0ORg04TlS;J!t1&!yM&kO2fHfKg04VNS;Kf0O1O6!#4M%kf1O5!#6I%5IQ2wO1S;L!yZ+0O2S;M!s5+FO2!$/Y+dQ!yZ'FO2Q6TO2!s7+!s]$NO!%|_'rQ!/#z%!s@%O!s5+!sw,EQ6]g04WLS;P!sQ-QQ!s5'!sQ+2{!za2!sO$RO2S;S!{l'!sC,!zX$TO2!zv+2!zs$XjS;U!w~'!%'1$;TQ;RQ2f!#>{/3Q!#>]:;VO6!#8?&O2O2i3B3Σ!#84$BO2i3C3cf!s5%Ci3D2!,4H$3D!#8C$f@O:S;W!#zHI!s+\i3E2cfpB113Ei3F3PMc!s3$Fi3G2Σ!s2$GpB112zi3H1!#{2$Hi3I1!sN%I!sB$~i3J2f!s8%Ji3K1F!s1$Ki3L2t6!s2$Li3M2t5!s2$Mi3N2t4!s2$Ni3O2t3!s2$Oi3P3s1!#|9$Pi3Q3s10!s3$Qi3R2s9!s2$Ri3S2s!$Db$Si3T2s7!s2$Ti3U2s!t<%Ui3V2s!t<%Vi3W2s!t<%Wi3X2s!t<%Xi3Y2s2!s2$Yi3Z2a!sn%Zi3[2a!sn%[i3\2a!sn%\i3]2a!sn%]i3^2a!sn%^i3_2a!sn%_i3`2a!u7%`!s+$>i3a2s!s8%ai3b2s!uH%bi3c2t!s\%ci3d2t!sJ%di3e2t!sJ%epB112{i3f2gp!s8$!wp$2Zi3g2ra!s8$g!}\$of0Q6np,5HcpcmO6!#>$T!s%P!#>U6Q!#>P:Q;4Q;5Q;6Q;9Q;:Q!#;2:;<Q;=Q;?Q;@Q;BQ!#8|{Q6n!#8},!|q~!|q&!wm$E!s+$!{}%!|^&!s2$H!s+$!|T&!s2$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$!#Y5$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$!zy&!s+$!y}%b!s+$!~@%d!s+$!z[&!s2$!zU&!s2$gg04ZQ!#<rF!#e`$!#<ujQ!#<p8!#<17!%_?2!'6?%;XO2S;!,[q,!%_<$p!%_'Q!$qT/S!$m@$!#<z5Q!#<u1Q;Y!$RS+1SQ!#<w=;LQ;MQ2yO3S;Z!#<]3p,!-sd$;[Q6TO2S;\Q;NO2S;!#M%,;OQ1vO3S;^!#<K'Q!#<:+!sh+_O3S;!/$d${Q!#<+%}!#;p+S;aO2S;bQ!#;q22q!#;q%!#;K0S;!'Vt%3B!s-&C!#;:-!xz7!%eV>!$&E-2Q:hQ:!#mx5f1Q2;f0O:i3h2c!#<R$h!tD,2pp+01^f0!y&3!'PP%;dO2S;e!%eI0Jp+01Fp!&:4$!%eO&}fy!%eS+!yJS!&Mb$fUp!%RS&Wp+01N!$ot-lo!%gV-Vp+01a!%E,%g04\4!sW$!u<$KQ;eQ8\Q2kQ1!--Y&6cO2S;fg04]XS;gO3Q3fQ1N!--w&KO2S;h!zG'eO2S;iO2S;jQ3f!%?O,sQ;hQ1R!,RS$!#L&$!-O{$:yQ;h!xQ%kO2!%QD%6bQ1r!tT%f0Q;g!$S_%og04_9Q;fQ3pQ6bQ!%CG$!#b$~!#b$74|Q50Q51Q52!#b455=Q4~Q!-H+$!%P13!$KU$!#b<+!-=v\!-BA1;!s+-2!s24!s5'5ZO!$qjB;lO2S;m!$E2&;n!t\A;mQ5lQ!->H,!#c,:!#3s&OQ!t0%oQ1NQ;l!-5f%f!-2~$9S;!-6:$!#kA$!#b^$!#b|L!s\%A!s+$!%NTy!u;'6bO2Q1NQ6b!u8&S;qeO2O6Q8:Q;jQ;k!{1&1J!s+$Nf0!-89/!#31$g!#31%r!#5<$!{K%!s_&;d!s_%Q1Jf0!sB+!{Y~!{Y?!%X[C!$me,!$lwD!$l1D!$k\p!#k8DlQ!%W~'!#uMT!u|-!$io&9lQ1Nf4Q1Qf5!xR&sO!$iNMf0!#tR'>!$i;%?!$i6']p+04eO!-A_$!%WZ~!%WZR;iQ3pQ;d!#7?~!#7?iwQ!-Gy-p+02Ap+04O!#<5'`p+04h!w'0!#4C~!#4Cg;d!#4C$;d!-E=+O6Q;hQ3pQ1J!w]~!w]j!#w2t9b!,Jj21\!,Jj,!#3JN!#=B\!%sw';t!#49F!-S^1!#xGENQ9jQ1^O2Q7V!x}+!%_Z'!-P}8!#x`$1Jp+04d!{S%!%7L-!{S~!{Sc4k!#;]$!{K/O3O4O5Q8\!%@65NQ2fQ;e!%@6-Q37!%3E$2hQ36p+02n!s4$sQ35p+02j!s4$uQ34p+02f!s4$zQ33p+02b!$6n%!s$'Q3tQ1:Q6iO2g04`_!#mi<Q;7!$w]%R!#mR$Q!#mb%p,2Σ!#me0!#m`6pB013A!#GL'!#>`%!%>Q%1df0!#mZ7!#>x~!#>xe1!$8C,!&'s48|!&'3$;uO3S;v!$n;G!s+48}f5!$ly+!s2<!&'X>!-go25Q6BO!&'XH!$eREbQ8S!$eG$!$m1%TO2S;w!#4SJN!sHC!&$wD!&$B-!$-q\!$gg&;w!#6`5!sfK8T!v+$!#Bm1!$g{ZQ!z#2!#t;$1lf2O2f3O2Q7P!s:$bf2!$9;%`f4Q1df5!$fF&`f5Q1d!$gX$3r!%,x$O!$9>]2q!#?_%!/As0!}r4p+02>!#@,'_!#D,1p,5HlenE!$9\~!$9\XQ;ip+01dO6!#4V0!#U_%f0!#z]-x!#4L&d!sM$!$|6-Q;r!%l8/;r!$|2+!s3,!$|,,!s;'Q8!/H['!-{{$Qp+01!'|l%;y!${y$;!-ed%;z!$F%/g04a@S;{Q!sN&Q1N!%p4%2S;!/o#$!s7%!s}'!'w[%;}!s}&~!$'V$;~!sZ$!s}/gS<0Q!sN&Q8e!u[&8g!so&j!so%<1!v=,!sb+bMS<2Q!sA'!sb+1sQ;X!s:%;X!v#,g!s<+!sJ%!t-%!'lK%<3!sA+8dp+01m!w<1p+01n!%$L11n!w@,!s5/!%$I0!s=&!wD2p+01o!v:%<4!vn%<!&&N0Q;{!sK,Q!w'1p+02!yF%S<!$D#$Q<5!vx0Q<0!sK,!vu/p+02!vj4Q<2!s>-!vg-p!&+X'!s0$!vk-!s@,!sP,!vb+f5!%u8$Q!-|l%!vD%8keS<6!#hG%`!,hE%!#UZ%!sH$f=Q!sF1!%`B&!sh'!$Bt,26!$Bt$<7eQ<7Q!#;~76@!$Lw'c3S<8!s1&!-rY$!$X|%2S<9Q!-XP$!#<H$C!$Mq&EQ!sX$Q<9Q!%rR$O3O3!sz+!%s&+!sL,C!sl+5E!sZ+Q5AQ;uQ5GO2S<:!u=$!#=?@6B!#<a78}!%'?~!%'?O<O2O3Q7L!%&}d!#IpIf!#_-,!t6B!ula!uf%8S!&1K$<;!uz=!%;t$5a!%r`j7L!%'99!v=B!%pC/<<!#>Tp!$~}0!%lC$5O2f2!%#+2!,s-%!&/&%!}c%!sc'Q;s!sd,6!#?E$!%l{14!#;=$<=Q<=!#>zZf5f<p+028f4f;f:f2fAp+04K!&@;/!$G3$Si3i2H5pB213ii3j2!-uK$3ji3k2q!s2%ki3l2H8!s2$li3m2H7!s2$mi3n2H6!s2$n!sh%!sz$u!s2$6i3o1q!s1$o!s=$!$}<;S<>!#>P+p+04Rg04d=!#nI+p!%aX$g04ea!s<1SO3f!#?'1!&q_%p+01Op,!&?O$4!wa$!/ce+!&3|%!#Cq$!#6r%S<?Q1pO2Q;!&fD'!#?`&\!sy,!+@]%;d!sz4Q;dO2S<@!s~+!#@='1pO2S<A!#=%,d!#9l+S<BO2S<CO2S<DO2fIQ8\Q1wQ<Dp+045Q8\Q<@Q<C!#N\~!#N\_!#Z,2!&?{a!%32'7LO3S<E!%3&0!~iH!s[%<;O!$R7H!~`/!~Q-!y1%!~%$6QO!%21&1!#I{$UO2!}A;!%iQ$>Q1x!%iT'L!$Q6%!&JD~!&JDS\Q<AQ<B!yn~!yn^!#`r3!-4Ka!%Wj$L!#9HP!zH%o!&Uy'!sf+!yhI!y_,<?!#8`$!$E|$s!~[$f2!yY7f0Q1p!#O=$+04U!%o|~!%o|XQ<>!#]l'!#O++!/t%/+01N!#_3$loO5e!#\y1f0Q!$Ix%!$+8&<F!#\p~!#\pd!zJU8I!yxJo!ym0S<G!ypR!#4N%1`Q3sf2O2S<H!yj8<F!#V%%6HceilE!yn~!yn[!yc,!xs%!$h&$2~Q4>!%qc$<IQ!/]f,4A!#Sx$<J!/UH+!$gP8<IQ<J!/]IP4E!%lx%9]!/]%04GO<!z]~!z]Q!%S\M!#da'8FO3O3S<K!%ks2<LQ!&BTMN!%Rh/<MO4S<N!%T:1!#Ni'7!%Ss3f7Q92!%Sx6!tB890O4S<O!sg2!s28!#eBbk!#e7,!$/8$hO1S<P!#R{$Q!#eDI!#rfV<Q!tI-;Q1i!tA%R!tA'!%S0jaQ<R!#:l1!s}`!%R1-!vW+6GO1S<SO2Q5b!#O{'S<T!t8C!%QlD:!#=RPaQ5k!#=R3O!%PSs!}@<!#Ot$6O2S<U!#J6$f7f6!%P2/2f7!#h5%1`f6Q9mO2S<VQ9@Q9!&uO$Qf6Q1O!%nuC!#P'I!s+$!%OC/f0Q4PQ4IQ4B!$${->!#5K+Af9fCfD!#h,1!&<@5!#9:~!#9:?!%oI+:Q1rQ3S!wC%f0Q;[!#?C~!#?C]!%Vi$!#7jK!&Ss,;vO3S<WO3!#uAR!&Rl,9!#65/S<X!#6R4!#7+22O4S<Y!#7Z,<N!%e42M!sj2:0O!&z1^:3!s@<8!$&K^!#6c&5Z!#6c$Z!#5_'!szc2Q<S!sz%!&{D&S<\!s}Y!%}C,!#_V%q!/Y`&SO2S<]O3S<^Q<ZO3Q<[O!%cx1!%2w9;O6S<_O7!s$'!#6mB!%3&f!#y-a!#9W%a!#UXP]!s[0!#8@uB0133i3p4__p3!s4$p!~0B1Mf7Q1Mf8!#a]+5O2S<`Q1MQ!#8m&!&$K$Q3Tf5O2!#aX&f9!#]#&O2!$><%!#y|$7!-L}$`Q3Sf5!#yg`!#8f4!s+$!$a}$pf0Q3}Q4LQ4J!06O/!06d$Q1J!06V/!#9:,;[fC!#z534HcrEO!#8]$!#KI~!#KIR6Tp+01b!#KI-!#K3%6Q;EO2S<aQ;F!#KI+6Q1R!#pH'b!sA%!&<[<9YQ<aQ<b!&<1_9ZQ46!s%$;Q;E!tN'Q!&;BM9\!%,V'!sd'!&:N%!uB,cO<OBQ;FQ;F!sC&;FO2!#Li>!#;N$!#<1W!#<'_!#<1G<W!#;pL:0!#LT0<XO!&gD$!#;A/!#Ko88}!#K`~5_Q!&cPK!#<?m<_!s@;!#9Z9<O6S<d!s[R=O6S<e!#;YG!#;J$xO2S<fQ9:!$5'-<PO2S<g!#8D&!#;,K!#K`f!$55b!#N]'g!#N];!#L_H!$ZU'!~'&h!#Lo~!#Lo&B013!#;M%i3q4__p4!s4$qi3r4__p!sx$3r!}nH<U!#;m&f9Q1Mf:Q1Mf;Q1Mf<!#dq&xf7O2S<if5!#;`+!#MX$5Q!&cR,6O2!#M\+5f9!#<A$!#Ml+!vC'!#Mqz!#<1-!s+$!sJ$3r!0F:%OQ3N!#<C$Q3zQ1JQ3|!#<%-FQ46f<!#<-7lvEO!#;J$!#N=~!#N=Sf7Oh!$pC7!$pV~!$pVI!+rw$O2S<j!$pSoV!$pSL<j!$pS,V!$pS'S<kO!$pV-!$nG@!+D?%3!v`~!v`4<3O2S<l!vVpT!vV55f4!vV9l!vV-T!$t'42!$t'$!$su$!$sP$!$sB$!$r}$!$rb>!%/U-4!%/U:!%/R0!wa%!$r[K4!$r[;3Q2;f2O:f0!x,|!{R~!{R&7f6!wz$!{&-4!wUi6!wUI!vP/1!vPL!%:[]2O9!#3uEo!#3u'm!wIpW!wI58f7!|E02!|E'm!|E-W!|E55!$}J-!%;+&1O2Q2y!%;/';\!%:v'1!w4+!%:s/1O2Q1v!%:g,!%:S'1O2Q;_!%:V91O2S<nO2Q;aO2!y#7<n!y#37!y#G!}NL8!}N<7Q!1;J+!yo&3!yo~!yo+4!yoG21!yo+o!yopY!yo5:f9!yo04!yo'o!yo-Y!yo57!yo74!yo<4!yo94!yo<4!yo?4O2S<p!yo?p!yo3:!yoH!uH45!uH<5!uH95!uH<5!uH?5O2S<q!uH?q!uH3;!uHE!|7L<!|7<;Q!1Cw+!v807!v8<8!v898!v8<8!v8?8O2S<r!v8?r!v83>!v8F!u+49!u+99!u+<9!u+?9O2S<s!u+?s!u+3?!u+C!x<L@!x<<?Q!1HQ+!ut0;!ut9<!ut<<!ut?<O2S<t!ut?t!ut3B!utD!tk4=!tk<=!tk?=O2S<u!tk?u!tk3C!tkA!w_LD!w_<CQ!1LN+!u[0?!u[<@!u[1;D!uG<;C!uG3F!uGB!t;4A!vp?AO2S<v!vp?v!tO3G!tO?!vnLH!vn<GQ!1OZ+!u?0C!u??DO2S<w!u??w!u?3J!u?@!t37EO2S<x!t3?x!t33K!t3=!vJLL!vJ<KQ!1RB'!t{4!&%^$!tx;!sL'HO2!u%3N!u%>!/=K%fI!#BP~!#BP&J!#BPG!+G;&S<y!#BPoo!#BP4PfO!#BP/J!#BP&y!#BP,o!#BP4MfE!/:;1!vPzK!vPHH!vP+z!vPo20!vP5QfP!vP0K!vP'z!&vd,0!vP-S<{!vS&!/=S,fJ!z,07ZfN!/=F;<{!s\+K!s\3O!/=CI!}3/Q!}3<PQ!-/y$f!{g'!x@wM!x@HJ!x@+|!x@p2!x@5SfR!x@0M!x@'|!x@-2!x@-!wU+M!wU3Q!/:S&!vWwN!vWH!+LO&S<}!vWp3!vW5TfSf1!vW-!%Lo&<}!vW-3Q;Kf1!vW2N!vW1]!-%J$!z~JU!z~<TQ!1`g$f0!wGxP!wGHM!wG+~!wGp5!wG5VfUf3!wG-!'p1&<~!wG-5Q;Kf3!wG'!v5vQ!v5HN!v5'=0!v5p6!v55WfVf4!v5-Q!v5&=0!v5-6Q;Kf4O1!0:V+fR!zT1`!,{[$!zTJY!zT<XQ!1gV$!#r1$f0!wHuS!wHH!/>W$!+@@-!wEf8!wE5YfXf6!wE-T!%OL42!/9o$!t\&!wW%9Q;Kf7!wW0U!#Br0EQ1Ff8O2fYO5Q!,;g=!s/~!s/8=Q1=!s/$>Q1>Q!/0j'!#P2%FfK!+Dp72e!{x+1!+H1,Af@!-=J&!2$|&!-D%&!woS!,gU$f3OOf2g04gFQ6cO1S=2f1Q6pf0!+tq21Cf1!#m$$!zJ^hp,1cfmf0!#HP/n!#HP:Q!us$!1]w0!'Q31fmp+02Mf0Q=1Q7?O7!%~f$hdS=3Q23Q8W!sF&O4!&65CoQ!&6$0?Q!&5m&!&5Z$:z!s+${Q23f1!uj&!&5#;:|Q!&4`$!&5Q'!&4`4!&3n,=4O2S=!#C6&U!s>'O!$qn&iO2i3s3f!%e-%sO2i3t2F!s4%t!sz&L!s-&M!s-&N!s-&O!s-&Z!s-&!$Jd%3!,?o%3!,KH%3!,WC%3!,c`%3!,pG%3>!s-&!#xY&!-N/%3e!#5WK]!#5W;\Q!,}Y$f2Q!}f~!}fmM!}f9g!}f+6!}f~!}f&Q!}\~RTfj!}\$o!}\2p!}\=6!}\Dop+02Of0Q=6!}\'Q!}W/O!}WHq!}W%!|5A!zX$s!s-&!|$~!|$;Q!{&~!{&jN!{&9h!{&+7!{&-B!{&~!{&}k!{&$p!{&2q!{&=7!{&Dpp+02Pf0Q=7!{&8P!{&Hr!{&~!{&j!#7|Ka!#7|;`Q!-%V$f!/3i~!/3i@!{oGP!{o9j!{o+8!{o-D!{o~!{o}m!{o$r!{o2s!{o=8!{oDrp+02Rf0Q=8!{o8R!{oHt!{o~!{od!zq~!zqbQ!zq9k!zq+9!zq-EfA!zq~!zq{n!zq$s!zq2t!zq=9!zqDsp+02Sf0Q=9!zq8S!zqHu!zq~!zqb!#7ZKe!#7Z;dQ!-,S$!#7Z~!#7Z<!{^CS!{^9m!{^+:!{^-!-iR,!{^~!{^sp!{^$u!{^2v!{^=:!{^Dup+02Uf0Q=:!{^8U!{^Hw!{^~!{^\!z`~!z`YT!z`9!$Ni'=;!z`-HfDf@!z`~!z`yq!z`$v!z`2w!z`=;!z`Dvp+02Vf0Q=;!z`8V!z`Hx!z`~!z`Z!#78Ki!#78;hQ!-1P$!#78~!#783!{MCV!{M830!{M+<!{M-!-l6,!{M~!{Mss!{M$x!{M2y!{M=<!{MDxp+02Xf0Q=<!{M8X!{MHz!{M~!{MT!zO~!zOPW!zO9!$Jy'==!zO-KfGfC!zO&?!zO~!zOqt!zO$y!zO2z!zO==!zODyp+02Yf0Q==!zO8Y!zOH{!#jQ1@!#jQ$=4!zO+!za~!zaC!#7$Km!#7$;lQ!-5_$!#7$~!#7$&!{NCY!{N93!{N+>!{N-!-o+,fA!{N~!{Nqv!{N${!{N2|!{N=>!{ND{p+02[f0Q=>!{N8[!{NH}!{N2B!{N~!{NN!zP~!zPGZ!zP94!zP+?!zP-NfJfF!zP&B!/e/$!zP~!zPkw!zP$|!zP2}!zP=?!zPD|p+02\f0Q=?!zP8\!zPH~!zP2C!zP~!zPL!#6pKq!#6p;pQ!-:$$!#6p}!{=C\!{=96!{=+@!{=-!-qd,!-A'%!{=~!{=ly!{=$~!{=1p+01@!{@=@!{@D~p+02^f0Q=@!{@8^!{@Gp+01A!{C2E!{C~!{CF!zE~!zE>]!zE97!zE+A!zE-QfMfI!zE&!-S}$!zE~!zElz!yR$+01@!zH5A!zH=A!zHC!sy$p+02_f0Q=A!zK8_!zKKB!zK2F!zK~!zKD!#6`Ku!#6`;tQ!->[$!#6`t!{8C_!{899!{8+B!{8-!-tV,!-Uq'!{8~!{8j|!{8'B!{85!$e3;Q!uo$!{8DBp+02af0Q=B!{88a!{8KD!{82H!{8~!{8>!z:~!z:5`!z:9:!z:+C!z:-TfPfL!z:&!-Wr&!z:~!z:j}!z:'C!z:5D!z:=C!z:GCp+02bf0Q=C!z:8b!z:KE!z:2I!z:~!z:<!#6DKy!#6D;xQ!-C<$!#6Dk!{#Cb!{#9<!{#+D!{#-!-wN,!-wK,!{#~!{#g!#=L$!{&&E!{&5!$r&;Q!ur$!{&DEp+02df0Q=D!{&8d!{&KG!{&2K!{&~!{&6!z+~!z++c!z+9=!z++E!z+-WfSfO!z+&!-l6+!z+~!z+kA!z+'F!z+5!$w_;Q!ur$!z+DFp!1Vr%=E!z+8e!z+KH!z+2L!z+~!z+4!#6$K}!#6$;|Q!-Gi$!#6$b!zqCe!zq9?!zq+F!zq-!-zL,!-zI/!zq~!zqiC!zq'H!zq5I!zq=F!zqGHp+02gf0Q=F!zq8g!zqKJ!zq2N!zq~!zq-!ys~f!ys9@!ys+G!ys-ZfVfR!ys&!-oV,!ys~!ysjD!ys'I!ys5!%+-;Q!ur$!ysDIp+02hf0Q=G!ys8h!ysKK!ys2O!ys~!ys+!#5^Jp!#V/$!#5a8p+01A!-Nc+!#5gY!ziCh!zi9B!zi+H!zi-!-}S,!-}P0!zi~!zihF!zi'K!zi5L!zi=H!ziGKp+02jf0Q=H!zi8j!ziKM!zi2Q!zi~Z!#5VV!ybCi!yb9C!yb+I!yb-]fYfU!yb&Q!#<D/!yb~!ybgG!yb'L!yb5M!yb=I!ybGLp+02kf0Q=I!yb8k!ybKN!yb2R!yb~Z!#5ENF!#5E>!-P0,!#5EP!zXCk!zX9E!zX+J!zX-!/$Z,!/$W0!zX~!zXhI!zX'N!zX5O!zX=J!zXGNp+02mf0Q=J!zX8m!zXKP!zX2T!zXy!yQll!yQ9F!yQ+K!yQ-`f\fX!yQ&T!/:;a!yQ~!yQ5J!yQ'O!yQ5P!yQ=K!yQGOp+02nf0Q=K!yQ8n!yQKQ!yQ2U!yQw!#4{NJ!#4{>I!-W}+!#4{G!zGCn!zG9!%D_'=L!zG-!/'a,!/'^0!/;OW!zG~!zG3L!zG'Q!zG5R!zG=L!zGG!vN$0f0Q=L!zG730!zGKS!zG2W!zGq!y@co!y@9I!y@+M!y@-cf_f[!y@&W!/<gc!y@~!y@3M!y@'R!y@5S!y@=M!y@GRp+031f0Q=M!y@81!y@KT!y@2X!y@o!#4YNN!#4Y>M!-`-+!#4Y>!z6Cq!z69!%I>'=N!z6-!/-\,!/-Y0!/={Y!z6~!z61O!z6'T!z65U!z6=N!z6GTp+033f0Q=N!z683!z6KV!z62Z!z6i!y/Zr!y/9L!y/+O!y/-ffbf^!y/&Z!/?;e!y/~!y/1P!y/'U!y/5V!y/=O!y/GUp+034f0Q=O!y/84!y/KW!y/2[!y/g!#47NR!#47>Q!-h?+!#475!y}C!/;d83!%Nn+P!y}-!/43,!/400!/@L[!y}~!y}/R!y}'W!y}5X!y}=P!y}G!yb$6f0Q=P!y}86!y}KY!y}2]!y}a!xvQu!xv9!-{_&S=Q!xv-ifefa!xv&]!/A[g!xv~!xv/S!xv'X!xv5Y!xv=Q!xvGXp+037f0Q=Q!xv87!xvKZ!xv2^!xv_!#3mNV!#3m>U!-pj+!#3m+!ylCw!yl9!%UV&S=R!yl-kfgfc!yl&_!/Bfj!yl~!yl+U!yl'Z!yl5[!yl=R!ylGZp+039f0Q=R!yl89!ylK\!yl2`!ylY!xeHx!xe9R!xe+S!xe-lfhfd!xe&`!/FWj!xe~!xe+V!xe'[!xe5\!xe=S!xeG[p+03:f0Q=S!xe8:!xeK]!xe2a!xeW!#3KNZ!#3K>Y!#3K%X!#3K$!y[@z!y[9T!y[+T!y[-!/<t,!/<q0!/C|^!y[~!y[+X!y[']!y[5^!y[=T!y[G]p+03<f0Q=T!y[8<!y[K_!y[2c!y[Q!xT?{!xT9U!xT+U!xT-ofkfg!xT&c!#8r0!xTT!#n\%OOf3!xT~!xT&Y!xT'^!xT5_!xT=U!xTG^p+03=f0Q=U!xT8=!xTK`!xT2d!xTO!#3%N^!#3%>]!,7w&!#3%$!yJ7}!yJ9!/89&S=V!yJ-qfmfi!yJ&e!+IR&!#F-$!yJT!#|\%OOf5!yJ~!yJ&[!yJ'`!yJ5a!yJ=V!yJG`p+03?f0Q=V!yJ8?!yJKb!yJ2f!yJI!xC6~!xC9X!xC+W!xC-!/H',!/H$0!/N2^f6Q=2f2!xC;2!xCg\!xC'a!xC5b!xC=W!xCGap+03@f0Q=W!xC8@!xCKc!xC2g!xCG!~_Ob!~_?a!~_&!4[J$!y9-p+01A!y<9Z!y<+X!y<-tfpfl!y<&h!/q2$!#E4&!y<T!#z2%OOf8Q=2f4!y<;4!y<g^!y<'c!y<5d!y<=X!y<Gcp+03Bf0Q=X!y<8B!y<Ke!y<2i!y<A!x50B!x59!/Db&S=!+a0,!+Zh$!x5&i!#7j0!x5T!#jL%OOf9Q=2f5Q6pf1!x565!x5g_!x5'df1!x53e!x5=Y!x5Gdp+03Cf1Q=Y!x58Cf1!x5If!x52j!x5%!,/=0!x3+!~CNf!~C?e!~C&!4f'$!y-+D!y-9!1\~$!&-:-fwfsfo!y'&k!/qz$!#D=&!y'T!#wc%OOf;Q=2f7Q6pf3!y'0!/qe<3!/I@&S=Z!tm-xftf!&0/%!#R?$!#4'+!tmT!#e8%OOf<Q=2f8Q6pf4!tm,S=[Q1F!&0>&!~A$!&0A43_!tu+\!&0D+3G!&?~'!/L7'!,S4$!&<N/p+01h!&dS%Cf;!|%ge!|%'jf7!|%3k!|%<!uG/a!uG+]!|>Gjp+03If7Q=]!|>8If7!|>Il!|>2p!|>%!&+r78!v1&!&+rD!,<\'!&+r>!}H5S=^!}KQl!}K?k!}K&jO:S=_!&9g$i3u3HC'pB113ui3v4Haft!s4$vi3w3ms!tw%w!z>/b!&;x&Z!z%-FQ;KQ=[!z&3c!&7K4!|v,=\!|a-yfufq!|a&m!#8W0!|aT!#h{%OOf=Q=2f9Q6pf5!~P-2p+01g!{Y+:!{Ygd!{Y'if6!{Y3j!{YH`!{Y+`!{YGip+03Hf6Q=`!{Y8Hf6!{YIk!{Y2o!{Y>7!{YL8!{YY!#?0%!#46$=^Q=_f0Q!,$T&!wjch!wj'mf:!wj3n!wjHd!wj+a!wjGmp+03Lf:Q=a!wj8Lf:!wjI!&:92s!wj>;!wjL<!wjY!wOei!wO'nf;!wO3o!wOH!&AV+b!wOGnp+03Mf;Q=b!wO8Mf;!wOH20!wO2t!wO><!wOL=!wOW!#8gM20!#8g>o!#8g%nO:f0!xHbk!xH&20f=!xH221!xHHg!#D<+!xEC21p+03Pf>!sg0!&4u&!xW8Pf>!xWI3!xW2w!xW>?!xWL@!xWX!ut:2p+03Qf?!ut0i!ut?Qf?!utI4!ut2x!ut>@!utLA!utU!{KO4!{K>23!{K%22O:f0!vm84p+03SfA!vm0k!vm?TfB!vmI7!vm2{!vm>C!vmLD!vmV!u82UfC!u8I8!u82|!u8>D!u8LE!u8S!x}O8!x}?7!x}&!'5p$!v1/WfE!v1I;!v11p!%N<$!v4<G!v4LH!v4T!t|F<!t|5A!t|>H!t|LI!t|Q!x0O<!x0?;!x0&:!~/%!uo<>!uo5C!uo>J!uoLK!uoK!te8?Q:J!te2D!#4$$!s}-!,SZ'!,em-!s>$!s<&:~Q:y!s4%!u5%!tc/!u5AL!sP'2!,dxL!,ek%2!,du52O!,du2!uw-!xbN@!xb??!xb&!'27%!vr3AQ:N!#Zm$!s>,Q:U!s4/!&~Z<p+02=!&~]$:sO6!#A>`2>!#A>&CfP!#A>-f!#A;G4:!#A;8!yB,J!yB17!yB%S=c!yE47!yE-!x8,7!x8&S=d!yX2!sI3!yX=R!sP'8!yXM8!yX=8!yX<S=e!'0:M3!yX?!$ov%2!0A$'i3x5Henv!,U7$xi3y3LK!'^&$yi3z3ri!/'8$z!yQB<!yQ%!,tO44Q!,tO'!yld=!yl'BfO!t965!t9,!yd09!ydCI!yd16!#4$96!ya86!xA'!y^1P!sF2!y^=!z0/!y^A=d!yN67!#4$>1MQ=cQ=!&c0@!-Nvu8Q!-Rr4Q!-Rm7!-CnH9O2f0!-Cn&S=fO!-R]~!-R]6=fO4S=g!-R]~!-R]o;O2f2!vO,h!-RWRQ:R!ts$!-R@WQ!-R;]<O2!-R8/=i!-R88=i!-R89!-E3T!-R-6Q!-R%7Q!-Q|4Q!-Qw4Q!-Qr~!vC$>O2S=j!-Qu/=kO4Q!-Qp4Q:_Q=k!sH%lO4Q=l!-Q]YQ!-Q/~f?O2S=m!-Kqw!w+6!-PkI@O2S=n!-Pn-!-Ld7!s-'!-OX@!s-$!-OP}:!-OPx=h!uj8!#?D$!-OBz=gQ=f!-OB9!t6$;O9!#@\1!#|V%:p+01L!#=e09!#=e9:!#=e7:!#=e8T!sF2!#=e<U!sP';!#DEL;!#Ee'o!#=x5;!#=x;!uJ4;!uJ-=o!u:2U!t=2!u:=V!sP'<!u:M<!#FY<<!u7:!#?|~!#?|6<!#?|q=!#?|0p!#?|~!#?|8pO4S=q!#?|~!#?|f=m!#?r-r!#?r~!#?rf=n!#?h0s!#?h9s!#?h~!#?h~!#?heBO2S=t!#?h0u!#?h<u!sH%vO4Q=v!#?h~!#?h[CO2S=w!#?h~!#?hUDO2S=x!#?h~!#?hd=j!#?^wr!#?^~!#?^:qQ=p!#?^E!%<7%2!%<7%!#<o-=!#?;7>!#?;8X!sF2!#=#<Y!sP'?!#=#L?!#?;'y!#=&5?!#=&:!#>{%y!tz2Y!s}2!tz=Z!sP'@!tzM@!#>{<@!tw8!#>y~!#>y6@!#>yqA!#>y0z!#>y~!#>y8zO4S={!#>y~!#>ygw!#>y-|!#>y~!#>ygx!#>y0}!#>y9}!#>y~!#>y~!#>yeFO2S=~!#>y/>0!#>y;>0!sH%1O4Q>1!#>y~!#>y[GO2S>2!#>y~!#>yUHO2S>3!#>y~!#>yet!#>yw|!#>y~!#>y:{Q=z!#>yE!%FW%2L!#>y'!#;J'A!#>c8\!sF'B!#<gB]!sP'C!#<gLC!#<g<C!#<g8!tg+]!sj2!tg=^!sP'D!tgMD!tg=D!tg6!#>N~!#>N6D!#>NqE!#>N/>4!#>N~!#>N7>4O4S>5!#>N~!#>Nf>!#o=->6!#>N~!#>Nf>3!#>N/>7!#>N8>7!#>N~!#>N~!#>NeJO2S>8!#>N09!#>N<9!sH%:O4Q>:!#>N~!#>N[KO2S>;!#>N~!#>NULO2S><!#>N~!#>Ne~!vSw>6!#>N~!#>N9>5Q>4!#>NE!%Pn%2!%Pn$!#<G$_!#;/&E!#<GBa!sP'G!#<GLG!#<G<G!#<G6!tJ;b!s\'H!tJMH!tJ=H!tJ4!#=i~!#=i6H!#=iqI!#=i0=!#=i~!#=i8=O4S>>!#=i~!#=ig;!#=i-?!#=i~!#=ig<!#=i0@!#=i9@!#=i~!#=i~!#=ieNO2S>A!#=i0B!#=i<B!sH%CO4Q>C!#=i~!#=i[OO2S>D!#=i~!#=iUPO2S>E!#=i~!#=id>8!#=iw?!#=i~!#=i:>Q>=!#=iE!%Zj%2!%Zj$!#<&7d!#;<&J!#<&3!sV8!#;l'K!sV1!#<X<L!#<X<L!#<X~!#<XGL!#<XqM!#<X0F!#<X~!#<X8FO4S>G!#<X~!#<XgD!#<X-H!#<X~!#<XgE!#<X0I!#<X9I!#<X~!#<X~!#<XeRO2S>J!#<X0K!#<X<K!sH%LO4Q>L!#<X~!#<X[SO2S>M!#<X~!#<XUTO2S>N!#<X~!#<XeA!#<XwH!#<X~!#<X:GQ>F!#<XE!%cw%2X!1kL-!#<$0g!#;<&M!#<$&Q!$ZX%!/L],1!/L]'!s\&h!s\'NO1f1O4!#<V<P!#<V<P!#<V~!#<VGP!#<VqQ!#<V0O!#<V~!#<V8OO4S>P!#<V~!#<VgM!#<V-Q!#<V~!#<VgN!#<V0R!#<V9R!#<V~!#<V~!#<VeVO2S>S!#<V0T!#<V<T!sH%UO4Q>U!#<V~!#<V[WO2S>VO6S>W!#<Y~!#<YSXO2S>X!#<Y~!#<YeJ!#<YwQ!#<Y~!#<Y:PQ>O!#<YE!%mO%2\!2IB1!#<4,3!#<42k!#;P&QO1f4!#<4>S!#<4<S!#<446:Q1:!$ZB0!,p7$>Y!s?$!%Ln'2\!%Ln>!$rA-!%j#'>!%Vf,p+0!-H6$op+01k!%M4%0p!%`v%1_p!&#2%1Wp+01Sp!&[a%1K!%MIRp+01Gp+01Cf~fzOOfvQ=2frQ!2@Z2p+02`O5!%Ou,2]!%W544Y!uD+[O2S>\!%P5&4AQ;!+^/,>[!ub14p+02!uU$!%fV&!tg$!1y'$p+01\p!&6H%1Tp+01Pp!&X,$!ubUHp+01Dp+01@f{OOfwQ=2fsQ6pfo!ue-1!,$DA!#>%uV!#Ahh>V!#A^-]!#A^~!#A^8]O4S>^!$st~!$stoYO2S>_!#Ak-`!#Ak~!#Akf!u2+Z!$sw1>a!#Au9a!#Au~!#Au~!#Aue\O2S>b!#Au0c!#Au<c!sH%dO4Q>d!#Au~!#Au[]O2S>e!#WM~!#WMU^O2S>f!#Ar~!#AreX!#Arw`!#Ar~!#Ar:^Q>]!#ArEc!#Ar%bO:S>g!%f]$!%fq&{2e!//N${!#@F-[!#@FJ!2Aw4p!%QP%1np+01!2LR&>Yp+01bp!&4@%1Zp+01Vp!&g?%1Np!&v0$!#=`T!%yg$f}fyOOfuQ=2fqQ6pfm!#@D2_!#@D0\!#@D%>!%i;,4@!#@+0!#BhB!#D00TO1!%h#$!#By~!#By<1O6Q1M!/y~&!#Bw$!#BJO!uD1U!uD'!#B[~!#B[@S>!2r1%3?Q23Q>hO2!-hH$Q>!2sW%>\O4O2Q>gf0!uo/_!uo0!zl/[!zl86!zq,!v%7W!v%'fp!{%A!v%V!/]6,f}OOfyQ=2fuQ6pfq!xJ0!u~-!uR;\!#HB'i!uU17!z{,!uU7X!uU'gp!z{A!uUVKp!z{-OOfzQ=2fvQ!2]G11S>j!xJ,j!xJ%!}U&i!1G'$!uuE!&#'&S>k!uu18!{T,!uu7Y!uu'hp!{TA!uuVLp!{T1OOf{Q=2fwQ6pfs!ux1l!ux,l!ux0kO2O4!#KM~!#KM6Z!#f7q[O2S>m!#KZ-n!#KZ~!#KZ8nO4S>o!#f:~!#f:ge!#KM-p!#f:~!#f:gf!#KC0q!#KC9q!#KC~!#KC~!#KCe`!0k01>r!#K@<r!sH%sO4Q>s!#K@~!#K@[aO!$gQ~!$gQVb!0i{0!#K:~!#K:YbO6S>t!#K=up!#K=~!#K=:oQ>n!#K=Eg!#K=%fO:f0!#=UA_!#Bx7:!#B}+!#=R6[!#=R&jp!#B}@!#=RU!#KX%!#B}'OOf}Q=2fyQ6pfu!#B{/!#=O&!uR;!&1O'>u!uU1;!#B}+!uU7\!uU'kp!#B}@!uUV!#KR%!#B}'OOf~Q=2fzQ!2s<11!#?s/uO2O4!0Kh$!#fu5!&<c$S>vO2S>wO2Q1r!v9Bb!xe8=p+02!yY$5!v67^!v6'mp!&4v%1ep!&R@%1]p+01Yp!&q-$!v6UQp+01Mp!'cv%1EOOS>xp+01AQ=2f|Q6pfx!v<4f0O!12@$of0Q>v!{6$O6!uq6>w!u_1<!#Ew+!u_7]!u_'lp!#Ew@!u_V!#N}%!#Ew'O!y$$@Q=2f{Q6pfw!xr5>v!xj&:Q=2!#oO1g!#V/Jc!x`8>!~L,!v#7_!v#'!#VR$p!~L<!v#V!#V~-+01!2qb$1Bf0f}Q6pfy!#VG2kO5i3|1!0v[$|f:Q6cg04jEQ6b!/Je-4!1oE%>yeS>zQ>yQ!7\\%!,n4-!vX$!~y%{!,n:$1`Q3yQ>{O1S>|Q<bO2S>}!-}a8>{Q>!7`+&>|O2Q;!-YG&!-}rF!7_V$4;!-XN3<cOBS>~O!zZ$OO4S?0Q>}!0ul14gO4S?1!0uo45`O4S?2!-mfJU!v-5!2CO$?3O1S?4Q1`Q!7W,$!s7%5O2S?6!-Y;&U!#xG%LO2S?7O1S?8!sW-7O1O2S?9!-nnNpQ1YQ:xO2S?:!7P2+:xO!/W?$OQ:yO!-M3%S?;!s/'<!7P2/:x!7P23?=!7P2/:yO2S?>!-M],2S??!0xH459!/@h%`!0xH$59!0xH35!1Xe$O!-Np/!/r`Lf;Q5;O1Q?;Q;pi3}!7>1&!/FA$}pB!/nXf3}i3~!t$'!/F_$~i406cstr10pB2140i415cstr9!s5$!70I$!-NVqi423LV!t>%!0jr$PQ;qeQ!}T%!{L%!{9%!z~L?4Q!zL+?8Q!z&P?:Q?<Q?=Q??Q4iQ;l!0|4$;oQ4u!xP+!s='S?@O2S?A!xT1!yF4:!yF2:!yF5<!yF7!1^b0!tZ+!08]+YQ1OO3S?BO1!s9&;l!/N:&YQ8g!tv,CO2Q?@!/a^1l!sL$jQ4r!3^Q%?AQ1NQ?@!7XN&!2Ns$!sk+DeQ?D!/^n$5!1^q$!/^n-5A!/^n15A!/P%&!uZ%!s5%S?E!/^q2!s@$!1`<1?EO2S?F!t^$!7]]&!1`?'5B!sq&GeQ?G!1`?:4uf;!2P&-Q8vf<!|g%!2PM,A!sI1yfB!sI%4sf6!sI&G!sI04uQ?>!~}$pfH!}^'!-f_A!/\4'!/\'+EO!1&u%!sB+!2PH$9JO2Q8{O3Q!/\+G!-{I3~!-{`-!sC2<O!2NU3!st193f7Q<M!si5M!-|\6!1b/$!1b?1!/]>~1rQ5[!2NN?!0=E$SO1O1S?!$rZ$3Q!2N6P!-he<!tf@!/]P$q!-fV'!t6D!u~:!2R<Vq!2R<1!viI;m!vi4q!-~c+!v\+!/^2P!s=9;n!-hG`!/$N$q!-h<2;t!-gG$!t%A!2P%D!13,q!/_}+O!/7'~!/7'-!/`H'2Q!2MQ-Mf8!/`2%!#7w$?B!2MB1!#9#-f8!/`;1!#;;$<`!#:3/:9Q::Q:;Q:<Q:9!sA/!s+J!/7_R?A!#9E%P!#9i$?C!#9F%!s6&!/7v+5PQ?@f?fAfBfHp+07cp+07kp+07op+087!1_U/!00m$!#AG$!1_U$!#A_$;!s8-!#B7-t!vP&?@Q1OO3epB213mp!/aO7!1_Te!#C0/pB214!#AZ$!#Bcwp!#B\-!#?C%sQ6b!#?W$!ue$O3!&g&/2f!#Pi8!#TE&6c!#TE42p+02j!7;@%rQ6T!t6$!0Y1$[f0O!0n^'p+02!3$e%01!6iz$[Q3S!#Tp&!sY'Q3S!sZ1gO!0mS$kh!/cP$4Lfz!#R?%!&`q$S?IQ6sp+04Pp!3Z5fS?Jp+03LQ1!3::%!t<&!5/V%?!-88%f0O2S?L!#Ku$?LQ1QQ?KQ3yQ9o!t]&!5-Ci1!#Ms$M!vZ$+06;!&Ri/op+04Nf|!#UP/!0Y^%?NO2S?OQ7?f1fj!/?J%?N!wh%f!0N4%!2$0$!w[%!#S\/!2rm%?PeS?QQ?P!#S\:k!#PT$R!#S\-?RO1S?S!#S\$?T!#S\8?RQ?S!#S\%?S!#S\'!#Ro&SO4S?UQ?T!#Ro2kO4S?V!#Ro5dO4S?W!#Ro\33!uA%XO1S?Y!#R>,X!wI%Z!#Rl2PO2S?[O1S?\!sT-[!sT%]!#Kh6U!y5,!4F~i1S?^O!8+s,?^O1O2!#LzH!#LD3!2'6$S?_!#LG+>!#LG4@!#LG5S?`!/\};5>!#Gt/!/dRU!/+Q9G!/']:4O6S?a!#?<,!/]8J!#=%3!/pz+3rO2f1!/d/$Q!/]F6!#:|'1!-;H%!y6%b!/;b$p+05!+61$!#3'-51p!#3'lO2Q?b!t6$fO!/l$/!#9n$!-}CR!#:L%i43!#V>$1pB214!vY$!#:V~!#:V0eQ19Q?OO2p+04dO6Q63O;i443HyqpB0144i452!s2&5g04mN!w~,?K!0,u+!#6?%B012X!#9=%O3eO7!3YB%zQ?IQ?JO4g04nkS?c!&\R$4Mf{!3_-$Q1JQ3hfeg050RS?d!#6&/!1J=%?eeS?fQ?e!#6&:!7Bs$?g!#6&/gO1S?h!#6&%i!#6&9gQ?h!#6&&h!#6&3RO4S?jQ?i!#6&2jO4S?k!#6&5cO4S?l!#6&]!&OU$?mO1S?n!#4,,m!#5T$o!#6&2OO2S?pO1S?q!sT-p!sT%r!#ZlZ!#4p3!3&X%?s!#4p+<!#4p4>!#4p7t!#4p@!#4j7!0T2,!#PYB!/J+/!1K8F!0cc$!0QE'O1S?!#E`$!~4fp!}|~!}|46:Q2v!2_3B!s%~!s%~3VQ9L!0mM>!s$~!s$<S?!#nR$`Q!2eY$!2[u&Q3!6Bz%30Q!#4V$!/JI'!sL$Q?vO1S?wO2S?xQ1W!#4R$7;!s1%!/JA??xQ7;!/JAb1J!tV$!/IM$JO2Q?wQ7:!/JDQ?vQ7:!sk&7:O2O<OBQ1WQ1W!t$'WO2S?yO<Q!#61$!#5v$!#5cK?nQ!#54'?qQ!#4jg?sQ!#4+~!/BC1!v4$3S?zQ5_Q9b!#4BM!#A@$7:O2S?{Q9j!#4N&Q!#4G~!#4Gv!/eO'1`Q?x!{~$eQ9oQ77O1g052HQ!7U~&!7@'/!7T\4!7@;fOHO6p+03EO<!3r8'!3wb&!#?o'Nf|!3rM$!#?o%fQ?dQ!#NW$!#M<$!#M%$!#LnK?YQ!#L?'?\Q!#Ku8!#<qW=!#p%1=!#<n4?!#p%B!#<ku?z!#<kOQ?{!{D~!{D~!#<e1g053jS?|g054JS?}O1!#8i+7;!#8i8!yl$!#8i'!sL$Q?|Q1RQ1jO1S?~O1S@0O1S@1O2S@2!#8y'!sT$g055kS@3Q1OQ?~O2S@4O2S@5!#9<E@2Q@5!#9<b7;!u%$!#8O$;O2Q@1Q@4!#9<Q@0!sZ&1r!s],?|!sL/!se$Q!u^$!1#m'Xg056HQ?~Q?~!#H}&~O2O<!#9|,!#9q$!}j~!}j1g0575!wR'Q3fQ!&T7&!wc&!4<G$rQ@4Q?~!%e]&1`Q?!0ZF$S@7!sG,1O!%}0%@4Q1r!~lH?!~l2?!~l%?F!~ZM!/S{/!#V<T!2Nx:!#VS8?a!#3S@!0Nc%\!xI'S@8!#r~,!/p@U@8Q5_!0O\,9i!#sq0!#=oD?zQ7L!/X|$!#=d'!#X=OB!2Oj3!y=$!7td%rf1!y0-@7f!&&{%!#Df$Qf1Q7:!#Xe%!8I8$V!#8%/!#Xn1!s+$!8;|%1rf<!yj$Q@6f<Q1Jf=!3[v/!#l=$!#6?$!#6W$!$/0N463z!8H9$46i473H!s3&!s+%!#?I~!#?I3!#6D-?}O1!#6p'!#?[$<O1g057W!7hjJ!#>m$B!#>m'|!42#'!#>m'Of}!2n~$!#>m%gQ!#WY1g!#WY$@9eS@:Q@9!#WY:!2TT$@;!#WY-@;O1S@<!#WY$@=!#WY8@;Q@<!#5Z%@<!#WY3TO4S@>Q@!3|u24lO4S@!3|u55eO4S@@!#WY]4!uA%AO1S@!1dj$O!uD$!s7$CO2S@D!#W\2QO2S@EO1S@F!sW-EO1O2S@G!#Ipf_Q!#dhBQ!#A1c9f!#A1P1Qf0Q9GO2S@H!#A;~!#A;~!#A;&!{C%!#@[$9P!#@8'9V!#?uE!32Y$9^!#=O-!zr%!z_%!zLL@BQ!yr+@FQ!yP~!yPl!3%5$!#P+RQ@H!3#a$!#P&~!#P&~!#P&19P!#7M%!uT%9HQ9p!#7a&p+035!#7&'}!2~m+599p+04Pf~!'E?%5fhg05:mO6Q:@f~O1Q8\!%@G$p!,M_$!$MR$eO1fHO4!&&y$!s@3Q!%A3'HO2O1S@IO4fC!1O<&=Q1r!s^,!'N<'f!%W0$!wk$ofOQ@IfDO6O4!2}y%!tK6p+06C!#yX-33p+04R!s}&!3{G14!0wA%@JO2S@KQ7?Q5Hg05<bS@LO1fn!tn&@JQ1rQ8!3J1$!#y]0j!#9~%MeQ@M!#9{%?3!#9d'?5!#9\%N!#j793Q?5!#H8&5!#9\3WO4Q@N!#9Y2o!2Co65h!2CoL!#9S57!#9S$O!#w2-@O!#w2$!#9J0TO2S@P!sN0P!sN%!#T/iA!#HA1A!#T/4C!#T/W1!0]7taQ8R!/y&5!0UhREQ1rf0f1O3Q!0Ua91fp+05HfM!1<z5!#:f~!#:fj!#u`$@K!#u`$hO6!|`$YQ5HQ!|y$0!1UA$!7c$'XO<!'XJ6!~,5!sg&O7Q6:Q:AQ!2ho&!$v<QgQ6=O7S@Q!$z%lhO2S@R!$z%,@S!$z%~!$z%7@SO4S@T!%F]~!%F]ojO2S@U!$z6,@VO4S@W!%F`~!%F`mkO2S@X!$zF/@Y!$zF8@Y!$zF~!$zF~!$zFemO2S@Z!$zI+S@[O5S@\!$zL;@\!vk%]O4Q@]!$zL~!$zL[nO2S@^O6S@_Q!$zR~!$zRRoO2S@`!$zU+S@a!';e~!';eciO2S@bO6S@c!vfu@V!$ze~!$ze9@TQ@S!$ze?S@d!2bLF+035!${1$34!2bL&Q!2bG:!#7Z,@QQ@d!s\$!sd&3p,6FRESHAfgQ6=!sA%!sW&!sd%!1u~A!#;c>@V!#;,~sQ@W!#:m~!#:molO2S@ef4!}2,f!%5}~!%5}J!#6l$g!#:79g!#:7~!#:7~!#:7@@aO5S@h!#9Y<h!#9Y$iO4Q@i!#9Y~!#9Y[pO2S@j!%5&~!%5&UqO2S@kf9!%5,~!%5,b@!%YAw@f!#9C~!#9C:WQ@V!#9C9!2,o'!t?$!2,i233g05><S@lQ6!0K4$eQ6[O1S@mfJO4S@n!$:H%!#U>$JO2Q2v!#v;%!#|V$Q6=O!0JM$0fFQ2|Q1rQ@nO2g05>X!s{&!ss%!9,]$1rg05?7!sM'!se$eg05@RfJO1!#[C&}Q1r!#9cGf0!#MT~!#MT5!{f?@RQ!vg+@mfKO!#83,oO4S@p!#:D~!#:Df@U!u80M!u8/q!%ID~!%IDf@X!u30NO4O3S@!8_A&@sO5S@t!#;#9t!#N8~!#N8~!#N8\@Z!vM0P!xZ/uO5S@v!#;^<v!#;^$wO4Q@w!#;^~!#;^-!#M[~!#M[L@`!vU0R!vU/x!#;/~!#;/6!#L~wq!#:a~!#:a:pQ@o!#L~:!#LR5og05B<Q6}Q1OO2g05B^S@y!#:8%!s<%3S@zQ:G!sJ'S@{O2Q@{Q5tQ@yQ@z!#9VDf1!#9N~!#9N0@sO4S@|!#8o~!#8oJ@u!#88~!#88g^!}:0Q!}:/}O5S@~!#859~!#85~!#85~!#85]j!vJ0S!vJ,O5SA!'CA<A!'CA$A1O4QA!'CA~!'CAS@k!#L]~!#L]UrO2SA2!w,0U!w,/!#Lk~!#LkY!&&[w@u!#90QSA3!#93g|Q@s!z\&SA4O7SA5!#9948!#99%7O:f1Q@z!#K2%2=Q!#K2A!#8Rw!8KJ$!#89~!#892f2!#\T~!#\TIxO5SA6!#7D8A6!#7D~!#7D~!#7D]k!#3=/T!#7D07!#7D<7!sH%8O4QA8!#7D~!#7DRA!%k#~!%k#VsO!#7A0V!#7A~!#7AeZO6SA9!#7Du}!#7DQp+039!#63%8!#HF,CAp!3EN%3!0d|06U!#6^$1fkfNp!9,[%!%hQ$!%]:'2!s'$Fp+02Bp!%jD0p!%^bE!,vK&7g05E1SA:g05FVSA;fJQ!9MK&!tf41!%``<o!%``7!tr-!%``6kO!%``$!u3D!%``U!uc3!%``$NQ6cp+01J!5Kj937f<O6SA<f:fefCp+06L!$/J+!$/O&8!4<a&!2f6$F!$/T$7?p+03>f4O;SA!7?D,Q8\!&V2<l!&V2<lO!&V22g05H<g05I^!zZ6addr!:G:;7O1fHp,5HdisjO4SA>g05K9!tc&!$ZU'!tS%NQ3eQ:y!tK-!5,p+!t5$!9g0/!+JZ-kQ6=O4SA?O3O1SA@Q1QQA@!9gL/!sB$2O4!9ji&lO1SAApB112Q!9j}+AAf0Q7?!3wM264Q1QQ64Q65O2O!1#;$1O3!}1$!9kK-p!9kK&Qi483mapp?1000148Q2f!$AZ$!'t^/!zG$!'\v0kO!'\v,f]fYO4p,4HrngO6SAB!/>Q$kp+02cp+02_!$?`/o!$?`$ACeSADQAC!$?c%@AQ;aO2SAEQ1`Q@C!$?f$AF!$RD9AQ@C!$RD&CO2SAG!$?i,SAHp+02\O4SAIQAF!$?o154O4SAJ!$?r5mO4SAK!$?u]<O2O2SALO1SAM!$?P+ALO1O2SAN!$?{2YO2SAOO1SAP!sT-O!sT%Q!$@%kF!%&}$AR!$@++F!$@+4H!%&}6AS!$@/~!$@/;!1`p$aQ<]O3SAT!19I/SAU!$@@'AU!1utR1df0Q3S!%8d$!s7&1!1RD$AV!1u};!%FY+3QO2SAWQ;[fY!$@c~!$@c}!}-%9RQAEQAFQAHQ!|5%!{z%!{gLAMQ!{8+APQ!znhARQ!z0~!z0?!5Ca0<h!1gp+AX!z,,X!1v1S!$et%!1>;&!z2$f1Q!4Jm$!s<,!z4846Q!3DT2!z@&O2O1SAYfL!zA~!zAx!1=S'ff0O`Q@|g05KZQ@r!&g3CA3!#Sh1ei493Hd0pB0149f0O1Q8ZQ@z!#x1$:Ag05MM!se,4O3!$4YG!#Ee2~g05Ni!#Ee~!#EeIQA:QA;fJQ!#Ba&Q!#B%/A>Q!#<j6!~K%!~?~!~?t!1]pB!1h}6<K!1hoT!%j^&8!%k9&4f8!%kX/!s4-!5<_I90!s[0!t$'!5<=$8O2!t/5!sF$6B!s?23!tq:8}!sO1!1ie^!1T2U!1h+Z!1j#0!1i'%A!1j#`!1i$,<^!1hb$AZ!1R'2<d!1TEL!t=@A!5Tm0!%jb`!v#%[O2SA[Q!1zn'6H!1z^/A\!t3ajQ5_QA!1m/'A]!%jUM!#BzH!${D&!5W{+!%k+mi4:4__x!sF$4!$2w$!${x&B!1iuFr!1U+/!1ih,Of7!%&K'!1iu'6!1TD$f1O2f:O!+oD,`QAVf3O2Q!1{k/d!5f5$!1TwG!%k'M4:pB!1j&U!%k9%MQAW!1j7/Q;[fHfYp+07hp+07lp+084!%k@/!#F2~!#F2y!#P:$2~Q2}!:{92A^!wy%@CQ!1jO$3|O2SA_O2!#PT>AGQA^QA_!&8#R!:q~344OBO<!#<Y~!#<Y|!1^`?!26k3M!#;I@!26A;!#:v37Q8~O4!1h~i!24,+!#67B!1h~~!1h~&!1hc<!1hHH<f!25R'!5g\-!#:kI!#Kz,!sH;!#9VC!#9%m!#Ms0!2ud7!1gEx!s+$!sJ$!1g5h<if!,%4,!#O3$!5kC%!#OI-!%}-'!5L$$Qf7!1Eb$!#8|C!#9&S!1fuS!#8~,3|Q46QAYf@fHfL!#8v2!1fp-!#Pg~!#PgxA5p,9gret_mre!#Og&2!#PqB5!#Pq2p!#Pj'n10213|13601021112R1113!2bR$|!s+$6!$q&[gO2Q@nO3SA`!$3&%AaO4SAbg05P[QA`!#R|C!$]p'Ab!$K4~!$K45!tx%c!$JU~!$JUgb!#wH/L!$76,Ad!$]t~!$]tKqO5SAe!$$F9e!$$F~!$$F~!$$F]e!wx0O!$$F0f!$$F<f!sH%gO4QAg!$$F~!$$F-!#|=v!$#x8@}!$#:~!$#:[R!$&rvAd!$I_~!$I_9AcQAa!$I_=!$nM'O:eO9O;!#56R@QQ@dO9p,;gbind_mbind!sG54O6i4;3F!:k}$4;i4<3Bi!s3%<i4=3PM!s3%=i4>3ZQ!s3%>i4?3ZP!s3%?i4@3GH!s3%@i4A3FR!s3%Ai4B3CR!%~\$BpB213ui4C4STK!sG%CpB014Ci4D3MI2!s3$D!4ph&11!v1$10!5_T'pB012Ti4E4ART!sT%E!sT=!'&L~!'&L6U!'NsiS!%/<,Ah!%/<~!%/<7AhO4SAi!'&?~!'&?gX!%//,Aj!$Ng~!$Ngf>_!%-w/Ak!#<p9k!#<p~!#<p~!#<p\>m!'&5/Al!#<b<l!sH%mO4QAm!#<b~!#<b-!&~0v!$=\T>e!'%S~!'%S@!'kbvAj!#<b~!#<b:iQAh!'%&Eb!'%&%a!#N[%3v!s+$up+01ffIfgfhO8i4F3DpipB014Fi4G3Hb!s3%Gi4H3Hl!s3%H!5sC1!#:m5I3bs!sS%I!sS7!3W5$!sS%!#;bDJ3Hw!ss%J!ss+!sS<K4Hpi!up$4K!sTEL4Hpi!#{O$L!sTEM3E!'Pb$4M!sSC!v{$x!s+$yp+02B!'iT%f@O8!un1!sh@=!sL7!v\%i4N5Hre!7/c$4Ni4O3Hk!#?$$O!uAEP4Hfr!sT%P!uBI!wnEQ4Hfc!sz%Q!szHu!s+$vp!/|D$f|f{!v;3!t;=R2m!t9%R!vA=!sR'S3!tf'S!sSET2F!sR%T!sREU2v6!sR$U!sREV2v5!sR$V!sREW2v4!sR$W!sREX2v3!sR$X!sREY2e7!sR$Y!sREZ2e!uR%Z!sRE[2e!uR%[!sRE\2e!uR%\!sRE]2e!uR%]!sRE^2e!w~%^!sRE_2e!|E%_!sRCpB013{!sxE`2v!tL%`!sREa2v!tL%a!sREb2v!s2$4b!sRA!|Z'i4c5Hpost!s[$c!s['1!#7P9!sFC!s{$w!tI?212R!#K]?!#H6-O!,o$:fNQ2;fM!#::&yi4d3LV!vD%d!tM7!ts/i4e3VS!sS%e!sSEf3SP!sS%f!sSC!sL$B!syEg4FR!tO&g!sTEh2H!#P3$h!wE+!sR<i3Σ!t#%i!yCEj3cf!zD%ji4k3s!:\R$4kpB013zO=i4l2MCpB214l!s+%!#T2I!#ND1DQ:j!#T53!sJ74O!<0?N\O:ei4m3PM!#Sd$mi4n3ZQ!s3%ni4o3F!;Aq$4oi4p6Henv1a!s6$pi4q4ART!sD%qi4r3HA!vU%ri4s3MI!s3%si4t3WM!s3%t!vo+!#@U;u3MU!sS%u!sSEv3Z!yn&v!sSEw3G!;8a$4w!xsEx4STK!sT%x!yuEy3FR!sS%y!sSCfw!:C/+!tU20!t#5z2u!#8`$z!s~20!zI5{2u!#8`${!sRE|2u!#8`$|!sRE}2u!#8`$}!sRE~2b!#;4$~!sRD502b!uR$50!sRE12b!uR$51!sRE22b!uR$52!sRE32b!uR$53!sRE42b!~H$54!sRE52b!x~$55!sRE62u!s~%6!sRE72u!s~%7!sRE82u!s2$58!sRE92m!s~%9!sRC!s+$j!sLC!sF'!#;'%!sF$!s/%!sl-m!sl?212Ri5:4HA!;B=$5:i5;2c!tt%;OCi5<3HAppB215<!s+%i5=3mo!sb$5=i5>3Mw2!s3$>i5?3INA!s3$?i5@4ESP1!s4$@i5A3ESP!s3$Ai5B3!;O%%5Bi5C5HAlo'!s5$Ci5D4Hout!s4$Di5E3Hlv!t\$Ei5F3Hcr!s3$F!uqCi5G4Hcre!sT$G!uy7!sT1H4HCRD!sT$H!sTEI3_H!xd%I!sSC!s+$w!sL?2!sy$J3_!;G}$5Ji5K3_!#6C$5!#OQ+!xR>5I!sLCi5L3H!-`i$5L!u%kM2MI!wn$M!u-%!u#X!tR\!uM%N3ST!wP%N!u#EO4HbdE!sT$Oi5P4Hcf!s4%P!v^EQ4Hcl!sT%Q!sTER6Hlive!sV%R!u=ES4Htp!sT%S!sTET6HenvE!un%T!unEU3Lcw!sS$Ui5V5Lcsep!s5$V!u@EW6Labov!|W%W!sVEX5Lmono!sU$X!sUEY6Ltrans!sV$Y!sVEZ5Lrefl!sU$Z!sUE[4Lloc!sT$[!sTE\4Lpo!v8%\!sTE]5Lpush!sU$]!w{E^4Lown!sT$^!sTE_5Lperm!sU$_!sUE`5Ls!xC'`!sUEa4Lstk!sT$a!sTEb3Lmi!sS$b!z&Ec4Hgo!t%%ci5d4Hw3!#3}$d!vpEe5Hwant!sU$e!sU?!t9%f3LR!#3U$fi5g3LOW!s3$g!t7Eh5USP1!#AN$h!sUEi4USPH!sT$i!vMEj4LO9!t&%j!sTEk3LOS!sS$k!sS'!#F#;5l3HA!z/%l!t$Em3HA!s3$5m!w}En2HA!sR$ni5o3Hf!|B%oi5p3H!:w[$5pi5q3Hfd!s3$!$;H$E!s+$F!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!tN$3!t:$3eo").
Qed.

End Z.

(** The handle's cells at the entry, then [giA_entry]. *)
Lemma giA_z : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (cf : config),
  fdfs_only PMc -> mat_stable PMc -> frm0 fc ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc GZI mE)) cf ->
  implMA (gz_init gops g) sE giA_Q cf.
Proof using HAlo HA16 Hmsgok Hout0 Hz0 Hain Hmode Hs0 HgfE HlvE HcrE HfkE HlenE HceilE HcallE HartE HenvE ERRA DINITA FRESHA FREEA MALLOCA Hheap HlawA Hres HPHI0 CRD fk_of Hnobs AF Hzrd_weak Hzrd Hlaws client Hstk Hcpcd Hcpcf Hcpcm Hpce cfk_of cstack_of cpc_of stack_of pc_of gbind_mbind gret_mret.
  intros t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc PMc cf Hfd Hms Hfc HA.
  pose proof HgfE as [[_ Hrel] _].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  rewrite Hain in Hzs. unfold GZ_OFF_STRM in Hzs. rewrite Hs0 in Hhead.
  unfold gz_zstate in Hz. rewrite Hz0 in Hz. destruct Hz as [jz Hz].
  replace (A + GZ_OFF_STRM + ZSTREAM_PUB) with (A + 184) in Hz by (unfold GZ_OFF_STRM, ZSTREAM_PUB; lia).
  destruct Hmem as (_ & _ & _ & Hpath & Hmsg).
  eapply (giA_entry nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 jz); eassumption.
Qed.

End Paths.

Theorem gz_init_okA :
  gz_init_stmtA gops pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live cl_frames
    RT nstep fk_of cr_of lv_of phi PHI0.
Proof using ERRA DINITA FRESHA FREEA MALLOCA Hheap Halign HlawA Hres HPHI0 CRD Hnobs AF Hzrd_weak Hzrd Hlaws client Hstk Hcpcd Hcpcf Hcpcm Hpce Hpc cfk_of cstack_of cpc_of gbind_mbind gret_mret.
  unfold gz_init_stmtA, gz_contract_A, call_contract_A. intros g file Hs0 Hmode Hain Hz0 Hout0 Hmsgok.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  destruct Hpre as [Hf Ha0].
  pose proof Hf as Hf0. destruct Hf as [[Hfile _] _]. cbn in Hfile. subst file a0.
  rewrite Hpc in HA.
  pose proof Henv as (Henv0 & _ & _ & _ & _).
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. inversion HAL as [|? ? HA16 _]. cbn [fst] in HA16.
  pose proof (Hheap _ _ _ _ _ _ _ Henv0) as HHB. inversion HHB as [|? ? HAlo _]. cbn [snd] in HAlo.
  eapply (giA_z ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g Σ); eassumption.
Qed.

End Main.
