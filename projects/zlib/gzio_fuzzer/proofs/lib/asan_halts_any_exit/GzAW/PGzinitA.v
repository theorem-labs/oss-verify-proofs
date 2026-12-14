(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Exec ITree Nodes
  RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow RT_iface D_defs D_kit I_lift Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzWrite GzRel GzFrame GzContracts GzEnvLaws
  GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzR Require Import GzRFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require Import ImplMA GzContractsA GzKeepA WalkA KitA RtCalleesA
  GzLibContractsA GzLookKitA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAW Require Import GzCreditA GzWriteContractsA GzDeflCallsA GzInitKitA PGzinitWA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_PGzinitA () := KReplay.lz_vm "#&GoI47Corelib4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!si+7Numbers7BinNums1N02!sD=8positive!sKI3C99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit1A8RT_iface3rtsI4ELinuxProcessSemantics?!s<25State5Model00!vJ<6option00C!s~:5Riscv7Prelude5bvmap!ujG1!twK3Run6config00!vGj9fdfs_only!sw_3Lib5RzCPS:mat_stable!vh25Logic2eq!w&/!yc4Z00C56Stdlib6ZArith6BinInt1Z6of_natC!wh<length!sf<3mul!u\_2Gz6GzDefs6g_want!{{>Z02!whj4ASTA!wc`GzA5WalkA3pin!z'K>!{4$!sE+=machine_state!z=a3Lib6M!}+$2MS!z6dFrame3mkRC!#4u?7Z_to_bv!t>_4GzAW9PGzinitWA6GZI_M1!z/=add!tcA;bv_unsigned!yd@3!zwlself!zYa6Shadow3SHB!}b=shiftrK!#6LB!|4`6Common8PropExec7seg_rom!z[dImageA5asegs!ssc4Step8rw_cells!z<n8gi_frame!~{c<GzContractsA5env_AC<!tub8!tu&A4Main5Paths1Z4giO1!#=yjARTK!#@g@1!#A/<prod!#4t`2Gz5GzRel7gz_head!}Xjx_have!ssi3g_x!spi5x_pos!#43kmod!uYj4g_fd!#>Q;3fst!u'lpath!#7K?1!t9i8g_direc!u0j7g_leve!#A1i:g_strategy!vwlseek!zejg_err!~5h8msg_add!sti7pad0_14!ssizs_head!#5UA2I!t;^3Lib5Cells4cell00K!ssn5!u0<3nat!#P9-!sE71!#:<y6giA_p!#>|c3Arr5u8a!zFj<ivs_disjoint!sxh5fp_of!#;b+5Lists7ListDef6Foral!#Rh4!#N~$3and!#Na=2l!#N]<3snd!#GQ<pow!w?c2FP4frm!#Tq<!yT$!#S@krt!#B]$s!swj6rt_sp0!stnvs!#Rk<2le!wS=sub!vDncreditK!zya;!#E{,5gz_fn0C!z`3Peano2le!xRl7rt_live!{:23Nat3ad!#Cx_!#HG39live_keepC!vHnow!#Ph/!#ND91I!tAa!#Bj'zst00C!#3?7notC;!#7^u9giA_fact!}>k:USTACK_TOP!#R=<modulo!|3k!t?%WIN!swj8RT_!sz$!z`c6ImplMA6i!s,$!#?6cNodes4nod!#\0b!|K34obsF!sx_4Spec5Monad4mretK!#PH@!#?i~_gd!|7x5giA_Q!u/z:giA_zpartsC!#87po!#J9b9GzEnvLaws8env_laws!sxl;law_mem_inv!s{l7law_st!unm=!sw%ack_s!#9Uc!vm-law_perm!twqown_write!twrush!wiqpo!vjm?law!#D}$_local!t#l>!t#,refl!u#wtrans!u#wmono!u#wabove!u#qclient!|mp@!s~-!{vd!#;x4TP_AC4!#@n%!#Oi$4List2In!s=74inc!yTc!#8%-3gzf!sub!#eU'f_r!#]uj=GZ_STATE_SIZEK!#FH62eq01!#Fb76eq_sy!#n=d!#ur$C!#t_%_!#s&,!t%j<!sv'_lit!x\+9micromega;ZifyClasses7rew_iff!sMB5mkrel!#GW24Znat5Nat2Z6inj_le!smB6mkapp2!sn+5!sm$8PeanoNa!#N8+!t6=7inj_!#N[a!#J+-FRAMES_MAX!#Qxm9gz_callee01!#Rwt6!w'B9and_morph!wTCeq!xi$!w4=9is_nonneg!#MB;>pow_po!sN'!#\E74True!#\F=:pow!t6'!u%59SatDivModCZ_mod!sP&!t?9!#IA+:comparison!tI>7!sL%eI!tF5:ZM!vT,!s\$!x,$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!sR66VarMap1t03!sD@!sbA2I!sD?!v@75Tauto8GFormula08I!ugC7!sQ'0C!su;5eKind!#xV<uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!w@8!sI22!sIE1!tbD3Op2!t;G4K!v`A!t8J5!vgF5!t\E7!x]<8B!sm&!sH6!{j-CZ!sT$Checker_sou!y:?bool!$@P-!sF81!t@A=!t@0!sR6!|&&4fin!#=|c!$5%%stk!#@5;!t4f3Mem7!#RZ&!#VTx=giA_owned_out!$>O8or!$'Ni8gz!t:%!vS,!#p$03map!tR85False!y94!#:y-!#D_89!s_$!wS$!sE77f_equal!sC88!x4%_r!#Fwh6x_nex!$%clsiz!#mw=op!#i\n7POS_MAX!syn6in_!#vnd!$#|+h!#u5`!$'T/star!thmeof!xclpas!$-3lrese!zNnkip!zN=eqb!vojs_ain!u+mt!#_Dc!ss's_nou!vnks_a!ssl7GZ_READ!sti4zle!wFkb_data!tfjg_!y-d!#:F%ou!#z4%!~ak!x9mg_again!#xP8iff!s?,7!#QB&MorphismsDiff_impl_subrelatio!#\y7=!$,x$_f!s,$!#?ay>giA_self!#>R%!#P,;div_mo!$-X=div!sC<=mod_pos_boun!#}><!#Q`-!$L`_3Lib9LiaTuning9zify_done!#HfE6!#HfD5K!#C$:2!s@<!$A&_!$WA+>!#z@$_ret_ev!#DY9ex!$Vwk6ret_pc!stc!#Hx$5munch!srjw!#jTb3Lib4Exec3ev!~v`!$X<2gi_w2!#zzx6giA_A8!{,F3!#Q`H!#TRE6!#gD9x!$I>c!#FZ/gz_postC:!vUqgiA_R!tv_!#dR-rt_after_fC!$aUX6ms_mem!~ji:asta_unpinC!$j9M9cf!$Pg$l!$%Z~perm_d!#]q'7Sorting;Permutation!s2/!#Pc93and!#69j9!vM$!#3<c!sv2true!#5$h9stk_split!svi<munch_weak!#DX`!sy,7outsid!#wHbR8GzR!sw$:!sw&_in!zKz9giA_in_O!#ccF7!vEi6sub_fp!ssi3iv!#xB_1A6ZA_kit<ART_of_!#<sc!sx,w!#}M%con!$?<j=!$#H&tatic!s{j7in!#Jhc!$?n-in_f!$gyc!sw-@!sw+_shad!#Y:`!we+;!we'nil!zJiB!$ke&!$/2$por!#|DB;!#|D%_rev!sQB8or!#wS&!#a=6!sk%fl!slB3inj!sI68ZifyInst7Inj_Z_Z!#}}Dap!}xj=!$W<&_f!$q'e!$[f$:!wM%size!#67y<!$[+$!#35%!#QU5;!#QU%imp!yuaGzA:GzLookKitA;gk_u8!#4Td!$Ze+gz!#73a!#VC,b_ptr!$Olh6gz_src!#lDc!#_x+src!vPh9comp!#Yqm8GZ_WRITEK!vWp!#n&85proj2!u~igz_field!$z,d:GzInitKitA?init!$nx%!$77e!ty%;GZ_OFF_STRM!swiZSTREAM_PUB!w-=1!t:h8gz_bytes!$dB<ap!}xkg_msg!u,h6gz!$<?l8set!#7u$!|2iset_in!}#i5gzbuf!#UEo5keeps!#9,m>gk!#dW%!$N%$!#Q/>B!s2-_!%:k%!uQm9!uQ$!#BSb!vN3res_w!#45c9GzCreditA6gz_phi!tqn7res!#yBe!sy/8fresh!$X%d!#{8/msg!sxrout!sxq3gzw!|&c4K!xT%w_wz!~ei!$i,$!%'Ci6g_junk!$jok_z!#B#j3s_!vOm_z!vOk;Z_MEM_ERROR!y2c!$R@/@!$p_'!#`C$r!#3ld!%C@0DI!%;,}2!t|d!#By,>init_ok_hand!$NB,!#Ld,9in_or_app!#]G~in_O2!tM77map_!#ACa!#nn65s!uEz;!#g3'!#5x`3GzP6GzCall>disj_all_!#?'c!%+l+!#Fm&!$Wu0!%'y82!#}u>5flip!sH/Program6Basics4impl!sf?Iiff_flip!#~b4!#9Wl8!va'!|Lo;!|L'!#G;p!$1El!su$!$1Gl5set!#8yp2!tgi7set_out!tii3gzx!#:cj9set_x!$Awb!$}X-entry_s!#}Wn3GZI!ueb7GzWrite7gz_in!#r0`!$|a,1M!vUj7call_ok!$`9x;!s}y<!xRd!#:A'<giA_mc_small!#rw5!$[N:!%jVj5mco!zra!#y~+8asta_p!$;|`!$#<,!$3$%!$/;a!}Z0_malloc!}Zn5gi_w!%X1j@af_!#tx,!%58b6D_defs;ASTA_unpack!~^j5mb!$W7a!#A#$Ops7g!wZe!ss+5g!tfl6gfresh!%E2<sum!$WofOps8gd_init2!sth4gr!$NEc!vl'free!uYjz_erro!$XKiAmsg_out_of_memory!#3zh<!#3z%bindK!$9oC!$l-%5!sOK7!$_\~!$_\$!$Mba3GzA:RtCalleesA@call_c!#;I%_Au!t&`!$ba%5wr_at!spg8bytes!ssb!$&,-unwind_!$,lc!%p>%ac!$+fj9rng_clas!$-\j7rt_ce!#g@`!#<H-LIVE!$``b!%EV,;!}>&!$;'b!tq-<!xK&ok!xNd!w],ALLOC_RA!%zs_!~81;giA_site_m1!#UVB1!$Q^@neg!$Q^$!%&|+!$,Z$PreOmega1Z;div_0_r_ext!sL>mod!sL'!#5CJ4!$H_=3Pol!$ADj=pin_!&-Sh!$QS+pin_!&-W+!#4Zb!$Q9%;!$Q9$_ev!#7K`1A5D_kitA!$4s'agree_nw!s|g8!ss%o!#9>c7GzKeepA>!tu+!#^dm!%w%%!$nt@6to_nat!$[0<max!$6a>@!&3F$_!sm%_eq!sp<8max_spe!$-uh<!%l]%!$5l~!$5l&!wZ%!#?~}gzo!$wL&!#gl4:!#{;$_map!z,c!#|q1!#>Y$rang!y6=8eqb!w|$!#I[;7reflect00!vAz8giA_comp!#4gi!#5_'!$O6d!s{+?!#5`+!s|%!#kg}want!$MZ|:giA!%|Y&!{Y~!$5i%in".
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
Lemma giA_oom_ro : ro_bytes asegs GZI_OOM (gz_bytes (msg_out_of_memory ++ [0])).
Proof. unfold GZI_OOM. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.

Lemma giA_oom_cstr : forall m, mem_inv asegs m -> GzContracts.cstr asegs m GZI_OOM msg_out_of_memory.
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
(** 1.4: gz_init's frame is 112 bytes (`add sp,sp,-112`, 13 saves: ra, s0 .. s11; 1.3.1's was 96). *)
Hypothesis Hstk : 112 + RT_STACK <= stack_of FGz_init /\ 112 + cstack_of CMalloc <= stack_of FGz_init
                  /\ 112 + cstack_of CFree <= stack_of FGz_init /\ 112 + cstack_of CDeflateInit2_ <= stack_of FGz_init
                  /\ 112 + stack_of FGz_error <= stack_of FGz_init.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Hypothesis Hlaws : env_laws asegs addr env frame client.
Hypothesis Hzrd : zrd_keep_law asegs addr zrd dblocks.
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
(** The instance laws, as in GzA/PGzlookOkA: [law_A_keep] (the memset), the owned blocks below the stack, and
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
Local Notation gzh := (gzf asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation res_w := (GzContracts.res_w asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation envA := (env_A addr env cl_live cl_frames RT).
Local Notation implMA := (implMA asegs node nstep obsF).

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
      (fun ms' => gz_post asegs (envA Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    c sE mE lo [] [] (fun r => owned (Some (fst r))) (giA_R g A) r s' ms'
                  /\ rt_after_f RT Σ' (bv_unsigned sp) lo mE (ms_mem ms')) cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr_of FGz_init <= rt_credit RT Σ'
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv_of FGz_init)%nat
    /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned (Some g)) (owned (Some (fst r))).

Lemma giA_facts : 0 < A /\ A + 248 < 2 ^ 47 /\ 0x7fff7f800000 <= lo /\ lo <= bv_unsigned sp - 112
                  /\ bv_unsigned sp + 16 <= USTACK_TOP /\ bv_unsigned sp mod 16 = 0
                  /\ rt_sp0 RT Σ - STACK_WIN <= lo /\ lo + RT_STACK <= bv_unsigned sp - 112.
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
Hypothesis Hhead : rw_cells asegs mE A (hd nxt 0 inp outp).
Hypothesis Hzs : rw_cells asegs mE (A + 136) (zs_head ni 0 ti no ao to p1 p2).
Hypothesis Hfields : gz_fields addr g inp outp nxt start skip ni no how eof past rst ao.
Hypothesis Hpath : u8arr asegs mE (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0])).
Hypothesis Hmsg : forall p bs, g_msg g = Some (p, bs) -> u8arr asegs mE (addr p) (gz_bytes (bs ++ [0])).
Hypothesis Hzz : rw_cells asegs mE (A + 184) [CB 64 jz].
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

(** The path and the message, unchanged (GzA/PGzlookOkA's [glA_pm]). *)
Definition giA_pm (m : mem) : Prop :=
  u8arr asegs m (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0]))
  /\ (forall p bs, g_msg g = Some (p, bs) -> u8arr asegs m (addr p) (gz_bytes (bs ++ [0]))).

Lemma giA_pm_gen : forall (P : mem -> mem -> Z -> Z -> Prop) m m',
  (forall p n bs, In (addr p, addr p + n) (fp_of addr (gz_owned dblocks iblocks g)) -> n = Z.of_nat (length bs) ->
     P m m' (addr p) n -> u8arr asegs m (addr p) bs -> u8arr asegs m' (addr p) bs) ->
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

Lemma giA_pm_munch : forall m m' W, giA_pm m -> munch W m m' -> wmono asegs m m' ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (gz_owned dblocks iblocks g)) -> giA_pm m'.
Proof using HfkE Σ Hres CRD lv_of cr_of fk_of RT cfk_of.
  intros m m' W H MU WM HW. rewrite Forall_forall in HW.
  apply (giA_pm_gen (fun _ _ a n => disjoint_from W a n) m m'); [| exact HW| exact H].
  intros p n bs _ En D Hu. apply (gk_u8_munch W m m' (addr p) bs Hu MU WM). rewrite <- En. exact D.
Qed.

Lemma giA_pm_keeps : forall m m' K, giA_pm m -> keeps asegs K m m' ->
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
  ASTA RT Σ1 (pin PMb mob) (eq (MS (mkR (wz GZI_M1) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz (A + 44))
                                      (wz (addr pi)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz SHB)
                                      (wz ((A + 44) ≫ 3 + SHB)) s9 s10 s11 t3 t4 t5 t6)
                                   F (wz GZI_M1) fc None m (seg_rom asegs))) cf ->
  rw_cells asegs m (bv_unsigned sp + -112) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  envA Σ1 c s m (giO1 pi) (wz (bv_unsigned sp + -112)) tp lo -> ART RT Σ1 m ->
  frame c sE s mE m sp [] ->
  rw_cells asegs m A (hd nxt 0 inp outp) -> rw_cells asegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) ->
  rw_cells asegs m (A + 184) [CB 64 jz] ->
  giA_pm m -> u8arr asegs m (addr pi) bsi ->
  ivs_disjoint (fp_of addr (giO1 pi)) -> Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr (giO1 pi)) ->
  frm0 fc ->
  rt_frames RT Σ1 = rt_frames RT Σ -> rt_sp0 RT Σ1 = rt_sp0 RT Σ -> rt_vsh RT Σ1 = rt_vsh RT Σ ->
  rt_credit RT Σ - cr_of FGz_init <= rt_credit RT Σ1 ->
  (length (rt_live RT Σ1) <= length (rt_live RT Σ) + lv_of FGz_init)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ1) (owned (Some g)) (giO1 pi) ->
  g_direct g <> 0 ->
  implMA (mret (giA_gd pi bsi, 0)) s giA_Q cf.
Proof using Hrng Hdisj Hfields HAlo HA16 Hmsgok Hout0 Hz0 Hain Hmode Hs0 HgfE HfkE HlenE HcallE HartE HenvE Hheap Hres HPHI0 CRD fk_of AF Hlaws client Hstk cfk_of cstack_of stack_of.
  ltac2:(KReplay.run1z_chk (kr_t_PGzinitA ()) [] "#6UZp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2p'3p'4p'5g0000S10g000PS11g0013S12g001QS13Q!s%$g0026S14O1O1S15O1S16O1S17O1S18O1S19g002[S1:p,2RTO1g003fS1;p-0pB1000Q1;p,3ptrQ19p,2StQ11Q12Q!t1'Q!sx%<O1S1=O1S1>O1S1?O1S1@g004\S1AQ18O1!su%S1Bg005>Q!ty$5jS1C!sk$!tq&DO1Q1@O2S1E!t6'=!s@%FQ1@!s%Jg006OS1Gg007DfF!uK$8UfG!s/$9fS1Hg00:@S1Ig00:^S1Jg00;>S1KQ18fEO2!sO$;^S1Lg00<;S1M!uy%p,2DSp,2ISp,1gO4S1Ng00=HS1O!u;/PO2S1QO3g00=fS1R!vy$fJg00?2S1SfIfHO2Q!tT$@<S1Tg00ACS1Ug00BMS1Vg00CWS1WQ1?g00D=O2S1XQ!s6'EOS1Yg00ElS1ZQ1?p,2spO2S1[g00FVS1\!wb-3Q1C!s%$!ti&]O1!s$%S1^O1S1_O2S1`O2S1ap,2gpp,2tpfAf@f?!t?%p,4addrg00G4S1b!u~;cO1S1dO2S1e!s^%Q1YQ1dQ!v7&!tU%DO1S1f!tP&2S1gO2S1h!t60fGO1O2f>f=f<f;f:f9f8p,2s2p,2s3p,2s4p,2s5p,2s6!v1+HAS1iO2S1j!tK+g00IJQ1g!tP$!uv'O2Q1iO2O2S1kp,2s9p,3s10!s+$1f7f6f5f4OOfCQ1XfBg00IjS1lQ1@O1S1mfDg00JLS1ng00K`S1oO1O7O2f3O5g00LmS1pQ1ofEQ1`g00N;fLp,2s0p,2s1!u;<p,2s7p,2s8!t`4p,2raO>O4g00OOS1q!}6$!wI+Cl!vS&p,3envp,7cl_livep,9cl_frames!z:%Lp,1cfGfFg00PbS1rfIO1Q!xb$tpp,2loO@g00R>S1!sX&MfGO3p,5!sl$p,1cp,2sEfIp,2mEfHp,2spg00SIS1tg00SiS1uQ1IQ1IO2S1vO1S1wO7Q!v0%IQ1dg00TIS1xg00UVg00VcS1y!ye;zO1S1{p,3nxtg00WmS1|Q!s<%}g00Y9S1~!sb:20g00ZFS21!sG;2!{:,[QS23!#55&0Q1I!~X$[nS24!sd;5O3O1S26g00];S27Q1Np,3inpp,4outpg00]YS28!sf;9p,3howp,5startp,3eofp,4pastg00^hS2:!sb;;g00`6S2<!sG;=p,3rstp,4skipg00aGS2>!sT;?g00bTS2@!sG;Ag00c`!sD5!z4&1gO5S2Bg00dn!si7!uL$d0O5S2C!s2%1OHO4!y'&J!#3%3!#3+$6O1S2DO1S2E!#4Y%2FO2S2Gg00f;S2Hp,2niQ27p,2tip,2nop,2aop,2top,2p1p,2p2O8!t8+K!t8:fO1S2I!#5h'2JO2S2Kg00gHS2Lg00ghS2Mg00i5S2Ng00jBS2OQ!s%~!s%~!s%%g00jaS2P!ug%QO1S2RO1S2S!s7%TO1S2U!v0'!s$~!s$2S2Vp,2jzO2Q1tQ2MO1O3S2WO4g00k@S2XfL!}P$l^S2YQ1ofM!#8~&PO1fO!sN$mhS2Zg00o:S2[!zM'!sK$Q1rfQO1O3O1g010ES2\Q1vQ1vg010fS2]g011AS2^Q27Q23!#4u$f0O3S2_O2Q2^g011]S2`!s@/ag012:S2bQ1P!#9[&!s%%]O1S2cO1S2dO1S2eO1S2fO2S2gO2O2i202ivpB0120S2hQ!tz6R!tz$3g012WS2ifNO1Q1HQ10Q1uQ1Ig013_S2jO2S2kO1S2lg014>S2m!#7a$WO2Q!s2&p,2ΣO2S2nO3!si$Ig015OS2o!sQ%XO2Q!s2&!sQ+p!sQ&9g016]S2q!sQ%YO2Q!s2&!sQ+r!ts$7kS2sg018GS2tg018dS2u!sO1vp,5cr_ofg01:5S2wO1O2S2xQ!sO&fZO2O2g01;HS2yQ1K!wc%;bS2z!sG%[!sG&=1S2{!sG%Q!sB&!t4+|O2S2}p,5lv_ofQ!t4'~!s_%HS30!w112|!si'f\!sJ$>_S3!#9,57dblocksp,7i!s0%g01@0S32g01@R!sW3O3S33p,1gO2S34O6S35Q1rfYO1O6g01A_S36!wS%Q29Q27!zV&B8Q2]Q!zC%1dO2S37!s7&!#4l42d!|H+38O2S39Q!zG/2IO1S3:O1S3;O2S3<O2S3=!st$s!#5\0!s%_C!s%:!sA>CQ2eO1!s$uS3>!#@T$2S3?!u^%!s6$Q2tQ1[!ui$^O1S3@O2S3AO2S3B!v+'Y!sG'<O1S3C!xv$CWS3DO2S3EQ2]!|F+DiS3FQ1[Q3CO2!w~$S3G!sm&2tQ2pg01EIS3HO2!t[+I!t2%!s6$g01FZO2Q!tO%JO2S3KO2S3LO2S3MO2S3NO2S3OO2S3PO2Q2]Q37Q3Pg01GjS3QQ1og01I8S3Rp,5nstepg01JES3S!#NW%uQ33!#B`$3Tg01KWS3U!sA%!s6$LcS3V!sI%g01MCS3Wf]f\!uC%4O3f[g01NaS3XfIO:f0!tM%!tV$=Q3OQ!tQ$Q!tL,Q!tG'3TQ!t7,Q!t2'Q3Wfaf`!t,,_Q3XfM!t$%!sw$2]Q3?Q3N!t$Wefd!t$,cQ3XfQ!t$%!sw$2]Q3BQ3M!t$Wifh!t$,gQ3XfU!t$%!sw$2]Q3EQ3L!t$Wmfl!t$,kQ3XfY!t$%!sw$2]Q3GQ3K!t$Wqfp!t$,oQ3Xf]!t$%!sw$2]Q3IQ3J!t$Wuft!t$,sQ3Xfa!t$%IQ3Jg01P<!{i$!#4h'NO2Q2^Q1N!#4@,3Q2cO1S3YO1S3ZO2S3[O2S3\O2S3]!}?'N!#4HA!#3@92S3^g01Q^S3_!#FF93`O2S3a!|a&]Q3a!v#Wzfy!v#,xQ3Xff!v#%!sw$2]Q3^Q3`!t$W~f}!t$,|Q3Xfj!t$%^Q3`p,5Hlawsg01RoQ1o!sh$!u_+!#Oj3!#No&6clientO8Q2]g01TA!sa83envO5S3b!sL%UV!sL@c!sL%Vg!tR@O5S3d!sP%X>!ss:4S3e!sI%YP!uJKO7S3f!s[%Zg!s[CO6S3g!sS%\9!uK@h!sL%]J!sL<!tO+6S3i!sT%^c!sQ&!sK$!sE&3S3j!sE%`;!sE9k!sE%aT!sE9l!sE%bl!sE9m!sE%dE!vMB!xi'6S3ng01e]!uPD!sZ,7S3oO2S3pO2S3qO2S3rO2S3sO2S3tO2S3uO2S3vO2S3wO2S3xO2S3yO2S3zO2S3{!{eVp+01Dp+01C!{k+p+01BQ3Xfo!{n%bQ3{!|p$cQ3z!t1ZHp+01G!t10FQ3Xfs!t1%!t$$2]Q3dQ3y!t1ZLp+01K!t10JQ3Xfw!t1%!t$$2]Q3eQ3x!t1ZPp+01O!t10NQ3Xf{!t1%!t$$2]Q3fQ3w!t1ZTp+01S!t10RQ3Xp+01@!t4%!t'$2]Q3gQ3v!t4Z!sv$W!t40V!t4&D!t4%!t'$2]Q3hQ3u!t4Z\p+01[!t40Z!t4&H!t4%!t'$2]Q3iQ3t!t4Z`p+01_!t40^!t4&L!t4%!t'$2]Q3jQ3s!t4Zdp+01c!t40b!t4&P!t4%!t'$2]Q3kQ3r!t4Zhp+01g!t40f!t4&T!t4%!t'$2]Q3lQ3q!t4Zlp+01k!t40j!t4&X!t4%!t'$2]Q3mQ3p!t4Y20p+01o!t40n!t4&\!t4%!t'$2]Q3nQ3o!t4Z4p+023!t4/22!t4&`!t4%nQ3op+01]Q!#fA\p+02:p,1cp+025!tF$Q1rp+027!#fH3Q2]!sv'!sV%6!s[$!sV&8!sV37Q!#LS%@!s;$!#jt&1g7O2O3S3|Q2]Q2\Q1u!u-%!#K$%}Q3}g01hIS3~Q1vQ3VQ1IQ1I!#Sd'!#e/'If0O3O1S40Q2`!s;0S41O4S42!#Ty'+02<O2O3i212pnpB0121!u-,O3!#;I$h`S43Q1!vN01cO1!sm/;O2S44!sX$Q43Q2k!vq1!sU%m!sU/O3Q!#Vz&Q44O2Q!#Vg&!t53O2S45Q1KQ3}!tj-2!s$/!ybZ9!ss%!yb/7!yb&eO:f0!xE18!sF%!tQ%:!xE8!x'+!wu$Q!wp%!w61?O2S46O3!w30;!w3&Q!w-D>O2S47!w-L>!w-27!w-%!vn2;!vn4!uBI@O2!u?2<!u?A46!u0L?!u026!u08<!u01!xvZ=!sq%!xv/;!xv&i!#3Z$!v&ECO2S48!v,2?!xFLBO2S49!v<LB!v<29!v<8?!v<2!u:CD!x>4@!x>B8!u$LC!u$28!u$8@!u$/!x<ZA!so%!x</?!x<&m!x<$!uz@FO2S4:!u}2B!u}B:!u}LF!u}2:!u}8C!u}0!yVGGO2S4;!tULG!tU2;!tU8D!tU,!wRZE!ym&!wR-C!wR%21!wR$!uODI!tx%!uLHJ!uL1!sl-J!vg%!uX4G!uX-!t2IK!t2<K!t2:H!t2'!vbZI!sk%!vb/G!vb&5!vb'!u+CM!u+<N!u+:K!u+'p,5HenvE!#B+^,2Σp!$$d&p,2mEQ35p,2sp!#B#<!sQ?7S4<!#:B?|!}w+35O3S4=!|S>|O3S4>!xm@nO3S4?Q2yQ2}!vJ035O2S4@O2S4AO2S4BO2S4CO2S4DO2S4EO2S4F!xfZN!x#&!xf-L!xf&:!xf%<Q4F!u}&4E!t4ZRp+02Q!t40P!t4&>!#;B&4E!v<$=Q4D!t4ZVp+02U!t40T!t4&B!uB%!t'$2]Q4>Q4C!t4ZZp+02Y!t40X!t4&F!t4%!t'$2]Q4?Q4B!t4Z^p+02]!t40\!t4&J!t4%?Q4Bp,4HgfEg01i9S4G!#[[3!$'d23zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&!#uz4!|>-1dQ34OB!#I3$jHS4H!tL$!tG}!tB+@S4I!vJ$HQ1AQ33O1S4JQ34Q32Q33f0O2S4K!#7u$!#ge4f1O4!s@$7!#w+'g01kUS4LO2S4MQ2gO2S4NO2S4OO2S4P!$@2$i221gpB1122S4Q!xCZcp+02b!xC0a!xC&O!xC%IQ4Qf0p,1gg01liS4RQ!uR$!#92&3`Q4O!s1-!tWZhp+02!#Uh/2!#Uh%2!#Uh%!t'$!vF%4N!t4Zlp+02!#Uh/2!#Uh%2!#Uh%!t'$1[!#tk$mCQ1@!#Q`$!x3%S!$9H%1m_!s0$O1O4!#R3'spQ4SO3g01o:Q1Yf1Q1_O2S4TQ4RQ1IQ1[O2S4U!#x8$f1Q1[O3S4VeQ4Vg020NS4WQ4BQ2sQ1JQ2}O1S4X!x~$JQ45O1S4!s1%@O1S4ZO2S4!sv$\g0215S4]Q2jQ1IQ2y!se$sg021ZS4^Q2}Q4X!tQ&4XO2S4_Q4AQ4[g022<S4`Q2j!s%&1I!s%%g022bS4aQ1J!s%'Yg023BS4bQ45Q4Y!sv'YO2S4cQ4@Q4Z!s:'ZO2OBO<S4dfAO4Q4\Q4W!#<r636O2O2S4e!#<u433!#R^$fO2S4!y+$!v3$4eO1S4hQ1YQ!v'&fO1S4iO2S4jO2S4kQ!u~4Q4^Q4eQ4h!tm'hO2Q4gQ4jQ!uq7Q!ul1Q!ug,cQ4fQ4i!sm'i!u\%fWO4Q4k!uY;7!uY%lQ2~!u<,lO1S4m!t+$XQ1J!$+y01S4nO2S4oO2S4p!uF:lQ4m!tW'mO2Q2~Q4o!uFK!y#&_!tF0Q4n!sw'!tM$qOBS4rO<p+02KO4Q4p!uY&!#WU$2kQ2!sN$sp,5fk!$//,4tg023eS4u!ug&!wo%sO1S4v!ud%!sV-1S4wO2S4x!sK$u!sh%y!ul:tQ4x!w{LsQ4v!uH'vO2!tE0Q4w!sA'!tL$zOBQ4u!tQ'!}e'!t_'O<p,4HfkEO4S4{Q4y!v$$]Q2yp,6c!s|$g0257S4|O1!v,4}!sQ'5!sP'6NS4~!sP550Q!$'l%7p,3CRDO2S51!s:-!$4J$Q4~!sU%!#R6$!w#%YQ1L!#{M+!s%`>!w\$53!#{I2S54O!#{`61S55O1O2!u&'!tv2!s5+!u\'6!y[&2U!z>+!uH'7!$5k258O2S59O2S5:O2S5;O2S5<O!up+J!wG+Q4|!tZ%=!xA%5>!sJ-!w-&!t5$1S5?!sI&@Q2]Q!w$%!vk%56!vn'O!$;f$5A!}U/!sf'BO2S5C!|6%5!wl$EO2S5FO2S5GO2S5HO2S5Ig027aS5JQ4}Q5<Q5>Q5H!{?8!u;1Q5=!z?&5=!zu7zO<Q5JQ50Q5;Q5@Q5G!s{:!ul-Q5?!sz'?!sz?1Q5:!s+$Fg028JS5K!s4$1Q4Rp-0Q51O2Q1H!s1%Q51O3eO3!s_$2Q59!s+$EQ5K!s/$2!sZ'2!sZ,2Q52!sZ,6Q58!s+$D!sZ$6Q56!sZ'6!sZ,6Q56!sZ%!~r857Q5C!#5OKUQ5A!v#'A!v#$!xH,Q5B!sA'BO2OB!#5t4qO<O6!s$'p,4HresO4S5LQ!x[$90S5M!#=5$5N!}j%Q4ZO2S5OQ5M!#5X$5P!s?'vO2S5QQ5M!#9&4<O2O2S5RO1!sS&1JQ5RO1O2Q5M!#8{25S!sx'!zM$T!sI%!#6`/5U!sI'!{]$V!tC'8p+03!|a$W!t90W!t93!{_'X!sK&!{h%Y!uL$u!sa/!#7g%5ZQ5M!#@P$5[!tJ'XO2S5\!tm/!s}'!#57%!zZ$S5^!s}$5O1S5_!sb'YO2S5`!sb$!~N3a!sc'=O2S5b!uR&!#?-'C!t_%c!uW0cO1O2g029US5dQ1PQ2fO2S5e!$2{&PO2S5f!sW&2fO2!s?&2gO2!$aV%5g!s/'h!t#'!s\$ig02:=S5jg02:YS5k!t,%f1O3pB0000i232HapB0123S5lQ5iQ5j!t9'gO2S5m!t$%pB1!sI$nQ!tr%!wp%oQ!tg+3;!tg+3<!tg,p!s/'q!t&&!tR%3;!tR,!tL'r!tL03<O2S5s!tL1tg02;=S5ufH!$?7%sQ27fH!s0'!s;$S5v!s4'FfJ!s9$!t^'!$et%!u9%1OQ1>O1S5wO2!u>,!s4$!w#&bQ1P!s7$S5x!uI,y!sl'!uF-5w!uF3!uC0!se,!u@%!vc'!}F$z!vc-Z!vc,[!t@,{!s/'|!vc1Z!vc5}!vc1[O2S5~!vc060Q5uQ1d!vJ%6!zH+dO2Q!vX-!sH,2O2S63!v_/S64f2Q4Rg02;nS65g02<T!z4'!vk$eS66O1S67Q5{f5Q!s3%8Q5yf9!s3&9Q5pf<!s3&:Q5g!#6%+2Lg02=5S6;g02=aS6<g02>MS6=!#J'$?6S6>!sO$SO2S6?Q!s?$Q!s:&QO2!s1'PO2S6@!$O}$2?_S6A!$S2$6!#rH$10!s0$g02@KS6B!t'%@iS6CQ1IO1f1Q!s;$Q!s6'3!s6'!sQ&AGS6DQ1If!v@$Ef3!sP'O4!sR,!sb,!sQ$3O2S6FO4!s$%g02AeS6G!$_'%2BCS6Hg02BgS6I!s;'CRS6Jg02D1S6KQ6Kg02DQS6Lg02E1S6MQ!sQ&Q6JQ!sG$Q!sB%US6N!tw%F@S6O!s1&cS6P!w-$!$J{$5O1S6QO1O2S6Rg02GFS6S!sF$OQ54O1S6TO2S6U!va$GiS6Vg02HPS6W!uT$!sq%4O2S6XQ!s_%3@O2S6YO3!uU$I3S6ZO7Q1lQ6KO1Q6H!t}7Q!u<9Q!u7$Q!u2$Q!t/,!zT$[O3Q6VQ!t{+13!s%]55O1!s$KS6\O2S6]O4Q!uOe!uF%>O2!uA$R!szm27O2S6^g02ISS6_!wo&2dO2!t22g02J:S6`!t7V^!u'$!wb11_O2S6aO3S6b!t8'!slAbQ6_g02J^S6c!u6,1!}q$dQ1?O3!sn&O7O8!s$%g02KA!sz,LO2S6eg02Kcf0!#4F&LUS6fg02M5S6gO2Q1HQ!s6%Uf0f2O2Q6gO3dg02NA!vN%f1O3O4S6hi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x2!s4$8i294__x!#i{$9Q!#57+s!#Z/$6TO2Q2tf0!|C$!#QW&f1!#:z$6\!s8%3>f3!#8e&f5!#K5'27Q1Yf4!w9&i!sH%6iQ5x!#;62!s+2127!s+$8!s+$9f0Q1dp,2lofSp+02Kp+02Tp+02\p+02dO7i2:7__arith!uj$:i2;8__sat106!s8$;i2<!s8'4!s8$<i2=!s8'1!s8$=i2>7!s8$99!s7$>i2?!s7&7!s7$?i2@!s7&8!s7$@!sN'A!sq'0!s8$A!sw'B!s>'2!s8$Bi2C!s8'3!s8$C!t['D!s>'5!s8$D!u,'E6cstr1!tq%Ei2F!s6%!t6%Fi2G5cstr!u#%Gi2H!s5$!tl%Hi2I!s5$!u4%Ii2J!s5$!v1%Ji2K!s5$!t?%Ki2L!s5$!v=%Li2M!s5$!tu%Mi2N!s5$!u>%Ni2O!s5$!te%Oi2P!s5$!td%Pi2Q4cstr!s4$Qi2R5Hres!sC%Ri2S5HfkE!s5%Si2T3LV!s3%Ti2U4Hbd!s4%Ui2V5Hbd!sP&Vi2W7heq_us!{O%W!y~,4!zf$^Q4T!yt&e!|`%1IQ1ZQ1!${<%!sM$O2Q4T!$9,$Yp!$1%$30p+02o!#G%%2O1!$yf'f2!z|&jO2S6k!#sa+fg!~D$N`S6lQ1o!sf$!$]2$!t>%6kO2O4g02OjS6m!tV31Yf3!t#&n!t`$1IQ!sn'31!t/%0O4i2X1z!}Q$Xf0Q6nf1O6!sN,0!t>%6nO4p+01_!uC'2!sk$!uC&4!uC+6iO2!u6-i!u6$PFS6o!tF'O2g02QRQ!$jf&!v}'a!$^6&6pg02S7S6qQ2sQ4MQ!$jg$sQ2aQ1d!#xU$S6r!$i|%6s!$i|2g02SQ!#mw4!#mB61gO6S6tO3S6uO3p,4HAlo!tD%!t\&!~c$!tz&!$k77!#b,$1O3O3!sM,!$k7%vO1S6vf1Q2LQ!$;'@Q3V!s2+p+03:Q1QO4S6wO3O1S6xQ1YQ6x!$;H-Q!sB$!xl%T_S6yQ3}!t3$}!t6+Q40Q1YQ40Q41O2O4!#yz$S6zQ35O4S6{O3S6|O3!#k|X3;!tw$O!#k|,39!#k|%gO:S6}!#6h$f0Q1HQ6vQ1w!u~U8!u~&~!u~$7!uF$7!$>H/Q!sB$2O4Q!uF$71!$n@$!t>Z9!t>%72!t>%3!t>$3!t>0!sB$!t>,4O3Q6m!t>&6v!xf%p-0f0Q5jg02U;S75i2Y1ln10112Y0002!s%$!s#$i2Z1e!w_$ZS76g02UXS77Q6|f0O6Q75g02V4S78Q6}f0O2i2[2H!#4W$[i2\1H!sa$\f0O!#<g$!z?$6!|b%!$t@01O3S79!#<-%`!s;/:Q!$sc$!z}+f!vb,!v_$f3f2O3S7;!vnU@!vn&<!vn%=!vn$=!vn1<!vn-!tG24f3O3S7>!tGUA!tG&?!tG%@!tG$@!tG1?!tG0g02VSS7AQ6v!s%&!x9$Q6vf0f5f0i2]1p!x2212]12Y!x,'B!u+&5f4O3S7C!u+UB!u+&D!u+%E!u+$E!u+1D!u+-!y;$!vO$f4!t<2Q1dQ4MO4S7FQ!~{+6zQ6tO!tl$GO3S7HQ!uf%1!uf-1vf0f7f1!ua@I!ua&6f5O3S7J!uaUC!ua&K!ua%L!ua$L!ua1K!ua/1!ua%1vf6!t63!sv$O1Q1Y!s73QO2O4!$z2%vf7!s_7D!s_3D!s_-!#4k$1vf8!sa7E!sa3E!sa-g02W0S7M!v66p+03F!sb3F!sb+!wL$!xC$9Q!wn%N!#9x,!w/SH!w/&O!w/%P!w/$P!w/1O!{p0S7Q!#3G52O3!#3D1!~s$R!#3D&!#9;XJp+03I!#9;/H!#9;$36O:i2^5Hpi_rpB112^i2_3Hr'!s3$_!#I>&01!$Q8$6vf8!vM&Sf0Q7NQ7MQ6vQ7GQ6v!v^^I!v^&T!v^%U!v^$U!v^1T!#4q0!v[4!xo7J!xo3J!xo+S7V!w33Q7VO3!w1aK!t3%!w1/I!w1&7O:!w$%!vy'012YQ!xu7!u@7I!u@3I!u@-W!u@5W!u@+p,5Hheap!#E'&Hp+03G!#B4%J!#GH-JQ1_!sX%!#E2&p+01@O8!#Dv+6p!#DA%7X!#C-9J!#C-/7X!yM&!#B~UM!y'&Y!y'%Z!y'$Z!y'1Y!#>f/[!#BF[N!t?$!w~0!$<$%3:O:S7\!#BFeK!uF&]!uF%^!uF$^!uF1]!uF0_!#BF_L!t>&`!t>%a!t>$a!t>1`!t>0b!#BF-76Q77Q7[!#A[%Q78Q7\f0O!#PE$[!#AK:sQ7:!#IN%!xr+!#@{,!#@oVS!u?&c!u?%d!u?$d!u?1c!#@o6!#@cVT!t;&e!t;%f!t;$f!t;1e!t;1!#@^'7BQ!#?xVU!tA&g!tA%h!tA$h!tA1g!#?x2!#?>-7IQ!#>]VV!tF&i!tF%j!tF$j!tF1i!#>]MV!#4R2V!#>]IW!s_3W!#>]KX!sa3X!tB/!#>X;Y!s]3Y!#>X/!#>K'7X!vuU[!vu&k!vu%l!vu$l!vu1k!#>K1m!|G$R!|G'!#4sX]p+03\!#4s/[!#4s%IO:i2`6Hpi_lopB112`i2a3HHB!s3$a!#>#/!#=r<!v,W\!v,&n!v,%o!v,$o!v,1n!#=r1s!#:h+!x'6]!x'3]!xb-!vaa^!su%!va/!$Hx%3J!#=V%`!vP'!#=V$m!t|C\!t|3\!t|5p!$Nh$`Q2]!#eH,{!#=k$1{!%0x+2dO1S7pO2S7qO2O2S7r!sZ/g02WNS7s!%SQ$7t!#Zr$7t!$5:$g02X[S7!$m<%!%0T37vO2S7w!s}%x!s}+g02YhS7yg02ZES7zO1Q1}!t#%1}Q7z!sV%{Q2]g02[XS7|Q20O1S7}Q2]Q7|Q22O1S7~!uR07v!uR%7vQ!u?&80!sG,1O!%P4$81Q1NO2S82Q3^O2S83!sy'9O1S84!s4%g02\jS85!uM:86O1!vB2^6S87!sU;8!th%88!#Ta'!t3&_DS89!s\;:!t3%!sO$`PS8;!sO;<!sO'Q2;!s1,=!se-a]S8=!se;>!uC4bkS8?!sU;@!uC&@!uC-!%Ep%?Q6f!#wN$d8S8A!sJ$7!{`$!wF$4O1n01!#Y7$20000O!wC+A!tR4dUS8B!tL,g02eaS8C!td;DO3S8E!ti&E!%9>,=O1S8FO2S8G!t|'!t4-fnS8H!st,Q!sn%I!zJ%8IQ!zz%!s['!s^,h;S8J!s^4K!tN&KQ!t;&!%I'+0g02iHS8LO3S8MO1S8N!t1$K!t1$!#6&$!t7%!sZ+7vQ27O3S8OO1S8P!s<%g02jVS8Q!s1%kaS8!%Jj%g02lnS8S!v?;T!{y%UQ1L!wl%Q8AQ20Q8LO2S8V!wg'Q1P!wj1!|f$O!$%v%!}H%n!zq<W!u1&!tn$Q!ti-oGS8X!s\;Y!vJ$!tf,V!x&'!yG4!t[3Q2\!#5|%2!#L`%f0O2S8ZQ2^f0Q1OQ53O1O2O2i2b1cpB012b!#8v,!%`M$Q25O3S8[!#Oi'!u5&[O2Q8FO2!|R$30SS8\!u99O!$th1!s$7S8]O2S8^O2S8_O2S8`O2S8aO2S8bO2S8cO2S8d!#9ZY_p+03^!#9Z/]!#9Z%KO:f0Q7rQ8d!|{$xQ8c!t4Zcp+03!$WE/3!$WE%3!$WE$!t'%2]Q7{Q8b!t4Zgp+03f!t40e!t4&S!t4%!t'$2]Q7}Q8a!t4Zkp+03j!t40i!t4&W!t4%!t'$2]Q7~Q8`!t4Zop+03n!t40m!t4&[!t4%!t'$2]Q80Q8_!t4Y43p+042!t4/41!t4&_!t4$!t'%2]Q83Q8^!t4Z7p+0!${G$!t4+5!t4&c!t4%!t'$2]Q84Q8]!t4Z;p+04!#n\/4!#n\%3g!t4%4Q8!#El$Q2Z!#V/84>!%`G$!#3#&!#Ve$qQ!%S]%!#Al&4@!#Al%S8e!#t[,!sG1O2O2i2c2j!%_e$cQ6{O3Q2ZQ6{O1S8f!s~&8e!$98$!#t2%!sh3!$x>$!tW<B!tW&!tT9B!sj%!tN/8fg031aS8g!s~@!#dA&S8h!t%9D!t%/S8i!t+%1v!$o'$f0!#Ts$8j!t-:F!u-@F!t'/f1!%}d&i2d1xpB112dS8kO2g032:S8l!u@@E!t8@E!v@51vQ!u,<G!ss@G!u,9!u$%f0O3i2e5lemm!#H~$eg032kS8m!tA$i!#R4&2Q8kf0Q7Fg033MS8nO2!yA'h!#_|+7F!#_M$!#Ie,7FO3!wh5Q!$c0&p+01F!$c3$8oeQ8oQ!$c-$4\Q4dp+01V!$`s>4J!#:%$p!$`s4!un%S8qO2S8r!tc%1JQ8pO1S8sQ!$`s'8qO1S8tO2S8uO2S8v!$Oq88pQ8s!$O%%8sO2Q8rQ8u!$`sS8qQ8t!sm't!$`s$p+01lO4Q8v!u\;KO2S8wO2S8xQ2~O2S8y!uE'xO1S8zQ4oO2S8{!u2:xQ8z!tC'zO!$`_'!$_g$3_O4Q8{Q!$\k$5LQ5IQ5NQ5OQ5PQ!$PS84P!w=%|!$Lg-8|!$O@$SQ5TQ5UQ!$Oq04OO2S8}!sW0}!sW%XQ!$OT,5ZQ5[Q5\Q5]Q5^Q5_Q5`Q5aQ!$N;34W!xN%~!sy0~!sy%eQ5hQ5lQ5nQ5oQ5qQ5rQ5tQ5u!%?i$!$K2+!s6$!$GP0p+01_!$K,<7pO2S90!$I[+7pO!$I[&7q!$I['9!&1b&92!$I[/7p!$I[39!$J{07qO2S94!}\-3S95Q5zQ5|Q5}Q60Q61Q64g0353S96!$IP'97!#H:+3CQ!%js$S98!s9&1dQ!$`X$3Cg035TS99!sa'O2Q62!#E_+S9:g0361S9;!sH%Q4RQ65g036X!ub+3CO2eS9<O3S9=Q2]Q63Q2^Q62!sx&S9>Q77g037>S9?!ts,@eS9AQ9@Q96p!%H#$CO2Q!tt'p+01g!tv+Q99!s7%!ts&!wc%!s5%S9B!#Ga,9;!s@'Q9<!#Fv%!vl$9B!u$%9B!sk'77Q9?p+01h!sn&CeQ9Cf0!wj$if9f0f1O2i2f1!#5g$fS9D!wg$~!wS$fS9Ef:!$LW$9FQ5{f3!s`&>!s`%!s['GQ5iQ!x6$!s5$Hf?!s[&IQ91f6!s[&D!s[1J!t8$s!s['KfE!s[&LQ5pf9!s[&I!s[1M!s[$m!s['NfJ!s[&O!$NF/1I!$MC&!$MA&!$Lo-!$L?%4O2S9Pf2!$Lj,1Q6FO4Q!$LE%!$FD9g038RS9Q!$J,\g0396S9RQ!$KO+!&8]%2S9SQ6dO3O3S9TQ6VQ!$Lb+!sF&UO!$E+$S9V!t<G9U!si'5O2!$K@%X!si&O7S9W!$I&'9WO8Q6eQ6!$Ab$!$>,$!$>B$6!wF$7!s+$8!s+$9i2g4__x!$4Q$!wA1!#=N&f0Q1Lf1!$Sb%S9Xf!s,$Y!sD&2f3O2S9Zf0!}M%!s\'1Q1Lf2!s\+[!sM%\!sD&3f4O2f1!#4a/!$DF1!s+$gf0Q4L!~i$N!#='+55O1f`O!uL%:!s+$;!s+$Di2h2z!up%!s+%<!s+$C!s8-=!s+$A!s8->!s+$!$Cs$h!#@>6h!#@>&!#E97h!#>`$ei2i2H!tb%ii2j2H!wB%ji2k2H!$BF$ki2l2H!#p|$li2m2H!$B@$m!s+$[!s+$?!t\->!tz-!u-%B!s+$!$E,%!s+$!$Dy%!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$\i2n3Hd!u=%ni2o2_!$5r$o!s+$nf1f0O2n21!#VE&12!s/&i2p3Hd'!s_$p!w<7>!w<@>!#Bv%!#HP$!%Bh;4C!%Ed+S9]!#<y%!%Gx$!sX%3}f0!s=&@!s=-!so4E!so,!#Ek2S9^O2Q!#Gh$!tX=!%G>3!t>0!tU-A!tU?F!tU=f0!s@&eQ8mQ3}Q!uf1!%F9$2Q9^f0!#l?-Q1cQ4LO4S9_g039YS9`Q1H!$@_$!sK+!t}$Q1QO4Q9_O3!u$%Q9_Q35O3g03:3S9a!s]&9_!sJ26tO3Q4R!s4%O2O3!sC/!v%-eO2i2q5Hlive!y-$qQ!%WM0Q1dQ38O4S9b!v2/BO2!tS%M!%>g&AF!#RT&!#RF:@!v6%!#RF$!yg$!#RD$4C!sx$!wN$Q1HQ1TQ1UQ1VQ!&H\&Q1Yp+01A!$&7+!&Gh%p+04:p+049p+048Q1eQ!&Fg1!u_'2p!#T}'p+045p+04!tR$!#VG$p+04!&Dj<Q1jQ!&FH5p+040!#XA+p+03mOOp+04<Q1!uO$;Q1mp+04=Q1nQ!&FF&Q1Tg03;bS9cQ1BQ1BQ9c!&Mj%!s/~!s/=!#iB%Tf?!w=%p,2ra!vc&+01Q!w7/!&JN$p!&H='!wf&27O2S9d!&Jf$!&IW&p!&HYUf3f2f1f0!ve%Lg03<<S9e!&Hp$!w7$KQ1mf>!vn-3Q2]!$O&$f>!$0<'Q!%:0$!&?~$>Q1dQ1xQ!&Fh&Q1}Q20Q22Q26Q1N!#;-/4PO1!&E8%Q!&Dr?Q2;Q!&D61Q2?Q2AQ2BQ!&Bf0!tW-2GQ2HQ27!&B5ES9fO4S9!%wD$3=JS9h!$A-52KO4Q1wO3S9ip+04Mf>!v0$g03>VS9j!$QA$!s=&6o!tT$O2S9kO!#e~,i2r3t6'pB012rO2i2s3t5!s5%sO2i2t3t4!s5%tO2i2u3t3!s5%uO2i2v3a7!s5%vO2i2w3a!sq&wO2i2x3a!sq&xO2i2y3a!sq&yO2i2z3a!sq&zO2i2{3a2!s5%{O2i2|3a1!s5%|O2i2}3t!sD&}O2i2~3t!sD&~O2i303t0!s5$30O2i312m!s4%1O2i323ms!s5%2p+03lp+03jp+03hQ1T!#3z>B!#3z7!#`@$p+049!#3z9A!#3z&8p!#4#@!#3zU!#4#2!|;%=!#3z%<!#3z%!|2-f0!$3X$!u[;C!u[8<p!u`+!u[:B!u['!#6}$p!u`<!u[V!#79%!u`+!u[%>!u[&=!u[&?!u[,!#6U$?bQ1oQ1TQ!#6[~!#6[lT!#6[?!#6PtOQ!#6K/N!#6KGT!#6K[S!#6Kw9g!s+$hQ!#5I$P!#5I%Q!#5D'!s8%!#5:0!#53&!#5+&!#4}&!#4v&!#4o&!#4h&!#4a&!#4Z&!#4S&!#4L&!#4E&!#4>&!#47&!#40&!#4&&!#3{$S9lf0O3i332ms!s9$3g03@k!#As+!vu${!vl3!vTf!#9a,!#9W-p+03Sg03B=p+03!y3$E!~j$!xe%!xJ$!&Yg/p,2n!#:N/!~e/p+04F!yo$p!&_qb!#408p!#3l]p!#3fFp+04>p+04=p+04?p+03gQ7MQ1IQ2p!s+$s!$qn%!&EN+!xb$XS9mp+03;!&OH'!#L$$p+03\O6f!s/$if~!#iE/C!#iE$9neS9oQ9n!#iH2SO4S9p!#iK=GO2S9qO2S9r!#iN5D!#X@$sO2S9t!#iN'9rO1S9u!#iN+9sO1S9vO2S9wO2S9x!#gB89rQ9u!#gB%9uO2Q9tQ9w!#iNS9sQ9!%FO&9v!#iN+iO4S9yQ9x!ub;HO2O2S9z!%KI-9zO1S9{!#iK$9|!u/:zQ9{!t@'{!#iK3\O4S9}Q9|!#iNOM!t\%~O1S:0Q!#g}'!s7%1O2S:!#iW<LO2S:3O1S:4!s`,:!%P9$:5!#i][T!sg%6O1S:7!t#-6!s>%8!#icAZ!#ck$:9Q!#if'Z!#if4\!#if5S::Q90Q92Q93Q!#hO6Q67Q5{Q68Q91Q69Q5pQ!%1p/!#bJ8Ef1!#b:+S:;!#b6A!#`\AXQ6VQ!%-;$9SQ!%,}$!#a?$:<!#`R':<!#`RH!u/&2sf0Q2tf1!$}]%S:=Q2sf1Q2tf2!s:&!#_L4f0p+01e!#<G&3iO!#]:$!#_6-!#\P$!#\h$!#\z$!#]4~!#]4p+03Cp+03Kf{p+03ep+03dQ!#57$!#4|$!~F%!}'A:0Q!|Q2:4Q!|+O:7Q!{Z>:9Q!zt`!zq3D!$mt$2S:>!zfD!%0BY_!#hH+S:?!{UE_Q!%0#%dQ12Q3YO1!%/y,S:@!{\,@!{\C!{S$]Q!$8l&3[O!$=r&^!%/h$2S:AQ2^f1!sB&!{\/f0Q1Np+03XO!#eW$!{O~!{O~!{O4!{9~!{9~!{98p-0Q!#nA-!#55%LQ6;Q6<!%A]0UO2!s71T!s7,!%B01R!sQ3OQ2PO1O2Q!%B;$!s$%Q!%B<8!#sy0!s+49Pf6!#t%,!s22!sO%F!s=/!s?/!#t{35O2!#tx/!t%:!#u:$!%B~/!sz=6O2!tq?!sz,!#v1C!%<>G!%=?$EO2S:BO!%>Nf!%=7&!#vg/CQ!&,,$S:CQ6dO3S:D!#ul%!#w/'3Q1DO1!sK%E!tXK!#5j8:?g03CYS:F!sE7f8O6!u[h:EQ6U!u=&!%Eu-3Q!%F`%:G!#>p-!t@gGQ!%E_'!%D@h!#8o$!u-%=!$Z^$!szc:Bg03D=S:HQ:D!sw4!wx;!#:7S:!#:7/!%C2&!s$%!#|?L!s+$gi344__x5pB0134i354__x!sT$35i364__p1!s4$6!#5I9sQ27f4!#K#%!#|;%6!#|;%!%B+$!#;;&2O2f8!sO+5!%Br'4!%Br05!%Br-!s_$8!%;J&f:Q1Lf;!t+%!$vC+f7!sQ$f!%Wq$O!%Bp>!s+5!#}b7pB1134!s+$5!s+$6f0Q2^!#xD0d!$=r'gO2Q1NQ1J!#Ky+cO2O1!%Cu&!#F=%!s`/fFfwp+01Kp+03\!#C}&!#TF$MO!#=]$!#>5~!#>5~!#>52!wn'!#d12Q2^!s91!x-&ep+03W!#G#~!#G#~!#G#I!#Fuwg03DdQ1I!#36/2dO1O3S:I!%R[%!#G:&!#3~F:I!#G#,J!#G#+J!#G#I2sQ7yQ7qO1S:Kf0!}^%0!$dd%!sG&:Kf!x{%f1!s?&!#G3129fW!#G0~!#G0~!#G08f}p$1Rf1f0O!vN%\!#cc$Q1GQ!'Gw%p+04DQ1Sp!#~#'O2!#kg~!#kgpR!#kg~!#kg5M!#kg0L!#kgGR!#kg[Q!#kg~!#kg&N!#kg3N!#kg~!#kgWf0O5g03EGS:LQ!'Sl'!s0-2]!{7'f0Q1;Q5j!$H/$Q1T!#|]$EaS:M!&ra5!&Ge]f1O9!&sB&Q3T!#j~'p!#jE,!#k5a!&H>-!%Qu$1wQ1wQ3TQ!'6aH!&=x$Q23!$1a$f0O3O2O6i371r!vy$7S:Ng03G4S:Op,1g!'63$:P!$2<2Dp!$8I$Q27O4S:Qp+04Bf0ORg03HIS:!wC&1Q1[!#na%2mEg03I[S:Sf0O1O6!x;+2O5!~7&2l!&L|&!#7[$n!$I/+!':t+0O!$qJ0o!sW-p!sW%1HQ19!'<G&!s@%r!sq&!#i$1f0O2S:TO2!#h}$!':k5:TQ35!v}Y!vS3!#6O'!$a1$O2O6O6!|d/i383Σ!$%1$8p+04Eg03JY!#ng+!wA,!#7;~!#7;pS!#7;~!#7;5N!#7;0M!#7;GS!#7;[R!#7;~!#7;&O!#7;3O!#{|~!#{|X:U!wK$7!#6|,!zs,Q:Uf1O5Q3!#?A$g03KjS:Vf1!$E=%!sZ1F!s_$Q9l!~{$!sZ%DQ:Vf2!#I8$!sS0G!#804Q!#8'rp+04H!#8-~!#8-?:NQ!#7%4!vv%O!$B?+Cf0ORQ:!v7,H!#6|/Q!#6w33!#6w5!vo$!#6z:!sC&!#6}5!s]+!#7$6!sC+!#7'+9r!#6o;9q!#6o\:Q!#6U6f0!yE/H!yJ&!#6>~!#6>nV!#6>~!#6>5Q!#6>0P!#6>GV!#6>[U!#6>~!#6>&R!#6>3R!#FS~!#FSX4!#5A'GQ:Vf5O1O2g03L`!s9$p!#5m&0!$%D%g03NBQ!$oD-!|CQ!#3L$!s~%!uv$6O3g03NmS:W!|>/K!#6]~!#6],L!#6]~!#6]TIp!$-K$!#6]'G!#6]2L!#6]@S:Xf7!#6`9K!#6`%S:Y!#6c7KO2O2S:Z!#6f7K!#6f%S:[!#6i7K!#6i%S:\Q2]Q8y!#6d68w!#FUk!#6O$O2S:]!#FX/S:^O2S:_O2S:`O2S:aO2S:b!{;$OH!yv=!#7=~!#7=lY!#7=~!#7=5T!#7=0S!#7=GY!#7=[X!#7=~!#7=&U!#7=3U!#7=~!#7=QS:c!~$'dQ:Xf7g03PX!zv,p+04JQ:df7f2O6Q1TQ:c!z{~!z{Y@!z{8Z!z{~!z{7U!z{1T!z{HZ!z{\Y!z{~!z{+V!z{4V!z{~!z{QQ!#=:yN!#=:~!#=:T!}9%!#=:,If2!#=:0N!#=:32!#=:$f0!}[~!}[SB!}[8\!}[~!}[7W!}[1V!}[H\!}[\[!}[~!}[+X!}[4X!}[~!}[K!z6~!z6PC!z68]!z6~!z67X!z61WQ1mf?!z69?!z6+]!z6/?!z6O\!$lb}?Q2GQ9f!zI&!zC'Yf?!zC2!s8%!$kh$?!zH/!zJ~!zJ8!#8wzR!#8w~!#8wT!#g?$!#8w,Mf6!#8w0R!#8w36!#8w+!}^~!}^HE!}^8_!}^~!}^7Z!}^1YQ1mfA!}^9A!}^+_!|,/A!}^O^!}^~A!}^8[fA!}^2!s8%!}^%A!}^~!}^>!z9~!z9GF!z98`!z90>!z9~!z9%[!z91ZQ1mfB!z99B!z9+`!x`/B!z9O_!z9~B!z98\fB!z92!s8%!z9%B!z9~!z9<!#8izV!#8i~!#8iTSp+04R!#8i,Qf:!#8i0V!#8i3:!#8i~!#8i>!}M+H!}M8b!}M0@!}M~!}M%]!}M1\Q1mfD!}M9D!}M+b!{t/D!}MOa!}M~D!}M8^fD!}M2!s8%!}M%D!}M~!}M6!z$~!z$>I!z$8c!z$0Af=!z$~!w=$!z$1]Q1mfE!z$9E!z$+c!xO/E!z$Ob!z$~E!z$8_fE!z$2!s8%!z$%E!z$~!z$4!#8GzZ!#8G~!#8GT!s'$V!#8G,Uf>!#8G0Z!#8G3>!#8G~!#8G5!}<+K!}<8e!}<0Cf?!}<~p+04`!}<1_Q1mfG!}<9G!}<+e!{c/G!}<Od!}<~G!}<8afG!}<2!s8%!}<%G!}<~!}<-!yo~!yo5L!yo8f!yo0Df@f<!yo~04a!yo1`Q1mfH!yo9H!yo+f!x>/H!yoOe!yo~H!yo8bfH!yo2!s8%!yo%H!yo~!yo+!#7}z^!#7}~!#7}T[p+04Z!#7},YfB!#7}0^!#7}3B!#7}~!#7}+!}'+N!}'8h!}'0FfBf>p!}'~4c!}'1bQ1mfJ!}'9J!}'+h!{R/J!}'Og!}'~J!}'8dfJ!}'2!s8%!}'%J!}'~{!#7l~!y^,O!y^8i!y^0GfCf?!y^1;!y^qd!y^1cQ1mfK!y^9K!y^+i!x,/K!y^Oh!y^~K!y^8efK!y^2!s8%!y^%K!y^~{!#7[zb!#7[~!#7[T_p+04^!#7[,]fF!#7[0b!#7[3F!#7[~!|r,Q!|r8k!|r0IfEfAp!|r0=!|rqf!|r1eQ1mfM!|r9M!|r+k!{A/M!|rOj!|r~M!|r8gfM!|r2!s8%!|r%M!|ry!yM~R!yM8l!yM0JfFfB!yM1>f:!yMog!yM1fQ1mfN!yM9N!yM+l!wt/N!yMOk!yM~N!yM8hfN!yM2!s8%!yM%N!yMw!#79zf!#79~!#79Tcp+04b!#79,afJ!#790f!#793J!#79v!|a+T!|a8n!|a0LfHfDp!|a0@f<!|aoi!|a1hQ1mfP!|a9P!|a+n!{0/P!|aOm!|a~P!|a8jfP!|a2!s8%!|a%P!|aq!y<uU!y<8o!y<0MfIfE!y<1Af=f9!y<mj!y<1iQ1mfQ!y<9Q!y<+o!wc/Q!y<On!y<~Q!y<8kfQ!y<2!s8%!y<%Q!y<o!#6ozj!#6o~!#6oTgp+04f!#6o,efN!#6o0j!#6o3N!#6om!|P+W!|P721!|P0OfKfGp!|P0Cf?f;!|Pml!|P1kQ1mfS!|P9S!|P'21!zw/S!|PN50!|P~S!|P8mfS!|P2!s8%!|P%S!|Pi!y'lX!y'82!y'0PfL!,PS$!y',D!#<m%!y'jm!y'1lQ1mfT!y'9T!y'+2!wR/T!y'O1!y'~T!y'8nfT!y'2!s8%!y'%T!y'g!#6Mzn!#6M~!#6MTk!#81$!#6M+ifR!#6M0n!#6M3R!#6Md!|?+Z!|?84!|?0RfNfJp!|?0FfBf>f:!|?ko!|?1nQ1mfV!|?9V!|?+4!zf/V!|?O3!|?~V!|?750fV!|?1!s8&!|?%V!|?a!xrc[!xr85!xr0SfOfK!xr1G!#<:'!xrg50!xr1oQ1mfW!xr9W!xr+5!wA/W!xrO4!xr~W!xr81fW!xr2!s8%!xr%W!xr_!#6'y52!#6'~!#6'T!#9`$!#6',mfV!#6'/52!#6'3V!#6'[!|-+]!|-87!|-0UfQfMp!|-0IfE!#Nn%!|-h2!|-051Q1mfY!|-9Y!|-+7!zU/Y!|-O6!|-~Y!|-83fY!|-2!s8%!|-%Y!|-Y!xaZ^!xa88!xa0VfRfN!xa1J!#;_,!xaf3!xa12Q1mfZ!xa9Z!xa+8!w0/Z!xaO7!xa~Z!xa84fZ!xa2!s8%!xa%Z!xaW!#5az6!#5a~!#5aS53!#7E$!#5a'51fZ!#5a06!#5a3Z!#5aR!{u+`!{u8:!{u0XfTfPp!{u0LfH!#Mq'!{uf5!{u14Q1mf\!{u9\!{u+:!zD/\!{uO9!{u~\!{u86f\!{u2!s8%!{u%\!{uQ!xPQa!xP8;!xP0YfUfQ!xP1M!#;+-!xPe6!xP15Q1mf]!xP9]!xP+;!vw/]!xPO:!xP~]!xP87f]!xP2!s8%!xP%]!xPO!#5?z:!#5?~!#5?T7!y-$!#5?,5f^!#5?0:!#5?3^!#5?I!{d+c!{d8=!{d0[fWfSp!{d0OfK!#Lt+p!{dd8!{d17Q1mf_!{d9_!{d+=!z3/_!{dO<!{d~_!{d89f_!{d2!s8%!{d%_!{dI!x?Hd!x?8>!x?0\fXfT!x?1P!#:Q-!x?X4!x?/9!x?18Q1mf`!x?9`!x?+>!vf/`!x?O=!x?~`!x?8:f`!x?2!s8%!x?%`!x?G!#4uz>!#4u~!#4uT;!v;$!#4u,9fb!#4u0>!#4u3b!#4u@!{S+f!{S8@!{S0^fZfVp!{S0RfN!#Kw+!uyWf6!{S/;!{S1:Q1mfb!{S9b!{S+@!yz/b!{SO?!{S~b!{S8<fb!{S2!s8%!{S%b!{SA!x-?g!x-8A!x-0_f[fW!x-1S!#9v-!x-X7f3!x-,<!x-1;Q1mfc!x-9c!x-+A!vU/c!x-O@!x-~c!x-8=fc!x-2!s8%!x-%c!x-?!#4SzB!#4S~!#4ST?p+05>!#4S,=ff!#4S0B!#4S3f!#4S7!{B+i!{B8C!{B0af]fYp!{B0UfQ!#Jz+!upWf9f5!{B,>!{B1=Q1mfe!{B9e!{B+C!yi/e!{BOB!{B~e!{B8?fe!{B2!s8%!{B%e!{B9!wu6j!wu8D!wu0bf^fZ!wu1V!#9C-!wuX:f6f2!wu'?!wu1>Q1mff!wu9f!wu+D!vD/f!wuOC!wu~f!wu8@ff!wu2!s8%!wu%f!wu7!#41zF!#41~!#41TC!|N%!#41+Afj!#410F!#413j!#41-!{1+l!{18F!{10df`f\p!{10XfT!#I}+!ugW!#^+$!{1'A!{11@Q1mfh!{19h!{1+F!yX/h!{1OE!{1~h!{18Bfh!{12!s8%!{1%h!{11!wd,m!wd8G!wd0efaf]!wd1Y!#8h-!wdX!#qF$1!wd%B!wd1AQ1mfi!wd9i!wd+G!v3/i!wdOF!wd~i!wd8Cfi!wd2!s8%!wd%i!wb3!#3gvJ!#3g~!#3gTG!wO%!#3g+Efn!#3g0J!#3g3n!#3g+!z{$o!z{8I!z{0gfcf_p!z{0[fW!#I'+!uaW!$&M%3!z{%D!z{1CQ1mfk!z{07M!':='!tz2J!tz0hfdf`!tz1\!#5_-!tzX!#le%!tz%E!tz1DQ1mfl!tz,!%{v%!|x%m!|x+KO4S:e!{J,m!|{OJ!|{~m!|{8Gfm!|{2!s8%!|{%m!|y,S:f!|~}NO9S:g!}%~!}%TK!wU%!}%%S:hp+05If1!}+1!%hQ41!}+%!&V-&013!#75,l!y;+J!w_/l!y8OI!y8~l!y88Ffl!y82!s8%!y8%l!#753eQ:f!y>=!xT~!xTG!x7&!#3f7L!#3f/jfffbp!#3f/^fZ!#JT+!tlW!$&F&!#3f$G!#3f0FQ1mfn!#3f+S:i!z+BQ:i!#83'!yx%o!yx+M!xG/p!yxOM!yx~p!yx8Jfp!yx2!s8%!yx%p!yv1!so%q!uHON!uH~q!uH8Kfq!uH2!s8%!uH%q!#@M~p+05!%ey~!%eyT5!{T$!%ey,5M!}68P!}60nfjffp!}60b!}8/!u-W!#g_&!}6%K!}61JQ1mfr!}6/!#O'1!%gn3Q:!#O+,!x|$s!zUO!'\P~t!zU8Nft!zU2!s8%!zU%t!|u5u!sm8Ofu!sm2!s8%!sm%u!{B~+05!%\R~!%\RT5S!|~%!{B,!%#{72!'U60rfnfjp!{B0f!{D/!u-W!#]`&!{B%!'U605NQ1mfv!{B/k!{B1!%^G3Q:k!{B2w!xz8Rfx!xz2!s8%!xz%x!xz,!sX+Sfy!sX2!s8%!sX%y!yR~5!%Q]~!%Q]T5!s'$!%Q],5!$p/72X!yR0vfrfnp!yR0j!yT/!u-W!#d6&!yR%S!yR1RQ1mfz!yR/l!yR1!%SR3Q:l!yR+!xe+Uf{!xe2Vf|!xe+|!y=+!sD'Wf}!sD+}!y%}!%Fa~!%FaT5[!ze%!y%,Y!y%8!&2^0zfvfrp!y%0n!y'/!u-W!#Fe&!y%%!&2^05VQ1mf~!y%/m!y%1!%HV3Q:m!y%,!xQ'Yp+01@!xT'p+01AO2g03Qh!s5&!%rO$!'hk$2_!,Bv$:n!s3$fA!'Y>-2_!'Y>$:oeQ:!+C]22o!+C]>5cO2O2S:!+C]55`!'8I$qO2S:!+C]+:pO1S:!+C],:qO1S:tO2S:uO2S:!+C]9:pQ:!+C]&:sO2Q:rQ:!+C]T:qQ:!+C]&:!+C]+3EO4Q:!+C]:5d!u\%w!'Y2-:wO1S:x!'Y2$:!,zJ9:wQ:x!t='xO!'Y2158O4Q:y!'Y/N5!/CX$:z!+B'-:zO!+CW=5hO2S:{!sW0{O!+CW]60!xH%!+E'/:|O1S:}!+CZB36!+CZ036!'Xr338!+CZ6!'Xon!'XZD!'Wz,!'P}WX!,ZA+9SQ6aO3S:~!'0wG:~Q6VQ9S!'=g,!'YHM:!//^%f1Q6j!w,%6jf2!vl0!'Y?03!&,i'5E!'Y?~!'Y?~!'Y?8!&p?$6l!#5e0:nO4!s;-Q!#5h%O4!#;l$!s@+C!#6<-`!#6<$;0!sb/CQ;0!sC$!#C[$!#<Nvc!#<N~!#<NT`p+05_!#<N,!$^38a!#<N-p+01@f{fwp!#<Q/sfofk!#jQ$f[!u1W!#jx&!#<Q$\!#<Q0[!'zw$1!%|b,S;!#b]1c!#<T3;1!#[W0p+01E!xu/b!'}x$!xr-F!s@&c!s@$!s0$O4g03S8Q9i!,#E3!sp$!,X~/p+02d!'~v%!t$$!+b575c!,9>$S;2!wM'1G!'=v$TKS;3!t7Je!t7&S;4!t:>d!t:%f!+rs+2]!/9X&f1O2S;5!'=3$!t/5f!t/+!&s,&1Q;3!t6:eO1!+]F%;3Q9if!&sV$!t=1!,=`$f3!t:6h!t:+7!t:Eh!t:$4O2g03UY!sK:i!sK$5Q1dQ4Mf0g03Vm!s>$Q7FQ8nO3O6!tm+Q1d!,g8$^f5Q!'o3$O1Q:W!sG06!sG%6Q!-X&$O1Q5j!#BV/k!#BV$;8eS;9Q;8!#BY13;O4S;:!#B\=o!ux%;!#B\5lO!wr$<O2S;=!#@C';;O1S;>!#B\+;<O1S;?O2S;@O2S;A!#@V8;;Q;>!#@V%;>O2S;BQ;=Q;@!#B_S;<Q;!-3L&;?!#B_+QO4S;CQ;A!ub:60O2S;DO2S;E!#Be-;EO1S;F!#Be$;!-4s8Q;EQ;F!tC'F!#Be3DO4S;HQ;G!#BhN65!wC%IO1S;J!#A?+;I!w@%K!#Bn:64O2S;LO1S;M!s]-L!s]%N!#Bt[<!sg%OO1S;P!t#-O!s>%Q!#BwA!+Ym$S;R!#Bz+B!#Bz4D!'tn6;S!#B}A97Q9:Q9=Q9>Q!+\B,3K!+\B33L!+\B13L!+\B/!s5&S;T!+\B2!s@$!+\B1;!,j^%;T!+\B23M!sn&UeQ;U!+\B$9DQ9EQ!+[q,9GQ9HQ!+[M,9JQ9KQ!+[%,9MQ9NQ!+Z]/!#EBRg03XNS;V!'O[j!#ES%!#Dp'S;W!sVA9SQ6_!,~&38O2S;X!'oX-;YO6!#G<'!t~Q!tQX2JO2S;ZO3S;[!tT-\O6!'y[P]Q2s!+_m$S;]!#:Y%Yf0!uY$!y&%5!y^&!#Ga%f!~6$^Q2^f2!'][$!-iw$!sQ-!#Gs6ffQ1df`!#Gk5!#G%$!+Z6Z!#9I-Y!#9I$Y!#9I'!+P=$j!s+$k!s+$l!s+$!+YO-\!s+$!'[g~!'[gp77O4!#>S%6O2ei392HnpB2139i3:3HxqpB013:!xU$of1!+Y_$0!+Y_3!sL%i3;2!sX&;g03Y2Q9iQ;2O2ef:O6Q9hQ!#B4-!+~7$?p,1cp+05bp+05ap+01H!#AU+Q;4!#HJ&lop+03Zf0f7f6O<!/-J2!sf$!sa<O7!#IS&!t=0!tB/;4Q1wO7O2!t$4cp+01I!#B&+Q;6!t$?!s',!ta$IQ;6!t$$!#L$zi!#L$~!#L$Tf!vD%!#L$+!$fm8g!#L$2Fp+01Bf}p!#L'/yfufqfmfifefa!u4Wf]!$?~$!#L'$b!#L'0a!#L'%!&#Y,S;_!#L'0i!#L'4_!#L'&!y>1ep+01K!y>&gO1Q;7!y>?f!vL,p+01L!#HB/i!#HB%!yP$p+04<!s]'gp+01M!#Go+p,2sp!sb0j!#SI%`O2S;a!|N-!x3+Q35f1p+03J!+>0%;`Q1!+2C%1[!$LD%XS;b!#Gj/j!#Gj%ceQ;c!#Gg2:!#cB?nO2S;dO2S;!-aq55k!#Am$fO2S;!-aq+;eO1S;!-aq,;fO1S;iO2S;jO2S;!-aq9;eQ;!-aq&;hO2Q;gQ;!-aqT;fQ;!-aq&;i!#Gd+PO4Q;!-at&;;!#GG';>!#G?%l!#IN>;B!#G71CO4Q;l!#G4O4!#G4$m!#aJ-;mO1S;n!#by<63O2S;o!sZ0o!#by_;!w|%p!sy0pO!,#RC3A!#bv1A!#Fz4C!#bv~!#bvH!#D#B:H!#D#+!#cH+!s[@b!#bN0!#B9GS;q!u9'HQ1!+{'$3!yi$Tf!#bI7S;r!}|$p+03LfQ!#bG~!#bG~!#bG8!#WD%;aO2S;sp+02hO6!#4r/!#[v'N!#4z$!+ym$Xf6Q!sV+O?!#7^0!#6P7!#7`/+03m!sT'h!s'+!s^$N!#6~4k!#6~%tO2S;uQ1wQ1tg03Z?S;vO1f1!t~'tQ;bQ!#W4$!#Vy$!#TC$!#R}@;JQ!#RN1;MQ!#R%N;PQ!#QW=;RQ!#PqC!|x;;qQ!z:-M!z:~!z:~!z:Eu!#b\$iO6!x4$3Q1tQ!xG$0O2f!,4-$\!s+$dO<!#>22!yS:!sg%O7g03[I!#86$,2AFp+05n!sX'1OQ9!$X6'5P!+TY+9mp+04d!'GE,5n!tq$5EO6fBf>g03\[Q1dQ2KQ1wQ;d!'HU,!#=0$w!#C\%I!#Lm+!'y$'!/8<%9`Q2]Q!#bo&3D!s;$6qg03]mS;xf1O1!s5%_BQ;D!#Oi$y!s8%`Q!t?-!#\K$zf!'O?$abQ!s2%O2S;{O2S;|!t:%!sx&;|Q9aQ;yQ;{Q:L!#5_%9cQ!#P~'!+wb0f1f0O4S;}!#;u-!t&$~!#WR&f1!#cq,Y!#L@$S<0!#Q'$i3<1npB01!-`,$!-#e$d!tH,!t?4!vH%4!t=/1O2S<1!#Xi'1df2!t>%2Q1Y!vx&!s$%!t7%Q38Q:W!s~&9bQ;D!sb/!'}6'39!sY$+01^!#Bs/n!#Bs$<2eQ<2!#Bs2>!#Bs4;~O2S<3!#Bd5oO!u1$4O2S<5!#Bd'<3O1S<6!#Bd+<4O1S<7O2S<8O2S<9!#@}8<3Q<6!#Au%<6O2S<:Q<5Q<8!#BgS<4Q<7!sp'7!#Bg+TO4Q<9!#cJ:3!yj$<;!#cG-<;O1S<<!#C-$<=!u/:;Q<<!t='<O2S<>!#C91GO4Q<=!#C9O8!t\%?!#Ab-<?O1S<@!#C9=!w'$A!sZ0A!#C9_?!xQ%B!sy0B!#C9EE!#C91E!#C94G!#C9~!#C9H;\!#^s+Y!#]PR!#]G/2JO2S<!#cN$2]Q!#]8/!#]c&!#]/7SQ1dfR!#}t~!#}t~!#}t9!-e`$3O3O3i3=3Hy!#[6$=i3>2!s2&>g03c:Q;dQ!#9C%O3O8O<Q1!#WN+np+01OO3g03dKQ1o!$;v%ip+01PQ2KQ2Wp+05MfCf?Q:W!,6m'Q2K!}T${Q2V!-h~$<DO1S<EO2S<F!'}4$<G!zJ$KQ2KO2S<HO2S<I!#rb2m!#6%%JeQ<Jg03edS<KQ<I!t81YQ5wQ2!}1$LO2S<M!t0&NQ<HO2g03fOQ<GQ<HQ!s9$Q4]!yZ'sQ1I!#>?%d!s4%!#y/$g7S<O!#9q$0O2O1i3?1y!vT$?!sS&<FQ<MQ4`!#5f+!s%,Y!s|/!s1:Y!sS&4R!t@&U!tK+h8Q<0O4O2i3@1m!tD$@!#9o%!vM$!#5@%2KO2Q<EQ<Lg03h\!#7B/!#7<%!tI82j!sg&1Jf0O!,Gf&dQ<DQ<L!-}|KVQ5!/1U&!-sb$PQ2!#8A&!wQ%POBO<O!'/$$d!tA'dO2O<Q<OQ<HO1O6!#;D2=!#;D4<1O2S<Q!#;D5n!#5q$RO2S<S!#9$+QO1S<T!#;D,RO1S<UO2S<VO2S<W!#9;9QQ<!/>C&<TO2Q<SQ<V!#;ATRQ<U!sm'U!#;A+SO4Q<W!uP&<3!#;&'<6!#:z%X!#='><:!#:o1FO4Q<X!#:oO!/;+$<Y!#9@/YO1S<Z!#:o=6O2S<[!sZ0[!#:o_>!w|%\!sy0\!#:oED!#:o1D!#:o4F!#:op!+Dt<!,OG\;[!#r$&S!|J+6^!+\X$!+D^K;[Q6VQ!#rW,!+DND!#6/'<CQ<LO2!#JL$s!s5$!vR'!+d=%dO1S<]!sg$!#;U~!#;U~!#;U'O!v,%!#pE$g03iAS<^Q9i!#:@$g03jUQ2WO1!,DV$:!$VN$!#:},!s[$kfp+05jp+01Q!#;I%MfDf@g03mJQ1vQ6sQ1vQ!t#&_Q2tQ2aQ2_!,Gz'!-T8$!0]k%Q6r!sQ&79Q2tQ7:Q79!#}F+f!+UP&!#}>%!#9X&;}O3S<!%Vg$!,Rp'4M!,hC+;}!,hC&<_!-e0'!#=+-f2Q2t!#wg%<`!,Lp,2K!$@S$!#<l134!#<l%aeQ<a!#7Q2D!#7Q-<?!#7F465!~H%bO2S<c!th&@!#7>,bO1S<dO2S<eO2S<f!#5W9?Q<@!#6O&@O2Q<cQ<e!#7>TbQ<!#9|&<d!#7>+ZO4Q<f!#KY:9O2S<gO2S<h!#K\/hO1S<i!#7`%j!u/:hQ<!#h\&<iO!$/}2MO4Q<j!#7hO>!#7h$k!#69/kO!$Kd=6=O2S<l!sW0l!#7e_E!xC%!#i@/<m!#7eEK!#7e1K!#7e4M!#7eT!$/b:T!$/b4UQ!$/b1U!$/b0!s5%S<n!$/b3U!$/b4<nO2Q2^Q<n!$/b3V!sn&oeQ<o!$/bf!+aC0!,#u=FO4S<p!+X9Y!+i<95O6!#;4]9UQ;X!#:y1S<q!$-nDVQ!,cR'O7!#kt,!,e0^!,&?,X!#<_&!t4+!uDKZ!uD4r!#m-J!s+$9pB!+f_32]f3!#7L-38!#=6$S<sQ;^!yt$!,d/,2tf!,cj%!#^U$!,d$$Q2J!,d%$S<t!#RG6p!+eH'!+e6$sfa!#9A&1dfafb!,d$8!s+$!,czbfUQ2tfTfU!uA$!#9l,!s7$!$0s~!$0s~!$0sC<^Q9if2Q<`O3e!#>\&!#=D&!#d-'2f1O4S<uO3S<vQ2t!#>0+<uO3Q<vO2O3ei3A3Hx!#Q9$Ap!#Q?,!$1W,12]01012112X12X!sF$fQ6u!#pR&7Q2Xp+01QO1g03mj!#@Y%kp+01R!$xK,n!$&H$m!#@v$EfA!#i/%1Q!zk%!,e+55o!#jk$!xK-!sC1!#?E%!$$6&!#?}-!tH1!,er0!sm0n!sm+!#Uz/o!#@4%weQ<w!#@42?!#@4/!$IA&:|O2S<x!#?z%<!#?z%:}O2S<yO2S<z!#bG><>Q<xQ<y!$dMT|Q:}!#>P%:}!#?j+UO4Q<z!$$-&m!$$-+n!#?H%!-$_9;m!sI$!$$~$n!#?H3HO4Q<!-$_?<h!#=]'<i!#?+=8O2S<!$bo/<|!#?+_@!#?+$!-%>/<}!#?+EF!#?+1F!#?+4H!#?+lO!#?+4P!#?+2P!#?+0!s5%S<~!#?+3P!#?+5~!#?+%~!#?+3Q!sn%=0eQ=0!$Ghn!#?%4!#>qD!#<d99VQ<q!#=3D9VQ!#;kR!t{,6qQ9YQ<s!#;J$9\Q!#:}>f0Q1!,wz06^O1p+02P!#Oo%!#:{t!t:-Q!#4m>!,'3$!#;5~!#;5~!#;5E1!+}$+5mO2O1S=1p+05WO6!#;C$!#871=1O3eO9Q2Y!#Sy%!#9z6!%6S&!-CZ:5oO!-CZF61O!-=r=6!+Z,%!z:$!-B%'!sv@2!sv@2!sv-0g03oA!$Co'!+EG'!$Ct%!/9~97S=2O3!-DN@63!tS@3!uK7f!-pR$!,|5C!xG$p!tL@0!tL@0!uy/Q=2O3p,7HfieldsQ2]Q8PQ9c!v4'3ptrQ!%\z%!vI&O1g040LS=!-fm&8TO2Q32!s4%f0O2S=!-lZ&I!,Zc'addrf0!y%$!#~K%!#33&S=5!tE$W!tECQ!t@,YO2Q!t3/4out!t4C6!t4&8M!-9<+1{Q!-9<$!#8^%!u&'nxt!vq%outpQ7t!#9%+!st'7!st$M!ts'I!%<3&Q8!0Es%!sq'howQ86!s:1eofQ8:!u5-pastQ8<O3S=!#ug/S=9!t6$N!sd/rstQ8>O3Q=8!sN,:!sH-!%=D$8@O3S=;Q!-]8-8E!uf$S=<O1S==g041XS=>p-0g042gS=?!-^a2=@!s|'2ni!v2$3inp!xT%AO3S=BQ5ji3B3offi3C5bytesn0112d00021013B2013C13B!tz'CQ2]g0443!}251g!%?7%!tB'o!wN-8!0Bt$!sB'aoQ8K!xX%!s~%D!u\&20g045BS=EO3S=F!{;&!u]$Q=@!|@$]Q=!0~[&!-\q$!$H>$8UO2O2S=GO2!tT0i!vU$!s9+f0!ve&HQ=<O2S=I!#F}%!uoBJQ8O!sk&=>Q=@g046QQ27O1O3!sp$!sO'K!s1,LO2S=MO2S=NO2S=OO2S=PO2S=QO2S=RO2S=S!t|%=5Q=S!s/&2]Q!{W%!zg%!y]%!y;%!y%%==!v/,!vT&7Q!x@%T!u?=S=U!tf'V!sl$DQ!v~<TQ!ve0Q27!vS&WQ!vNCS=X!t5'YQ!v'/ZO2S=[O2S=\O2S=]O2S=^O2S=_O2S=`O2S=aO2S=bf0!v,-6Q=RQ!s:%!s1$!v5%=Q!s:&!s1$!vC%=P!s:&!s1$!vQ%=O!s:&!s1$!v_%=N!s:&!s1$2]Q=CQ=M!s:&!s1$!v;&L!s:&!s1$:W!tc$afM!s1$6Q=`fI!s1$7Q=_fE!s1$9Q=^fA!s1$:Q=]f=!s1$;Q=\f9!s1$VQ=[Q==Q78Q=Uf0p,4HainO1O2i3D2H!$[9$D!sQ$DQ=Zf1Q=F!s4$YQ=KQ8P!s_$Xf0p,3Hs!#y]'3Dg047`S=cQ=JQ=Kf1!#6F%4i3E2Hw!sJ$E!/g-&!s$'i3F2f!#Y/$Fi3G2f8!s2$G!#RZ'11000!#RZ$!$]3+2\i3H2f7!sR$H!sREI2f!,B&$I!sREJ2f!,Bd$J!sREK2f4!sR$K!sREL2f3!sR$L!sREM2f!vr%M!sREN2!#>7$3N!sR?212fg04!-sX6!#@<%1g!,p>13nxt!%O@+!%O#%7!,pQ%!%O]$!%OU,!%OO&2aoOAS=deQ=dg049J!t?<!0CGc+01U!u-$+061p+060!u''!u>0!u8:!,sZ+!uB?!%Q]$0!%Qd%!,t-+f0p,5Hdisjp,4Hrngp+04`!{x%!|_&p,3Hz!sM$modep,5Hout0p!%tK%+05Fp+05Z!#qM/2!#X?$=eeS=fQ=e!#XB2BO4S=g!$Z9<6!0=%$=h!#qj5!,kn$=iO2S=!%4Q%1JQ=hO1S=k!#qr+=iO1S=lO2S=mO2S=n!#WG8=hQ=k!#WG%=kO2Q=jQ=m!#Y-S=iQ=l!sm'l!#Y-+XO4S=oQ=n!#Z~&Y!$&5+Z!#Y1$=!0<K9<Y!sI$!#qS$ZO!#Y12KO4S=qQ=p!#qVO!0+B$=rO1S=sQ!#X#'!s7%tO2S=u!#YY;;O2S=vO1S=w!s`-v!wU%x!#Y_[!0&9$=yO1S=z!t#-y!s>%{!#YeA!/s]%=|Q!#Yh'I!#Yh4K!#Yh5S=}!,`<`!,HQj:?!#oA:3O6S=~!#Wf,:?!#WJF!#l''2]Q8Zf1O2Q:A!uq+!#W8%!,Q;66SO!,Q;,!s>1p+03:!$SC~!$SC~!$SC9!#4K$!#48$!}]%!|aA=sQ!|/2=wQ!{bO=zQ!{8>=|Q!zRc!$b3W!#vmO4O6S>0!#uvAT!,\T22e!,\T,S>1!{:->1!#_^L!#tE-2]f2Q2^Q9X!/1F'^Q9[!05u,!#_e2!{Y'!,V:-6SO1O2!#_x0!{T+!#_x4!{T~!{T~!{T$f1f!$Z?'7!vb$!$2h&VQ!0[5%4:fO2S>2!-F]$f0p!1akC!wa$XfLQ8E!#HO&6Q:LQ19!s%$!t00>2g04<7O2S>3Q2LQ2MQ2NQ2V!#qM$!1]`&O4i3O1j!x\$Op,2jz!}]~!}]~!}]8!#9-B!$;YA:H!#~i&!%/Q1!0u-$!0/z8!1r-'!0//&>4O2!,jk+!$<FC!#Ql$<C!y;$Yf0!t<$Q!sk%!|p%Q!$<:~!$<:~!$<:2!s+$!/7q&2KQ>3O3S>5eQ>5Q!/zM$2K!|H0Wf0Q2W!{m+5Q>3!,Y{$212\O4f2g04=H!#gg+UQ26g04=cS>6g04?1S>!w&$8[Q2L!}P't!xp$O3S>8O3O1O4S>9!#a#%!/7^&1HQ1A!13j,!s=%O2S>:O1S>;g04?NS>!1oa9Q32Q>:!-]<,!se%!$c/$!,j&$!u#'X!#b'&2O1Q>6Q!t}$f1Q!ti'!#6g$i3P2bspB113P!y%$]S>=f3O3Q=cQ>9Q!s3&<PO!-Rg$4@ZS>>Q1o!#Ml~1U!#5&$AfS>!/CZ3Q1Ng04C5S>!1r-3g04DBS>!#eE%!#fO'p!$du$Q6yQ1!$Z@$ZQ17O1S>B!#gt$4O!1cN$5O5S>CO@!0k&5Q>C!%V#&!uu~!uu&VQ1dQ!up8Q!uk5Q!uf82!uf/!u^%1!u^1D!u^:D!%W{{6!'/>~!'/>T63!vG'!%2y%61!%2y634!%2y2Sp+01Op+01!'E|0p+01Gp+01Cf~!%ms$!%sx$!%3&S!%nB%!%3&$!'Kv05n!%3&%!'F,,S>E!%3&/6!'1E3Q>E!%X/'!z}~!z}&X!z}e4!z}53!z}/!zz:!tB`5!tB54!tB04Q:W!{~x9!{~~!{~V6!v+&S>F!&Be$>G!v'$!|+87O2S>H!|/1Vp+01Rp!$z0&!|/0Jp!%<K,!%<>$!uIW!%<r&!|2$6!'F-061!|2&!'@N,S>IORS>J!|5/9!|55IO1S>KO6S>LQ:LQ!'5&C!s/~!s//EQ1E!s/$FQ1F!s/$BQ1B!#nW&!&Nu73I!#4e2hp!1Sd&`!w\4\p!1WR&Tp!1Yu&Lp!1\=&!&O;Wp!%f}&fs!wk%!&Q:06C!wk&!&OA/!u>+p!{f1!2<Y$!u,,!2;@0!'/wY6f5f4f3OOf!yV-f1Q1mf0!&Zw22if1!$+8$!~IaK!%'A%6Ff0!,Ibg6Hp+06!1a#&S>M!,Ib$p!%3;1@Q2]!%+l/!~m$+06F!{c$f!vu$p!%J7&g04EPS>NQ1oQ1w!sH&O4S>OQ!,nC'Q>M!u>&f>O!,Z{,pB!-lc&Q3fc!,jX$QO2i3R2F!s4%RO2i3S2t!#ox$SO2i3T2t!#oZ$TO2i3U2t!#o<$UO2i3V2t!#nv$VO2i3W2a!#^h$WO2i3X2a!sl%XO2i3Y2a!sl%YO2i3Z2a!sl%ZO2i3[2a!sl%[O2i3\2a!tw%\O2i3]2a!#o$$]O2i3^2a!$t3$^O2i3_2t!sP%_O2i3`2t!sP%`O2i3a2t!sP%ap+01V!#38~!#38I!#3/VH!#3/2gp+0!zc$1!&]'0p+01[p+01Wp!#A<1!#A/'!}>X!#Ac%!#3+$C!#3+0B!#3+%k!#3+F!u3$!#3/~!#3/~!#3/1J!#3/&E!#3/jG!}e$!#3/'P!#3/QE!#3/6Q!~p1P!u#&!~p9!s-$Q!s-&R!s-&S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&Y!s-&Z!s-&!%P,%3\!s-&]!s-&^O!}m+!s-$`p+01R!}Y~!}YB!}PWG!}P3fp+01bp+01^p!}P3Zp!#BX1!#BK0!{_X!#C#%!}P%!&og06A!}P&j!}PK!u3%!}S~!}S~!}S2I!}S'D!}SkF!|H$!}S+Q!}SRD!}SFQ!u#&!}S~!}ST!zh$!}K~!}K9!}BWF!}B3ep+01ap+01!&yn0p+0!/'\$Up+01Qp+01Mp+0!-s~$Ep+01!&z'X|fxftfp!}B%!&~i06@!}B&i!}BK!u38!}E~!}E~+06H!}E'C!}Ek!|c%!}E+R!}ERC!}EFR!u#&!}E~!}ELQ9d!};~!};0!}2WE!}23!#Q|%+01!'0`0p!#Q|@+01!'0uX{fwfsf!/4r$6@!}21?!}2&h!}2K!u3;!}3~!}3~6G!}3'B!}3kD!|$$!}3+S!}3RB!}3FS!u#'9d!}4~!}4Bp+01J!}-~!|}[D!|}3!#Or%+01[p!|}3!#Or<f~!{&X!#jW%!|z%!'B|06>!|z&g!|zK!u0@!|}~!|}}F!|}'A!|}kC!{r$!|}+T!|}RA!|}FT!u#'!|}~!|}<p+01F!|uy!|lWC!|l3!#O6%+01Z!zb4!#O6<!&$$$!zqT!&$O%!|l%!'Qa06!/Hc%1f!|lK!u0E!|o~!|o{E!|o'@!|okB!{d$!|o+U!|oR@!|oFU!u#'!|o~!|o4!zF$!|gp!|^WB!|^3!#LE%!1-M$!zT2!#NR<f|!z`Xxftfpfl!|^%=!|^1!/Tx%1e!|^K!u0J!|a~!|ayD!|a'?!|akA!{V$!|a+V!|aR?!|aFV!u#'!|a~!|a+f}!|Vg!|MWA!|M3!#K`%!$8P$!zC2!#Mm<f{!zLXw!&`]$!|M%!'m+06!/kC%1d!|MK!u0O!|P~!|PwC!|P'>!|Pk@!{E$!|P+W!|PR>!|PFW!u#'!|P~Yfy!|H^!|?W@!|?3!#J}%+01W!z54!#M/9fz!z8Xv!'40$!|<%!'{J06:!|<&c!|<K!u,U!|?~!|?tB!|?'=!|?k?!{4$!|?+X!|?R=!|?FX!u#'!|?wfu!|7U!|-W?!|-3!#J?%+0!sQ$!z#1!#LI9fy!z#X!&Mr%!|-%:!|-19!|-&b!|-K!u,W!|-~!|-rA!|-'<!|-k>!z{$!|-+Y!|-R<!|-FY!u#'!|-ofq!{~L!{uW>!{u3!#IV%!$xJ$!yn2!#K`9fx!ynXtfpflfh!{u%!+=v068!{u&a!{uK!u,~!u,2!{u~!{u<@!{u';!{uk=!zj$!{u+Z!{uR;!{uFZ!u#'!{ugfm!{mC!{dW=!{d3!$DW-!y]3!#Jw9!'+/$!y]T!'+V%!{d%!+Ku067!{d&`!{dK!u,~!u,4!{d~!{d:!&i'&6:!{dk<!zY$!{d+[!{dR:!{dF[!u#'!{d_fi!{\:!{SW<!{S3!$@{-!yL3!#J36fv!yIXr!'JU$!{P%7!{P16!{P&_!{PK!u&~!u&3!{M~!{M8>!{M'9!{Mk;!zB$!{M+\!{MR9!{MF\!u#'!{MWfe!{E1!{<W;!{<3!$>g-!y83!#IA6fu!y8X!&p5%!{<%!+eC065!{<&^!{<K!u&~!u&5!{<~!{<6=!{<'8!{<k:p!&+L%>!-xL$S>^!{?R8!{?F^!u&'!{?Ofa!{7$!{-W:!{-3!$<S-!y&3!#FK6ft!y&Xpflfhfd!{-%!+ru064!{-&]!{-K!u&~!u&8!{-~!{-3!&x`&67!{-k9p!%r=%>_!{-&`!{-R7!{-F`!u&'!{-Gp+062!{%$!zxN9!zx3!$:A-!xt3!#E_6fs!xtX!'M>%!zx%4!zx13!zx&\!zxK!u&~!u&G!z{~p!#Nm$!z{%6!z{k!&^p'>a!z{&bO3O2S>c!z~N6!z~Fb!u,'!z~?p+061!zv$!zmE8!zm3!$81-!xi3!#D|3!'j0$!xfT!'jW%!xf%!,3R062!zj&[!zjK!u#~!u#5S>d!u&:!zm7p!%qV%!zpd!3@s&65!zpk7!y_$!#G3'e!zm%f!zmN5!zmFe!u&'!zm7p+01ZQ:!%7-$TQ>I!xVA!$y^~!$y^[g!xY/!#4Kg9!xY'4!t;%!x\Y>GO3S>hO2S>iO6S>j!xE4S>k!xH;4!xH$p!$88&!xK%S>l!xN$!$s,-!sI$O4S>m!xc/G!u4-9dO6S>nO2S>oO2S>pO2S>qO2Q6m!2tt'1@!#4N3!yl$!#4C~!#4Ch!~k<!sR2O3i3b1b!{]$bQ4R!{U$gO2Q>Hp+036O6Q:W!y[->qp+05RQ:WQ>kQ>pQ:W!yR'!y20!xE5!}:$!3A>D6:O2S>r!0v#&S>sQ>jO3S>tQ!318;<gO3S>uQ!37#G69O2O3S>vQ2yQ<!%`n0>j!~d%S>wO2S>xO2S>yO2S>z!0b~$U!u\2!%\-$6!/M6R>FO2O6S>{!vB2p+01_f<O:Q:WQ3|Q>zp+03h!w3$tQ>yg04Fa!tv$s!tI->{p!#|u%3d!wu%>uQ>xp+03`!s4$vQ>wp+03\Q6mQ2j!%^:/6O1O2Q2j!%d2+>rO!37u%f0!#5h'<p!1j$$!vD%{O2g04H;!sm0!tV'O4O6!%nU+!tO$lQ>op+04=!~&2!~//63!~40p+05Zf;O;!sg$mQ>ng04Hk!%4b$!~='3Q:Wg04J@!%4y3!wJ+!#54&!%8]a!#3D6CS>!{4$!%vc%WQ2sQ81Q!1eg4Q>FO4S>}O!&v5%1!%w'&1\!%M/$3S>~!s<&>}Q7vO3!sQ21!sy8Q2!02S%!sL%!4;i4!sL&0!sL/!1`g-Q!1`b4!tz%?0O3Q8E!t+0|Q!4=V4!sT$O1Q1}!sQ/!49x4!tW&?!tW0?!sL98@!sL+=>Q!&%=/!te$=@!t:08!t::9O3Q2sg04KQS?!}S63phiQ>FO5p,4PHI!',T'!s$/S?2!yx%Lc!yx~!yx>!%/%$N6!uZ5!-N'$g04OJ!sC8g04P\!s@8!uO%3!#@l&@Q9dg04QnQ2`!#=8-?4O1S?5O3Q!39r~!39r&!#6Q,dQ>iOBQ7MQ1!338%Q?4O2S?6!#<}&@Q9!1/W'!#:S%@Q?6O2Q?5g04S=Q?4O1!#5a$!3:Y~!%DT$!u%'@!v\$HQ4JQ>fQ4KO3S?7Q!39Z&pB1122!w;'IQ1d!tS&Q!4M{4!wm%1S?8O3!%Fe~!%Fe%!u7%hO!&g#&?8O2f1O4Q33Q?7Q7AQ4JQ33Q4J!3=&$Q33f0f0g04TI!u14!uD7!%F6I9!%F648!%F6+S?9O4!#416!s>%~!s>9!#685!s>%4!sn:NQ!4US4!sA%!1lM4!s>&X!t1:8!s>8g04UV!sp:5!s>:\!s>:7!s>:9!s>:;!tx::!s>:<!sn:=!s>:?!sn:>!s>:@!s>9>!tF;C!s>8OKi3c1on10113c!&40%220!&Bd$ZQ>c!#BU$f1O2!2I4&33Q>a!246&33Q>_f2O3Q6m!s3$]Q33Q!3E980O4Q4OO2i3d2g!%;{$dQ:W!%O+7]!sR$f4!sF$7Q4Np+03=!#x0$4O4f3!0;4+!267$212\i3e1E!s~$e!t+%!#A|&!#;9'!#?G5!#SQ4!%PQ`6!}A55!%Yl/?:Q27O4O3S?;O4Q27O3S?<!#?LL!u#s7!u#56!u#/!t|+=O4S?>O3!u%$Q1Hg04VcS?!#?L,O2S?@g04X0S?A!z%/>O3g04Y:!sQ1BO3S?CO2S?D!%}k%?E!1yr,!~c6!vO,FO1S?G!vT'!&GD6!#3b5=O4O2Q1l!sT'O3S?HQ?CO!&<I&?IO2S?J!#AZ,@!tS8g04ZG!{h%>;!}'8=O4Q1lQ>:O1!&G[&S?!49U$6Q?!2%1%!#ES;!u_$=EO3Q?F!#?[$LQ2!2+c-s!#7u7=!#;B$MO2Q2sQ?MQ!1~c/?>O3S?!3\b%!sp'!1~M/!sH%O!0S%&Q1YQ?NQ!s7$!|H6!y#%!%?&$!v_+QO2S?RQ:WQ?EQ?IQ?<Q78Q?D!&3$/8!&3$$?SeQ?S!&2}2H!&dA-=!0|I569O1O2S?TO2S?U!ub%=t!&2[+?TO1S?VO2S?WO2S?!'4$9=rQ=!+IC&=tO2Q?UQ?W!&2[S?TQ?V!#>=&V!&2[+^O4Q?X!&59:=!xD%Y!&}L-?YO1S?!&2w%?[!u+9?YQ?!&2w&?!&2w4QO4Q?[!&2tOB!tY%!'4_/?!'4_%!&2k9AO2S?]!sW0]O!&eF^!%oe$?^!sy0^O!&eFDO!&eF1O!&2\4Q!&eFT!&',<!&2\9!0hd0!s6<!s+-:>!0|O-!s2;O!0hmb:CQ:HQ6^!'g<3!0U}k!0d'%:C!t1'!&4a/>0!0b#H36i3f4__p!#Y&$f!w1,=HQ2]Q:Af2O2f4!x3/!&4|-!s+$ff0Q75Q3\Q1NfRp+05M!&y&5!'Le~!'Le~12!$U^&eQ?GQ:WQ?HQ?C!&Br-LO1!&C7$!%zr%o!#A5$?KQ?Qp,6HmsgokQ!#9B$!#<V'?PQ!&[D$!#:0@=!#:0&!#=4<=!#=4%!#9V%!#:K@!#@Ur8!#@U47!#@U7_!#;k$`!#;k%`!#;k0!#GO6_O4S?aO3S?b!#<'>!sH$c!#<'/bQ!s7$!#<'6_!0&q%!+F6%!#Evc?9!uZ+!wM'!x@A!wGs:!wG59!wG8d!y`Ed!y`0!u9~!u91;!u95:!u98e!u9Ee!u9&!{q~!{q;<!u=5;!u=8f!{q%!+$o%?g!{qEfO4S?hO3S?i!{q?!sH$j!{q0iQ!s7$!{q7f!{q-!xZ~!xZ1=!vC5<!vC6!xWD!tfs>!tf5=!tf9!yt$78!yw~!yw;?!tr5>!yw8k!yw%l!yw&l!ywEkO4S?mO3S?n!yw?!sH$o!yw0nQ!s7$!yw7k!yw'p+05T!'[\+3ei3g3_H!#W3$g!&su'!&]>9!#<B$!sLCO!-OO%?JQ?RO2eQ?3e!#<v$!#oT'82O2S?pQ2]Q!#n|'1N!#n|%S?q!#o#/2Q22O3S?r!s:-0Q20O3S?s!s:,8EQ8EO3S?t!#61,}Q1}O3S?u!sb-?Q2?O3S?v!sb-@!&p6$?wQ!#mT+@Q=!s:$x!sb-9Q29O3S?y!x=$!#m1:?:!#m1,S?zO2S?{O2S?|O2S?}O2S?~O2S@0O2S@1O2S@2O2Q9aQ?pQ?qQ:W!vB%Q<Pp+04e!2Zl%!2IB$82!2IM4!s:%!2HS0!s:%!2GY0!s:%!2F_0!s:%!2Ee0!s:$!2Dk1!s:%!s1$!#R$-T!#R$$@3eQ@3!#R$2d!+97>6XO2O2S@4!#R?5UO!v4$5O2S@6!#P-'@4O1S@7!#RG+@5O1S@8O2S@9O2S@:!#PA8@4Q@!'cA&@7O2Q@6Q@9!#RGS@5Q@8!sm'8!#RG'4:O4Q@:!u\;Y!u\%!'uK/@;O1S@!'uK%@!'uK9@;Q@!'uK&@<!#RG3mO4Q@!'uHP^!tY%>!#Ps-@>!#RG?]O2S@!'uy/@?!#RG_e!xH%@!sy0@!#RGEk!#RG1k!#RG4m!#RGnQ1!1#M~!1#M,!&K~%81O!1#80S@A!#PY0@A!&^<R2sQ81f0!'JV$!s4&1O2!&^J73^Q1NfS!&]y~!&]y~!&]y8i3h3_H!&%F$hi3i3Hw!&Y?$i!&pu10!&qI4j3_H!&%r$j!sSEk3_H!#yJ$k!sSEl3_H!#<m$l!sSEm3_H!&&M$m!sSCp!#=[/!sL?!+UN,!sL6!&N|$O3Q:WQ?rQ@2!#44%22!'bN$?sQ@!3}6&20!s:&tQ@0!s:&8E!s:&uQ?~!s:&1}!s:&vQ?!'GI&2?!s:&wQ?|!sb'@!s:&xQ?{Q4R!#<x$!s:&yQ?!2Hn&29O2Q7MQ?@Q?BQ?@Q2sQ!#kP-!'&}&!#=$$f0O1Q27i3n1di3o1i!'Mf%d0003001013n1013o!#=L'!vD$2p,5HPHI0Q!#l</8DO3!#Ve%6!tF6!sS2!#Cj5:O4S@BO3!tn3!tdDeQ?ze!&|l2!#BL$!$2hD!tE%!+%w'!#BW'@C!$2UH?:O!$2UE!sL%!$2U<!un$!$2=F?:!$2=H!t?%!$2=B!sL$!$2==!te$!$2=C!t:%9O3Q?zO!$1i3eQ?2!/g}%!$7D-!st%?!#Rl&!$7O;hO4S@D!wM1?4!$7O+!wu'D!$7LIh!wuG!sL%!$7LP!tw$E!$7LJh!$7LIh!x5G!sL$!x5?E!$7LGh!x5'!#I<>>h!$7G?O2eQ>n!}D6!s$?Q>JeQ:W!+0R,69Q>!/Tv%6oQ1oQ>KO2S@F!+Ld$Q>!/WB$Q1[O4S@GO2f:Q:WQ@FQ@GfHfY!s{%LeO4i3p4Hok!&>]$pi3q5Hrel!s5%q!#Nr'!'D7$!',+3i3r3Hf!s3$3ri3s4Hsep!s4$si3t3Bi'!s3$ti3u3PM!s3%ui3v3ZQ!s3%vi3w4ART!s4%wi3x3F!3`V$3xi3y5Henv2!s5$yi3z4Hfr!#:s$zi3{6Henv!2PT$3{!#:7'!tx<|3MUo!sq$|i3}4STKf!sa$}!#:x1!sg<~3MI!v6%~i403WM!s3$40!s`?012\i413MU!sS%1!sSE23ZS!sS%2!'1K>!sS%33GH!sS%3!#SfBi444STK!sT%4!t%Cfp!$+X,!t$D52u!sR$45!s~7!#:9$!sR'62u5!sR$6!sRE72u4!sR$7!sRE82u3!sR$8!sRE92d7!sR$9!sRE:2d!uR%:!sRE;2d!uR%;!sRE<2d!uR%<!sRE=2d!uR%=!sRE>2d2!sR$>!sRE?2d!|^$4?!sRE@2u!s~%@!sREA2u!s~%A!sREB2u!s2$4B!sRCpB0131!sLH3O8Q:WQ:YQ:bp+03c!s4$ZQ:a!2#r/I!#W,%HeS@IQ@H!#W011YO4S@J!#W3+9~!2#X5J!#QR$KO2S@L!#MG$:1!#Vl,KO1S@MO2S@NO2S@O!#Tf89~Q:!#GD&:1O2Q@LQ@N!#VlTKQ@M!#UU&M!2#P+oO4S@PQ@O!#Vo94NO2O2S@Q!#Vo/QO1S@R!#Vo%S!#Vo9QQ@R!t@'R!#Vo23bO4S@TQ@S!#VrN4S!t\%UO1S@V!#UI,!#[$%W!#Vx:4RO2S@XO1S@Y!s]-X!s]%Z!#V~Z4Z!sg%[O1S@\!t#-[!s>%]!#W+@1`!'6-$@^!#W/'1`!#W/31b!'6-6@_!+MQ`!'fVV!#Vv@!1gS$XQ9S!'{r1S@`!#Vt+`!'fVX2!231$f1O2!+X|$sQ<`f3O!',s929f0!0~i-mO!4K;0Q2vp+04B!',k~!',k~!',k8Q:WQ:[Q:`!|o$!s4$\Q:_p+03aQ:WQ8yQ:^Q!#5$$<K!~M8L!|o%a!~M0aO1S@b!~M$!~J:aQ@b!~J'b!~J0Q!#5~$!#3j$!~OA@VQ!}x2@YQ!}SO@\Q!}%>@^Q!|C~!|CZ!,VZ09U!'7=+@c!|C,c!|C[f0!+cI$2!#OF$sf1Q9Z!|C@4n!4\o$!y15!-4p$1fN!|C~!|C~!|C5!+C3&g04[Y!#Nt&!$Wp$!11r'!#85$H!$j5R:]O2O6!,Z2$^O9!#Nr-i4C2P1pB214C!ww$oi4D4HA!2T#$4D!#G|'!#K79O4i4E3HA!#B#$Ei4F2c!s2%FOBi4G3IN!w0$4Gi4H3Dpi!s3$Hi4I3_H!#F0$Ii4J3Hdr!s3$!'W92!#a>8h!sLHj!sLHk!sLHl!sLH!#cL~!#cL3!sL$`!s+$af:!'3b'm!s8$[f9!s8+!3az/212[!s0,!s@'f9f!+H}&!tL&!t+-!3v$$d!-xn'4n2002!3vN$0102014112d!s7&00Q6!3rR&0Q7b!3gR[Mp+03LO!%$=$!3>f$K!3;<%9O:!#3;&!3Ut$_O1f0Q4RQ6vQ7bO2!$UK&!s+$!2}Y$^!s+$_!vHz^!vHe4!vH\:!v2%!vH/8!4-<%f!vH31!vH/4!vH2_i4K5HAlo'!}]$Ki4L4Hout!s4$Li4M2MI!s2$Mi4N3STK!s3$N!s+%i4O4ES!#3S%Oi4P3ESP!s3$Pi4Q3!49:%4Qi4R4HA6!#P9$Ri4S4HA!2`g$4S!{Z+0!|$H!'xH8fi4T4HokE!sz$T!sZ2!|\:i4U4Hbd!sZ%Ui4V4Hcf!s4%V!tdCi4W4Hcl!sT%W!sTEX6Hlive!sV%X!~lCi4Y4Htp!sT%Y!sTEZ6HenvE!s6$4Z!unE[3Hbd!sS$[i4\3Hcf!s3$\!u>E]3Hcl!sS$]!x#Hq!syE^3Htp!sy$^!u`E_5Henv!u_%_!u_E`3Lcw!sS$`i4a5Lcse!t9%a!tfEb6Labove!sV$b!sVEc5Lmon!~z$4c!sUEd6Ltrans!sV$d!sVEe5Lref!wB%e!sUEf4Lloc!sT$f!sTEg4Lpo!v8%g!sTEh5Lpush!sU$!#=-Ci4i4Lown!sT$!#zFD4j5Lperm!sU$!#zHD4k5Ls!xC'!#zJD4l4Lstk!sT$!#zKD4m3Lmi!sS$m!z&En4Hgo!t%%ni4o4Hw3!#]-$o!vpEp5Hwant!sU$p!sU?!t9%q3LRT!sS$qi4r3LOW!s3$r!t7Es5USP1!#Bd$s!sUEt4USPH!sT$t!vMEu4LO9!t&%u!sTEv3LOS!sS$v!sS'1!sS<w3HA!z/%w!t$Ex3HA!s3$4x!w}Ey4Hdi!#E`$yi4z3LK!#FK$zi4{3LV!s3%{i4|3CR!s3%|i4}3VS!s3%}i4~3SP!s3%~i504FR!sA%50i513Hf!};$51i522H!t6$52i532Hd!s2$3i542B!y{$54i552PM!s2$5i562ZQ!s2$6i572Z!vJ$57i582G!wY$58i593Hf!s{%9i5:4HA!y-%5:i5;4Henv!s4$;i5<2FR!s2$<i5=2HA!s2$=i5>3Hl!tL%>i5?3H!2iA$5?i5@3Hf!tr%@i5A2!#8r$5!+NK$!tZ$3!t9$3U!s+$V!s+$!zF$3X!s+$Y!s+$Z!s+$[!s+$!#G2$]!s+$_!s+$`!s+$ai5B2!vF&Bi5C1F!s1$C!sC$@i5D1!tc%Di5E3bs!t}%Ei5F2p!s2%Fi5G3mob!s3$Gi5H3PM!s3%Hi5I3Σ!wW%Ii5J2p!s?%Jo").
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
  ASTA RT Σ3 (pin PMb mob) (eq (MS (mkR (wz GZI_DI) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz (A + 44))
                                      (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz (A + 56)) (wz (A + 48)) (wz (A + 64))
                                      (wz (A + 136)) (wz (A + 96)) (wz SHB) (wz ((A + 44) ≫ 3 + SHB)) (wz ((A + 56) ≫ 3 + SHB))
                                      (wz ((A + 48) ≫ 3 + SHB)) (wz ((A + 64) ≫ 3 + SHB)) t3 t4 t5 t6)
                                   F (wz GZI_DI) fc None m (seg_rom asegs))) cf ->
  rw_cells asegs m (bv_unsigned sp + -112) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  envA Σ3 c s m (giO2 pi po ++ dblocks d) (wz (bv_unsigned sp + -112)) tp lo -> ART RT Σ3 m ->
  frame c sE s mE m sp [] ->
  rw_cells asegs m A (hd nxt 0 (addr pi) (addr po)) ->
  rw_cells asegs m (A + 136) (zs_head ni 0 0 no ao 0 p1' p2') ->
  zrd true m (A + 136) d -> d_tin d = 0 -> d_tout d = 0 -> phi d <= PHI0 ->
  giA_pm m -> u8arr asegs m (addr pi) bsi -> u8arr asegs m (addr po) bso ->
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
  ltac2:(KReplay.run1z (kr_t_PGzinitA ()) [] "#7iWp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2p'3p'4p'5g0000S10g000PS11g0013S12g001QS13Q!s%$g0026S14O1O1S15O1S16O1S17O1S18O1S19g002[S1:p,2RTO1g003fS1;p-0pB1000Q1;p,3ptr!s+%Q19Q19p,2DSp,2StQ11Q12Q!t?'Q!t-%<O1S1=O1S1>O1S1?O1S1@g004\S1AQ18O1!t'%S1Bg005>Q!u/$5jS1C!sk$!u#&DO1Q1@O2S1E!t6'=!s@%FQ1@!s%L9Q!u]$6OS1Gg007DfK!u_$8UfL!s/$9fS1Hg00:@S1Ig00:^S1Jg00;>S1KQ18fIO2O1S1Lg00;^S1Mg00<;S1N!v8'!v+%ISp,1gO4S1Og00=HS1P!uD/QO2S1RO3Q1HQ1IQ1LQ1OO3g00=fS1S!wF$fPg00?2S1TfOfNO2Q!te$@<S1Ug00ACS1Vg00BMS1Wg00CWS1XQ1?g04]7O2S1YQ!s6&0EOS1Zg00ElS1[Q1?p,2spO2S1\g00FVS1]!wy-3Q1C!s%$!tw&^O1!s/%_O1S1`O1S1aO2S1bO2S1cp,2gpp,2tpfDfCfB!tB%p,4addrg00G4S1d!v7;eO1S1fO2S1g!s^%Q1ZQ1fQ!vH&!tX%DO1S1h!tS%O2S1iO2S1j!uR+];S1kO2S1lfAf@f?f>f=f<f;!sw4_!se%mO2S1n!t=:!tC+4!t>&!uo$oO1S1!vN$qO2S1r!sc4!{=$sO2S1tO2S1u!t+=C!{y&v!t+,wO2S1xO2S1y!s^7o!un%O2S1z!uk+HAS1{O2S1|!sY+g00IJS1}Q1i!sa$!x/,~O2Q1{!si$20!t1-}Q1mQ!sD01!sD1q!sD12!sD1t!sD13f:f9f8f7OOfFQ1YfEg00IjS24Q1@O1S25fGg00JLS26g00K`S27O1O7O2f4O5g00LmS28Q27fHQ1bg00N;fRp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1p,2raO>O4g00OOS29p,2St!zK+Cl!ze&p,3envp,7cl_livep,9cl_frames!}?%Rp,1cfJfIg04?1S2:g00SiS2!#5c%Q1IO2S2<g04^IS2=!}e%p,7dblocksfKO1O3Q!|<$tpp,2loO@g00R>S2>!t0%SfJO3p,5!tD$p,!sQ$sEfLp,2mEfK!}h$g00SIS2?Q2;Q1I!tC&!vz$AO7Q!v[%LQ1fg00TIS2Bg00UVS2Cg00VcS2D!}=:2EO1S2Fp,3nxtg00WmS2GQ!s<%Hg00Y9S2I!sb;Jg00ZFS2K!sG;L!~j,[QS2M!vP'0Q1IO1g00[nS2!#69:2OO3O1S2PQ1kQ1O!sq&fRO1!s1'Q!sj$]YS2Q!sj;Rp,3howp,5startp,3eofp,4pastg00^hS2S!sb;Tg00`6S2U!sG;Vp,3rstp,4skipg00aGS2W!sT;Xg00bTS2Y!sG;Zg00c`!sD5!zf&1gO5S2[g00dn!si7!uL$d0O5S2\!s2%1OHO4!y2&MQ1xg00f;S2]p,2ni!vt$kp,2nop,2aoQ1kf<f;O8O4p,3zrdg02M5S2^fNQ1xfPO4!#:L$p,5d_tinfQO1Q1k!#:c&p,6d_toutfR!s>&g017kS2_p,3phifS!w~$PHI0O2g00k@S2`fR!x0$l^S2aQ27f!uc'fYO1fWO4Q!s=%T!s=2g00mhS2bg00o:S2c!v+'!sK$Q2=f[fZO2O3O1g010ES2dQ2@Q2@g010fS2eg011AS2fQ1kQ2M!|]%f0O3S2gO2Q2fg011]S2h!s@/ig012:S2jQ1Q!#6b&!s%%^O1S2kO1S2lO1S2mO1S2nO2S2oO2O2i202ivpB0120S2pQ!t|6\f[!t|$3Q2b!sF3!#3N,YO1O3O1Q!uD&p!sQ>Z!sQ$3!sQ'@!s/+g02S7S2qQ2_Q!uV+1O3S2rQ!us%_Q2i!v3,!sA$s!u>%12j!u>%1S2t!u>7`f_!u>%!ud%!tn>[!tn%g012WS2ufXO1!y\$0!#54$g013_S2vO2S2wO1S2xg014>S2y!#6-$dO2Q!s2&p,2ΣO2S2z!zG'g015OS2{!sQ%eO2Q!s2&!sQ+|!sQ&9g016]S2}!sQ%fO2Q!s2&!sQ+~O3Q2_g018GS30g018dS31!sJ032p,5cr_ofg01:5S33O1O2S34Q!sO&fgO2O2g01;HS35Q1K!zH%;bS36!sG%h!sG&=1S37!sG%Q!sB&!t4+8O2S39p,5lv_ofQ!t4':!s_%HS3;!wV138!si'fi!sJ$>_S3<!#3>4!wZ'p,7i!s0%g01@0S3=g01@R!sW3O3S3>p,1gO2S3?O6S3@Q2:Q2<Q2=fffe!#;@/b!xU$6!#Fd%2R!~u'B8Q2eQ!}6%1fO2S3A!s7'!#Al32l!#Ad'3BO2S3CQ!}:3hO1S3D!sI%EO2S3FO2S3G!sy$_!#Cg3!s%\C!s%:!sA>CQ2m!#D{+!s$mS3H!#?/$2S3I!u^%!s6$Q30Q1\!ui$`O1S3JO2S3KO2S3L!v+'Z!sG'<O1S3M!y1$CWS3NO2S3OQ2e!|T+DiS3PQ1\Q3MO2!x%$S3Q!sm&30Q2|g01EIS3RO2!t[+S!t2%!s6$g01FZO2Q!tO%TO2S3UO2S3VO2S3WO2S3XO2S3YO2S3ZO2Q2eQ3AQ3Zg01GjS3[Q27g01I8S3\p,5nstepg01JES3]!#P~$2;Q3>!#A@$3^g01KWS3_!sA%!s6$LcS3`!sI%g04_eS3a!#;~6fjg02T_S3bQ18Q1IQ1[Q17O1S3cfhO4fiQ!s@+3cfgO4ffO9Q1kO4O3feg01NaS3dfQO:f0!u8%!uA$GQ3YQ!u<$Q!u7,Q!u2'3^Q!tz,Q!tu'Q!tp:n!tQ0lO4fm!s80kO4fj!tc,iQ3dfU!t^%!tU$2eQ3IQ3X!t^kr!tL0pO4fq!s80oO4fn!t^,mQ3dfY!t^%!tU$2eQ3LQ3W!t^kv!tL0tO4fu!s80sO4fr!t^,qQ3df]!t^%!tU$2eQ3OQ3V!t^kz!tL0xO4fy!s80wO4fv!t^,uQ3dfa!t^%!tU$2eQ3QQ3U!t^k~!tL0|O4f}!s80{O4fz!t^,yQ3dfe!t^%!tU$2eQ3SQ3T!t^jp+01C!tO/p+01AO4p+01B!s>3@O4f~!tj,}Q3dfi!tj%SQ3Tg01P<Q2e!#9H,OO2!s1$O!#8x,3Q2kO1S3eO1S3fO2S3gO2S3hO2S3i!#5r&O!#8{A!#7s92S3jg01Q^S3k!ue7O4S3lO2S3m!#5<%iQ3m!vinH!vQ3F!vi%G!s>3E!s>%D!vl+!wO&dfn!vo%!tg$2eQ3jQ3l!tpnL!tX3J!tX%K!s>3I!s>%H!tp0GQ3dfr!tp%jQ3lp,5Hlawsg01RoQ27!tX$!tI+!#U03!#S]&6clientO8Q2eg01TA!sa83envO5S3n!sL%UV!sL@o!sL%Vg!tR@O5S3p!sP%X>!ss:4S3q!sI%YP!uJKO7S3r!s[%Zg!s[CO6S3s!sS%\9!uK@t!sL%]J!sL<!tO+6S3u!sT%^c!sQ&!sK$!sE&3S3v!sE%`;!sE9w!sE%aT!sE9x!sE%bl!sE9y!sE%dE!vMB!xi'6S3zg01e]!uPD!sZ,7S3{O2S3|O2S3}O2S3~O2S40O2S41O2S42O2S43O2S44O2S45O2S46O2S47O2S48!|UnQ!|=3O!|=%P!s>3N!s>%M!|U0LQ3dfw!|U%nQ48!~G$oQ47!tpnU!tX3S!tX%T!s>3R!s>%Q!tp0PQ3df{!tp%!tg$2eQ3pQ46!tpnY!tX3W!tX%X!s>3V!s>%U!tp0TQ3dp+01@!ts%!tj$2eQ3qQ45!tsn]!t[3[!t[%\!s>3Z!s>%Y!ts0X!ts&D!ts%!tj$2eQ3rQ44!tsna!t[3_!t[%`!s>3^!s>%]!ts0\!ts&H!ts%!tj$2eQ3sQ43!tsne!t[3c!t[%d!s>3b!s>%a!ts0`!ts&L!ts%!tj$2eQ3tQ42!tsni!t[3g!t[%h!s>3f!s>%e!ts0d!ts&P!ts%!tj$2eQ3uQ41!tsnm!t[3k!t[%l!s>3j!s>%i!ts0h!ts&T!ts%!tj$2eQ3vQ40!tsm21!t[3o!t[$20!s>3n!ts%m!ts0l!ts&X!ts%!tj$2eQ3wQ3~!tsn5!t[223!ts%4!s>32!s>%1!ts/20!ts&\!ts%!tj$2eQ3xQ3}!tsn9!t[37!t[%8!s>36!s>%5!ts04!ts&`!ts%!tj$2eQ3yQ3|!tsn=!t[3;!t[%<!s>3:!s>%9!ts08!ts&d!ts%!tj$2eQ3zQ3{!tsnA!t[3?!t[%@!s>3>!s>%=!ts0<!ts&h!ts%zQ3{!u&$Q!#u$\p+02Gp,1!t[%!tH$!#`R'p+02Dp+02C!#`X-!t}$!#tu5Q2e!t<'!st%@!sy$!st0E!sy$!st3AO1O3S49!sw17Q!#\n%@!s;$!#{9&1g7O2O3S4:Q2eQ2d!t'$<g01hIS4;Q2@Q3`Q1IQ1I!#h\'!#sq'If0O3O1S4<Q2h!s;0S4=O4S4>!#eA'+02IO2O3i222pnpB0122Q49O3!#E<$h`S4?Q2@!vx/1cO1!sf/HO2S4@!sX$Q4?Q2w!wC1!sU$!#i0&!sU%O3Q!#g;&Q4@O2Q!#g$&!t53O2S4A!sA$<Q49O2!s$/!zlnF!zT3D!zT%E!s>3C!s>%B!zl0A!zl&mO:f0!y11B!sF%!y1/G!t?$!y13C!z#5!y-$!xl1Q!xg%!x,1LO2S4B!#n?%2!t:0H!t?$!t:3D!zE%C!wx,!xM@KO2S4D!xMLK!xM2D!xM%!x5,C!x52!u\IMO2!uY8I!u^$!uY3E!uY%E!uY?4B!uJLL!uJ2B!uJ3E!zWzJ!z?3H!z?%I!s>3G!s>%F!zW0E!zW%21O:f0!w'GPO2S4F!w-8L!xJ&!w-1H!w-%G!yaJOO2S4H!w=LO!w=2H!w=3G!y_3!uT@Q!yY:M!xQ&!uQ1I!uQ%I!yY@F!uBLP!uB2F!uB3I!yWxN!y?3L!y?%M!s>3K!s>%J!yW0I!yW&5!yW$!v{@SO2S4J!v~8O!tW$!v~3K!#}E&!v{<J!v{LS!v{2J!v{2!t\/P!ta$!t\3L!t\$!#4C0!{4CTO2S4K!tsLT!ts2K!ts>Q!tx$!ts3M!ts/!y;nR!x{3P!x{%!#Yq22!#Yq$2N!y;0M!y;&9!#3l$!vTCV!u}$!vQIW!vQ1!sl-W!uy%!v]:!y''!v]1P!v]0!tPIX!tP<X!tP@U!tU$!tP3Q!tP,!x,nV!wm3T!wm%!#]-22!#]-$2R!x,0Q!x,&=!x,+!v1BZ!v1<[!v1@Xp!w~%!v11T!v1,p,5HenvE!#I\^,2Σp!$>K&p,2mEQ3@p,2sp!#I9<!sQ?7S4L!#@0?8!#5I'3@O3S4M!#3A=8O3S4N!z8@zO3S4OQ35Q39!vh03@O2S4PO2S4QO2S4RO2S4SO2S4TO2S4UO2S4V!ykn[!yS3Y!yS%Z!s>3X!s>%W!yk0V!yk&B!yk%LQ4V!vd&4U!tsn_!t[3]!t[%^!s>3\!s>%[!ts0Z!ts&F!#AU&4U!ts$MQ4!#xCm2c!t[3a!t[%b!s>3`!s>%_!ts0^!ts&J!ts%!tj$2eQ4NQ4S!tsng!t[3e!t[%f!s>3d!s>%c!ts0b!ts&N!ts%!tj$2eQ4OQ4R!tsnk!t[3i!t[%j!s>3h!s>%g!ts0f!ts&R!ts%OQ4Rp,4HgfEg01i9S4W!#p/3!tN+!#4+&zrd!s+$i!$CW&!$CH'p,5i!s7&i!s7&!$8t4!#3q,1fQ3?OB!#Sl$jHS4X!tL$!tG}!tB+@S4Y!w1$HQ1AQ3>O1S4ZQ3?Q3=Q3>f0O2S4[!#=9$!#}q4f1O!#i%$A!$9p'g01kUS4\O2S4]Q2oO2S4^O2S4_O2S4`!$]@$i231gpB1123S4a!y&m3!#ck22!#ck$2o!s>3m!s>%l!y&0k!y&&W!y&%YQ4af0p,1gg01liS4bQ!v9$!#>o&3lQ4_!s1-!u>n!#dN23!#dN$3!#dN23!#dN$3!#dN/3!#dN%2!#dN%!tj$!wl%4^!tsn!#dN23!#dN$3!#dN23!#dN$3!#dN/3!#dN%2!#dN%!tj$1\!$;~$mCQ1@!#^9$!z@%c!$To%1m_!s0$O1!$Mb%!#=9$Q4cO3g01o:Q1Zf1Q1aO2S4dQ4bQ1IQ1!zK$!$=+%f1Q1\O3S4feQ4fg020NS4gQ4RQ2_Q1JQ39O1S4h!{3$JQ4AO1S4i!s1$PO1S4jO2S4kO2S4lg0215S4mQ2v!ua$5Q1JQ2_g021ZS4nQ39Q4h!tQ&4hO2S4oQ4QQ4kg022<S4pQ2v!s%&1I!s%%g022bS4qQ1J!s%'Zg023BS4rQ4AQ4i!sv'iO2S4sQ4PQ4j!s:'jO2OBO<S4tfAO4Q4lQ4g!#Bx63CO2O2S4u!#B{:3@p+03?!#B{13<!#B{$S4vO2S4w!$LY$1JQ4uO1S4xQ1ZQ!vI&vO1S4yO2S4zO2S4{Q!vD4Q4nQ4uQ4x!u3'xO2Q4wQ4zQ!v77Q!v21Q!v,,sQ4vQ4y!sm'y!uz%fWO4Q4{!uw;D!uw%|Q3:!u<,|O1S4}!t+$hQ1J!$JF01S4~O2S50O2S51!uF:|Q4}!tW'}O2Q3:Q50!uFK!yE&o!tF0Q4~!sw'!tM$2OBS53O<p!#TR$Q51!uY&!#da%wQ2zO2S54p,5fk!$LT,55g023eS56!ug&!{E$54O1S57!ud%!sV-1S58O2S59!sK$6!sh%:!ul955Q59!u[K54Q57!uH&57O2!tE0Q58!sA'!tL$;OBQ56!tQ'!~''!t_'O<p,4HfkEO4S5<Q5:Q4gQ2eQ35p,6c!s|$g0257S5=O1!v,4>!sQ'5!sP'6NS5?!sP6@Q!$:y%kp,3CRDO2S5A!s:-!$Qo$Q5?!sU%BQ!$JD+ZQ1M!$<++!s%`>!w\%C!$<$2S5DO!$<?61S5EO1O2!u&'!tv2!s5+!u\'F!y[%g00jBS5GQ!s%4g00jaS5H!t&%I!s,%J!t:'K!zt+!u~'L!$Sn25MO2S5NO2S5OO2S5PO2S5Q!#`7%_!zA$!w}&Q5!$tF$5R!xw&S!sJ-!wd&!t5$1S5T!sI&UQ2eQ!w^%!wI%5F!wL'P!$\N$5V!~3/!sf'WO2S5X!|l&YO2S5ZO2S5[O2S5\O2S5]O2S5^g027aS5_Q5>Q5QQ5SQ5]!{u8!u;1Q5R!{8'R!{S65;O<Q5_Q5@Q5PQ5UQ5\!s{:!ul-Q5T!sz'T!sz?AQ5O!s+$[g028JS5`!s4$AQ4bp-0Q5AO2Q1H!s1%Q5AO3eO3!s_$BQ5N!s+$ZQ5`!s/$B!sZ'B!sZ,BQ5B!sZ,FQ5M!s+$Y!sZ$FQ5F!sZ'F!sZ,FQ5F!sZ%!#3P8LQ5X!#3PKKQ5V!v#'V!v#$!xH,Q5W!sA'WO2OB!#6R352O<O6!s$'p,4HresO4S5aQ!x[$90S5b!#>1$5c!~H%Q4jO2S5dQ5bQ1KQ18p+03BO2S5eO1!sI&1JQ5eO1O2Q5b!#6[%f!sA&57O2S5g!sd&!#<^1Gp+03!#rd23C!#<^%5h!t/0h!t/&!#:?25i!tw'!{3$j!t9'!#;@/LO2O2S5k!sx0k!sx,!#8S0l!u3'!|r$m!uq0IO2S5n!sn0n!th3!|t'o!sn'!|}$p!v<$6!sa0!#9Z%qQ5b!#Ba$5r!uD'hO2S5s!tm/!s}'t!s}'TO2S5uQ5b!#C7$5v!sb'iO2S5w!sb$!#3c2x!sc'RO2S5yg029US5zQ1QQ2nO2S5{!$L{&QO2S5|!sU&2n!$M1%kQ2oO2!%&X%5}!s/'~!uK'QO2S60g02:=S61g02:YS62!t,%f1O3pB0000i242HapB0124S63Q60Q6!v6'2oO2S64!t$%pB1!sI$5Q!tr%3EO2S66Q!tg+3E!tg+!ya$!t^%67!s/'8!t&&!tR%3E!tR,!tL'9!tL03FO2S6:!tL1;g02;=S6<fI!$]j$!sR$fI!s0'!s;$S6=!s4'PfK!s9$!t^'!%/+%!u9%1sO2!u6,!s4$!vw&j!sE'S6>!uA,?!sd&!u>/1s!u>3!u;0!se,!u8%!v['fO2S6@!v[-f!v[,g!t@,A!s/'B!v[1f!v[5C!v[1gO2S6D!v[1EQ6<Q1f!vB&F!un'fO2Q!vP-!sH,GO2S6H!vW/S6If2Q4bg02;nS6Jg02<T!z+'!vk$eS6KO1S6LQ6Af5Q6KO1Q6?f9!s0$S6MQ67f<!s=%5}!#6^'g00gHS6Ng02=5S6Og02=ag02>MS6P!#K^$?6S6QQ1IQ5JO2Q!s<$Q!s7&IO2!s1'H!$n|$g02?_O2Q2?Q6O!$$Z$0!s0$g02@KS6R!sz%@iS6SQ1IO1f1Q!s;$Q!s6'3!s6'!sQ&AGS6TQ1If2O2S6Uf3!sP'O4!sR,!sb,!sQ$3O2S6VO4!s$%g02AeS6W!${~%2BCS6Xg02BgS6Y!s;'CRS6Zg02D1S6[Q6[g02DQS6\g02E1S6]Q!sQ&Q6ZQ!sG$Q!sB%US6^!tw%F@S6_!s1&cS6!$0c$!$iA$5O1O1O2S6ag02GFS6!#FO$PQ5DO1S6cO2!vX$GiS6dg02HPS6e!uN$!sk%4O2S6fQ!s\%3JO2S6gO3!uO$I3S6hO7Q24Q6[O1Q6X!tw7Q!u69Q!u1$Q!u+$Q!t/,MO2O3Q6dQ!tu+13!s%]5EO1!s$KS6iO2O4Q!uIe!u@%HO2!u>$a!szm1kO2S6jg02ISS6k!wi&2l!u-4g02J:S6l!t7Vj!u'$!w\11aO2S6mO3S6n!t8'!slAnQ6kg02J^S6o!u6-QO2S6pQ1?O3!sn&O7O8!s$%g02KA!sz,\O2S6qg02Kcf0!#4,&LUS6rQ2^O2Q1HQ6rg02MUf0f2O2Q2^O3dg02NA!vI%f1O3O4S6si254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x2!s4$9i2:4__x!#p|$:Q!#DW'2_!#[H$6cO2Q30f0!|8$!#RR&f1!#:T$6i!s8%3Hf3!#8G&f5!#KR+kQ1Zf4!w4&t!sH%6tQ6>!#:h2!s+2128!s+$9!s+$:f0Q1fp,2lofTp!$/\&Up+02]p+02eO7i2;7__arith!uj$;i2<8__sat106!s8$<i2=!s8'4!s8$=i2>!s8'1!s8$>i2?7!s8$99!s7$?i2@!s7&7!s7$@i2A!s7&8!s7$A!sN'B!sq'0!s8$B!sw'C!s>'2!s8$Ci2D!s8'3!s8$D!t['E!s>'5!s8$E!u,'F6cstr1!sf%Fi2G!s6%!u%%Gi2H!s6%!tF%Hi2I5cstr!u7%Ii2J!s5$!t|%Ji2K!s5$!uD%Ki2L!s5$!vA%Li2M!s5$!tO%Mi2N!s5$!vM%Ni2O!s5$!u,%Oi2P!s5$!tf%Pi2Q!s5$!te%Qi2R!s5$!td%Ri2S4cstr!s4$Si2T5Hres!sC%Ti2U5HfkE!s5%Ui2V3LV!s3%Vi2W4Hbd!s4%Wi2X5Hbd!sP&Xi2Y7heq_us!{_%Y!z6,4d!z+%4d!z+&e!|p%1!$vR$?!%>B%4d!{;$4dO3p+01Yp!$>`$3:p+039!#Jz/?p+03>!#Jz2;!#=+$!%?7%f2!{R&uO2S6v!#{8+fg!~m$N`S6wQ27!t+$!${m$!t\%6vO2O4g02OjS6x!tt31Zf3!t#&y!t~$1IQ!sn+;!t/%0O4i2Z1z!~#$Zf0Q6yf1O6!sN,:!t>%6yO4p+01_!ua'<!sk$!ua0Ap+03@!ua3=!ua-6tO2!uT-i!uT$PFS6z!td'O2g02QR!%1n,!wa$2i!$}7%Q!%1p$4]!%1c-1f!$$B$S6{!%1/$S6|!%122g02S!%;j5!#qT61gO6S6}O3S6~O3p,4HAlo!tD%!tT&p+02W!%45;!v,&Dp!#fj%!%46,p!%2C&@O1S70f1Q6NQ!$It@Q3`!s2+p+03FQ1OO4S71O3O1S72Q1ZQ72!$J9-Q!sB$2O4!t'UGQ1RO4S73!t'%4!t'$4!t'13!t'&3b!xi$@Q2<!t1+Q4<Q1ZQ4<Q4=O2O4!$&l$S75Q3@O4S76O3O3S77O!$^`m3!$sD23!$sD$3!$sD23EO4S78!wb$!#or/C!#or%oO:S79!#9E$f0Q1HQ70Q2A!veUD!wj&:!ve%;!ve$;!ve1:!wj[E!wj&<!t'%=!t'$=!t'1<!t'&!w7'>!%8?$!uEZE!uE&?!t@%@!t@$@!t@1?!uE[F!uE&A!t'%B!t'$B!t'1A!uE2CO3Q6x!uE&70!|`%p-0f0Q61g02U;S7Di2[1ln10112[0002!s%$!s#$i2\1e!zY$\S7Eg02UXS7FQ77f0O6Q7Dg02V4S7GQ79f0O2i2]2H!#92$]i2^1H!sa$^f0O!#AR$^Q2@!tZ$!$}V&2!#SR%2rQ!%A9$S7H!~`+f1O3S7I!wU&!vM$f3f2O3S7J!v\UL!wa&K!v\%L!v\$L!v\1K!wa[M!wa&M!t'%N!t'$N!t'1M!wa0!y}+!uN%4f!wu$O!tIX!uN$P!tI%Q!tI$Q!tI1P!uN[N!uN&R!t'%S!t'$S!t'1R!uN2g02VSS7TQ70!s%&!z3$Q70f0f5f0i2_1p!z+212_12[!z#'U!v3&5f4O3S7V!u-X!v3$W!u-%X!u-$X!u-1W!v3[O!v3&Y!t'%Z!t'$Z!t'1Y!v30!|<$!x]$f!t>:!s~$O1Q1Z!s73R!ts6Q1fQ4]O4S7[!#9S+75Q6}O!vP$\!yv$!wI%!}$%!wI%2@f0f7f1!wD@]!wD&6f5O3S7^!v?X!wD$_!v?%`!v?$`!v?1_!wD[P!wD&a!t'%b!t'$b!t'1a!wD11!wD%2@f6!w>MOO2O4!}\%2@f7!s_7P!s_3P!s_-!#;]$2@f8!sa7Q!sa3Q!sa-g02W0S7c!y>:R!sb3R!sb+Q2@!y~&9!y~=T!sf3T!y~,!yQ%S7dQ!#7/-;!#?loW!#?T2UO4S7ep+03!$IJ23!$IJ$3S!#?l/R!#?l$3>O:i2`4Hr''pB112`i2a5Hpo_r!s5$a!#RM&012_!v5&8!v5=S!v53S!v53f0Q7dQ7c!#7]'!sm7U!sm3U!sm1!#;F0!%SC%!soM!xU$S7fO!#Uf%!%TH&Q7fO3!#<3%Q7I!wun!%%d23VO4S7!x8&!w}%T!we0S!we&?O:!w]%!wT'012[!urI!za9!ur&h!ur5h!ur,!#J^'!wh<V!t'3V!xW3!#KK/!#KC<p+03Y!ss3Y!ss1S7i!|Kp!$KO23!$KO$3!%-j23WO4S7j!uU%!wd/U!wd&AO:S7k!#I9I!sw%!u`2W!u`3l!#GbC!u#%!sn2X!sn3m!#F3/EQ7FQ7i!#EH%Q7GQ7kf0O!#Xe$]!#E897HQ!#Dh'!#D\:p+03_!t[3_!xz4!sk&O!sk=`!sk3`!sk4!#AE+UQ!#@_:p+03a!sq3a!sq1!#?0/!#3U$!#=|']Q!#=C:p+03b!t$3b!t$+S7n!t'%!#;o-7n!#;C@c!sv3c!sv+!#;CBd!sa3d!sa-Q!#;>;e!s]3e!v:,!#;>,!yZ%o!~gFg!sw3g!w~3S7p!#4_4f2!#4/2f2!#4-+!~Im!%2I23gO4S7qp+03!%2L23!%2L$3!%2L/3!%2L%3PO:i2b5Hpi!#;`%b!#7>'!#;f4!y|%Q7o!#;/%7\!yv$!vkDh!vk3h!yv-r!#6W'!#8LFi!sq3i!sq-s!#8L4s!wDw!$Sd23hO4S7t!w_%!wL%f!w40e!w4&Q!#;=%!w'+012[Q!y_7Q7r!uC5r!uC+p+03=!%lV5!#^t%i!tc%2!%lW$e!#a?,q!#m[$!v_-jO!#<,$!#aB,!sD1!#mF$012!#;1=j!w]3j!|=-6!xM+!tU>k!sW&!tU9k!tU076O3Q2bQ76O1S7u!xJp!$YH23!$YH$3jQ!xO%!$Y8/3!$Y8%3R!$rm'!uV;l!w,@l!w,Il!w,3l!w,Sn!w,@n!w,5!v}$!s{Bo!s{@o!s{7!wxn!$W~23!$W~$3n!s>3l!s>%k!x00j!x0&V!x0C41!u\?41!u\7g031aS7v!s~@2!y0&S7w!t%92!t%/S7x!y6<!sq%!t&4!y6,S7yO3Q2@!$kt$f!#Kq<43!sp33!sp3z!sp%!uG64!{Q?44!uD/f1!&<g&i2c1xpB112cS7{O2g032:S7|!vY@3!t8@3!wY1z!uqJ4!uq34!|s5!t\85!t\@5!un9!ui%f0O3i2d5lemm!#L|$dg032kS7}Q2@Q7xQ7yO3f5O2Q7{f0Q7[g03Vm!u\$!s3%3MS7~!#9%$!th$7w!#9B,[O3S80!tc&h!s<01!z#5Q!$[n'g!$[n$82eQ82Q!$[i$4lQ4tfw!$YS>49O2S83O2S84!$YV:46!v3%!#u?0!tQ$!s_$5O2S8!$TW&JQ84O1S87Q!$YV'85O1S88O2S8!t<$!$TH984Q8!$Ss&87O2Q86Q89!$YVS85Q8!$TG&88!$YV$p!%Xp$Q8:!u};:O2S8;O2S8<!$Y\-8<O1S8=Q50O2S8>!u/:<Q8=!t@'=!$Y?'!$XG%3AO4Q8>Q!$UK$5aQ5^Q5cQ!$Hh04!v<$?!$E:-8?!$Eu$fQ!$HU94!s'$<!w]39O1O3S8@O2S8A!sw0A!sw%iQ!$H;84BO2O2S8B!s[0BO1S8CO2Q5lQ!$Gy04?O2S8D!sT0D!t1%oQ!$G\,5qQ5rQ5sQ5tQ5uQ5vQ5wQ5xQ5yQ5{Q5~Q63Q65Q66Q68Q69Q6;Q6!wx$@!$C:,!s6$!$?`0p!%mR$!$C546@Q6BQ6CQ6EQ6FQ6Ig0353S8E!$@:'8Fg01A_S8G!|L%Q3MQ1kO3O1S8H!s9&1!$m8$MQ3Mg035TS8I!sf'O2Q6G!%6N$1000S8Jg0361S8K!sH%Q4bQ6!s:$XO!$C-'MO2eS8LO3S8MQ2eQ6HQ2fQ6G!sx&S8NQ7Fg037>S8O!tx,PeS8QQ8PQ8Ep!%j8$MO2Q!tt'p+01H!tv+Q8!s7&!ts&!vB%!s5%S8R!u$,Q8K!s@'Q8L!#?q%!vu$8R!u$%8R!sk'7FQ8Op+0!vD$O2S8SeQ8Sf!$E6$0f9f0f1O2i2e1!#5d$eS8TQ60Q6DpB1!s5$Uf:!$CV$8VQ6Af3!s`&?!s`%!s['W!s[$:!s['Xf@!s[&YQ67f6!s[&D!s[1Z!s[$4!s['[fE!s[&\!$D^-Q1I!$Cb&!$C`&!$C6-!$B^%4O2f2!$C-,1Q6VO4Q!$Ba%!$<l9g038RS8]!$@O^!#:v$!&OR%2S8^O3S8_Q6dQ!$Bn+!sA&`!$;D%S8a!t+G8`!si'5!$AU'f!$</'S8b!$?B'8bO8Q6qQ6spB212!$4I$!$4^$7!w3$8!s+$9!s+$:i2f4__x!$$}$f!w-1!#<[%!wn%S8cf!{C$d!s<&2f3O2S8ef0!ys$!sT+1!sM%f!sE%g!s<&3!w[$1!~@0!$:S1!s+$ff0Q4\!}i$O!#;k,_O1f\O!uB%;!s+$=!s+$Di2g2z!$:a$g!s+$C!s+$>!s8-?!s+$!$9n$g!#?%6!#fF&!$M$$!$/T%!sD/O2O2ei2h2H!tP%hi2i2H!$84$ii2j2H!$81$ji2k2H!#^G$ki2l2H!$8'$l!s+$]!s+$@!t\-!th%B!u$-!u4%!$;$%!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$^i2m6Hpose!$8y$m!#Hl;!vX<!#Hl%Q!#HY%!%BR:47!%FO+S8h!#;_/3!#@,$!$6W1o!#;_$iO3!sy'<f0!s^04!sc$O2S8j!#<B00!sa%k!sa,!t\$8!&@H&2!#DS2S8lO2Q!#G9%!u9<8!u9,Q!t'/!tf35!tk$!#>#21!%Dr&!t`/;!t`;f0!s@&dQ7}Q2<Q8hQ8i!$<~$TO2Q8lf0!#wK-Q1eQ4\O4S8mg04a@S8n!s\$!v85Q8mg03:3S8o!u4%Q8mQ8jO3S8p!s7+!vn6g039YS8qQ1HQ2<!#xo143Q1OO4Q8mO3!s|,6N!sP64Q1RO4S8rQ3@!v/$!sy+8r!sf23@O3Q8o!sE'm!t,3}O3Q4b!s4%!$:#$O3Q8peO3O5O2i2n5Hlive!{A$n!w<&!#K]&Q1fQ3BO4S8s!xR/6O2!#d<$7!xB%@!#~%/8jO4S8t!s:/!vH54S8u!#sx$!t@%7[!x;+[Q8nQ2@Q8tQ8uQ7[Q!wJ&@!s2$t!uS&!s4%uO3g04a^S8v!{S,Q7[Q7~O4O3O5!th1kO4g04c?!t{/!tj55O6!t1,!#]x28kO3O3S8weQ8wg03:M!%@6&AF!#VK&!#V=M4!%,=24!%,=$4!%,=24!%,=$4!%,=&!t{$!#V;$48p+047!w`$Q1HQ1UQ1VQ1WQ!&d-&Q1ZfhQ1aO2O2!&c4+p+03lp+03k!#W/$1gQ1jQ1!s9$!#`P$p+03gp+03fp+03ep+0!#WS$cQ1nQ1rQ1uQ1yQ1zQ1|Q20Q21Q22Q23p+03bp+03ap+03`p+03_OOp+03nQ1Yp+03mQ25p+03oQ26Q!&^C&Q1Ug03;bS8xQ1BQ1BQ8x!&i$%!s/~!s/=!%fC%Uf?!vm%p,2ra!%/8%x!vg/!&eD$p!&`7'Q1l!&a@&f6f5f4p!&`HUf3f2f1f0!vW$4>g03<<S8y!&`_$1p+04=Q25f>!v`-3Q2e!$I'$f>!$H'$x!%8&$!&XJ$>Q1fQ2BQ2F!#:8,DO1Q2HQ2JQ2LQ2PQ1O!#?U0EO1!sT3!&\;>Q2TQ!&[W1Q2XQ2ZQ2[Q!&Z/1!tf-xQ2]Q1k!s%%!t>21O!#MA$3n!yP$O8!sb$g03=JS8z!#Y>1!#LP&!&MT03!$}7'S8{O2S8|O4Q2AO3S8}p+04?f>!v[$g03>VS8~!$KO$!s=&6z!ts$O2S90O!%VN'O2i2o3t6'pB012oO2i2p3t5!s5%pO2i2q3t4!s5%qO2i2r3t3!s5%rO2i2s3a7!s5%sO2i2t3a!sq&tO2i2u3a!sq&uO2i2v3a!sq&vO2i2w3a!sq&wO2i2x3a2!s5%xO2i2y3a1!s5%yO2i2z3t!sD&zO2i2{3t!sD&{O2i2|3t0!s5%|O2i2}2m!s4%}O2i2~3ms!s5%~p+03\p+03Zp+03WQ1U!#3o;i!#3o7mp!#3t'!#3o/jp!#3t?!#3oDcp!#3t0!#3o$o!#3o%n!#3o$40!|5,f0!#}Z$!u38j!u38!z8%p+03l!u30!#67$p!u8;!u3E!#6L$p!u8+!~K%0!u3&o!u3&1!u3,!#5z$?bQ27Q1UQ!#6$~!#6$i{!#6$~!#6$5AQ!#5{/@!#5{D{!#5{CG!#5{AH!#5{/G!#5{~!#5{5G!#5{,4!uk$0!#5{%Q8zQ!#58$B!#58%Q!#53'!s8%!#5%0!#4z&!#4s&!#4l&!#4e&!#4^&!#4W&!#4P&!#4I&!#4B&!#4;&!#44&!#4,&!#3~&!#3w&!#3q&!#3j$S91f0O3i302mspB0130g04c[!#B>+!wb$F!wQ3!w2f!vu,!#@?'p+03;g03B=p+03!vQ$:fj!yH$!&s,$!wH-7!xn06O1p,2ni!&mk+p+04;!zS$p!&wtb!#4D8p!#4;Dp!#3u5!yB$p+03o!yQ'3VQ7cQ1IQ2|!s+$_!$l/%!&]t+!wr$ZS92p+02c!&g|'!#h=$p+03DO6f3p+03Xff!#l9+j!#l9$93eS94Q93!#l</zO4S95!#l?=<O2S96O2S97!#l?;9p!#Q4$!#IF05!#l?%98O2S99!#i{'97O1S9:!#l?+98O1S9;O2S9!t<$=!#j6897Q9:!#j6%9:O2Q99Q9<!#l?S98Q9;!sm';!#l?+QO4S9>Q9=!v$;=O2O2S9?!#l?-9?O1S9@!#l?$9A!u/:?Q9@!t@'@!#l?3DO4S9BQ9A!#lBA!v?$CO1S9DQ!#jA'9CO1O2S9E!#lH>@p!#j}$!wf1!%KW&9FO1S9G!sz-F!sz%H!#lK=E!v'%IO1S9J!sa-I!sa%K!#lN5BO2S9LO1S9M!sW-L!sW%N!#lTjC!#g}$9OQ!#lW'C!#lW4E!#lW5S9P!#lZ4Q!%+z$6!#g-$9QQ67Q6M!#g4+!#g-9Uf1!#fy+S9R!#fuA!#eSAfQ6dQ!%%D$8^Q!%%-$!#f6$9S!#eI'9S!#eIH!u/'_f0Q30f1!$xq%S9TQ2_f1Q30f2!s:&!#dS4f0p+01K!#72$+03OO!#bS$!#d=-!#au$!#b5$!#bG~!#bGj+02kp+033f!$P'$p+03SQ!#6%$!#5q$!~u%!}Z;9DQ!}5+9GQ!|E+9JQ!{n+9MQ!{Ig9OQ!zc=Q!z\2!zY4T!&|?$2S9U!zND!%'9Yk!#m#+S9V!{=EkQ!%&v%pQ12Q3eO1!%&p,S9W!{D,W!{DC!ui$!$;S%f0O2S9XQ2ff0Q3gO!%bQ%!sB%!ux$YQ2ff1!sB&!{N/f0Q1Op!$y'%B!{A~!{A~!{A-3?fep$1Gf1f0O6!vH$^!#Cg$Q1GQ!'C1%p+049Q1!#gk$p!#j'$!#LR~!#LRmy!#LR~!#LR5?!#LR0>!#LRDy!#LRCE!#LRAF!#Fb/E!#LR~!#LR5E!#[O-op+03n!#LR3@!#LR3@!#LR~!#LRWf0O5g03EGS9ZQ!'P2'!s0-2e!{v'f0Q1;Q61!%Ez$Q1U!#]7$EaS9[!&f75!&&B]f1O9!&fp&Q3^!#Ko'p!#K6,!#K~a!&&s-!%+{$2AQ2AQ3^Q!'0]H!%tz$Q2M!#jo$f0O3O2O6i311rpB0131S9\g03G4S9]p,1g!'/y$9!#kJG!%ol247O4S9_p+04!%oo246O4S9`p+04!%or&S9ap+044f0ORg03HIS9b!vv&Q1\!#P@%2mEg03I[S9cf0O1O6!y$+2O5!#3c%2x!&0d&f0O2Q2z!$-C'!'5],!$#J%!#Mn%!#N>&!sW%|!sW%1HQ19!'7'&!s@%~!s@%!#Jp2!#:A$dO2!#Jm$!'5T59dQ3@!wjY!w@G8Q!vj%7!w,35!#ol%!$Fk'O2O6O6!~$/i323Σ'!xl$2p+04:g03JY!#QF+p!#O|'!#9>~!#9>mz!#9>~!#9>5@!#9>0?!#9>Dz!#9>CF!#9>AG!#9>/F!#9>~!#9>5F!#^j-!#XI$!#9>3A!#9>3A!#^j~!#^jYe!x5$7!#9#,!{Z,Q9ef1O5Q3]!{d$g03KjS9ff!$,]&!sZ1;!s_$Q91f2!sZ+9Q9ff2O1!sS4<!#:34Q!#:-rp+04=!#:1~!#:1?9\Q!#9+H:!#4b28!#4b$9Q!#91$6!#}@,5f0ORQ!#8f%!uV$!#8i/Q!#8d33!#8d5!wF$!#8g:!sC&!#8j5!s]+!#8m6!sC+!#8p+97!#8\<6!#8\\9a!#7k6f0!yt/!$I4$!#7T~!#7Tm}!#7T~!#7T5C!#7T0B!#7TD}!#7TCI!#7TAJ!#7T/I!#7T~!#7T5I!#7T-!$:_%!#7T2D!#7T3D!#Il~!#IlX4!#6W'<Q9ff5O1O2g04dm!s9$p!#7''p!#@@'p!$/`+7g03NB!#d}2!s\%!#d}28O1O3!}WQ!#57<!&sF24:O4S9!sA$;!sA39!#5>$8O9!~B$3g03NmS9h!~</@!#92~!#92,A!#92~!#92h>!v^3<!v^%!&wq24;O4S9i!wC%!#9E+9!#9E2A!#9E@S9jf7!#9H9@!#9H%S9k!#9K7@O2O2S9l!#9N7@!#9N%S9m!#9Q7@!#9Q%S9nQ!#KF5!sI&S9o!#KI%S9p!#9n7o!#KL~4=Q!w%%<Q!{D%9O9S9q!#K?/S9rO2S9sO2S9tO2S9uO2S9vO2g03OH!{I=!#:f~!#:fhp+01A!#:i~!#:i5F!#:i0E!#:iC!ts%!#:lBL!#:lAM!#:l/L!#:l~!#:l5L!#:l-!$ge%!#:l2G!#:l3G!#:l~!#:lQS9w!#3V&xQ9jf7g03PX!{c,p+04?Q9xf7f2O6Q1UQ9w!{h~!{hY@!{h8B!{h~!{h7G!{h1F!{hHB!{hDM!{hBN!{h0M!{h~!{h7M!{h/!$K6$!{h4H!{h4H!{h~!{hQQ!#@?yC!#@?~!#@?h!'6e24!'6e$4?!s>3=!s>%<!#@<,;f2!#@<0C!#@<32!#@<$f0!#3/~!#3/QB!#3/7D!#3/~!#3/5I!#3/0H!#3/GD!#3/CO!#3/AP!#3//O!#3/~!#3/5O!#3/-!$7?%!#3/2J!#3/3J!#3/~!#3/I!z{~!z{PC!z{8E!z{~!z{7J!z{1IQ25f?!z{9?!z{+E!y;/?!z{7P!z{BQ!z{0P!z{w?!z{=P!z{/!#U%$!z{4Kf?!z{2!s8%!$V'$?!{$/!{&~!{&8!#;'zG!#;'~!#;'hD!#:k2B!#:_$!'pt24!'pt$4@!#;',?f6!#;'0G!#;'36!#;'+!~}~!~}HE!~}8G!~}~!~}7L!~}1KQ25fA!~}9A!~}+G!}=/A!~}7R!~}BS!~}0R!~}wA!~}=R!~}/!#`T%!~}3MfA!~}2!s8%!~}%A!~}~!~}>!zq~!zqGF!zq8H!zq0>!zq~!zq%M!zq1LQ25fB!zq9B!zq+!y10B!zq7S!zqBT!zq0S!zqwB!zq=S!zq/!%;h%!zq3NfB!zq2!s8%!zq%B!zq~!zq<!#:hzK!#:h~!#:hh!&4=24!&4=$4!&4=24!+$[$4D!#:h,Cf:!#:h0K!#:h3:!#:h~!#:h>!~l+H!~l8J!~l0@!~l~!~l%O!~l1NQ25fD!~l9D!~l+J!}+/D!~l7U!~lBV!~l0U!~lwD!~l=U!~l/?p+04>!~l4PfD!~l2!s8%!~l%D!~l~!~l6!z`~!z`>I!z`8K!z`0Af=!z`~!w=$!z`1OQ25fE!z`9E!z`+K!xx/E!z`7V!z`BW!z`0V!z`wE!z`=V!z`/!$an%!z`3QfE!z`2!s8%!z`%E!z`~!z`4!#:FzO!#:F~!#:Fh!+:124!+:1$4!+:124!+:1$4H!#:F,Gf>!#:F0O!#:F3>!#:F~!#:F5!~[+K!~[8M!~[0Cf?!~[~p+04R!~[1QQ25fG!~[9G!~[+M!|s/G!~[7X!~[BY!~[0X!~[wG!~[=X!~[/Bp+04A!~[4SfG!~[2!s8%!~[%G!~[~!~[-!zO~!zO5L!zO8N!zO0Df@f<!zO~04S!zO1RQ25fH!zO9H!zO+N!xg/H!zO7Y!zOBZ!zO0Y!zOwH!zO=Y!zO/C!zT$!zO4TfH!zO2!s8%!zO%H!zO~!zO+!#9|zS!#9|~!#9|h!+C@24!+C@$4O!s>3M!s>%L!#9|,KfB!#9|0S!#9|3B!#9|~!#9|+!~J+N!~J8P!~J0FfBf>p!~J~4U!~J1TQ25fJ!~J9J!~J+P!|b/J!~J7[!~JB\!~J0[!~JwJ!~J=[!~J/Ep+04D!~J4VfJ!~J2!s8%!~J%J!~J~x!#9k~!z>,O!z>8Q!z>0GfCf?!z>1;!z>qV!z>1UQ25fK!z>9!$~I'1Q!xV/K!z>7\!z>B]!z>0\!z>wK!z>=\!z>/F!zC$!z>4WfK!z>2!s8%!z>%K!z>~x!#9ZzW!#9Z~!#9Zh!+T&24!+T&$4S!s>3Q!s>%P!#9Z,OfF!#9Z0W!#9Z3F!#9Z~!~9,Q!~98S!~90IfEfAp!~90=!~9qX!~91WQ25fM!~99M!~9+S!|Q/M!~97^!~9B_!~90^!~9wM!~9=^!~9/Hp+04G!~94YfM!~92!s8%!~9%M!~9y!z,~R!z,8T!z,0JfFfB!z,1>f:!z,oY!z,1XQ25fN!z,9N!z,+T!xE/N!z,7_!z,B`!z,0_!z,wN!z,=_!z,/I!z2$!z,4ZfN!z,2!s8%!z,%N!z,w!#98z[!#98~!#98h!&ad24!+dJ$4!&fs24U!s>%T!#98,SfJ!#980[!#983J!#98v!~$+T!~$8V!~$0LfHfDp!~$0@f<!~$o[!~$1ZQ25fP!~$9P!~$+V!|@/P!~$7a!~$Bb!~$0a!~$wP!~$=a!~$/Kp+04J!~$4\fP!~$2!s8%!~$%P!~$q!ytuU!yt8W!yt0MfIfE!yt1Af=f9!ytm\!yt1[Q25fQ!yt9Q!yt+W!x4/Q!yt7b!ytBc!yt0b!ytwQ!yt=b!yt/L!yy$!yt4]fQ!yt2!s8%!yt%Q!yto!#8nz_!#8n~!#8nh!+tE24!+tE$4!+<#24!+<#$4X!#8n,WfN!#8n0_!#8n3N!#8nm!}o+W!}o8Y!}o0OfKfGp!}o0Cf?f;!}om^!}o1]Q25fS!}o9S!}o+Y!|//S!}o7d!}oBe!}o0d!}owS!}o=d!}o/Np+04M!}o4_fS!}o2!s8%!}o%S!}oi!yclX!yc8Z!yc0PfLfH!yc1D!#?L%!ycj_!yc1^Q25fT!yc9T!yc+Z!w{/T!yc7e!ycBf!yc0e!ycwT!yc=e!yc/!u}$N!yc4`fT!yc2!s8%!yc%T!ycg!#8Lzc!#8L~!#8Lh!,'v24!,'v$4!+KX24!+KX$4\!#8L,[fR!#8L0c!#8L3R!#8Ld!}^+Z!}^8\!}^0RfNfJp!}^0FfBf>f:!}^ka!}^1`Q25fV!}^9V!}^+\!{v/V!}^7g!}^Bh!}^0g!}^wV!}^=g!}^/Qp+04P!}^4bfV!}^2!s8%!}^%V!}^a!yRc[!yR8]!yR0SfO!,p}$!yR,G!#>q'!yRhb!yR1aQ25fW!yR9W!yR+]!wj/W!yR7h!yRBi!yR0h!yRwW!yR=h!yR/R!yW$!yR4cfW!yR2!s8%!yR%W!yR_!#8&zg!#8&~!#8&h!,;,24!,;,$4!+Zg24!+Zg$4`!#8&,_fV!#8&0g!#8&3V!#8&[!}M+]!}M8_!}M0UfQfMp!}M0IfE!#T3%!}Mhd!}M1cQ25fY!}M9Y!}M+_!{e/Y!}M7j!}MBk!}M0j!}MwY!}M=j!}M/!$0@%!}M3efY!}M2!s8%!}M%Y!}MY!yAZ^!yA8`!yA0VfRfN!yA1J!#>>,!yAfe!yA1dQ25fZ!yA9Z!yA+`!wY/Z!yA7k!yABl!yA0k!yAwZ!yA=k!yA/U!yF$!yA4ffZ!yA2!s8%!yA%Z!yAW!#7`zk!#7`~!#7`h!'>L24!'>L$4!+iT24!+iT$4d!#7`,cfZ!#7`0k!#7`3Z!#7`R!}<+`!}<8b!}<0XfTfPp!}<0LfH!#S6'!}<fg!}<1fQ25f\!}<9\!}<+b!{T/\!}<7m!}<Bn!}<0m!}<w\!}<=m!}</Wp+04V!}<4hf\!}<2!s8%!}<%\!}<Q!y0Qa!y08c!y00YfUfQ!y01M!#=c-!y0eh!y01gQ25f]!y09]!y0+c!wH/]!y07n!y0Bo!y00n!y0w]!y0=n!y0/X!y5$!y04if]!y02!s8%!y0%]!y0O!#7>zo!#7>~!#7>h!,X=24!,X=$4!'EU24!'EU$4h!#7>,gf^!#7>0o!#7>3^!#7>I!}'+c!}'8e!}'0[fWfSp!}'0OfK!#R9+p!}'dj!}'1iQ25f_!}'9_!}'+e!{C/_!}'650!}'A51!}'/!sT%!}'s_!}'<!t>$!}'+Zp+04Y!}'4kf_!}'2!s8%!}'%_!}'I!xwHd!xw8f!xw0\fXfT!xw1P!#=0-!xwX4!xw/k!xw1jQ25f`!xw9`!xw+f!w7/`!xw71!xwB2!xw01!xww`!xw=1!xw/[!x|$!xw4lf`!xw2!s8%!xw%`!xwG!#6ty53!#6t~!#6tg5!,%Q24!,%Q$4!'PQ24!'PQ$4l!#6t,kfb!#6t/53!#6t3b!#6t@!|r+f!|r8h!|r0^fZfVp!|r0RfN!#Q<+!v`Wf6!|r/m!|r1lQ25fb!|r9b!|r+h!{2/b!|r73!|rB4!|r03!|rwb!|r=3!|r/]p+04\!|r4nfb!|r2!s8%!|r%b!|rA!xf?g!xf8i!xf0_f[fW!xf1S!#<U-!xfX7f3!xf,n!xf1mQ25fc!xf9c!xf+i!v~/c!xf74!xfB5!xf04!xfwc!xf=4!xf/^!xk$!xf4ofc!xf2!s8%!xf%c!xf?!#6Rz7!#6R~!#6Rh!'0625!'06$53!s>31!s>%0!#6R,off!#6R07!#6R3f!#6R7!|a+i!|a8k!|a0af]fYp!|a0UfQ!#P?+!vWWf9f5!|a+50!|a1oQ25fe!|a9e!|a+k!zy/e!|a76!|aB!&pE/!sT%!|ase!|a=6!|a/`p+04_!|a351fe!|a1!s8&!|a%e!|a9!xU6j!xU8l!xU0bf^fZ!xU1V!#;z-!xUX:f6f2!xU'1!xU050Q25ff!xU9f!xU+l!vm/f!xU77!xUB8!xU07!xUwf!xU=7!xU/a!xZ$!xU42ff!xU2!s8%!xU%f!xU7!#60z;!#60~!#60h!&Rq25!,Cb$5!&O&25!&O&$54!#60+53fj!#600;!#603j!#60-!|P+l!|P8n!|P0df`f\p!|P0XfT!#OB+!vNW!#f$$!|P'3!|P12Q25fh!|P9h!|P+n!zh/h!|P79!|PB:!|P09!|Pwh!|P=9!|P/!#|,%!|P34fh!|P2!s8%!|P%h!|P1!xD,m!xD8o!xD0efaf]!xD1Y!#;G-!xDX!#{y$1!xD%4!xD13Q25fi!xD9i!xD+o!v\/i!xD7:!xDB;!xD0:!xDwi!xD=:!xD/d!xI$!xD45fi!xD2!s8%!xD%i!xB3!#5fv?!#5f~!#5fh!&A]25!-5}$5!&AZ25!&AZ$58!#5f,7fn!#5f0?!#5f3n!#5f+!|B$o!|B721!|B0gfcf_p!|B0[fW!#NH+!vHW!$7f%3!|B%6!|B15Q25fk!|B07c!'AY'!tz22!tz0hfdf`!tz1\!#7^-!tzX!#v`%!tz%7!tz16Q25fl!tz,!&E`%!~?%m!~?'23O4S9y!|Z,m!~B7>!~BB?!~B0>!~Bwm!~B=>!~B/hp+04g!~B49fm!~B2!s8%!~B%m!~@,S9z!~E}CO9S9{!~H~!~Hh!&/k25!&/k$5!&/k25!&/k$5!&/k&S9|p+05;f1!~K1!&/n41!~K%!+?e+30!zZ,l!zZ+2!xo/l!zW7=!zWB>!zW0=!zWwl!zW==!zW/gp+04f!zW48fl!zW2!s8%!zW%l!#9s3yQ9!%T8=!ys~!ysG!xo&!#5e74!#5e/jfffbp!#5e/^fZ!#Oq+!tlW!$7_&!#5e$9!#5e08Q25fn!#5e+S9}!zdBQ9}!#:2'!zX%o!zX+5!xp/p!zX7A!zXBB!zX0A!zXwp!zX=A!zX/!s'$j!zX4<fp!zX2!s8%!zX%p!zV1!t@%q!v$7B!v$BC!v$0B!v$wq!v$=B!v$/l!v,$!v$4=fq!v$2!s8%!v$%q!#DK~p+05!&,i~!&,ih5!&,i25!&,i$5!&,i25!&,i$5!&,i,5!&TZ728!#35/nfjffp!#35/b!#37-!umW!#qZ&!#35$=!#350<Q25fr!#35-~!#350!&/^3Q9~!#35'!z4%s!{t7!'gpA5!'gp/5!'gpwt!{t=!'3G-4op+04!'3G35@ft!{t2!s8%!{t%t!~t5u!t>=!&zG-50!tC$!t>4Afu!t>2!s8%!t>%u!}2~+05!%|3~!%|3h5!%|325!%|3$5!%|325!%|3$5!%|3,5!&Av72<!}20rfnfjp!}20f!}4/!umW!#fl&!}2%!'bk05@Q25fv!}2-:!&g,05!%~$3Q:0!}22w!z2=H!z2/2p+051!z24Dfx!z22!s8%!z2%x!z2,!sX+Efy!sX2!s8%!sX%y!zb~5!%pO~!%pOh5!%pO25!%pO$5!%pO25!%pO$5!%pO,5G!zb8@!zb0vfrfnp!zb0j!zd/!umW!#nR&!zb%E!zb1DQ25fz!zb/!#Lc1!%rD3Q:1!zb+!yL+Gf{!yL2Hf|!yL+|!y|+!sD'If}!sD+}!yh}!%d;~!%d;h5!%d;25!%d;$5!%d;25!%d;$5!%d;,5!%uM72!&XA0zfvfrp!yh0n!yj/!umW!#LK&!yh%!&XA05HQ25f~!yh/!&\=05!%f03Q:!&\>+!y8+Kp+01@!y;'p!&o\$g03Qh!s5&!&=F$Q1Zp+02G!,K{$:3!s3$fA!'hX'!sC&\O3S:4eQ:4!'hX-p+02W!+Uq>5XO2O2S:5!'hU:5Up+05!-ON25!-ON%S:6O2S:7O!'f9&:5O1S:8!'hU+:6O1S:9O2S::O2S:;!'fL8:5Q:!+U#&:8O2Q:7Q::!'hUS:6Q:9!sm'9!'hU'2mO4Q:;!uz;Y!uz%!+Uk/:<O1S:!+Uk%:!+Uk9:<Q:!+Uk&:!+Uk34`O4Q:!+UkA5WO2S:!+Uk/:!+UkB5\p+05[!wZ3XO1O3S:@O2S:!+Uk/:!+UkA5a!uw%!+Uk/:B!s[%!'h@25^O2S:C!sQ0C!+Uhm2_!+Uh02_!'h732a!+UhG!'`O8!'`R5!'gpD!'g8,!'`SWf!,df+8^Q6mO3S:D!,d[G:DQ6dQ8^!,d@,!'h^M9TQ2e!'hP$6u!vs%6uf2!vZ0!'hU02g!#Y1&4k!'hU~!'hU~!'hU+!'D~$6w!#6P0:3O4!s;-Q!#6S%O4!#=>$!s@+C!#7#-H!#7#%E!sb/CQ:E!sC$!#El$!#=xvX!#=x~!#=xh!-_m25!-_m$5!%hq25!%hq$5Q!#=x,P!#=x7I!#=x-p+01@f{fwp!#={/sfofk!#s`$f[!upW!#t/&!#={$N!#={0M!+3r$1!&Gd,S:!%jT05X!#=~4F!#bg0p+01E!y\/J!+6N$!yY-F!s@&K!s@$!s0$O4g03S8Q8}!+o|32!,cm'!vJ$!sb&L!+7L%!,0-$!,#i2!#9/,Xp!#9h$!#9/0!-c$$3O3S:G!wm$p+01GQ1Ig03TKS:H!tUJM!tU&S:I!tXDY!{B%!tX2U!#:a$J!,Ba$!#Gy%!/f1%!tD$f1O2S:K!'m~$!tP5N!tP+L!v-&1Q:H!tW@Z!t\$!tW3V!tW%MO3f1O2Q:HQ8}f!'IU$!t^1!,+C$f3!t[6P!t[+N!t[K]p+05\!t[3!/rA$3f4O2g03UY!si@^!sn$!si3Z!uF%OO3f5Q1fQ4]!'yk$ZO6!uG+Q1f!,sw$ff5Q4!$g`$1Q9h!sG06!sG%6Q8|!sG&61!#Eb/S!#Eb%PeS:QQ:P!#Ee2cO4S:R!#Eh=d!vR%S!#Eh;ap+05`!uX3]!#Eh&TO2S:U!#CO+SO1S:V!#Eh,TO1S:WO2S:XO2S:Y!#Cb9SQ:!-<{&:VO2S:ZQ:UQ:X!#EkTTQ:!-=R&:W!#Ek'39O4S:[Q:Y!v$;eO2S:\O2S:]!#Eq/]O1S:^!#Eq%_!u5:]Q:^!tC'^!#Eq3lO4S:`Q:_!#EtAcO2S:aO1S:b!#Cv,aO!}=$c!#Ez>hp+05g!wl3d!wl'dO1S:e!sz-d!sz%f!#E}=mO2S:gO2S:hO1S:i!sd-!s7$jO2S:k!#F15!s?$lO1S:m!sZ-l!t@%n!#F7j!-8x%:o!#F:+k!#F:4m!+/K6:p!#F=58FQ8JQ8MQ8NQ!+r},32!+r}333!+r}133!+r}/!s5&S:q!+r}2!s@$!+r}1:qO2S:rQ2fQ:q!+s$234!sq&seQ:s!+s$$8TQ8UQ!+rW,8WQ8XQ!+r3,8ZQ8[Q!+qg-!#HRSg03XNS:t!+&8lf!#H$/S:u!sVA8^Q6k!-3Y3BO2S:v!+&>-:wO6!#JL'!t~Q!tQX8{O2S:xO3S:y!tT-zO6!+4%PeQ2_!+r/%:{!#<O%Zf0!uY$!xq%!->:%!#Jq&f2O2S:|Q2ff2!--G$8{!sQ2!#K'6fbQ1ff\!#J{5!#JK$!+qcH!#:2-!+|o$fX!#:2'!+f;$i!s+$j!s+$k!s+$!+p|-^!s+$!#L2~!#L2iQ7FO4!#?h%6O2ei332HnpB2133i343HxqpB0134i352_H!s2$!$XZ$2n2001!,r=$12!s/&!sR'62!s^&6g03Y2Q8}Q:GO2ef:O6Q8zQ!#D9-!,<I$gp,1cp+05!#]{$p+01HQ:JQ:I!#KM&lop+03Bf0f7f6O<!/I~2!s_$!sZ5O7!#LO&!t/0!t40IQ2AO7O2!sy4Up+01IQ:MQ:L!sy?U!s'+T!sX&L!sy$!#Nuz^!#Nu~!#Nuh!%l625!%l6$5!,\f25!,\f$5W!#Nu,V!#Nu7O!#Nu2Fp+01Bf}p!#Nx/yfufqfmfifefa!usWf]!$MI$!#Nx$T!#Nx0S!#Nx%!&IR,S:!$2a1^!#Nx4!$2a'!yv1Wp+01KQ:@Q:N!yv?X!s'+!sX$L!#J$/Q!#J$%!z0$p+03d!s]'Yp+01MQ:Op,2sp!s[0R!#Vo%~O2S;0!|q-!xd+Q3@f1!#>P$!+Q[$:~Q!+Ds&1\!$Zx%ZS;!#Ho0R!#Ho$;2eQ;2!#Hl2b!#gS?cO2S;3O2S;!,>F;5`p+05_!#C~2\!#C~%;5O2S;!,>F+;4O1S;!,>F,;5O1S;8O2S;9O2S;!,>F9;4Q;!,>F&;7O2Q;6Q;!,>FT;5Q;!#hE&;!,>F+38O4Q;!,>F&:S!#HL':V!#HD$;;!#JS>:Z!#H<1kO4Q;;!#H9AbO2S;<!#e--;<O1S;=!#g2@!~%$f!w63c!w6'>!sw0>O1S;?!#g2?lO2O2S;@!s^0@O1S;A!#g57iO2S;BO1S;C!sW-BO1O2S;D!#H&jj!#g;1j!#H#4l!#g;~!#g;6!#E4Ag03D=S;E!#E9+!#gj+!-LMB!#fp-!#CKGS;F!{W'HQ1If0f1O3!zS$df!#fk7S;Gf0Q1\p+032f!+P@~!+P@~!+P@,!#Yw%;!}U$Hp+02PO6!#5n/!#_Y'N!#5v$!,:8$Zf6Q!sV+O?!#8L0!#7E0!#8N/+03U!sM'Z!s'+!sW$N!#7s4S!#7s$;IO2S;JQ2AQ2?g03Z?S;KO1f1!tw&;IQ;1Q!#Y-$!#Xs$!#Uw$!#TY::bQ!#T4':eQ!#SD':iQ!#Rg':mQ!#RBf:oQ!#Q\7!|^5;FQ!ys-3!ys~!ys~!ys9J!#ex$QO6!ym$HQ2?Q!x/$0O2f!,j}$^!s+$cO<!#>`2!y;9!sg&O7g03[I!#7+$,2AFp+05!s]+1OQ8}!#H-&5?!+ha+92p!'=K${!#=:-p+04mO6fBf>g03\[Q1fQ8|Q2AQ;3!'v$,!#=e$L!#fL%I!#Mf+0!#Mf$0!#Mf%Q8qQ2eQ!#eL&3N!#@Y$qg03]mS;Mf1O1!s5%_BQ:\f1O2S;N!s8%`Q!t?/eO2S;Of1O2g03abQ!s2%O2S;PO2S;Q!t:%!sx&;QQ8oQ;NQ;PQ9Z!#54%8x!#7U&e!,6Y1f1f0O4S;R!#:k-gO2S;!&,I%2_f1!#f,,Z!#M9$!s$%i371npB0137!#Am%_Q1f!tE,!t<4!vE%4!t:/fO2!#Y<+f!-[|$!#Rx$!vr&!s$%!t4%Q3BQ9h!s{&8sQ:\!sb/1!sb%1Q!/4E$p+01_!#CJ/V!#CJ%TeQ;T!#CJ2f!#CJ4;SO2S;U!#C;;d!yP'!#?'/`!#?'&VO2S;W!#C;+UO1S;X!#C;,VO1S;YO2S;ZO2S;[!#C;9UQ;X!#BL&XO2Q;WQ;Z!#C;TVQ;Y!sm'Y!#C;+<O4Q;[!#F::h!z#%\!#dx-;\O1S;]!#CZ%^!u+:\Q;]!t=']O2S;_!#Ce1oO4Q;^!#CeAfO2S;`!#B4/`!$'nBkp!#cC%;a!w`1g!w`'b!sw0b!$'n@6!zC$S;c!s[0cO1S;d!#Cb7mO2S;!-~I/;e!$'qnn!#C\1n!#C\330!#C\~!#C\6:z!#`K+w!#_$R!#^w/8{O2S;f!#6+$eQ!#^h/!#_;&!#^_7QQ1ffP!$&\~!$&\~!$&\,!-tU$3O3O3i383Hy!#\l$8i392!s2&9g03c:Q;3Q!#:$%O3O8O<Q!0ts%p!#;M%!1$W$3kfp+05[p+01P!$e,'Cf?g03mJQ2@Q6|Q2@g03iAS;gQ8}Q2gQ30Q2iQ2g!,M_'0S;hQ2@!0uJ'Q6{Q!sT&s!sT$rQ2sO2O3S;i!wg%f0!xR,!,k:-;RO3S;!,%<$O!-_--M!sG-!{H%;j!-_9'Q9h!,W{+2Q30!#dz%;k!,RN,8|!$0v$!#v^2[!#8I%leQ;l!#8I2k!#8I-;@!#8>;i!#5h%!#3\0e!#3\&!~V$n!u-&A!#86,mO1S;oO2S;pO2S;q!#609@Q;A!#60&AO2Q;nQ;p!#86TmQ;o!sm'o!#86+AO4Q;q!#TK&h!#TK+j!#7o%r!#TK9hQ:!/J7&:j!#ui254O4Q;r!#7lAkO2S;s!#5h/s!#7lA60p+05o!w33l!w3't!st0tO1S;u!#7l?5!#7l$v!s^0v!$<\86!sQ$wO1S;x!sT-w!#TM$y!#7oi!#sf%!#7o'33!#7o45!#7oH!#uK::!#uK4;!#uK2;!#uK0!s5%S;z!#uK3;!#uK4;zO2Q2fQ;z!#uH3<!sn&{eQ;{!#uHUp-0!{V,!,$%>VO4S;|!+xTXg03CYS;}!sB7f5O6Q!,hM\8`Q:vO!,g?0S;~!#tYDdQ!,hZ+<0O7!#XP,!,j'`!,&S'fO3!tg%!t7+!uGKx!uG3<1O7S<2!,iXO3:4__p1pB013:!xU1ef3!#82/BO2f0O2S<3Q:!$UD%!,iM'Q30f!,i8%!#Kg$!,iN$Q8{!,iO$S<4O2S<5!#>k4!s+$:pB113:f0Q2_!%tk%O2Q1ff]f^!,iQ8!s+$!,iKPfTQ30fS!&M,$!#:C-!s7$!#vo~!#vo~!#vo=;gQ8}f2Q;kO3e!#>]&!-?p2!w}$4S<6O3S<7Q30!#>Y+<6O3Q<7O2O3ei3;3Hxy!y>$;i3<1!s1%<!#V%$!#wR,12_01012112Z12Z!sF$eQ6~p+02OO6O7Q2`p+01PO1g03mjS<8!#A=%\p+01Q!$d',b!#ot$`!#AZ$Df@Q!-3~@5!-Hc&S<9!--p75cO!-3~-<:!-<f%!-0Q+7!u}$;!t-:!-HQ&!t'9eO!-/u=S<<!,jH+!u6;!-J8&S<=!t19dO!-7932@Q!t~<f!t~@fO!-1uA!s@$!,jf$@Q!vK&p!&/9$Q<<f0!,e'%!~f'<9Q!-1H&!-1:-!w;'!#[9%1R!#3c$!v~:f0!}R0!v}5Q6!,{^&Z!#E[+<=!sZ9d!sZ+!#EW/X!#EW$<>eS<?Q<>!#EZ2hO4S<@!#sL=iO2O2S<A!#Et;f!u$%!#Ag1!1'}$2S<BO2S<C!#5~%JQ<AO1S<D!#E|+<BO1S<EO2S<FO2S<G!#D=8<AQ<D!#D=%<DO2S<HQ<CQ<F!#F#S<BQ<E!sp'E!#F#+>O4S<IQ<G!v$;j!v$%J!#W:-<JO1S<K!#FI$<L!u2:JQ<K!t@'KO2S<M!#FL11O4S<NQ<L!#FOAhO2S<OO1S<PQ!#DN'<OO1O2S<Q!#WC>mp!#s4$S<R!wo1i!wo'SO1S<T!s}-!s7$UO2S<V!#F^=2!v4%WO1S<X!sd-W!tc%Y!#WO5oO2S<ZO1S<[!sW-Z!sW%\!#Fdj!#W2$S<]!t2%!s9$!#Fg42!#Fg5S<^!#FjM7!#Fj48!#Fj28!#Fj0!s5%S<_!#Fj38!#Fj4<_!#Fj$<_!#Fj39!sn&`eQ<`!$=4\!#Fg5!#FWD!#DB^g0396Q!#DD%pO3O3S<a!#EX1bQ;~!#EYD<bQ<1!#vuJ!#D6$!uk-!--W'Q1Mf1!/Q:%S<cf2O2Q<3!#C}01Mf2!sI+df3O2Q<4O!--D;f0Q!--;16PO1f\O!-+]$!#Chb!s}-F!#;A&!#8f66F!#8f$!#Cz$!-/G$!#D$@!#Cz~!#Czp=p+05HO!xX%^i3=6Hpi!-,~%3=!#D4$!#BB0Q1J!#45+`O2O1S<eO3S<feO9!1JG$!#Bx:O4Q!#CE']p+01R!sK6p+058fEfA!#>@&OQ!#>@;c!#>@>c!#>@=!sl0!'%w$!sm;b!#>S8W!#>S%geQ<g!#>P2g!#]+/\!#>6;ep!$Tm$!#9E0a!#9E&hO2S<!/Kl%;]!#>-,hO1S<jO2S<kO2S<l!#l6>;_Q<iQ<k!#={ThQ<!#\+&<j!#={+=O4Q<!uS'<A!#=a'<D!#=Y%m!#?e><H!#=N10O4Q<m!#=KAgO2S<!/h6/<n!#\tA5lp!#]U%<o!v~1h!v~'p!sw0pO!#mb@!#w_$<q!s[0qO1S<r!#mb7nO2S<!#^x/<!#^x%!#mbho!#mb1o!#=041!#\q`6!#=,47!#=,27!#=,0!s5%S<t!#=,37!#=,5!/S\%<t!#=,3!#=u&ueQ<u!#=,~!#=,L8a!#<=G8a!#<=`8d!#;}'8g!#;eRNO1p+02M!#;ht!-&#$O2S<v!#;k8D!#;k-!#Xg~!#Xg~!#Xg7<ep+05FO6Q!#;&1!#:]6O4p,4HzrdQ2^p!$h+%1SQ1xp!#:{&?g04fPQ27!$nm4!|k$xg04<7O2S<w!s6+gfO2S<xO4S<y!1Zn<p!$$Q&S<zO3S<{!tO,fFfBg04i8Q2@Q;hQ<yQ<z!#;V-!t9%Q1pO2S<|Q30!s7&3JO2Q<!#`O$!xf,!s8'61Q!#Rq$!#R^$!#Ob$!#ND:<PQ!#Mw'<TQ!#M%'<XQ!#LR'<[Q!#L,f<]Q!#KG7!,b@G!,b6,!#Hp]!s+/!/f8'wO2O3S<}!s6'p!s6%~!#f`%!sU%<}Q6gO3Q<~!#fk&!#f3'!%%1AyQ6dQ<~!$]k'!,bIE!xm/Zf0!tq$S=0!xw%=1!xw&=!/dq$Q=!#f2$!#ZV%;f!s7&!#4J$f0Q1fO!-M}$!$:Y~!$:Y~!~S+!#EG,Q<wQ30Q<xQ<w!{n4w!#E:'!#db3<yO3S=2!#dS0yO3Q=2O2O3e!#b~+;hQ<!-kd1!~C@a!~C$=3O3Q;hf1O1S=!/~`-cO2g04iYp-0Q7vp-0p-0g04j;!-[,+!#ea&g04jY!tT,=3!tTN!#]6$3S=5Q!tM1f0O7!#aD/!uV-!$#i'=5Q!$#S3!$8+$;R!tFA!#}L$3!#f]0!s/%!1j-4;aO3S=6!$%?'=7!t'Af!vy%8!u~Ng!sY%9!uW&!tX;<RO3S=:!tX'!#fq3=;!#fq2!sp<oO3S=<!sp'Q!tI'!t|H!#F|$!tyA!#Gg$np!$5$%==O3S=>!u0;!#f{3=7Q=8O3p+05:O2Q=;f0!#mW+3f2O4!$=G$!#iR0!|2+!sQ+4f3O4S=?O3!/e>-!|n+=!/[4$!#iV&=6!y&3!s}:5f4O4S=@O3S=A!t$9!sB$B!t',S=CQ=<!w+1=:O3!t5?7f6O4S=D!u4;D!u4/!x|5E!#lo7!t556f5O4S=FO3S=G!t89!sB$H!vI/:!uA2>!uAA8f7O4S=I!uA;I!uA?!y55!vj%f0O2Q=E!#m/$8vp!#e8'!-SD'!#\&&=A!#mA,Q!w^%!$2q/6Q30f5f6O2S=J!#wT06O!#Tk5b!#Tk$=KeQ=K!#Tk132!$``>6!u_$S=L!#U&%;tO2S=!#NF&JQ=LO1S=N!#TZ%;uO2S=OO2S=P!#Rs8=LQ=N!#Sk%=NO2Q=MQ=O!$2XTtQ;u!$2X&u!#TZ+HO4Q=P!uB;4!uB%Q!#kT-=QO1S=R!#Ty$=S!u+:QQ=!0Ek&=R!$2w3;O4Q=S!#D05;xQ;y!$2X>7p+066!#X_163!#T_%=T!#ST-=T!#T_A<!uU%U!s[0UO!$2U89O2S=V!sQ0V!#T\m!$1E&!#T\&!w8$!#T\1<!#T\`A!#T\4B!#T\2B!#T\0!s5%S=W!#T\3B!#T\4=WO2Q2fQ=W!#T\3!-3t%=XeQ=X!#T\~!#T\L<0!#T\0!$-gP!t_-qQ:|!#T@$!$,f<f0Q1ffafb!#hjkfXQ30fWfX!#EG1!s7%!#hX~!#hX~!#hX>gQ8}f6Q=J!$,T+=HQ30Q=GQ=HO2O3!ul%^i3>4Hxy'pB213!u>$3>i3?3Hdf!s3$?pB013;p!$,GGi3@2x!$H#$@O2O6g04kOQ8}Q<{O2eO8O7!0p8$!#T|$!#Tw+O4g04lc!$xx4!#BP%!0pld9Hzrd_weakp+01T!$yz&ep!$]~&dp+05bp+05a!-J-&3inpp,4outp!%ui+4skip!-J--!%v0$!%v$,!%uz&2ao!%ul$0!%us%p+05Np+05Mp,7Hfieldsp,5Hdisjp,4Hrngp+04Gp,3Hs0p,4Hainp,3Hz0p,5Hmodep+04mp+05I!#<p/Y!#<p%YeS=ZQ=Y!#j`2iO4S=[!#<v+<J!#<_&>O2S=\!{v%<K!#<W&?O2S=]O2S=^!$##><MQ=\Q=]!#<OT>Q;?!#<O&?!#<O+?O4S=_Q=^!$%$:k!#9{$`!#<R/`O1S=a!#<R%b!#<R9`Q=a!#<R&a!#<R32O4S=cQ=b!#<U6CQ;D!#<U8==!#J+0j!#<I&dO1S=!%>],=!%>]$=!%>],!#@j$g!#8]&NO2S=h!#<95!uL$iO1S=j!sv-i!sv%k!#<?j!#iR$S=l!#<B+1!#<B$:r!#<0-S=m!#[OF!$?s%!#[R=!->bP9VQ!$E293O6S=nO7S=o!-=n+V!#:<F3:S=p!tw'eQ9Xf!vq$qQ9Y!#:823:S=rf0Q2f!#fE0E!$7J'oO2!s>1!#g_$!$n8~!$n8~!$n8+!#3V$!#3C$!}Q%!|6G=eQ!{R+=gQ!{?+=jQ!zrg=lQ!zFP1!$|NW!zI9!zF:4O6S=s!#b0@<a!-Es22m!#X<$t!$,<&=u!#BD,=u!#BDL!$Iw-2ef!#rh$c!/n%'fQ<d!0^\,!#BS2!$I5$f!&$N/6EO1O2!#ox0E!#ox<!{?~!{?wp+01ep+05H!{I~!{I~!{I+Q=pQ!#4K&<v!#482D!ww%`!#48~!#48~!#48~!#48~!#48~!#48&!#3uB8_Q6kQ!#3b,v!#3b-v!#3b`8!#3b-8f!#3bRD!#3b4!zi+!#3b~!#3b~!#3b/ip+057p+056p+055p+05?p+05>fO!$6J&k!vo$8!#{F%UQ1!1<\$4:fO2!&8b$f0!&8a0!+#>-5!%lf$O8!%2h'Kg02dUS=w!#MY+g02eaS=x!%Gk6O4S=yO3S=z!#K2%O6f0f2f1g04=H!#}/+TQ2Pg04=cS={Q!#T|$!042+!2c;$Q2OO3S=|Q6N!uP&2?!s?$O3S=}O3O1O4S=~!s[21HQ1AQ!2gY+!s=%O2S>0O1S>1g04?NS>2!u39Q3=Q>!/=f-!se%!%&g$!%%C$!u8'W!va&f2O1Q!u;'f1Q!ti'!zw%i3A2bs!zq$A!z}$_S>3f3O3g047`Q=~Q!s5%O!2:1$4@ZS>4Q2!1C[}!wC$1f!%Ls=!2+825cO4S>!z+$!'p425!'p4$5aO9S>6O@!1D'5Q>6!%y<&!uP~!uP&U!uPA!1K_25dO4S>!|`$eQ!uX%bO9S>8!u@:8!%zr|j!%R{~!%R{h!'e#25eO4S>9!vw%!vd%c!%Rn,b!%Rn7[!%Rn2Rp+01Np+01!+,b0p!%S2,!%R}&!uoW!%SY$f]!%Rw$`!%Rw0_!%Rw%!+,k,S>!,GA05j!%Rw3>!,GB+!{9~!{9&W!{9A!'it25fO4S>;!wv%!wc%dO9!{69!s|=!0&[25gO4S><!t?%!t+%eO9O4Q9h!{txm!{t~!{tj!0%X25hO4S>!%#q$Q!vI%fO9S>>!&m5$>?!vS$!{z8^O2S>@!{}1Up+01Qp+01!'}f0p+01Ip+01Ep+01Af|fxftfp!u{Wfl!&w?$!|$%c!|$1b!|$&!'}r,S>AORS>B!|'/m!|'5AO1S>CO6S>DQ9ZQ!'j4C!s/~!s//EQ1E!s/$FQ1F!s/$BQ1BQ!',~&!w_730!#4[2gp+01cp!0ho$!w\2[!}d$p+01Sp+01Op+01Kp+01Gp!&5O%!whU~!&HY$!wh$65!wh064!wh&!&}%,!u;-p!|=1!31+$!u&,!316&!,,$&!tlX6f5f4f3OOf2!ti,f1Q25f0!'0&22u!%G:$e!~xa6?!%JZ%67f0!->+{6!''v26!''v$6!''v269O4S>Ep+06!''y&S>FO3O2O6p!%R~1@Q2e!%Lo/,2s!s`$7!|J$f!w_$p!%kH&g04EPS>GQ27Q2A!sH&O4S>HQ!-i3'Q>F!v$&f>O!-S9,pB!/H,%3B3fc!-d+$BO2i3C2F!s4%CO2i3D2t6!s4$DO2i3E2t5!s4$EO2i3F2t4!s4$FO2i3G2t3!s4$GO2i3H2a7!s4$HO2i3I2a!sl%IO2i3J2a!sl%JO2i3K2a!sl%KO2i3L2a!sl%LO2i3M2a!$:F$MO2i3N2a!%#Z$NO2i3O2a!#rP$OO2i3P2t!sP%PO2i3Q2t!sP%QO2i3R2t!sP%Rp+01U!#3w~!#3wI!#3nU2o!#3n2fp+01bp+01^p!#3n2Zp+01Vp!#Aq1!#Ad'!~$X!#B@%!#3n$!';2063!#3n%j!#3nF!u3$!#3q~!#3q~!#3q1>!#3q&6!#3q~;Q!#3F$!-aa268O4S>I!~?$!#3a'J!#3aQ6!#3a6Q!#3J0J!uY&!#3J8!|k$B!s-&C!s-&D!s-&E!s-&F!s-&G!s-&H!s-&I!s-&J!s-&K!s-&LO!~Y+!s-$N!s-&OO!~G+!s-$Qp+01Q!~3~!~3B!~&Wn!~&3ep+01ap+01!'Ey0p+01Yp!#Cq1!#Cd0!|9X!#D@%!~&%!'KT062!~&&i!~&K!u3%!~,~!~,~!~,2=!~,'5!~,~6:Q!}j%!-~n267O4S>K!|z$!~,+L!~,R5!~,FL!uY&!~,~!~,T!{B$!}}~!}}9!}tWm!}t3dp+01`p+01!'V50p+01Xp+01Tp+01!uX$Lp+01Hp+01Dp+01!'VJX{fwfsfo!}t%2!}t11!}t&h!}tK!u38!}w~!}w~+06<!}w'4!}w~69Q!}\%!']Y266O4S>M!|l$!}w+N!}wR4!}wFN!uY&!}w~!}wLQ1l!}m~!}m0!}dWl!}d3!#TI%+01[p!}d3!#TI<f~!{jXz!&|h$!}a%!'jW060!}a&g!}aK!u0;!}b~!}b~6;!}b'3!}b~68Q!}G%!'g}265O4S>!#L;$!}b+P!}bR3!}bFP!uY'1l!}c~!}cBp+01I!}]~!}T[k!}T3!#R/%+01!'ts0p!#R/?!&@y$!{\T!#mI%!}T%!'z\05!/uL%1f!}TK!u0@!}W~!}W}:!}W'2!}W~67Q!}<%6!}W34O4S>Q!|L$!}W+R!}WR2!}WFR!uY'!}W~!}W<p+01E!}Oy!}FWj!}F3!#QK%!1Up$!{<2!#QK<f|!{KXxftfpfl!#n'$o!}F1!0%y%1e!}FK!u0E!}I~!}I{9!}I'1!}I~66Q!}-%!0=k263O4S>S!|>$!}I+T!}IR1!}IFT!uY'!}I~!}I4!zx$!}Ap!}8Wi!}83!#NZ%+01X!{-4!#Pg<f{!{:Xw!&}v$!}8%!+@q05!0@|%1d!}8K!u0J!};~!};y8!};'0!};~65Q!|x%!+>X262O4S>U!|0$!};+V!};R0!};FV!uY'!};~!};+f|!}0g!}#Wh!}#3!#Mx%!$<n$!zu2!#P&9fz!z{Xv!'UR$!||%!+PW05l!||&c!||K!u,O!}#~!}#w7!}#&5o!}#~64Q!|d%!+HA261O4S>W!{t$!}#+X!}#Q5o!}#FX!uY'!}#~Jfx!|w^!|nWg!|n3!#M:%+01V!zg4!#OD9fy!zjX!&if%!|n%l!|n1k!|n&b!|nK!u,U!|q~!|qt6!|q'n!|q~63Q!|V%2!|q30O4S>Y!{f$!|q+Z!|qRn!|qFZ!uY'!|qwft!|iU!|`Wf!|`3!#LT%+01U!zY4!#N^9fx!zYXtfpflfh!|`%!+mu05j!|`&a!|`K!u,W!|`~!|`r5!|`'m!|`~62Q!|E$6!3S225oO4S>[!{U$!|`+\!|`Rm!|`F\!uY'!|`ofp!|XL!|OWe!|O3!#Kk%!%&A$!zH2!#Mu9!'LF$!zHT!'Lm%!|O%!+}?05i!|O&`!|OK!u,~!u,2!|O~!|O<4!|O'l!|O~61Q!|4$6!+u'25nO4S>]!{D$!|O+^!|ORl!|OF^!uY'!|Ogf!#w2C!|>Wd!|>3!$KN-!z73!#M46fv!z4Xr!'m%$!|;%i!|;1h!|;&_!|;K!u&~!u&1!|8~!|8:3!|8'k!|8~60Q!{u%!+}}25mO4S>_!{,$!|8+`!|8Rk!|8F`!uY'!|8_fh!|0:!|#Wc!|#3!$G_-!y{3!#LE6fu!y{X!'7,%!|#%!,AZ05g!|#&^!|#K!u&~!u&3!|#~!|#82!|#'j!|#~5oQ!{d%!1X925lO4S>a!zt$!|#+b!|#Rj!|#Fb!uY'!|#Wfd!{w1!{nWb!{n3!$EK-!yj3!#KS6ft!yjXp!$b>$!{n%!,PT05f!{n&]!{nK!u&~!u&5!{n~!{n61!{n'i!{n~5nQ!{S%!3yS25!{_$!}>%O9S>d!{q&e!{qRi!{qFe!u\'!{qOf`!{i$!{`Wa!{`3!$C7-!y\3!#H]6fs!y\X!'pS%!{`%f!{`1e!{`&\!{`K!u&~!u&8!{`~!{`30!{`'h!{`~5mQ!{E%!,P^25jO4S>f!zR$O9S>g!{`&h!{`Rh!{`Fh!u\'!{`Gp+05c!{[$!{RN`!{R3!$@}-!yN3!#Gt3!+7T$!yKT!+7{%!{O%!,ku05d!{O&[!{OK!u#~!u#D!{O~p!#mw$!{O%g!{O~5lQ!{4%!,Xo25iO4S>!&z~%9S>j!{O&kO3O2S>l!{RNg!{RFk!u_'!{R?p+05b!{J$!{AE_!{A3!$>j-!y@3!#G63fq!y@X!'YA%!y@%!,zS05c!{A&Z!{AK!u#~!u#5S>m!u&:!{G7p!&i]%!{Jdn!{J'f!{J~5kQ!{/%jQ!%&I$!2#R&S>n!{4%o!{4Nf!{4Fn!uI'!{47p+01YQ9h!z{&>A!xuA!%'Z~!%'Z[p!xx/b!xxgm!xx'e!t;%!x{Y>?O3S>qO2S>rO6S>s!xE4S>t!xH;e!xH$p!$>^&!xK%S>u!xN$!$|B-!sI$O4S>v!xc/?!u4-1lO6S>wO2S>xO2S>yO2S>zO2Q6x!3Un'1@!#4m3!yl$!#4b~!#4bh!#32;!sR2O3i3S1bpB013SQ4b!{U$pO2Q>@p+02]O6Q9h!y[->zp+059Q9hQ>tQ>yQ9h!yR'!y20!xE5!}:$!4+eD5nO2S>{!&,O%2S>|Q>sO3S>}Q!3or;:gO3S>~Q!3w+G5mO2O3S?0Q!'5i%!&Z@,>s!~d%S?1O2S?!s0$3O2S?4!'P8$<!u\2!&Vs-jp!&rN$!{j-!&9K'?5!|;Q>>O2O6S?!#5I2p+01^f;O:Q9hQ4:Q?4p+03O!wT$}Q?3g04Fa!u?$|Q?5Q?6p!$%z%3K!x7%>~Q?2p+03GQ9hQ?0Q?1!%~D$6xQ2v!u|&?5O2Q2v!%o{+>{O!3w0%!'NZ$!yD$7!&$5%!sY%6O2g04H;!sf%!tH'O4O6!36?&!%>S$>uQ>xp!'lE'!~6,!~;/5d!~@0p+05Hf:O;!sg$vQ>wg04Hk!%?D$!~I'3Q9hg04J@!%?[3!w5+!#5@&!%B[a!#3P6CS?!{F$2q!#A%&!%Sy$kO3S?8Q2!4{K$6O1S?9g02X[S?:!to3Q>>O4S?;O2!%M+$!sl,]!1t^$3S?<!s<&?;Q!sg5p!%Sn$?=O3!sj1!58,4!t:$Q2!&+T%!sL&I!sL:J!sL/!%UG-Q!%UB4!u;&>O3Q=z!t+0GQ!5:a4!sT$O1Q2H!sQ0W!tW:X!sL-g02bkS??!sQ9!s>5!v;'!4DI%1Hg041XS?Ag042gS?B!si-!u5$!s80=yO3S?C!tt0Q!tt:RO!5-0$4KQS?!5=L53phiQ>>O5!56K'!s$5S?E!{6%Lc!{6~!{6>!%9`$N6!uZ5qO4!sC%OJ!sC8g04P\!s@8!uO%F!#B6&@Q1lg04QnQ2h!#>Z-?GO1S?HO3Q!3vC~!3vC&!um-fQ>rOBQ7c!tj$XQ1?Q?GO2S?I!#>G&@Q1l!&@c&!#;u%@Q?IO2Q?Hg04S=Q?GO1!#6i$!3w&~!%Oh$!u%'@!v\$HQ4ZQ>oQ4[O3S?JQ!3v'&pB1123!w;'IQ1f!tS&Q!5O@4!wm%1S?KO3!%Qy~!%Qy%!u7%qO!1J:&?KO2f1O4Q3>Q?JQ7TQ4ZQ3>Q4Z!3yS$Q3>f0f0g04T!#4Z4!uD5g04n;S?L!sQ5kg04oJS?M!sA4!#6T4g04AfS?!5Fb3Q1Og050YS?O!sY551eS?P!vU-+05iO3g0532S?Q!t26DBS?R!s>%Q3=!sG&!',L$Q>fO3g04C5S?!5Fi3Q!s\8mO2Q>cO3p,1gO5!s$%S?TO4Q?T!s2%UO4g054@Q2C!#7?6?UO4S?VO1Q1kQ2GQ?VO1O3!#8r6?UO4!#9X6!s>%N!s>9!#;D5!s>$1!sV9g02lnS?W!sC;oGS?X!tP:Q!s[:4UV!su;\jS?Y!sC:30SS?Z!s`;^6S?[!sC;_DS?\!sC;`PS?]!u9:S!s>:U!ss;a]S?^!w@:?!ss:!v{9Q2!v#9Q!%jH4!s>%!#>Q5?UO4OKi3T1on10113T0002101230!2h-$\Q>l!#Fy$f1O2!2ed&3>Q>jf1!2d_$3>Q>gf2O3Q6x!s3$dQ3!3q<$!4,,40O4Q4_O2i3U2g!%I}$UQ9h!%f97d!sR$f4!sF$AQ4^p+02d!$#N$4O4f3!1De+!2j,$!&?o$V1E!s~$V!t+%!#F]&!#>\'!{G6!#X]3g055LS?_!sP41kQ!#4d7Q!#4_51OQ!#4J7Q!#4E4Q!#4@2fO3Q!#4;4!#3X8iO2Q><O3Q!#41JjO2Q>=O3S?`!#440a!s/'bQ1kO4O3S?cO4!#GR%d!#E@L!#\M4!vi~!viCg!vi:`!vNLkO2Q>i!#7Y2e!s/%!vH+fO4S?gO3Q!5Tf%g04VcS?h!t+,O2S?ig04X0S?j!tC/gO3g04Y:!sQ1!w<$lO2S?m!&;|%?nQ!2HV'!#6<6!ws,oO1S?p!wx'A!sQ%O1g040LS?q!u[&!#7@6f!%rY$4!sY'O3Q!tS%!&=W%S?s!#L//Y!tU8g04ZGS?t!#3$$>1!#4C7fO4Q24Q>0O1S?u!&RK&S?vQ!+cw$?d!#^Z$!#Ls;!t8&5BS?wO3Q?!3;X$?xQ2!5:Q$_Q1kg02WNS?y!#<97f!#B2$z!&D4$?zg02fnS?{!wc2S?!,-Y'!sz'h;S?}!sM4~O!3O:'ZQ?|Q!s7$!#<@6f!0t2%2S@!&AI&@1!&_#$?nQ?sQ?dQ7GQ?m!&Ho/_!&Ho$@2eS@3Q@!+@F3oO4S@!'4T-c!#Y:%<SO2S@5!u]%;d!&Ho%<UO2S@6O2S@7!'3t9cQ;!46'&;dO2Q@5Q@6!'3|TSQ<U!'3|&U!&Hw+EO4S@8Q@7!&Jo&q!'4#+r!&HX$@9!&JY9qQ<r!sy'r!&HX38O4S@:Q@9!&{96!&zm$!&^/<4p!&b2$!#[v/60!&Hd%@;O1S@<!&Gl+@;O1O2S@=!&^5=9!xZ%>O1S@?!sa->!sa%@!&I$5!w^$AO1S@B!sW-A!sW%C!&I$j!'2:%@D!&I$+7!&^D49!&^D5S@E!&4`I!&I=9!3lJ0!s6<!s+-9!1i2/!s2;O4O4!+@D`!2PZ'v!w4%FQ;EQ6j!+@O3!1c#r@F!t1'=n!t6-=sO8!&KQHi3W4__p!#a=$W!wA,1HQ1If0!#:9$2eQ9Yf2O2f4!x>/!&Kn-!s+$Wf0Q7DQ3hQ1OfPp+052!'e]5!&6S~!&6Su!#dQ%VQ?pQ7GQ?rf0p!-Ax$!s@'!#D]$?vQ@1p,6HmsgokQ?xQ!#6p$!#6]$!#4c$!#3gF@<Q!~w+@?Q!~H+@BQ!}{g@DQ!}=L!}:7!&SQD!&Ro,!{?;!3oj\!|a'S@GQ@GO7!sr_f!'pJM6jQ6fO3!~5$!2[++!'=wH!&@U'=q!#?N-Q1kO2S@HQ@H!#>h,f1!#>P-!s6%f1!#>9$!},5f0!||%!|z%!&H:~!&H:~!&H:+@0e!vP$5O4!'14%!#NCN!#JSb!#BV6aO4Q!#LU'@I!#I3&@J!#G`&@K!#LU~!#LUA!u$7eO4Q!#K22@LO4S@M!#K2+Q?iQ!#Jq/!sC$?!uG$N!z$'!#JZ?!ux-O!#HD+!#JW'Q!#JR>@L!#JR4!tE,!#JLA!tG$!#JG@@LO4Q!#J?+!#J<%@K!#J<A!t$%wO3Q@O!#I5'!}d'!#J/8!u@$1S@P!#E[$@PQ!#J&/@MO3S@Q!#J&/Q!#I}/!sH%R!~S/@QQ!s7$!xK6!t=$!~j-O2O2eQ?Fe!#WY%qQ2eQ!#tS$?9!'Hx$@SO2S@T!s?$!#sy&1OQ!#s`$S@U!w40LQ2LO3S@V!s:-JQ2JO3S@W!{N-zQ=zO3S@X!sN-HQ2HO3S@Y!s:-XQ2XO3S@Z!~#-@Q?@O3S@[!s:&?AQ?CQ?CO3S@\!sb-RQ2RO3S@]!uD$!#q3:?b!#q3,S@^O2S@_O2S@`O2S@aO2S@bO2S@cO2S@dO2S@eO2Q8oQ@TQ@UQ9hQ?8Q@!#ln$!4'S$!+P%$3l!xl02FO2Q2!2>5$!5cM&2!,%@$@f!#Hy$g!yE4EO1S@h!y0&h!4O$%?=O2S@!'rk$@j!sZ+g02Yhg02ZES@!/-<$!s^%2HQ@!&n<$@lQ2eg02[XS@mQ2JO1S@nQ2eQ@mQ2LO1S@o!tP1=!u%%?=Q!tq'!3;h$eQ@SQ3jO2S@q!sf'R!|%%@mQ?!6/89!$3<%!t++[!sM9S@r!tE%@!3h?&!s~'\!s~?@mQ!#da4!sG22T!s1,V!s],^!t~I@!v+&@!te-!zd+6r!#y}$d8S@sQ?@!xw$Q1kQ1PQ14O1n!+x^&20000!#G9$@mQ2Z!t42=!+5e%=z!5id,=O1S@tO2S@u!#3\4!#34-=yO3S@v!yG&vQ!y<%!sV'!#3E7!sY%w!w9&wQ!t1&!#7_+Jg02iHS@x!3@S$_!sK$i!#6i0!sT+?=Q!2}A$!s6%g02jVS@y!s1%kaS@z!#7z&!65n9!tK$1M!vn%Q@sQ2JQ@xO2S@{!vi'Q1Q!vl1!zg$!#7Q,g02n9!t,9!tu&!t`$Q!t[,X!t[H{!wV'!x>4!tP3Q2dQ!&\d&Q!20H&1PQ5C!'X+$i3X1cpB013XQ=!1d<%2f!te&=|O2Q@tO2!z[$Z!z[;O2!s$ES@|O2S@}O2S@~O2SA0O2SA1O2SA2O2SA3Q@Sf0Q@gQA!zP%jQA2!s:&!s1$2eQ@lQA1!s:&!s1$2eQ@nQA0!s:&!s1$2eQ@oQ@~!s:&!s1$2eQ@pQ@}!s:&!s1$2eQ@qQ@|!s:&!s1$!#\],3;!#\]$A4eQA!,^O23K!'<@?!4P\$A!,^O;6Ip+06!5B-26E!#YZ%A6O2SA!,^O+A5O1SA!,^O,A6O1SA9O2SA:O2SA!+t89A5QA!+u0&A8O2QA7QA!,^OTA6QA!,^O&A!,^O+3aO4QA!,^O:6M!uz%!,^O/A<O1SA!,^O%A!,^O9A<QA!,^O&A!,^O35TO4QA!,^OA6KO2SA!,^O/A!,^OB6Pp+06!5:Q26!5:Q%SA!+uc/A@O!'=?@U!ut%!,_%/A!,_%%!#^&3RO2SA!,^w/A!,^w%!#]|hS!'=?1S!#]y4U!'=?H!'$2~!#RIE!$&k$9O2!+C=0AC!#[x0AC!#R$O!#:'$?9f0!+BI$!s4&1!#QZ:jQ1OfQ!#QW~!#QW~!#QW+i3Y3_H!&F<$Yi3Z3Hw!v7%Z!'9S'1!#9P%!,8H/2^i3[3_H!&Fh$[!sSE\3_H!$3a$\!sSE]3_H!#\z$]!sSE^3_H!&GC$^!sSE_3_H!#|c$_!sSC!sL$5!sL?212^O4O3Q9hQ@VQ@e!#4`%2L!#o-$@WQ@!#mR&2J!s:&XQ@c!'5V&z!s:&YQ@b!sN'H!s:&ZQ@!'5~&2X!s:&[Q@`!$3U&@!s:&\Q@_Q4b!#K<$!s:&]Q@!,Nr&2RO2p+05B!{8$!#w1,!sk$!#S7-!$%S6b!uU$1k!#Kb$f0O1Q1ki3`1di3a1i!'?a%c0003001013`1013a!#L-'eQ@^e!$GK+!$GS'2e!#OA2!#P&6IO4SADO!#Da%!#OS'ADQ!$D5G@I!$D5F!sL%!$D5O!tg%E!$D5I@I!$D5H!tW%!$D5-!$/66!sL$!$Co+!xe$!$CS-!te$!$CSC!t:%!$CS$!#QA<@I!$CN?eQ?E!/<S%!$J?4?G!#k1%!xL;>qO4SAF!x41?G!$J/+!x\'F!x\I!$CB$!$IkCq!x\T!tw%G!$IkJq!$IkIq!x\G!sL$!x\?G!x\G!t:%!x\C>q!x\@O2eQ>w!~'6!s$?Q>BeQ9h!+l4-mQ>!t~&6zQ27Q>CO2SAH!,0d$Q>!,p:&\O4SAIO2f9Q9hQAHQAIfGfX!s{%DeO4i3b4Hok!&Zy$bi3c5Hrel!s5%!'M0'1!#7\$1!#7\1ei3d4Hzd!'N'$di3e3Bo!s3%ei3f3Bi!s3%fi3g3PM!s3%gi3h4ART!s4%hi3i3F!4Ry$3ii3j5Henv2!s5$ji3k4Hfr!#:4$ki3l6Henv!3Kz$3l!,Mj1!tk6m3MUo!sq$mi3n4STKf!sa$n!#:21!sg<o3MI!v%%oi3p3WM!s3%p!s`?!#;g$q3MU!sS%q!sSEr3ZS!sS%r!#;n1!sS6s3GH!sS%s!we?!sS%t4STK!sT%t!t%Cfp!$:e,!t$Du2u!&`I$u!s~7!#:k$!sR'v2u!#AQ$v!sREw2u!#AC$w!sREx2u!#AB$x!sREy2d!&bW$y!sREz2d!uR%z!sRE{2d!uR%{!sRE|2d!uR%|!sRE}2d!uR%}!sRE~2d!#Cm$~!sRD402d!|^$40!sRE12u!s~$41!sRE22u!s~%2!sRE32u!s2$43!sRC!s+$}!sLG30O8Q9hQ9kQ9vp+03K!s4$lQ9u!2x4+p!#W-%JeSAKQAJ!#W111AO4SAL!#W4+8B!2wu;?p+04!4^224;!#RA&MO2SAN!#Lo$8C!#Vm,MO1SAOO2SAPO2SAQ!#Tg88BQ8C!#EQ%8CO2QANQAP!#VmTMQAO!#UV&O!2wm+WO4SARQAQ!#Vp9!5uI$SAS!#Vp/SO1SAT!#Vp%U!#Vp9SQA!52[&AT!#Vp23JO4SAVQAU!#Vs@4AO2SAWO1SA!+WX,A!+WX$AY!#Vy=!0o;&!w^2B!w^'ZO1SA!+W{,A!+W{$A\!#W#<4K!v'%]O1SA^!sa-]!sa%_!#W,44HO2SA`O1SAa!sW-`!sW%b!#W3i1!3`l%A!52]%!s9$!#W631!5%U6SAd!,1lM1!'k@V!#V}@!+4?$fQ8^!+sw1SAe!#V{+e!'k\Y!3+E$f1O2!,>6$_Q;kf3O!+@z>!29H,`O!5?c0Q32p!4,\$!tI$!$%~~!$%~~12YQ9hQ9mQ9t!}B$!s4$nQ9sp+03I!s4$pQ9rQAKQAJg03ed!~z8A!{u%f!~z0fO1SAg!~z$!~w:fQAg!~w'g!~w0Q!#6q$!#4?$!~|;AXQ!~W+A[Q!}g+A^Q!}8+AaQ!|kgAcQ!|,~!|,H!-?G08`!3$[+Ah!|,,h!|,[f0Q8!'s;$f1Q8e!|#@4~!5P{$!xw5!/^M$1fL!|#~!|#~!|#%!u2&Yg04[!#{$'!$ir$!2C_'8!2CbQ9qO2O6f0p+03FO9!#O0-i442P1pB214!#D9$5i454HA!3K{$4!#KZ'1!#KZ9O4i463HA!#BJ$6i472c!s2%7OBi485HinA!v%$48i493IN!w>$49i4:3Dpo!s3$:!tH%!s+$=!t@?!#Ba'm!sL+!#J/3i4;3H!#Oi$4;!sS$b!s+$`f:!#Jn$!'yj$012]f9!s8+!4It/212]!s0,!s@'f9f!,>`&^!u#,!t+&!4^2$c!/oF'4n2002!4^X$0102014112c!s7&0!4cS$HQ70f0Q7m!4O>oYQ!4Nk$XQ!4Sa$!6VJ/3!6VJ%3@O!5@6'!4?<$lO1f0Q4bQ7!t`$2!$an&!v[%!s+$a!vad2!5>D%!s~2!vaeC!vapGQ!4ta$!6?}23!6?}$3C!vq0B!4ty%n!vq3>!vq/C!vq,i4<3Hr!za%<i4=5HAl!#WN$4=i4>4Hout!s4$>i4?2MI!s2$?i4@3STK!s3$@!s+%i4A4ES!}v&Ai4B3ESP!s3$Bi4C3!5&K%4Ci4D4HA6!w@$4Di4E4HA!3W-$4E!#L;'!|~>!#WBE4F4HokE!sz$F!sZ21!sZ8^i4G4Hbd!sZ%Gi4H4Hcf!s4%H!tdCi4I4Hcl!sT%I!sTEJ6Hlive!sV%J!th?!sV%K4Htp!sT%K!sTEL6HenvE!#PS$L!unEM3Hbd!sS$Mi4N3Hcf!s3$N!u>EO3Hc!}1$4O!x#G2n!u3EP3Htp!sy$P!sSEQ5Henv!u_%Q!#7'<!u_'R3Lcw!sS$Ri4S5Lcse!t9%S!uaET6Labove!sV$T!sVEU5Lmono!sU$U!sUEV6Ltrans!sV$V!sVEW5Lref!wB%W!sUEX4Lloc!sT$X!sTEY4Lpo!v8%Y!sTEZ5Lpush!sU$Z!wzE[4Lown!sT$[!sTE\5Lperm!sU$\!sUE]5Ls!xC']!sUE^4Lstk!sT$^!sTE_3Lmi!sS$_!sS?!z&%`4Hgo!t%%`i4a4Hw3!#[t$a!vpEb5Hwant!sU$b!sU?!t9%c3LRT!sS$ci4d3LOW!s3$d!t7Ee5USP16!sU$e!sUEf4USPH!sT$f!vMEg4LO9!t&%g!sTEh3LOS!sS$h!sS'!#e5;4i3HA!z/%i!t$Ej3HA!s3$4j!w}Ek4Hdir!sT$ki4l3LK!#:E$li4m3LV!s3%mi4n3CR!s3%ni4o3VS!s3%oi4p3SP!s3%pi4q4FR!sA&qi4r3Hf!};%!34d$?i4s3Hd!t=%si4t3Hd!#7/$ti4u2H!s?%ui4v2H!s>%vi4w2B!#3\$wi4x2B!zO%xi4y2PM!s2$yi4z3Hp!v>%zi4{3Ht!sX%{i4|3Ht!sY%|i4}3Hz!s~%}i4~2Z!wF%~i502G!xU$50i513Hf!tW$51i524HA!z&%52i534Henv!s4$3i542FR!s2$4i552HA!s2$5i563Hl!tN$56i573Hl!tN$57i583H!3`z$58i593Hf!t[$59i5:2!#9{$5:i5;3p!3o&$5;i5<3p!#J'$5<pB013D!s+$!%#0$!#>#$G!s+$!->X$I!s+$J!s+$K!s+$L!s+$!vG$3N!s+$P!s+$Q!s+$Ri5=2!wi%5=i5>1!sy$5>i5?1m!s1$?i5@1!u&%@!sY$`i5A3bs!uW%Ai5B3bs!uW%Bi5C2p!s?%Ci5D2p!s>%Di5E3mob!s3$Ei5F3PM!s3%Fi5G3Σ!yF$5Gi5H2p!s?%Ho").
Qed.

(** The path block, the only other block gz_error's [Orest] holds here. *)
Local Notation giP := (fst (g_path g), zlen (snd (g_path g)) + 1).

Lemma giA_sbb : forall pi po bsi bso, same_but_bufs (giA_g2 pi po bsi bso) g.
Proof using. intros pi po bsi bso. repeat split. Qed.

(** gz_error returned: return -1. *)
Lemma giA_errfin : forall (pb : list byte) (Σ5 : rts RT) (PMb : Model -> Prop) (mob : Model) (pi po : ptr) (bsi bso : list byte) (g' : G)
    (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word) (jz' : list byte)
    (cf : config),
  fdfs_only PMb -> mat_stable PMb ->
  ASTA RT Σ5 (pin PMb mob) (eq (MS (mkR (wz GZI_GE) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5
                                      a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6)
                                   F (wz GZI_GE) fc None m (seg_rom asegs))) cf ->
  rw_cells asegs m (bv_unsigned sp + -112) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  envA Σ5 c s m ((g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ [giP]) (wz (bv_unsigned sp + -112)) tp lo ->
  ART RT Σ5 m -> frame c sE s mE m sp [] ->
  err_result (giA_g2 pi po bsi bso) Z_MEM_ERROR g' -> msg_ok g' ->
  rw_cells asegs m A (head_cells addr g' nxt (addr pi) (addr po) start skip how eof past rst pad0 pad1) ->
  (forall p bs, g_msg g' = Some (p, bs) ->
     u8arr asegs m (addr p) (gz_bytes (bs ++ [0])) /\ 0 < addr p /\ addr p + zlen bs + 1 < 2 ^ 63
     /\ Forall (fun iv => addr p + zlen bs + 1 <= fst iv \/ snd iv <= addr p) ((A, A + GZ_STATE_SIZE) :: fp_of addr [giP])) ->
  rw_cells asegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) -> rw_cells asegs m (A + 184) [CB 64 jz'] ->
  u8arr asegs m (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0])) ->
  frm0 fc ->
  rt_frames RT Σ5 = rt_frames RT Σ -> rt_sp0 RT Σ5 = rt_sp0 RT Σ -> rt_vsh RT Σ5 = rt_vsh RT Σ ->
  rt_credit RT Σ - cr_of FGz_init <= rt_credit RT Σ5 ->
  (length (rt_live RT Σ5) <= length (rt_live RT Σ) + lv_of FGz_init)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ5) (owned (Some g)) ((g_self g', GZ_STATE_SIZE) :: msg_allocs g' ++ [giP]) ->
  g_direct g = 0 ->
  implMA (mret (g', -1)) s giA_Q cf.
Proof using Hrng Hdisj Hfields outp inp HAlo Hz0 Hain Hmode Hs0 HgfE HfkE HlenE HcallE HartE HenvE Hres HPHI0 CRD fk_of AF Hlaws client Hstk cfk_of cstack_of stack_of.
  intros pb Σ5 PMb mob pi po bsi bso g' s m F fc t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4
         t5 t6 jz' cf Hfd Hms HA FR Henv HART Hfr Her Hmok GH Hmsg' ZS ZQ Hp Hfc FRS5 SP5 VS5 CR5 LV5 LK5 Hdir.
  pose proof giA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof giA_zparts as (Hwant & Hw32 & Hgok).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof HenvE as (HenvE0 & HtpE & HliveE & HclE & HcfE & HbdE).
  pose proof HgfE as [_ HokE]. destruct (HokE g eq_refl) as (_ & HA0' & HA63).
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (ESP1 : bv_unsigned (wz (usp + -112)) = usp + -112) by (apply unsigned_lit; ul).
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
  destruct (stk_split asegs m lo (usp + -112) usp STK' ltac:(lia)) as [_ STKf].
  pose proof (Lpop c s m _ sp (wz (usp + -112)) tp lo sE mE (owned (Some g)) Henv0 HenvE0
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

(** The message block's address (GzAS/GzLeafA's [msg_addr_pos]). *)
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
    (t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 : word) (jz' : list byte) (cf : config),
  fdfs_only PMb -> mat_stable PMb ->
  ASTA RT Σ4 (pin PMb mob) (eq (MS (mkR (wz GZI_F2) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) x1 a0 a1 a2 a3
                                      a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6)
                                   F (wz GZI_F2) fc None m (seg_rom asegs))) cf ->
  rw_cells asegs m (bv_unsigned sp + -112) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  envA Σ4 c s m (owned (Some g)) (wz (bv_unsigned sp + -112)) tp lo -> ART RT Σ4 m ->
  frame c sE s mE m sp [] ->
  rw_cells asegs m A (hd nxt 0 (addr pi) (addr po)) -> rw_cells asegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) ->
  rw_cells asegs m (A + 184) [CB 64 jz'] -> giA_pm m ->
  frm0 fc ->
  rt_frames RT Σ4 = rt_frames RT Σ -> rt_sp0 RT Σ4 = rt_sp0 RT Σ -> rt_vsh RT Σ4 = rt_vsh RT Σ ->
  rt_credit RT Σ - (2 * 134217728 + CRD) <= rt_credit RT Σ4 ->
  (length (rt_live RT Σ4) <= length (rt_live RT Σ) + 7)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ4) (owned (Some g)) (owned (Some g)) ->
  g_direct g = 0 ->
  implMA (gbind gops (gz_error gops (giA_g2 pi po bsi bso) Z_MEM_ERROR (Some msg_out_of_memory))
            (fun g' => gret gops (g', -1))) s giA_Q cf.
Proof using Hrng Hdisj Hfields outp inp HAlo Hmsgok Hz0 Hain Hmode Hs0 HgfE HlvE HcrE HfkE HlenE HceilE HcallE HartE HenvE ERRA Hheap Hres HPHI0 fk_of Hnobs AF Hlaws client Hstk Hpce cfk_of cstack_of stack_of pc_of gbind_mbind gret_mret.
  intros pb Σ4 PMb mob pi po bsi bso s m F fc t0 t1 t2 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 jz'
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
  assert (ESP1 : bv_unsigned (wz (usp + -112)) = usp + -112) by (apply unsigned_lit; ul).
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
  assert (GHe : rw_cells asegs m A (head_cells addr (giA_g2 pi po bsi bso) nxt (addr pi) (addr po) start skip how eof past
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
  assert (FR2 : rw_cells asegs m2 (usp + -112) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
  { apply (rw_cells_agree_nw asegs m m2 _ _ FR). intros yq Hyq.
    apply (Labove c s s' m m2 (wz (usp + -112)) [] yq Hfr2); [rewrite ESP1; lia| exact I]. }
  assert (HinK : In (A + GZ_OFF_STRM, A + GZ_STATE_SIZE) ((A + GZ_OFF_STRM, A + GZ_STATE_SIZE) :: fp_of addr [giP]))
    by (left; reflexivity).
  assert (ZS2 : rw_cells asegs m2 (A + 136) (zs_head ni 0 ti no ao to p1 p2)).
  { apply (rw_cells_keeps _ m m2 _ _ (A + GZ_OFF_STRM) (A + GZ_STATE_SIZE) Hk2 HinK);
      [unfold GZ_OFF_STRM; lia| rewrite zs_head_size; unfold ZSTREAM_PUB, GZ_OFF_STRM, GZ_STATE_SIZE; lia| exact ZS]. }
  assert (ZQ2 : rw_cells asegs m2 (A + 184) [CB 64 jz']).
  { apply (rw_cells_keeps _ m m2 _ _ (A + GZ_OFF_STRM) (A + GZ_STATE_SIZE) Hk2 HinK);
      [unfold GZ_OFF_STRM; lia| cbn [cells_size csize]; unfold GZ_OFF_STRM, GZ_STATE_SIZE; lia| exact ZQ]. }
  assert (Hp2 : u8arr asegs m2 (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0]))).
  { apply (u8arr_keeps _ m m2 _ (zlen (snd (g_path g)) + 1) _ Hk2); [right; left; reflexivity| |exact (proj1 PM)].
    unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
  pose proof (Lmono c s s' m m2 sp (wz (usp + -112)) [] [] Hfr2 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr2.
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
    (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x5 x6 x8 x9 x11 t3 t4 t5 t6 : word) (jz' : list byte) (cf : config),
  fdfs_only PMb -> mat_stable PMb ->
  ASTA RT Σ4 (pin PMb mob) (eq (MS (mkR (wz GZI_F1) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz (A + 44)) a0
                                      a1 a2 a3 a4 a5 a6 a7 x2 (wz (A + 48)) x4 x5 x6 (wz SHB) x8 x9
                                      (wz ((A + 48) ≫ 3 + SHB)) x11 t3 t4 t5 t6)
                                   F (wz GZI_F1) fc None m (seg_rom asegs))) cf ->
  rw_cells asegs m (bv_unsigned sp + -112) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  envA Σ4 c s m (giO1 pi) (wz (bv_unsigned sp + -112)) tp lo -> ART RT Σ4 m ->
  frame c sE s mE m sp [] ->
  rw_cells asegs m A (hd nxt 0 (addr pi) (addr po)) -> rw_cells asegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) ->
  rw_cells asegs m (A + 184) [CB 64 jz'] -> giA_pm m ->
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
  intros pb Σ4 PMb mob pi po bsi bso s m F fc t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x2 x4 x5 x6 x8 x9 x11 t3 t4 t5 t6 jz' cf Hfd Hms
         HA FR Henv HART Hfr GH ZS ZQ PM Hfc FRS4 SP4 VS4 CR4 LV4 LK4 Hdir.
  pose proof giA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hstk as (_ & _ & Hs3 & _ & _). pose proof Hres as (_ & _ & HCRD & Hcre & Hcr & Hlv).
  set (usp := bv_unsigned sp) in *.
  assert (ESP1 : bv_unsigned (wz (usp + -112)) = usp + -112) by (apply unsigned_lit; ul).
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
  assert (FR2 : rw_cells asegs m2 (usp + -112) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
  { apply (rw_cells_agree_nw asegs m m2 _ _ FR). intros yq Hyq.
    apply (Labove c s s' m m2 (wz (usp + -112)) [] yq Hfr2); [rewrite ESP1; lia| exact I]. }
  assert (GH2 : rw_cells asegs m2 A (hd nxt 0 (addr pi) (addr po))).
  { apply (rw_cells_keeps _ m m2 A _ A (A + GZ_STATE_SIZE) Hk2 giA_self_owned);
      [lia| rewrite gz_head_size; unfold GZ_STATE_SIZE; lia| exact GH]. }
  assert (ZS2 : rw_cells asegs m2 (A + 136) (zs_head ni 0 ti no ao to p1 p2)).
  { apply (rw_cells_keeps _ m m2 _ _ A (A + GZ_STATE_SIZE) Hk2 giA_self_owned);
      [lia| rewrite zs_head_size; unfold ZSTREAM_PUB, GZ_STATE_SIZE; lia| exact ZS]. }
  assert (ZQ2 : rw_cells asegs m2 (A + 184) [CB 64 jz']).
  { apply (rw_cells_keeps _ m m2 _ _ A (A + GZ_STATE_SIZE) Hk2 giA_self_owned);
      [lia| cbn [cells_size csize]; unfold GZ_STATE_SIZE; lia| exact ZQ]. }
  assert (PM2 : giA_pm m2) by (apply (giA_pm_keeps m m2 _ PM Hk2); exact giA_gzo_owned).
  pose proof (Lmono c s s' m m2 sp (wz (usp + -112)) [] [] Hfr2 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr2.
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
  ASTA RT Σ3 (pin PMb mob) (eq (MS (mkR (wz GZI_DI) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz (A + 44))
                                      (wz r) a1 a2 a3 a4 a5 a6 a7 (wz (A + 56)) (wz (A + 48)) (wz (A + 64))
                                      (wz (A + 136)) (wz (A + 96)) (wz SHB) (wz ((A + 44) ≫ 3 + SHB)) (wz ((A + 56) ≫ 3 + SHB))
                                      (wz ((A + 48) ≫ 3 + SHB)) (wz ((A + 64) ≫ 3 + SHB)) t3 t4 t5 t6)
                                   F (wz GZI_DI) fc None m (seg_rom asegs))) cf ->
  0 < r < 2 ^ 64 ->
  rw_cells asegs m (bv_unsigned sp + -112) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  envA Σ3 c s m (giO2 pi po) (wz (bv_unsigned sp + -112)) tp lo -> ART RT Σ3 m ->
  frame c sE s mE m sp [] ->
  rw_cells asegs m A (hd nxt 0 (addr pi) (addr po)) -> rw_cells asegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) ->
  rw_cells asegs m (A + 184) [CB 64 jz'] -> giA_pm m ->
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
  assert (ESP1 : bv_unsigned (wz (usp + -112)) = usp + -112) by (apply unsigned_lit; ul).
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
  assert (FR2 : rw_cells asegs m2 (usp + -112) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
  { apply (rw_cells_agree_nw asegs m m2 _ _ FR). intros yq Hyq.
    apply (Labove c s s' m m2 (wz (usp + -112)) [] yq Hfr2); [rewrite ESP1; lia| exact I]. }
  assert (GH2 : rw_cells asegs m2 A (hd nxt 0 (addr pi) (addr po))).
  { apply (rw_cells_keeps _ m m2 A _ A (A + GZ_STATE_SIZE) Hk2 HinA1);
      [lia| rewrite gz_head_size; unfold GZ_STATE_SIZE; lia| exact GH]. }
  assert (ZS2 : rw_cells asegs m2 (A + 136) (zs_head ni 0 ti no ao to p1 p2)).
  { apply (rw_cells_keeps _ m m2 _ _ A (A + GZ_STATE_SIZE) Hk2 HinA1);
      [lia| rewrite zs_head_size; unfold ZSTREAM_PUB, GZ_STATE_SIZE; lia| exact ZS]. }
  assert (ZQ2 : rw_cells asegs m2 (A + 184) [CB 64 jz']).
  { apply (rw_cells_keeps _ m m2 _ _ A (A + GZ_STATE_SIZE) Hk2 HinA1);
      [lia| cbn [cells_size csize]; unfold GZ_STATE_SIZE; lia| exact ZQ]. }
  assert (PM2 : giA_pm m2).
  { apply (giA_pm_keeps m m2 _ PM Hk2). intros iv Hiv. apply giA_in_O1. exact (giA_gzo_owned iv Hiv). }
  pose proof (Lmono c s s' m m2 sp (wz (usp + -112)) [] [] Hfr2 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr2.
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
  ASTA RT Σ3 (pin PMb mob) (eq (MS (mkR (wz GZI_MS) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz (A + 44))
                                      a0 a1 a2 a3 a4 a5 a6 a7 (wz (A + 56)) (wz (A + 48)) (wz (A + 64))
                                      (wz (A + 136)) (wz (A + 96)) (wz SHB) (wz ((A + 44) ≫ 3 + SHB)) (wz ((A + 56) ≫ 3 + SHB))
                                      (wz ((A + 48) ≫ 3 + SHB)) (wz ((A + 64) ≫ 3 + SHB)) t3 t4 t5 t6)
                                   F (wz GZI_MS) fc None m (seg_rom asegs))) cf ->
  rw_cells asegs m (bv_unsigned sp + -112) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  envA Σ3 c s m (giO2 pi po) (wz (bv_unsigned sp + -112)) tp lo -> ART RT Σ3 m ->
  frame c sE s mE m sp [] ->
  rw_cells asegs m A (hd nxt 0 (addr pi) (addr po)) -> rw_cells asegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) ->
  rw_cells asegs m (A + 184) [C8 jm; C8 jst; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jr] ->
  giA_pm m -> u8arr asegs m (addr pi) bsi -> u8arr asegs m (addr po) bso ->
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
  assert (ESP1 : bv_unsigned (wz (usp + -112)) = usp + -112) by (apply unsigned_lit; ul).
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
  assert (ZP1 : rw_cells asegs m (A + 136)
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
  assert (FR2 : rw_cells asegs m2 (usp + -112) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
  { apply (rw_cells_agree_nw asegs m m2 _ _ FR). intros yq Hyq.
    apply (Labove c s s' m m2 (wz (usp + -112)) [] yq Hfr2); [rewrite ESP1; lia| exact I]. }
  assert (GH2 : rw_cells asegs m2 A (hd nxt 0 (addr pi) (addr po))).
  { apply (rw_cells_keeps Kx m m2 A _ A (A + 136) Hk2); [left; reflexivity| lia| rewrite gz_head_size; lia| exact GH]. }
  assert (PM2 : giA_pm m2).
  { apply (giA_pm_keeps m m2 Kx PM Hk2). intros iv Hiv. unfold Kx. right.
    unfold fp_of at 1. cbn [map In]. right. right. exact Hiv. }
  assert (Bi2 : u8arr asegs m2 (addr pi) bsi).
  { apply (u8arr_keeps Kx m m2 (addr pi) (g_want g * 2) bsi Hk2); [| lia| exact Bi].
    unfold Kx. right. unfold fp_of. cbn [map In fst snd]. right. left. reflexivity. }
  assert (Bo2 : u8arr asegs m2 (addr po) bso).
  { apply (u8arr_keeps Kx m m2 (addr po) (g_want g) bso Hk2); [| lia| exact Bo].
    unfold Kx. right. unfold fp_of. cbn [map In fst snd]. left. reflexivity. }
  pose proof (Lmono c s s' m m2 sp (wz (usp + -112)) [] [] Hfr2 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr2.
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
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x2 x6 x9 : word) (cf : config),
  fdfs_only PMb -> mat_stable PMb ->
  Z.of_nat (length bsi) = g_want g * 2 -> Z.of_nat (length bso) = g_want g ->
  ASTA RT Σ2 (pin PMb mob) (eq (MS (mkR (wz GZI_M2) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz (A + 44))
                                      (wz (addr po)) a1 a2 a3 a4 a5 a6 a7 x2 (wz (A + 48)) (wz (A + 64)) (wz (A + 136)) x6 (wz SHB)
                                      (wz ((A + 44) ≫ 3 + SHB)) x9 (wz ((A + 48) ≫ 3 + SHB)) (wz ((A + 64) ≫ 3 + SHB))
                                      t3 t4 t5 t6)
                                   F (wz GZI_M2) fc None m (seg_rom asegs))) cf ->
  rw_cells asegs m (bv_unsigned sp + -112) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  envA Σ2 c s m (giO2 pi po) (wz (bv_unsigned sp + -112)) tp lo -> ART RT Σ2 m ->
  frame c sE s mE m sp [] ->
  rw_cells asegs m A (hd nxt 0 (addr pi) outp) -> rw_cells asegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) ->
  rw_cells asegs m (A + 184) [CB 64 jz] ->
  giA_pm m -> u8arr asegs m (addr pi) bsi -> u8arr asegs m (addr po) bso ->
  ivs_disjoint (fp_of addr (giO2 pi po)) -> Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr (giO2 pi po)) ->
  frm0 fc ->
  rt_frames RT Σ2 = rt_frames RT Σ -> rt_sp0 RT Σ2 = rt_sp0 RT Σ -> rt_vsh RT Σ2 = rt_vsh RT Σ ->
  rt_credit RT Σ - 2 * 134217728 <= rt_credit RT Σ2 ->
  (length (rt_live RT Σ2) <= length (rt_live RT Σ) + 2)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ2) (owned (Some g)) (giO2 pi po) ->
  g_direct g = 0 ->
  implMA (giA_mout pi bsi po) s giA_Q cf.
Proof using Hrng Hdisj Hmsg Hfields inp HAlo HA16 Hmsgok Hz0 Hain Hmode Hs0 HgfE HlvE HcrE HfkE HlenE HceilE HcallE HartE HenvE ERRA DINITA MSETA FRESHA FREEA Hheap HlawA Hres HPHI0 CRD fk_of Hnobs AF Hzrd_weak Hzrd Hlaws client Hstk Hcpcd Hcpcf Hpce cfk_of cstack_of cpc_of stack_of pc_of gbind_mbind gret_mret.
  intros pb Σ2 PMb mob pi po bsi bso s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x2 x6 x9 cf Hfd Hms Hli Hlo HA FR
         Henv HART Hfr GH ZS ZQ PM Bi Bo Hd Hr Hfc FRS2 SP2 VS2 CR2 LV2 LK2 Hdir.
  pose proof giA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof giA_zparts as (Hwant & Hw32 & Hgok).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  set (usp := bv_unsigned sp) in *.
  assert (ESP1 : bv_unsigned (wz (usp + -112)) = usp + -112) by (apply unsigned_lit; ul).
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
  (* out = it; to __asan_memset(strm + 64, 0, 24) *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 PMb mob _ _ cf Hms HA).
  { intros ms <-. eapply (gi_w3 RT AF);
      first [ exact HA0 | exact giA_A8 | exact HAh | exact HART | rewrite SP2; exact LOW | exact INA | exact FR | exact STK
            | exact USPH | exact LOS | exact HAlo' | exact GH | exact ZS | exact MI | lia | ul
            | exact (addr (g_self g)) | exact (wz 0) ]. }
  intros c5 HA5x.
  destruct (ASTA_unpack RT Σ2 _ _ c5 HA5x) as (ms5 & (m5 & u0 & u1 & u2 & d3 & d4 & d5 & d6 & d7 & u3 & u4 & u5 & u6 &
                                                    -> & FR5 & STK5 & GH5 & ZS5 & MU5 & WM5 & MI5) & HA5).
  clear HA5x.
  (* what the head writes keep *)
  assert (MU5' : munch ((lo, bv_unsigned (wz (usp + -112))) :: fp_of addr (giO2 pi po)) m m5).
  { eapply munch_weaken; [|exact MU5]. intros xq Hxq. destruct Hxq as [_ Hxq].
    pose proof (outside_in _ _ _ _ Hxq (giA_in_O2 pi po _ giA_self_owned)) as Hn. unfold GZ_STATE_SIZE in Hn.
    cbn [outside]. split; [lia| exact I]. }
  destruct (Lown c s m m5 _ _ tp lo Henv0 MU5' WM5 MI5) as [Henv5a Hfr5].
  assert (Henv5 : envA Σ2 c s m5 (giO2 pi po) (wz (usp + -112)) tp lo)
    by exact (conj Henv5a (conj Htp (conj Hlive (conj Hcl (conj Hcf Hbd))))).
  assert (ART5 : ART RT Σ2 m5).
  { apply (ART_of_munch RT AF Σ2 m m5 _ lo HART ltac:(rewrite SP2; exact LOW) MU5 WM5).
    apply wclient_cons; [| apply wclient_nil]. intros y0 Hy0. right; right; left. exists A, 248.
    split; [exact INA| lia]. }
  assert (ZQ5 : rw_cells asegs m5 (A + 184) [CB 64 jz]).
  { eapply rw_cells_transport; [exact ZQ| exact MU5| exact WM5|]. cbn [disjoint_from cells_size csize].
    split; [lia| exact I]. }
  assert (PM5 : giA_pm m5).
  { apply (giA_pm_munch m m5 _ PM MU5 WM5). eapply Forall_impl; [|exact Hout].
    intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from]. unfold GZ_STATE_SIZE in Hxy. split; [lia| exact I]. }
  assert (Bi5 : u8arr asegs m5 (addr pi) bsi).
  { apply (gk_u8_munch _ m m5 _ bsi Bi MU5 WM5). cbn [disjoint_from]. unfold GZ_STATE_SIZE in Dpi.
    split; [lia| exact I]. }
  assert (Bo5 : u8arr asegs m5 (addr po) bso).
  { apply (gk_u8_munch _ m m5 _ bso Bo MU5 WM5). cbn [disjoint_from]. unfold GZ_STATE_SIZE in Dpo.
    split; [lia| exact I]. }
  pose proof (Lmono c s s m m5 sp (wz (usp + -112)) [] [] Hfr5 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr5.
  (* __asan_memset(strm + 64, 0, 24): zalloc, zfree, opaque *)
  destruct (asta_unpin RT Σ2 PMb mob _ c5 HA5) as [_ Ho5].
  destruct (gk_split64 m5 (A + 184) jz ZQ5) as (zm & zst & za & zf & zo & zr & ZQ5').
  change [C8 zm; C8 zst; C8 za; C8 zf; C8 zo; CB 24 zr] with ([C8 zm; C8 zst] ++ [C8 za; C8 zf; C8 zo] ++ [CB 24 zr])
    in ZQ5'.
  apply rw_cells_app in ZQ5' as (ZQa & ZQbc). apply rw_cells_app in ZQbc as (ZQb & ZQc).
  cbn [cells_size csize Nat.add] in ZQb, ZQc.
  replace (A + 184 + Z.of_nat 16) with (A + 200) in ZQb by lia.
  replace (A + 184 + Z.of_nat 16 + Z.of_nat 24) with (A + 224) in ZQc by lia.
  pose proof (proj2 ZQb) as WZb. cbn [cells_size csize Nat.add] in WZb. change (Z.of_nat 24) with 24 in WZb.
  apply (implMA_rt RT nstep Hnobs _ _ _ _ PMb mob c5 HA5); [| exact Ho5].
  eapply cps_conseq.
  { exact (MSETA Σ2 (pin PMb mob) (wz GZI_MS) (wz (usp + -112)) gp tp u0 u1 u2 (wz A) (wz (A + 44)) (wz (A + 200))
             (wz 0) (wz 24) d3 d4 d5 d6 d7 (wz (A + 56)) (wz (A + 48)) (wz (A + 64)) (wz (A + 136)) (wz (A + 96)) (wz SHB)
             (wz ((A + 44) ≫ 3 + SHB)) (wz ((A + 56) ≫ 3 + SHB)) (wz ((A + 48) ≫ 3 + SHB)) (wz ((A + 64) ≫ 3 + SHB))
             u3 u4 u5 u6 F fc m5 (A + 200) 24 (Z_to_bv 8 0) lo
             (pin_fdfs_only PMb mob Hfd) (pin_mat_stable PMb mob Hms) eq_refl eq_refl eq_refl ltac:(lia) ltac:(lia)
             ltac:(split; [intros _; split; [exact (acc_sub asegs m5 A 248 (A + 200) 24
                                                          (proj2 (af_acc_live RT AF Σ2 m5 A 248 ART5 INA)) ltac:(lia)
                                                          ltac:(lia))
                                             | left; exists A, 248; split; [exact INA| lia]]|];
                   split; [intros k Hk; right; right; left; exists A, 248; split; [exact INA| lia]| exact WZb])
             ART5 MI5
             ltac:(unfold call_ok; rewrite ESP1; split; [exact STK5|]; split; [rewrite SP2; exact LOW|];
                   split; [lia|]; split; [lia|]; clear - USP16; Z.div_mod_to_equations; lia)). }
  { intros c0 H0. exact H0. }
  intros c' Hpost. exists Σ2. eexists. split; [exact Hpost|].
  destruct (ASTA_unpack RT Σ2 _ _ c' Hpost) as (ms6 & (m6 & (v0 & v1 & v2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 &
                                                            v5 & v6 & F6 & ->) & (ART6 & MI6 & WM6 & STK6) & PRES & BZ)
                                              & HA6).
  rewrite ret_pc_even in HA6 by (unfold GZI_MS; lia).
  rewrite ESP1 in STK6.
  (* the env back by law_A_keep: the memset writes inside the state block *)
  assert (AGR : forall a : word, aclient (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned (wz (usp + -112))) (bv_unsigned a) ->
                  aclient (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned (wz (usp + -112))) (bv_unsigned a) ->
                  outside (fp_of addr (giO2 pi po)) (bv_unsigned a) -> m6 a = m5 a).
  { intros a Hc _ Ho. apply PRES; [exact Hc|]. intros Hin.
    pose proof (outside_in _ _ _ _ Ho (giA_in_O2 pi po _ giA_self_owned)) as Hn. unfold GZ_STATE_SIZE in Hn. lia. }
  destruct (HlawA Σ2 Σ2 c s m5 (giO2 pi po) (wz (usp + -112)) tp lo s m5 m6 (giO2 pi po) (wz (usp + -112)) Henv5
              ART5 (Z.le_refl _) Henv5 ART5 AGR WM6 MI6 ltac:(rewrite ESP1; exact STK6)) as [Henv6a Hfr6].
  pose proof (Lmono c s s m5 m6 sp (wz (usp + -112)) [] [] Hfr6 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr6.
  rewrite ESP1 in PRES.
  assert (CL : forall x, A <= x < A + 200 -> aclient (rt_live RT Σ2) (rt_frames RT Σ2) (usp + -112) x
                                              /\ ~ (A + 200 <= x < A + 200 + 24)).
  { intros x Hx. split; [right; right; left; exists A, 248; split; [exact INA| lia]| lia]. }
  assert (GH6 : rw_cells asegs m6 A (hd nxt 0 (addr pi) (addr po))).
  { apply (gk_pres_rw _ _ _ _ _ m5 m6 A _ PRES); [| exact GH5]. intros x Hx. rewrite gz_head_size in Hx. apply CL. lia. }
  assert (ZS6 : rw_cells asegs m6 (A + 136) (zs_head ni 0 ti no ao to p1 p2)).
  { apply (gk_pres_rw _ _ _ _ _ m5 m6 _ _ PRES); [| exact ZS5]. intros x Hx. rewrite zs_head_size in Hx.
    unfold ZSTREAM_PUB in Hx. apply CL. lia. }
  assert (ZQa6 : rw_cells asegs m6 (A + 184) [C8 zm; C8 zst]).
  { apply (gk_pres_rw _ _ _ _ _ m5 m6 _ _ PRES); [| exact ZQa]. intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    apply CL. lia. }
  assert (ZQc6 : rw_cells asegs m6 (A + 224) [CB 24 zr]).
  { apply (gk_pres_rw _ _ _ _ _ m5 m6 _ _ PRES); [| exact ZQc]. intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    split; [right; right; left; exists A, 248; split; [exact INA| lia]| lia]. }
  assert (ZQb6 : rw_cells asegs m6 (A + 200) [C8 (wz 0); C8 (wz 0); C8 (wz 0)]).
  { apply gk_rw_zero3; [exact BZ| exact (wr_at_transport asegs m5 m6 _ _ WZb WM6)]. }
  assert (ZQ6 : rw_cells asegs m6 (A + 184) [C8 zm; C8 zst; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 zr]).
  { change [C8 zm; C8 zst; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 zr]
      with ([C8 zm; C8 zst] ++ [C8 (wz 0); C8 (wz 0); C8 (wz 0)] ++ [CB 24 zr]).
    apply rw_cells_app. split; [exact ZQa6|]. cbn [cells_size csize Nat.add].
    replace (A + 184 + Z.of_nat 16) with (A + 200) by lia. apply rw_cells_app. split; [exact ZQb6|].
    cbn [cells_size csize Nat.add]. replace (A + 200 + Z.of_nat 24) with (A + 224) by lia. exact ZQc6. }
  assert (FR6 : rw_cells asegs m6 (usp + -112) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
  { apply (gk_pres_rw _ _ _ _ _ m5 m6 _ _ PRES); [| exact FR5]. intros x Hx. unfold gi_frame in Hx.
    cbn [cells_size csize Nat.add] in Hx. split; [left; ul| lia]. }
  (* the blocks and the path / message are live chunks outside the state block *)
  assert (LIVEO : forall p n, In (p, n) (giO2 pi po) -> In (addr p, n) (rt_live RT Σ2)).
  { intros p n Hin. rewrite Forall_forall in Hlive. exact (Hlive (p, n) Hin). }
  assert (PM6 : giA_pm m6).
  { apply (giA_pm_pres _ _ _ _ _ m5 m6 PM5 PRES). intros [x y] Hiv z Hz. cbn [fst snd] in Hz.
    unfold fp_of in Hiv. apply in_map_iff in Hiv as ([p n] & Epn & Hpn). cbn [fst snd] in Epn. injection Epn as <- <-.
    pose proof (LIVEO p n ltac:(unfold giO2, giO1; right; right; right; exact Hpn)) as Hl.
    rewrite Forall_forall in Hout. pose proof (Hout _ (in_fp addr _ (p, n) Hpn)) as Ho. cbn [fst snd] in Ho.
    split; [right; right; left; exists (addr p), n; split; [exact Hl| lia]| unfold GZ_STATE_SIZE in Ho; lia]. }
  assert (Bi6 : u8arr asegs m6 (addr pi) bsi).
  { apply (gk_pres_u8 _ _ _ _ _ m5 m6 _ bsi PRES); [| exact Bi5]. intros x Hx. rewrite Hli in Hx.
    pose proof (LIVEO pi (g_want g * 2) ltac:(right; left; reflexivity)) as Hl. unfold GZ_STATE_SIZE in Dpi.
    split; [right; right; left; exists (addr pi), (g_want g * 2); split; [exact Hl| lia]| lia]. }
  assert (Bo6 : u8arr asegs m6 (addr po) bso).
  { apply (gk_pres_u8 _ _ _ _ _ m5 m6 _ bso PRES); [| exact Bo5]. intros x Hx. rewrite Hlo in Hx.
    pose proof (LIVEO po (g_want g) ltac:(left; reflexivity)) as Hl. unfold GZ_STATE_SIZE in Dpo.
    split; [right; right; left; exists (addr po), (g_want g); split; [exact Hl| lia]| lia]. }
  eapply (giA_dinit pb Σ2 PMb mob pi po bsi bso s m6 F6 fc);
    [ exact Hfd | exact Hms | exact Hli | exact Hlo | exact HA6 | exact FR6
    | exact (conj Henv6a (conj Htp (conj Hlive (conj Hcl (conj Hcf Hbd))))) | exact ART6
    | exact (Ltrans _ _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr5) Fr6) | exact GH6 | exact ZS6
    | exact ZQ6 | exact PM6 | exact Bi6 | exact Bo6 | exact Hd | exact Hr | exact Hfc | exact FRS2 | exact SP2
    | exact VS2 | exact CR2 | exact LV2 | exact LK2 | exact Hdir ].
Qed.

(** malloc(want * 2) returned [in], a compressing write: in = it, the direct test, malloc(want), then [giA_out]. *)
Lemma giA_comp : forall (pb : list byte) (Σ1 : rts RT) (PMb : Model -> Prop) (mob : Model) (pi : ptr) (bsi : list byte) (s : St)
    (m : mem) (F : bvmap 5 word) (fc : bv 32) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (cf : config),
  fdfs_only PMb -> mat_stable PMb -> Z.of_nat (length bsi) = g_want g * 2 ->
  ASTA RT Σ1 (pin PMb mob) (eq (MS (mkR (wz GZI_M1) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz (A + 44))
                                      (wz (addr pi)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz SHB)
                                      (wz ((A + 44) ≫ 3 + SHB)) s9 s10 s11 t3 t4 t5 t6)
                                   F (wz GZI_M1) fc None m (seg_rom asegs))) cf ->
  rw_cells asegs m (bv_unsigned sp + -112) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra) ->
  envA Σ1 c s m (giO1 pi) (wz (bv_unsigned sp + -112)) tp lo -> ART RT Σ1 m ->
  frame c sE s mE m sp [] ->
  rw_cells asegs m A (hd nxt 0 inp outp) -> rw_cells asegs m (A + 136) (zs_head ni 0 ti no ao to p1 p2) ->
  rw_cells asegs m (A + 184) [CB 64 jz] ->
  giA_pm m -> u8arr asegs m (addr pi) bsi ->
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
Proof using Hrng Hdisj Hmsg Hfields HAlo HA16 Hmsgok Hz0 Hain Hmode Hs0 HgfE HlvE HcrE HfkE HlenE HceilE HcallE HartE HenvE ERRA DINITA MSETA FRESHA FREEA MALLOCA Hheap HlawA Hres HPHI0 CRD fk_of Hnobs AF Hzrd_weak Hzrd Hlaws client Hstk Hcpcd Hcpcf Hcpcm Hpce cfk_of cstack_of cpc_of stack_of pc_of gbind_mbind gret_mret.
  intros pb Σ1 PMb mob pi bsi s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 cf Hfd Hms Hli HA FR Henv HART Hfr GH ZS ZQ
         PM Bi Hd Hr Hfc FRS1 SP1 VS1 CR1 LV1 LK1 Hdir.
  pose proof giA_facts as (HA0 & HAh & LOS & LO96 & USPH & USP16 & LOW & LRT).
  pose proof giA_zparts as (Hwant & Hw32 & Hgok).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hstk as (_ & Hs2 & _ & _ & _). pose proof Hres as (_ & _ & HCRD & Hcre & Hcr & Hlv).
  set (usp := bv_unsigned sp) in *.
  assert (ESP1 : bv_unsigned (wz (usp + -112)) = usp + -112) by (apply unsigned_lit; ul).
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
  assert (MU3' : munch ((lo, bv_unsigned (wz (usp + -112))) :: fp_of addr (giO1 pi)) m m3).
  { eapply munch_weaken; [|exact MU3]. intros xq Hxq. destruct Hxq as [_ Hxq].
    pose proof (outside_in _ _ _ _ Hxq (giA_in_O1 pi _ giA_self_owned)) as Hn. unfold GZ_STATE_SIZE in Hn.
    cbn [outside]. split; [lia| exact I]. }
  destruct (Lown c s m m3 (giO1 pi) _ tp lo Henv0 MU3' WM3 MI3) as [Henv3a Hfr3].
  assert (ART3 : ART RT Σ1 m3).
  { apply (ART_of_munch RT AF Σ1 m m3 _ lo HART ltac:(rewrite SP1; exact LOW) MU3 WM3).
    apply wclient_cons; [| apply wclient_nil]. intros y0 Hy0. right; right; left. exists A, 248.
    split; [exact INA| lia]. }
  assert (ZQ3 : rw_cells asegs m3 (A + 184) [CB 64 jz]).
  { eapply rw_cells_transport; [exact ZQ| exact MU3| exact WM3|]. cbn [disjoint_from cells_size csize].
    split; [lia| exact I]. }
  assert (PM3 : giA_pm m3).
  { apply (giA_pm_munch m m3 _ PM MU3 WM3). eapply Forall_impl; [|exact Hout].
    intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from]. unfold GZ_STATE_SIZE in Hxy. split; [lia| exact I]. }
  assert (Bi3 : u8arr asegs m3 (addr pi) bsi).
  { apply (gk_u8_munch _ m m3 _ bsi Bi MU3 WM3). cbn [disjoint_from]. unfold GZ_STATE_SIZE in Dpi.
    split; [lia| exact I]. }
  pose proof (Lmono c s s m m3 sp (wz (usp + -112)) [] [] Hfr3 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr3.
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
  assert (FR4 : rw_cells asegs m4 (usp + -112) (gi_frame pb s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra)).
  { apply (rw_cells_agree_nw asegs m3 m4 _ _ FR3). intros yq Hyq.
    apply (Labove c s s' m3 m4 (wz (usp + -112)) [] yq Hfr4); [rewrite ESP1; lia| exact I]. }
  pose proof (giA_in_O1 pi _ giA_self_owned) as HinA1.
  assert (GH4 : rw_cells asegs m4 A (hd nxt 0 (addr pi) outp)).
  { apply (rw_cells_keeps _ m3 m4 A _ A (A + GZ_STATE_SIZE) Hk4 HinA1);
      [lia| rewrite gz_head_size; unfold GZ_STATE_SIZE; lia| exact GH3]. }
  assert (ZP4 : rw_cells asegs m4 (A + 136) (zs_head ni 0 ti no ao to p1 p2)).
  { apply (rw_cells_keeps _ m3 m4 _ _ A (A + GZ_STATE_SIZE) Hk4 HinA1);
      [lia| rewrite zs_head_size; unfold ZSTREAM_PUB, GZ_STATE_SIZE; lia| exact ZP3]. }
  assert (ZQ4 : rw_cells asegs m4 (A + 184) [CB 64 jz]).
  { apply (rw_cells_keeps _ m3 m4 _ _ A (A + GZ_STATE_SIZE) Hk4 HinA1);
      [lia| cbn [cells_size csize]; unfold GZ_STATE_SIZE; lia| exact ZQ3]. }
  assert (PM4 : giA_pm m4).
  { apply (giA_pm_keeps m3 m4 _ PM3 Hk4). intros iv Hiv. apply giA_in_O1. exact (giA_gzo_owned iv Hiv). }
  assert (Bi4 : u8arr asegs m4 (addr pi) bsi).
  { apply (u8arr_keeps _ m3 m4 (addr pi) (g_want g * 2) bsi Hk4); [| lia| exact Bi3].
    unfold giO1, fp_of. cbn [map In fst snd]. left. reflexivity. }
  assert (Bo4 : u8arr asegs m4 (addr po) bso) by (split; [exact Hbo| rewrite Hlo; exact Hwo]).
  pose proof (Lmono c s s' m3 m4 sp (wz (usp + -112)) [] [] Hfr4 ltac:(rewrite ESP1; lia) (fun x H => H)) as Fr4.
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
Proof using Hrng Hdisj Hzz Hmsg Hpath Hfields Hzs Hhead jz p2 p1 pad1 pad0 ao rst past eof how to ti no ni skip start outp inp nxt HAlo HA16 Hmsgok Hout0 Hz0 Hain Hmode Hs0 HgfE HlvE HcrE HfkE HlenE HceilE HcallE HartE HenvE ERRA DINITA MSETA FRESHA FREEA MALLOCA Hheap HlawA Hres HPHI0 CRD fk_of Hnobs AF Hzrd_weak Hzrd Hlaws client Hstk Hcpcd Hcpcf Hcpcm Hpce cfk_of cstack_of cpc_of stack_of pc_of gbind_mbind gret_mret.
  ltac2:(KReplay.run1z (kr_t_PGzinitA ()) [] "#=0>p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2p'3p'4p'5g000PS10g0013S11g001QS12Q!s%1g0026S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%Ig005>Q!tA$5jS1;!t8$!t0&<O1Q1:O2S1=Q10Q11Q17!s@%>g003fS1?p-0pB1000g006OS1@g007DS1Af1O1g008US1Bf2O1g012WS1Cf4!s>$=fS1Dp,2RTp,2Σf4g009fS1Eg00@<S1Fg056\S1Gp,2rap,2spp,2gpp,2tpfDfCfBp,2s0p,2s1g00CWS1HQ19p,4addrg00G4p,3ptrp,2DSp,2ISp,1gO4S1IO1S1JO2S1KfAf@f?f>f=f<f;p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1f:f9f8f7f6f5g057lS1Lp,2mEOSO2f3O5g01B8g010fS1Mg011AS1Ng00];S1OQ!tV%PQ1MQ!s<$EOS1QQ1Jg00=HS1R!xm-;!s%-!wg&SO1S1TO1S1UO1!s$%S1VO2S1Wg012:S1XQ!sj&!sX&Y!s6$!sn+<O1S1ZO1S1[O1S1\O1S1]O2S1^O2S1_Q!u$$7kS1`Q!tZ0!s%_;!s%:!sA>!s%%UO1S1a!u_'!s$oS1bp,2loO2S1c!wR$`!s6$g018GS1dg00ElS1e!yw$2spO2S1f!v04!wT$g!sx'hO1S1iO2S1jO2S1k!s}%Q1QQ!sa&!}l$lO2g01CWS1mO2S1n!sL$Eg00:@S1og01DiS1p!sY$lO2Q1OO3S1q!sr'dg015OS1r!|X,O2S1sg01EIO2!uJ+t!tH%!uJ'FZS1uO2S1vQ!tk%wO2S1xO2S1yO2S1zO2S1{O2S1|O2S1}O2!t?$PQ1}g01GjS1~g00K`S20g01I8S21p,5nstepg01JES22p,2Stg00SiS23g01@R!}D3O3S24Q1oO2S25g059;g05:JS26!sb$O1!}u54gops!}|$6S2!}F$Eg01NaS28f6O:f0!tr%!t{$_Q1|Q1~Q20Q!tl,Q!tg&Q25Q!sg&Q28f:!sb%!sY%MQ1cQ1{!sbK>!sb%!sY%MQ1kQ1z!sbKB!sb%!sY%MQ1nQ1y!sbKF!sb%!sY%MQ1qQ1x!sbKJ!sb%!sY%MQ1tQ1w!sbKN!sb%tQ1wg01P<!sg$MQ1NQ1Og00<;S29!#6w92:O2Q1NQ2:Q1XQ!#49%2Q1TO1S2;O1S2<O2S2=O2S2>O2S2?!{N&2:!#4+B!~t6S2@O1S2AO2S2Bg01Q^!te;CO2S2D!{K%2?Q2D!v&KSO:S2Ef0!s\'MQ2BQ2C!seKWO:S2Ff0!s\%p,5Hlawsg01RoQ20!sX$!u%+Cl!#:x%p,3envp,5framep,6clientO8!#7R$TA!sa83envO5S2G!sL%UV!sL@H!sL%Vg!tR@O5S2I!sP%X>!ss:4S2J!sI%YP!uJKO7S2K!s[%Zg!s[CO6S2L!sS%\9!uK@M!sL%]J!sL<!tO+6S2N!sT%^c!sQ&!sK$!sE&3S2O!sE%`;!sE9P!sE%aT!sE9Q!sE%bl!sE9R!sE%dE!vMB!xi'6S2Sg01e]!uPD!sZ,7S2TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2ZO2S2[O2S2\O2S2]O2S2^O2S2_O2S2`!{JK\O:f0Q2GQ2`!|-$HQ2_!sbK`!sb%!sY%MQ2IQ2^!sbKd!sb%!sY%MQ2JQ2]!sbKh!sb%!sY%MQ2KQ2\!sbKl!sb%!sY%MQ2LQ2[!sbKp!sb%!sY%MQ2MQ2Z!sbKt!sb%!sY%MQ2NQ2Y!sbKx!sb%!sY%MQ2OQ2X!sbK|!sb%!sY%MQ2PQ2W!sbJp+01A!se%!s\%MQ2QQ2V!seNE!se%!s\%MQ2RQ2U!seNI!se%!s\%MQ2SQ2T!seNM!se%SQ2Tp,5HenvEg00OOS2a!}pB7cl_livep,9cl_!}Q$s!#CI+p,1c!t6$p,2mEg01>_!#:Y47dblocksp,7i!s0%g01@0S2bQ24p,1gO2O6S2!so$!#ML$!#D<$@Q1M!tU'!t5/Q!sQ57S2dQ1MQ1EQ1:!s>$Q1HQ19g01g7O2O3S2e!#4Y$0ES2fQ23!tu%!#C[%gQ2gg01hIS2hQ23Q1o!s?&ig01LcS2j!s9%!#Nq+[QS2k!sj+f0O3O1g011]S2l!s=14g01;bS2m!#Fw/2nO3i202pnpB0120S2oQ2cO3S2p!tv%h`S2qQ2i!wH/1cO1Q2nO3S2r!xt$q!t{%g013_S2sO2S2t!wo11c!tf$4>S2u!tO1vO3S2wg01;HS2xg00;>S2yQ2iQ2nO2S2zg01=1S2{Q!s<$!tV3O2S2|!sA$gQ2cO2S2}O2S2~O2S30O2S31O2S32O2S33O2S34!zlNR!zl%dQ34!u]$eQ33!seNV!se%!s\%MQ2pQ32!seNZ!se%!s\%MQ2rQ31!seN^!se%!s\%MQ2wQ30!seNb!se%wQ30p,6HcallEg05;SS35!}-/2mE!{k'loO5!yK$2N`S36!#<I$!sE$loQ1fO4S37Q!#Gc%!#NK$vQ1fO2S38Q!#IB%qO2S39O2S3:O2S3;!u#Ng!u#$37Q3;!t3&3:!seNk!se$!s\&MQ38Q39!seNo!tL%!s\%!uB&!seM23!tL%nQ1qp+01H!#3oBfRO8g02PFS3<!w-'O2p,4Hst!#S=-iQ1uO2p,8stack_ofg01:5S3=!|G$3>!sQ/p,9c!sM,5<bS3?O1!sd0Q!s_'@!s_>>9!s\;A!s\=257S3B!s_;C!s\-!uA-26NS3D!s[;EO2S3FO2S3GO2S3H!#Kt$3>Q3H!w`N9!xG%!s\%MQ3@Q3G!seN=!se%!s\%MQ3AQ3F!seN!#>'$!s\&MQ3CQ3E!seN!#>'$!s\$p,4Hres!~i$xp,6cf!vK%BO1p,5f!vX0I!sL'!s>'D!sK6J!x;'Op,3CRDO2S3K!s:-5cr!sb'O2S3L!xj-Qg00;^S3M!#R0,!s%_8O!#]763N!s=7O1S3OO1S3PO2S3Q!u2'!t~2!s5,!ud&RQ2xQ2{g00jBS3SQ!s%4g00jaS3T!t0%UO1S3VO1S3WO1S3XO1S3YO1S3Zp,5lv!v7/[!s8,!t:&\O2S3]O2S3^O2S3_O2S3`O2S3a!xr$IQ3`!xrN!#W`$!s\&MQ3JQ3_!seN!#Wc$!s\&MQ3KQ3^!seN!#<1$!s\&MQ3LQ3]!seN!#<1$!s\&MQ3RQ3\!seN!#<1$!s\$g02QRQ2fQ2iQ2i!zK&2l!#B-$f0O3S3!#cW&g02S7S3c!zm'Jg01kUS3dO2S3eQ2k!s[/fO2Q1`Q3bQ1JO2O2O2S3gi212ivpB0121S3hg00o:S3i!#Ei&!#CC%2SQ!#E{F!#`L%3jO3S3kO3p,4HAlo!tD$e!u%&Q1f!#B^$mCQ1:!#EJ$f0O2S3lp,2spg01m_!s0$O1O4!#Eu'spQ3lO3g01o:S3mQ1Qf1g00FVS3nQ1hO1S3oO2S3pg01liS3q!up$fO2S3r!sk$of1Q1fO3S3seQ3sg020NS3t!wl$!v[%R!#fc$3ug00:^S3v!{g11S3wO2S3xQ!s@/=!s@%yO2S3zg0215S3{Q2sQ1oQ2xQ3vQ1`g021ZS3|Q3[Q3xg022<S3}Q2s!s%&!wj$!v3$22bS3~Q3v!s%&1Qg023BS40Q3ZQ3uQ!uN%3u!~V$!tk,Q3w!sA'wO2OB!tn0Q3y!sC'yO2S41O<S42f5O4Q3zQ3tQ30!wh$vQ2zO1S43Q1Q!s4$|O1S44!s1$}O1S45O2S46O2S47Q!u[4Q3|Q2zQ43!t:&43O2S48Q2~Q46Q!ue7Q!u`1Q40Q2|Q44!sg'4O2Q2}Q45!s7'!tN$9OBO<S4:fnO4Q47Q3t!#5F$Q2yQ2tQ2vO2S4;!#8R24<g023eS4=!{k%!uX%4;O1S4>!x?%!sV-1S4?O2S4@!sK$!sh&A!uj94<Q4@!uVK4;Q4>!uE'>O2S4B!tH0Q4?!sD'!tO$COBQ4=!tT'!x4'!tb,DO<p,4HfkEO4S4EQ4A!x>$a!#3;%3v!#<,0O1S4F!t%&G!sJ-!#<',O1S4H!sI&I!#6E%!#5d$!#5'%zO2S4JO2S4KO2S4LO2S4MO2S4Ng027aS4O!#7h%4GQ4M!vR8!tc1Q4F!uj'F!{=$!v,14CO<Q4O!#7~%4IQ4L!s{:!u<-Q4H!sz'H!sz?KQ3^Q3KQ4Kg028JS4P!s:$KQ3qp-0Q3KO2Q1E!s1%Q3KO3eO3!s_$LQ3]Q3LQ4JQ4P!s5$L!sZ'L!sZ,LQ3L!sZ,RQ3\!va%!sZ$R!s%$!sZ%R!sZ,RQ3R!sZ&2O6!s$'!#AJ%O4S4QQ!w1$90S4R!}O&S!#@X$!|0&TQ4R!{A&U!s?'!z&$VQ4R!#4h24W!sI&!~z%X!sI%!{r1Y!sl'!y+$Z!sl0!yI&[!sl'wO2S4\!tP$=O1!s<'!zp,]Q4R!#3n%^!s}'3O2S4_!tH0!s}&`!sI'HO2S4a!sb$|O1S4b!s?'4O2S4c!sb$!{P3d!sJ'FO2S4eg029US4fQ1YQ1]O2S4g!#o?$Q1YO2S4h!sU&1]!#o/$1OQ1^O2!$%7$S4i!s/'j!sN'!s\$kg02:=S4lg02:YS4m!t,%f1O3pB0000i222HapB0122S4nQ4kQ4l!si'^O2S4o!t$%pB1!sI$pg02;=S4qfB!#xe%`Q1OfB!s0'!s;$S4r!s4'pfD!s9$!ty'!s+%Q!u_&RQ18O1S4sO2S4tQ!u\+4s!u\,XQ1Y!s7$S4u!ug,v!s/'w!u&&!uR%4s!uR,!uL'x!uL0!sk,!uI'y!t\&2<O2S4z!tT,2<!tT+2=!tI,{!s/'|!tI02<!tI5}!tI02=O2S4~!tL050Q4qQ1J!vV%5!zR'1JO2S52Q!vg-!sK,3O2S54!vn/S55f2Q3qg02;nS56g02<TS57!xx'O2Q4heS58O1S59Q4{f5Q!s3%:Q4vf9!s3&;Q4i!#8o'g00gHS5<g02=5S5=g02=aS5>g02>MS5?!#>Q$?6S5@Q1oQ3WO2S5AQ!s?$Q!s:&UO2S5B!s4'TO2S5CO3O3g02?_S5DO2g00SIS5EQ5=O1O3g0!uD$F!s5$g02@KS5G!t8%@iS5HQ1oO1f1Q!s;$Q!s6'3!s6'!sQ&AGS5IQ1of2O2S5Jf3!sP'O4!sR,!sb,!sQ$!vs$KO4!s$%g02AeS5L!sJ$g02BCS5Mg02BgS5N!s;'CRS5Og02D1S5PQ5Pg02DQS5Qg02E1S5RQ!sQ&Q5OQ!sG$Q!sB%US5S!tw%F@S5T!s1&cS5U!w@$!$,H$4O1S5VO1S5!vw$Xg02GFS5Y!sI$RQ3NO1S5ZO2S5[!vn$GiS5\g02HPS5]!uW$!st%!uN$^Q!s_&iO2S5_O3S5`!u[$I3S5aO7g00IjS5bQ5PO1Q5M!u07Q!uG9Q!uB$Q!u=$Q!t7,!zg$cO3S5dQ5\!s<'!#QY`3OO1!s$KS5eO2S5fO4Q5aO7Q!uR`!u3%bO2S5g!uD$X!s}nOO2S5hg02ISS5i!w}'UO2!t22g02J:S5j!t7Vh!u'$!wh13oO2S5kO3S5l!t8+!sl@lQ5ig02J^S5m!u6-YO2S5nQ19O3S5o!sq&O7O8!s$%g02KA!s},QO2S5pg02Kcf0!#4b&LUS5qg02M5S5rO2Q1EQ!s6%Uf0f2O2Q5rO3dg02NA!vQ%f1O3O4S5si234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x2!s4$7i284__x3!s4$8S5tQ!#GQ'1`Q1Qf1Q!|~%uQ1df0!|Z$!#H}&f1!#;S$5e!s8&b!#3V$v!#95$f5!#^r$!#7q%Qf4!wE&w!#9W$5wQ4u!#;j2!s+2126!s+$7!s+$8S5xf0Q1J!#cL$Lp+02[p+02dp+02lp+034O7i297__arith!uv$9i2:8__sat104!s8$:i2;!s8'1!s8$;i2<7!s8$99!s7$<i2=!s7&7!s7$=i2>!s7&8!s7$>!sN'?!sq'0!s8$?!sw'@!s>'2!s8$@i2A!s8'3!s8$A!t['B5cstr!s}%Bi2C!s5$!tE%Ci2D!s5$6!s5$Di2E!s5$5!s5$Ei2F!s5$!uN%Fi2G!s5$!t-%Gi2H!s5$!tO%Hi2I!s5$!ui%Ii2J!s5$!u,%Ji2K4cstr!s4$Ki2L5Hres!sC%Li2M5HfkE!s5%Mi2N5Hbd!s5&Ni2O4Hlv!s4%Oi2P7heq_us!zM%P!xs,3p!xi%3p!xi&!yP$E!z+$eQ19!#Vy$!sM$O2Q3pO3Q2fQ2gQ2o!|,$FQ2gO1S5yf1Q2cO3Q2hQ2iQ!#u/&Q1JQ1VO4!#sd$5z!y]%fv!sb$yQ5E!se&{!#tS$5|Q5|g02OjS5}!sG${!s+$FQ2gp-0f0Q4lg02U;S5~i2Q1ln10112Q0002!s%$!s#$i2R1e!|M$Rg02UXS60Q2cf0O6Q5~g02V4Q5zf0O2i2S2H!vB%Si2T1H!s[$Tf0O!}P%TQ2gQ5y!uJ2!#[6%Q!#wN-1O3O1S61Q!#wL-1O3S62!us'6!vX,!s@%4!u{'<Q2gf3f2O3!va%!s=/4f3!s=&g02VSS65!sB$y!v5+Q5yf0f5f0i2U1p!v-212U12Q!v%%!sw&5f4!sw$!v,$!t8$f4Q3jO3Q!t%%!uh%!t%%2gf0f7f1!s|E6f5!s|%1!s|%2gf6Q2j!v&+Q1IQ3dO4S66!uW%2gf7Q66O3f0!s5&8!s5$g02W0S67Q2gQ66Q2g!tr&9!tr$S68Q!vf/;O3Q!yk$12S!s+$T!#4V&012U!sa&8!sa$f0Q68Q67Q5yQ3j!xDH!t_$O!xB0!s9%!x@'9Q64!tN4012QQ69!|5,!tL$1i2V2H!#81$Vi2W2H!yy%Wf:f0O!#3Q$V!s8$Sf9!s8+S!zO/2!s00!sd&0f2!#Ie%12W!sf%!sZ%!tW%i2X1x!s1$Xf3f2f1f0O4n2002!x>%0102014112X!s7&00Q5y!vX&0!zN%!}m'!uR&2cO1f0Q3q!vc$cO2!ta'Q5zg05?PQ3MQ2:!#=$$6:Q!#b9'3!#b9$6;eQ6;Q!#b4$3zQ42f7!#_L-47Q4:fp!#]O$!#ZM$4QQ4NQ4SQ4TQ4UQ4VQ4WQ4XQ4YQ4ZQ4[Q!#SS,4]Q4^Q4_Q4`Q4aQ4bQ4cQ4dQ4eQ4gQ4jQ4nQ4pQ4q!#Ox%!#PH%DO!#LT/fF!#P=7zQ4|Q4}Q50Q51Q55Q!#L4$6!#L#$6<!#L#-Q1oQ5<Q5=g05@gS6=Q5CQ5>!#K`&C!#KU&XO2S6>O3Q5DO2O2Q!#KK'Q!#KF%!#JH11!#K+-!s+1IQ1of4O2S6?f4!#K3,!s2-S6@f4!sV'K!s@1A!sQ%!sx/J!sn;O4O4S6BQ!#Kb%!#EPX^!#Hb+2A!#E@'S6C!#FO`!#L-'2!$TM$6!#qQ$6E!t=$!#K\$XQ5_O3S6F!tC+G!tCagQ5\Q6E!su+H!suahQ!#HS+;Q16O1!v>-I!t&,!sk>g0396S6J!w1'nO3S6K!#Lu22@O1O1S6L!t-+!#GY&Q5pQ5s!~:$!#@M$!#@b$5!~f$6!s+$7!s+$8i2Y4__x4!s4$!t&%!#F2+f0!xK$S6MQ1`f3Q1df2!#Oh$6NO2S6O!#F$%!zv$P!#F$%6!}O%3Mf4Q1YO2Q6L!#EmN!s+$Y!#Ep,KQ2:p+02Rp+02gp+02kp+033O!#Cj$!#E9$@!s+$<!s+$=!s+$>!s8-!#Du%!sP-B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!#B^&g05ASQ6:O1S6QQ3PO3g03KjS6!u9$dO1Q1?g05B`S6S!$17,+02f!sg$FQ!$a08p+036p+035p+034p!$a9'Q1K!v1$p+032p+031p+030p+02op+02np+02mp!$`oU!#J&&!w:$2jp+02ip+02h!wS$Q!$`|,S6Tp+02ep+02aO6Q!$cg-g00?2S6U!uY%!u}%eO1O2Q!s[&O5Q5}!#u_'1:!sd0Q!s_%hf2!w#&!v>+f0!v;18p+037!vE%!v;3!vR&!vE<!v;Z!vy&!vE6!v;/!vL$O5i2Z2sp!|y$Zf0!#xj%6O2S6Vf5!vR2!ul&gf1!ul3Q6V!um1!uh&!u[$!um3!uh>!u4$!umZ!uh8p+02h!um3fO5g05Co!uP'AF!#~k&p,5Hnobs!#~p6!{w'hf!us3!vS%7O2!xi~!xioQ1Fg03;bS6WQ5F!$m`&5O1S6XO1S6YO1S6ZQ6ZQ6W!$nP$4\S6[Q6YO1!#eq%6\Q6\!sE%Q1:!s/~!s/>1!$G0$Ff@g00ACS6]g00BMS6^!$G=&0D=S6_O2S6`!#Q1%1QfH!#WM$6a!wv/!$n-$Q1K!sN+Q1J!#`i,ZO1S6bO1S6!$DD$6dO2S6e!sT&6:O2S6f!$n9-f4!x2<!tl+HAS6gO2S6h!tD+g00IJQ6d!$m+&!$m<$6iO2Q6gO2O2S6j!xh4!#H['Op+03;!t-'5E@S6kO2S6lp+03:Q5bQ1:O1S6mf>g00JLS6nQ20O1O7O3Q1Mg00LmS6oQ20f>Q6ag00N;S6pf?!z~,!zXX,2raO>S6qO4Q1MQ36!t0$!$CA$6a!s;%!tE'1Jg00TIg00UVg00Vc!$/+41gO4S6rO1S6sp,3nxtg00WmQ!s9%tg00Y!$cy:6ug00ZF!sD;v!#Nw35FQ1oO1g00[n!s\;w!#T^$xQ1OQ2:p,3inpp,4outpg00]YS6y!sa;zp,3howp,5startp,3eofp,4pastg00^hS6{!sb;|g00`6S6}!sG;~p,3rstp,4skipg00aG!sQ:70g00bT!sD;1g00c`!sD5!$SJ%1gO5S72g00d!vB8!uF$d0O5S73!s2%1OHS74O4S75!xj0!}+2!$t0$5!{j$76!#iz%77O2S78g00f;p,2niQ1Op,2tip,2nop,2aop,2top,2p1p,2p2O8S79O4S7:!{K$3=JS7;Q5<!#\J0dfHQ1iO2fHO4Q5EQ2iO1S7<O3p,2mEf>!|1&3>VS7=!$G=&!s=$3<!u5$!}U$7!s,$!s$'i2[3t6'pB012[O2i2\3t5!s5%\O2i2]3t4!s5%]O2i2^3t3!s5%^O2i2_3a7!s5%_O2i2`3a!sq&`O2i2a3a!sq&aO2i2b3a!sq&bO2i2c3a!sq&cO2i2d3a2!s5%dO2i2e3a1!s5%eO2i2f3t!sD&fO2i2g3t!sD&gO2i2h3t0!s5%hO2i2i2m!s4%iO2i2j2pb!s4$jO2i2k3ms!sC%kp!#GA&ef0Q1F!#;y78!#;y29!#;~,!#;y26!#;~A!#;yYo!#;~;!#;y+f0O3Q5}!u759!u73:!u<-!u737!u<B!u7Y!#Gz4!u<+!u7,!#>0$?bQ2!wR$6WQ!#=v'!#=`~!#=`TQ6]Q6^Q!#=F-K!#=F$7?!#=F86eQ!#<hL6hQ!#<-C>Q!#;v$=Q6mf>Q!#;i0!#4Y'7?Q!#:m77?!s;%!#5/$7!uR$!#3s7K!#3s$KO4Q!#3k0!#3H0!|[$[!s-&\!s-&]!s-&^!s-&_!s-&`!s-&a!s-&b!s-&c!s-&d!s-&e!s-&f!s-&g!s-&h!s-&i!s-&jO2S7@!s1$kS7Af0O3i2l2ms!s9$lg05FP!#Gk+Q1JQ6sQ6tQ6uQ6vQ6xQ2:Q!#;%?Q6|Q!#:E1Q70Q71Q72Q!#8{'!#8/,!#7}-p+02ag03B=p+02]!%3~$9!wM$!#>T$!#<x/p,2n!#8q0ra!}rF!}o~!}o=!$]p%5HartEp+02If6fp!#d&+9!#d&$7BeS7CQ7B!#d,/=O4S7D!#d02vO4S7E!#d3~Q4qf!$1C%7F!#d6%J!#d61L!#d65S7G!#d9:Q!#d2-!#cP%!#cN2Jf1!#bT,7H!#azf!$,A-!%6i%2S7I!#`s$7J!#^x&7K!#^x'7K!#]xHS7L!#]a-1df1!#|b+f1Q6NO2S7M!#\x4S7Nf0f!%2P$!yD$O!t2%!#\Z~!#\ZQp+02Qp+02Yf:g05Ga!#Sf-!$fM+!{<%O5p,5Hheadp,3HzsQ!{/%!zw%!zg~Q4pQ7FQ!z2G!z/4I!#w-$2S7O!y|Dj!#e|[^!yu+P!zkEiQ!$-5%nQ11Q2;O1O3!$-+'S7Q!z_,Q!z_C!zS$!%2W%f0O2S7RQ1Nf0Q2=!z^%!sB'!ux$SQ1Nf1!sB&!zm/f0!#dK%\O!$#~$!z`~!z`Sfbp$1Ef1!#ui$!#u/'lQ1@!#^#6if3O2!#Af~!#AfwI!#Af%T!#Af~!#Af,<!#Af%;!#Af@T!#Af9T!#AfII!#Af$I!#Af~!#Afe!s-$kf0O5g05I9S7U!ym4jf4!ym~!ym{J!ym&V!ym~!ym/=!ym&<!ymAV!ym:V!ymJJ!ym%J!ym~!ymn1f0O6!ww$F!s%$MQ7Af0O1!#4l6k!$<O$!x?$0O2S7Wf2O5!sq&lO2!sm1!#5W7lf6O2Q7Wf3!s_,!$j?If!$yk%!t+$!{O~!{OuM!{O&X!{O~!{O/@!{O&?!{OAX!{O:X!{OJM!{O%M!{O~!{Og!zE7nf8!zE%5O!$Db%!yg~!ygaA!yg6N!yg&Y!yg~!yg/A!yg&@!ygAY!yg:Y!ygJN!yg%N!yg~!yg{of9!#5q'1O2S7Zf6O5!#50J7O:f0!zA~!zAbC!zA6P!zA&[!zA~!zA/C!zA&B!zAA[!zA:[!zAJP!zA%P!zA~!zAh!yB~!yBaD!yB6Q!yB&\!yB~!yB/D!yB&C!yBA\!yB:\!yBJQ!yB%Q!yB~!yBe!#4[533f=!#4['5O2S7]f:!#4[L;O:!$RE%0!z?~!z?\F!z?6S!z?&^!z?~!z?/F!z?&E!z?A^!z?:^!z?JS!z?%S!z?~!z?_!y1~!y1YG!y16T!y1&_!y1~!y1/G!y1&F!y1A_Q6pf@p!$/Kf!yx7_!yxJT!yx%T!yx~!yx]!#5167fA!#51'9O2f>!#5-L?!#5--!zr~!zrQI!zr6V!zr&`!zr~!zr/I!zr&H!zrA`Q6p!&&R-p!zrq`!zrJV!zr%V!zr~!zrW!yg~!ygPJ!yg6W!yg&a!yg~!yg/J!yg&IQ6mf?!yg9?Q7aQ6pfC!ygt?!yg&!$=}/?Q1JQ74!s9178Q79!z5&!z%7W!z%%W!z%0?!u<%!$78,?!$78'?!z@/!zD~!zD:!#606;fE!#60'=O2fB!#60LC!#60,!{>~!{>IL!{>6Y!{>&b!{>~!{>/L!{>&KQ6mfA!{>9AQ7bQ6pfEp!{>sA!{>&b!{'/A!{>5A!{>DY!{>%Y!{>0A!{>4A!{>+A!{>~!{>@!z3~!z3GM!z36Z!z3&c!z30>!z3|M!z3&LQ6mfB!z39BQ7cQ6pfF!z3tB!z3&c!yx/B!z35B!z3DZ!z3%Z!z30B!z34B!z3+B!z3~!z3>!#6C6?fI!#6C'AO2fF!#6CLG!#6C~!#6C@!{,+O!{,6\!{,&d!{,0@!{,|O!{,&NQ6mfD!{,9DQ7dQ6pfHp!{,sD!{,&d!zr/D!{,5D!{,D\!{,%\!{,0D!{,4D!{,+D!{,~!{,8!yz~!yz>P!yz6]!yz&e!yz0Af=!yzzP!yz&OQ6mfE!yz9EQ7eQ6pfI!yzt!%xh%7e!yg/E!yz5E!yzD]!yz%]!yz0E!yz4E!yz+E!yz~!yz6!#5y6CfM!#5y'EO2fJ!#5yLK!#5y~!#5y7!zt+R!zt6_!zt&f!zt0Cf?!ztzR!zt&QQ6mfG!zt9GQ7fQ6pfKp!ztsG!zt&f!za/G!zt5G!ztD_!zt%_!zt0G!zt4G!zt+G!zt~!zt0!yi~!yi5S!yi6`!yi&g!yi0Df@f<!yixS!yi&RQ6mfH!yi9HQ7gQ6pfL!yitH!yi&g!yV/H!yi5H!yiD`!yi%`!yi0H!yi4H!yi+H!yi~!yi-!#5W6GfQ!#5W'IO2fN!#5WLO!#5W~!#5W-!zc+U!zc6b!zc&h!zc0FfBf>!zcxU!zc&TQ6mfJ!zc9JQ7hQ6pfNp!zcs!%0#$Q7h!zP/J!zc5J!zcDb!zc%b!zc0J!zc4J!zc+J!zc~!zc$!yX~!yX+V!yX6c!yX&i!yX0GfCf?!yX,;!yXmV!yX&UQ6mfK!yX9KQ7iQ6pfO!yXtK!yX&i!yE/K!yX5K!yXDc!yX%c!yX0K!yX4K!yX+K!yX~12d!#556KfU!#55'MO2fRO5Q2E!#4e~!z&,X!z&6e!z&&j!z&0IfEfA!z&,=!z&mX!z&&WQ6mfM!z&9MQ7jQ6pfQ!z&tM!z&&j!yo/M!z&5M!z&De!z&%e!z&0M!z&4M!z&+M!z&{!yG~Y!yG6f!yG&k!yG0JfFfB!yG,>f:!yGkY!yG&XQ6mfN!yG9NQ7kQ6pfR!yGtN!yG&k!y4/N!yG5N!yGDf!yG%f!yG0N!yG4N!yG+N!yGy!#4C6OfY!#4C'QO2fVO5Q2F!#4Cv!yq+[!yq6h!yq&l!yq0LfHfD!yq,@f<!yqk[!yq&ZQ6mfP!yq9PQ7lQ6pfT!yqtP!yq&l!y^/P!yq5P!yqDh!yq%h!yq0P!yq4P!yq+P!yqs!y6u\!y66i!y6&m!y60MfIfE!y6,Af=f9!y6i\!y6&[Q6mfQ!y69QQ7mQ6pfU!y6t!$s9$Q7m!x{/Q!y65Q!y6Di!y6%i!y60Q!y64Q!y6+Q!y6q!#3y6Sf]!#3y'UO2fZ!#OML[!#OMo!z0+^!z06k!z0&n!z00OfKfG!z0,Cf?f;!z0i^!z0&]Q6mfS!z09SQ7nQ6pfWp!z0sS!z0&n!yu/S!z05S!z0Dk!z0%k!z00S!z04S!z0+S!z0k!x}l_!x}6l!x}&o!x}0PfLfH!x},D!#:A%!x}f_!x}&^Q6mfT!x}9TQ7oQ6pfX!x}tT!x}&o!xj/T!x}5T!x}Dl!x}%l!x}0T!x}4T!x}+T!x}i!#4#6Wfa!#4#'YO2f^!#4#L_!#4#f!yw+a!yw6n!yw&p!yw0RfNfJ!yw,FfBf>f:!ywga!yw&`Q6mfV!yw9VQ7pQ6pfZp!ywsV!yw&p!yd/V!yw5V!ywDn!yw%n!yw0V!yw4V!yw+V!ywc!xlcb!xl6!&45%7q!xl0SfOfK!xl,G!#9f'!xldb!xl&aQ6mfW!xl9WQ7qQ6pf[!xltW!xl&q!xY/W!xl5W!xlD!&=`$fo!xl0W!xl4W!xl+W!xla!#3]6[f!&-q&Ff]O2fb!#3]Lc!#3]]!yf+d!yf6q!yf&r!yf0UfQfM!yf,IfE!#GZ%!yfdd!yf&cQ6mfY!yf9YQ7rQ6pf]p!yfsY!yf&r!yS/Y!yf5Y!yfDq!yf%q!yf0Y!yf4Y!yf+Y!yf[!x[Ze!x[6r!x[&s!x[0VfRfN!x[,J!#93,!x[be!x[&dQ6mfZ!x[9ZQ7sQ6pf^!x[tZ!x[&s!xH/Z!x[5Z!x[Dr!x[%r!x[0Z!x[4Z!x[+Z!x[Y!#3;6_fi!#3;'aO2ff!#3;Lg!#3;T!yU+g!yU6t!yU&t!yU0XfTfP!yU,LfH!#F]'!yUbg!yU&fQ6mf\!yU9\Q7tQ6pf`p!yUs\!yU&t!yB/\!yU5\!yUDt!yU%t!yU0\!yU4\!yU+\!yUS!xJQh!xJ6u!xJ&u!xJ0YfUfQ!xJ,M!#8X-!xJah!xJ&gQ6mf]!xJ9]Q7uQ6pfa!xJt]!xJ&u!x7/]!xJ5]!xJDu!xJ%u!xJ0]!xJ4]!xJ+]!xJQ!~q7cfm!~q+eO2fj!~qMk!~qL!yD+j!yD6w!yD&v!yD0[fWfS!yD,OfK!#E`+p!yD`j!yD&iQ6mf_!yD9_Q7vQ6pfcp!yDs_!yD&v!y1/_!yD5_!yDDw!yD%w!yD0_!yD4_!yD+_!yDK!x9Hk!x96x!x9&w!x90\fXfT!x9,P!#7}-!x9T4!x9/k!x9&jQ6mf`!x99`Q7wQ6pfd!x9t!'fh$Q7w!w~/`!x95`!x9Dx!x9%x!x90`!x94`!x9+`!x9I!~O7gfq!~O+!#Qz$!~OLo!~OC!y3+m!y36z!y3&x!y30^fZfV!y3,RfN!#Dc+p!y3S6!y3/m!y3&lQ6mfb!y39bQ7xQ6pffp!y3s!'0T$Q7x!xx/b!y35b!y3Dz!y3%z!y30b!y34b!y3+b!y3C!x$?n!x$6{!x$&y!x$0_f[fW!x$,S!#7J-!x$T7f3!x$,n!x$&mQ6mfc!x$9cQ7yQ6pfg!x$tc!x$&y!wm/c!x$5c!x$D{!x$%{!x$0c!x$4c!x$+c!x$A!~,7kfu!~,+mO2fr!~,Ms!~,:!xz+p!xz6}!xz&z!xz0af]fY!xz,UfQ!#Cf+p!xzS9f5!xz+40!xz&oQ6mfe!xz9eQ7zQ6pfip!xzs!'9O$Q7z!xg/e!xz5e!xzD}!xz%}!xz0e!xz4e!xz+e!xz;!wo6q!wo6~!wo&{!wo0bf^fZ!wo,V!#6o-!woT:f6f2!wo'1!wo%40Q6mff!wo9fQ7{Q6pfj!wotf!wo&{!w\/f!wo5f!woD~!wo%~!wo0f!wo4f!wo+f!wo9!}c7ofy!}c+qO2fv!}cMw!}c1!xi+s!xi5p+01A!xl&|!xl0df`f\!xl,XfT!#Bl+p!xlS<f8f4!xl'3!xl&2Q6mfh!xl9hQ7|Q6pflp!xlsh!xl&|!xY/h!xl5h!xlC!vY%1iO2!'h2$!xr/h!xr4h!xr+h!xr3!wg,t!wg9B!wg&}!wg0efaf]!wg,Y!#6H-!wgT!#e:$1!wg%4!wg&3Q6mfi!wg9iQ7}Q6pfm!wgti!wg&}!wT/i!wg5i!wgGB!wg+B!wg0i!wg4i!wg+i!we3!}S443f}!}S+uO2fz!}SM{!}S/!sg$v!xd9D!xd$!xa0gfcf_!xa,[fW!#B%+p!xaS!#q_$3!xa%6!xa&5Q6mfk!xa067Q1F!tq9E!zW&~!tt0hfdf`!tt,\!#3B-!ttT!#`_%!tt%7!tt&6Q6mfl!tt,!%fP&!y-$m!tk&F!tk%80Q6pfqp!zeiS81!zh,m!zh%80!zU/m!zh5m!zhGF!zh+F!zh0m!zh4m!zh+m!zf/S8!zk:7!{e%2S83Q7Zf~!zjLp+01@O:S8!'9x/i2m3ms!&qR$m!u[,lQ7~Q6pfpp!~osl!~o&~!vr/l!w,5l!w,GE!w,+E!w,0l!w,4l!w,+l!~o3MQ81Q8!w3283!~-%!|99G!~+5jfffb!|6,^fZ!#BB+p!|6S!#pH%!|6%9!|6&8Q6mfn!~+-2!xl$!x>'f0!vX&o!ts&!&VD$Q6pfs!x4tp!x4%!t7%!%~M$!x'/p!x>5p!x>GI!x>+!%|s0p!x>4p!x>+p!x<3!tp%q!tp/J!tp4q!tp5q!tpGJ!tp+!%wv0q!tp4q!tp+qO!#9u?;!#3,$2!z/?K!z/5nfjff!z/,b!z1/!z/T!#Yn%!z/%!%{^%4<Q6mfr!z//p+01C!#3xOD!#;g,!w_%s!w_/L!w_4t!w_5t!w_GM!w_+!%t-0t!w_4t!w_+t!yO1!t<%u!tO5u!tOGN!tO+!%nn0u!tO4u!tO+u!y-??!y|%!y-@O!y-5rfnfj!y-,!y00!y-T!#P/%!y-%!%rT%4@Q6mfv!y-3G!y-PH!%Sc-!w'$w!w>5x!w>GQ!w>+!%eO0x!w>4x!w>+x!xe5y!t:GR!t:+R!t:0y!t:4y!t:+y!xP=C!yD%!xP@S!xP5vfrfn!xP,j!xR/!xPT!#U[%!xP%E!xP&DQ6mfz!xP3K!xPPL!xP4{!w%GU!w%+U!w%0|!w%4|!w%+|!x;,!s};V!s}+!%U^0}!s}4}!s}+}!w~;G!xp%!w~@W!w~5zfvfr!w~,n!x$/!w~T!#?A%!w~%!%Z/%4HQ6mf~!w~3O!w~PP!w~-!vl;X!vl+X!vl/p+01@!vo3p+01!%J7'!s3%!wr'!sJ0B!sJ/B!w?9K!x/%!w?@[!w?5~fzfv!w?,r!wA/!w?T!#<Q%!w?%!%H:%4LQ6mp+01C!wB3S!wBPT!wB/!v<0D!v</E!v<9Np+01Y!v<A^!v<4!w5$f}fy!v?,ufqfmfi!#W;$!v?T!#Wb%!v?%!%<P%4O!v?&F!v?3VO5g03[I!uD'!&NH/+01G!z@9!%3B$S85!s3$!zC,lo!&W;,3nf6f2g03\[Q!sP&Q7<Q2nQ2v!#?l%!&Jo$`!s|&!%,U$S86f0O2Q1Nf!w5$`O2O2g03:3S8!+7#$!#xO$f1O2S88!&K,$1mO2O2S89Q3cg03]mf1O1!s2%_BQ2nf1O2!s5%`QQ2vf1!sy$ab!s2&!#4p%!&Y6&p+01a!&Y9$8:eS8;Q8:!&Y9-p+01eO4S8<!&Y<1p+02^O4S8=!&Y?~Q4qp+022!&YB$8>!&Y5$!s9$!&YE0p+024!&YH68?!&YHG!s%%5<Q5=!'>I+6>!'c40VO2S8@Q5CO3S8A!'>W%!s[3!sR&YO2S8B!s:'A!s[&C!s[+!'?2&!'?44!s+-!'>Q$!'=|'2!s2-!'?c2!'>]&6A!'>K2!&TNv6FQ5\Q7I!'[_G7IQ5i!'^R+!'^Tb!']='[O3Q5\Q!'>h'!s}gXQ5c!s}%!'aQi!'aF$!&Wo'8D!'?dl7!'?_+8E!s},!&YeV^!x=0S8F!x@H!v@'!'@$+!'@&N!s+$!'?z1MQ1`Q6N!'5l$Nf1f!#BN%`Q!'_<$3!#66%GO!'_?&4!'_?,!'_5'7O2S8H!su%f5!'@B$Nf6!sL$O!'@<>!'@BC+029fI!#7<$H!#C%&4Pp+04Xp+04`O!&[&$!&[0~!&[0QQ89eO3i2n2H!'Q$$!+PP$Xg03c:!#:B,O3O8O<g00R>S8!#;m'Σp+01GO3p+03M!+Fm0p+01H!+Fr&!#></!%E,%8JO2S8K!#>=$,!&f,%lQ67Q1oQ8J!xa+!vn%0!xC$f0!+4g$8LO2i2o1z!t|$o!#:P/`!#:P%MeQ8M!#:M2d!'Qj3p+02]!'Qm~!#:G'1!'Qp,!s6$!#:D43!#:j%NO!'QyG!#:D2!&li>KO4S8O!&ld_7Ig03D=S8P!'LR,!&lc$8Q!#5gI!&lz,!#4;\!#76$7IQ5kO3S8R!#9`G8RQ5\Q!tw+!#4F$!#4@L!#47,!+;y$f2O3Q7!+rc$`f2Q1Qf3!{@&S!xU%8Sf4!#3Z5!#3H1!{:$p+028!{P%Gp+04SO!'hh$!#31~!#31R!'h%$8K!#GY$^O6g03S8!#G@286!#F+$!#G3$S8T!sG2!#Fq%fO4Q!+B&1!'gt$8UO3S8V!#3J,1og03TKS8WQ8V!~g%Mg01A_S8XQ1MQ!#F{'!$%A$1Q8WQ8U!#8u$MQ!sJ%!#H''!%@C$S8Y!'Jq$Nf!uC$!$4h$1Q4lO2f0!sZ+!wW%3!sO%3!t/34O2g03NmS8Z!t43!%4+$S8[!&\J$Nf5!s<$!t4+!#4_/f!#4_%\eS8]Q8\!#4b2jO4S8^!#4e5cO4S8_!#4h~!#4h%7!#4E%`!#4k+7!#4k49!#H17a!#4k4g0353S8bQ!+,k&8c!v_$!'o#$l!,'s$8dO1S8e!s<'JQ1QQ3MQ1lg035TS8f!sd'O2Q53O2O3!t@'gg0361S8h!sH%Q3qQ56g036XO2S8i!+29&!tG$jeS8kO3S8lQ1MQ54Q1NQ5!#7+$O2S8mQ60g037>S8n!t|,oeS8pQ8oQ8bp+02>!#7~$!tz'p+02?!t|+Q8f!s7&!ty%!vI%!s5%S8q!u-,Q8h!s@'Q8k!#Wf$!v|%8q!yZ$Q8q!sk'60Q8np+02@!sn&reQ8rf0Q4lQ4kf9f0f1O2i2p1!+6\$pS8sQ4kQ4~pB1!s5$tf:!'d+$8uQ4{f3!s`&?!s`%!s['v!s[$o!s['wf@!s[&x!#M321!#M<9!#L_%ZO2S8y!s:&8BQ!+1?$!#M97!#M-/!sd%SQ3T!#9\$z!s]-!#M;G!#Lp&7!'eI55O2S8{f7!'%M,8|!sP,!sJ$6O2S8}!sJ1~O4!#N-$!t0?!s<,!sn$7O2S90O4S91!ss/O4S92!#No-!#OL4?!tK093!s5/!tC,K!sL1!t#$5!t81!#>9C!s=8g03XNS96!#=AUcQ8PQ5h!#<^&6S97!'d0GQ5^!s`$T!uv$!'d7$c!',=,!,;<-!'Nv$98!s,%9O1O2O3!sR-2Q5VO1S9:!yV$9;!&~4+8!#N&`!tq%!t6$6cO2S9<!#A7I!vi;!#SoVE!#SoS!tu+O7O6!ux`9;!xM0S9=!su`!'lU%`!vdJ!'koD!'k5,!w9n5`!#X&T^!w9-!#Rj+!#RnVi2q4__x!sF%qi2r4__x!sN%ri2s4__x!sV%!+Sp,!s%/8dQ5!+D0%S9>!#FG&!#:J'!#4T$?f5O2S9@!#:7'!#Fn&6!#:3&f4!#AJ'f7!#<o$~!sR07Q1OO3Q1`f6Q1df4!#AD$9A!#Ll%b!t7%B!#T?%9O2S9C!#Av'f7!sU$f8!t1%8!t12!s+P!#T[7!s+$q!s+$r!s+$sf0!#==%H!#Na%f!#=>%!s6'!'nN%W!s:$f9fQfSp+04[p+04cp+04gp+04oO!#He$!#I'-;i2t2z!+5X$!+8V$!#I'$!sP%t!#Dg12!$CD$fP!ur%P!s9$!#Dd$ei2u2H!y7%ui2v2H!yI%v!s+$V!s+$W!s+$S!s+$T!s+$!#JL~!#JL@60O4i2w2_!+0n$wi2x3Hxq!s3$xf1f0O2n2001!+$M$12!s/&Q8W!#k28!%h~$S9D!s3$!#J}&9Ef1O2!+2V$xi2y2!t0&yg03Y2Q8TQ8VO2ef7O6f3f2O>!,+12!#WL%Q!#W/-O7p+03F!#Wv4I!#Ws$7<!tb&a!tb&Ff8f4g03EGS9G!+1^%!$];/!u>%!,,V7f2!s{$!v0$7!'@<&p+01d!t'&HO2O2i2z2lo!uQ$zO2i2{2t!'mc${O2i2|1O!s3$|Q2cQ9G!tGI!#Z:&!tH/8YO!$Oh&z!s-&{!v6$!s|$!ssF!#uA$!sv+9D!sv,!#O_$8ZQ2d!#Mq&Q9FO2p+02mQ!#ms$!#m`$!#mM~4pQ8>Q!#lgC7LQ7!#q/$2!'LX%+04T!'D:~!'D:X!+PA&O:!,@9+!w^,!zy7O7g03dKQ20Q9!sE,J!'aJ6[!+L>'9IO2S9JQ5<g00ghS9Kg00i5Q!+vB6!s%~!s%`ZO1S9L!uE%MO1!s$~!s$2S9Np,2jz!#K{$9KO1O3S9Op,3Hzzf9f5Q8ZQ!+tW'9JQ3vQ2{Q9N!+W[$9PO1S9QO2S9R!|_$Q1`!#5g$9JO2O2!#VM2b!#VM$9SeQ9Sg03edS9T!t-&9R!~A$S9U!sk&c!sk$S9VO2!tQ01QQ4s!+P,$9WO2S9X!s_&YQ9VO2g03fOQ9UQ9VQ!s9$Q3{!~~'`Q1of!+9,$X!s4%!#Z`$g7S9ZQ1`!#8J$O1i2}1y!sM$}!sS%S9[Q9RQ9XQ3}Q!#@K41Q!t#0!s19Q!sS&3q!tC&U!tN+h8Q1Q!tK&4O2i2~1m!s]$~i301npB0130S9\Q9J!wK$qQ1o!v<$Q9QQ9Wg03h\S9]!+o,0!+o#$!tZ82s!+nS'f0O!#S\&XS9^Q9PQ9W!+p#J9NQ4!sq'4sO2Q3TQ1O!s7&!wh%_OBO<OBS9`Q8YQ8Y!sC&8YO2O<Q9ZQ9VO1O6!#\G2f!#j'7_!#j'~!#j''3!#j'13!#\>45!#\>5!#7]@p-0!vh,!#W02AQ!#},,!#V;&S9a!#jL7!#Ty5!+`J'K!+`a-!+`c$!#T~-b!'Xh`!+]a1VO2S9cO3S9d!+9a09e!#N-e!'YZ+9f!#N1d7P!sH'g038RS9g!uv\!u|19IO2O3S9h!s?'!s<$!{s$5hO3O3S9i!uE0g03CYS9!#OG7f5O6S9k!+;8W314__p1pB0131!z+01`Q1Qf0!ww&lf2O2S9mQ6OQ!+:|'3O2S9n!#6e+1Qf4!uQ$Q9WO2Q1df5!#Cy%oO2f7O!+;@Q31f0!#7|$2:Q9JO2!#vS':!#z;%;p+04Up+04Yp+04a!+;M~!+;MRO!w;%!#JV$g03iAS9pQ9E!#;V$g03jUS9qQ9O!#<@$rO3eO:!$Bq$!#@N$9JQ9O!sa$kf!#@e'K!#n\3Yp+01!&-1&Q8Zg00l^S9s!$:E&Q6xg04=cS9tg04?1S9uQ1o!+Ot+!+$6%Q6wO3Q5<!s}$OQ5E!~_%3S9vO3O1O4!sU21EQ6[!,OO+!s=&O2S9wO1g04?N!'~R8Q2bQ9w!+S[+!s_&f1f0O4O2O3Q!u1,!#pU%f2O1Q9tQ!u/$f1Q!t`+!yR$i322bs!yF$2!yR$Up,5Hpathp,4HmsgO4f:f6g03mJQ2iQ3hQ2iQ9p!vg39Hp!#|=%!vg$3fQ1dQ3bQ3f!#iI$0121!sW$!,Qv%Q3g!sl68[!#9~&!sl$!,6S'!vh$xQ1d!,7C+1O3Q9x!#jN+f!}3+MQ!,7k,!t&+!vA%S9yO3S9!#KC$!#@r'!,7f,Q9yO3!#:#$9z!,7d'!#Bp-f!}Q$1!~0%{!}_$p+01!%rD$S9|!#Bo'i!$,g%!#Bn1i!#Bn%}eQ9}!#<q2m!#<q7f!#<q~!#<q':!#<q1:!#<q4<!#<qH8cQ8gQ8lQ8mQ!#p$-A!#p$4B!#p$2B!#p$0!s5%S9~!#p$3B!#p$49~!#p$$9~!#p$3C!sn%:0eQ:0!#p$$8sQ8tQ!#oW,8vQ8wQ8x!#>x$!#7u0!s%-!#n_4!#?/5!#nB8!#>y%2!s<0!#m{$!#l2,93O4!#ls4!#mn18~!#lQ/:!+yE$92!#lI\Q!#kVJ8Q!#kV<;Q!#k<2;Q!#k4%:2!#k4N!#ecU7IQ5\!#kK&bO2S:!t>'Q!#>999O6S:4!$=dh!tE$76O2S:5Q9!$=o%!tP,!t0_:2!#jz/!sra3!'vi+8Q!'vY$:6!t$g!$?e$!uh+S:!subhQ5iQ:5!su+!yJ,!#Dw]^!uq&7IQ5^!#x{$\Q!uv,!y>::O6S:9!$?a-!#kuV!s+$!#bn$r!s+$s!#Dg$i334__p2!s4$3!#4%>!#kk'3Q1QQ9?f6!#5m,!$3?%f4!#jK&`Q1Qf6Q1VO2!'br'of8!$&-$::Q1`f7Q1df6Q1iO2O2S:;!s[$bf8O2S:<!#E~%:O2S:=!#;F+!sZ$!#kM&1df9!se&f?!$@}E!#kTU!#FK$!s+$3!#FQ'KfT!#=U,!s3$1`fS!#=H%!#9B%K!#:p%p!s3/J!#G-'KfSfTf9fRp+02Lp+04^p+04fp+04jp+052O!#FZ$!#l//!s+$!#l%6!v?+MQ1dfL!&Da$!#l6%D!vB&!u4&D!sC%e!s`$u!s+$!#k~~!#k~b!#Cv6|p+01!&4B&S:>f2Q9{O3eQ9pQ:>!#B-+!#B^'2f1O4S:?O3S:@!#CQ-Q:?O3Q:@O2O3ei343Hxy!{q$!+b$$!#[T%!#m9,12U01012112o12!#i|$pQ3kp+01eO6O7g00k@S:Ap+01KO1Q67Q!-4|%Q25O2S:Bg05JJS:C!s;%6[!#Gu$O1Q25g05KWS:DQ!-5WBQ6!~u$E!se/!s1'Q:Bf0g05LdS:F!spE!#J5&!tL$MoS:G!sZDf0Q6:O7!sa+5qQ:Bg02d8S:HQ!+L$4g04C5S:I!s>6DBS:J!u-&2b!s/%f1O2S:Kf0O3S:L!+JJ%:MO4Q1OO2Q!uKG!vt0Q!voG!-4`4Q:MO4S:NO6!w+<Q!w#QQ!vzI!tY7!vZ4Q!vU53O2S:Of2O3S:P!vU'QO4!wp-!t~Fg05O;S:R!s?$Q1oO2S:S!y4%OZS:T!wCF!+Q53g0532S:U!u;5L!uQI4O2S:Vf3O3!uN%O5S:WO4Q!+R#4Q:W!uh$:SQ!u:,!{y'PhS:X!xzF5Q2jQ24!+i{$5LS:Y!t541Og04n;S:Z!sA9oJS:[!u~52X[S:\!s>54AfS:]!sq4!xy7!vd6P!vdI6O2f5!va/^O4g050YS:!-$+3g051e!s5,!}C%`Q:^!s`%aO4Q:aO5O5O5Q1O!w9%!{sGP!ya%R2S:b!sUE:OO6S:cQ5P!t+MQ!t#G!v2+7O2O6!t-K24!u4%S=S:d!u4FU!w[F5O2f4O3S:e!x3I8O2f7!x3,g04ZGS:fQ2b!+\g+5TKO2S:gO8Q24Q!{YRf0Q3n!$:,$4O7i352g'pB0135S:hO9!,NW$!s-,i361ri371d!#;g$3600021113711!#;i%36O9i384outb!s6$8O9!x?{2!x?TQ!x:HQQ:fQ!vq$!u|/i394pouti3:2pon101139!uw':0!#eu$9O9!wKSQ!~k6:NQ:M!|}+n!$--&20101i3;3in!v{%;O9S:i!uvqp,1g!uw0S:ji3<3pini3=2pi!uq%<!uq'=!uq&<S:kO5Q:B!$w[>f0p!$wZ,]O:pB012~g05UcS:l!sX'!+px0!#=y1EQ:k!sl/\p,7MALLOCAQ2cQ!,1},p!$-O$fO3S:meQ:m!#^G2h!#^G7a!#^G~!#^G'5!#^G15!#^G47!#t:`!#\4'!,2-48BO!,1{+!#\X/g05W6!s-&_!sl$YO2Q5AO3Q5!$rJ?!,0oD!,0:E!#Z-87P!#S9:6O6!$BUEG!#sld!,/--!+I4[6K!$B`G!,/_%[!$B`+!#Uc_!#s:2oQ6MQ1MQ7S!#T^$`f4Q!$n='b!s:$!$n$%NQ1OQ3Mf5!,;g$:n!sK%:nQ5ZO!$n5[!#s='2>!#S--<!+J8$4Bp+04Fp+04W!$@<+O:!u^$!$4r~!$4rQg05XHQ2xQ2}!$|5$:!$l?0e!#3~%peQ:pQ9T!sQ&9M!vb%45Q1RQ6DO1S:qO2!,v}9}Q45Q49Q9MQ:q!$&>%:qO2O<Q3tQ:o!sp&6iO2S:r!skB3VQ6i!sk&6iO2O<f1O4Q:rQ!$`6$!$_{~4pQ8`Q!$_=6!+S^B7O!,=Nk!uk$!#ba2!scK!w=$!#g~+!+S2C`f0!t?$!+ZX$:qO!+Rf245fGO!+Rc~!+RcVS!#{X&!s+$TO4g05Ymp,!-]3G!-LV=!#>G%!#=`+p,6cpc_ofQ3?O1!-<?-!s7$Q3TQ6QQ3!$_'$Q2cQ:EQ7<Q8U!#TP75yf0Q5<Q2g!,O0-!#Wc$4!$kh$:sQ2c!#@I$!#F5$012U00S:t!#F5$S:u!uR&2StQ6\!%rM&!s%8EQ1:f7Q6f!,n|,!s+Di3>2a0!t<$>!sP<!tQ37<!sQ;!vk0!sW,6W!wo'!u|%M!#~D$!sQ'f4!#Gf+0O2S:v!#u1%!uI$1!${9$!#}j&0!#p`$w!sI&NQ1O!sA2x!s?'Q!s?-Q6:O2!-fs,aO1S:yO2S:zO2S:{Q1Mg05[IS:|Q20f2!sa2!%KL$!+5k&!tj&oQ3vQ2yQ6Y!$<v$Q6:O3S:}g05\SS:~Q20f3!so'1O!$$8%!w3$2O2!-6;+!#dm&!sQ-!,0o$;0Q!-5g+!sD-O!$J%&1Q8UO3S;!%9$'S;2!sC+UO2i3?3a!+{Q$3?!s;$i!wu+136S;3OHQ5}Q1o!{b1Q1o!z&@!s%e=Q1>Q6\!yr-1og002[S;4!}V$O1Q!-}r,Q1@g05]`f6fWfPfVO4S;5Q!-X4\f3f6f5f7Q2cfWfUf4O@S;6!z0&P!|S$S;7!wi,!$'C&!,_+$7!-dN$5_1S;8Q20f=!#fb$g05`:S;9!t1%9!s;%!#6c&i3@1B!#fD%X00012013@130i3A3pa!~Q%A!#g{$;!#na'!$xz$fZO2!#4>3!x^%;!zI&1p!sQ&[O!%<v$!#oS$;<Q1Cf=O1Q1Af8O1Q1Bf9O1Q!%,Q%f;f?O3S;=Q!-Q=%f<f@f`f=O5S;!%=^$!s{$aO2g05aKS;?!sM%=!tL%@!-5-0!-W2$!,,/$Q3TO2Q4=O2S;AQ1`Q6Qg018dS;B!sL%?!si%!-KS&!|Z%2iQ!-YI%f@O2S;DO2S;EO1Q3v!#6x&O1S;F!t^$bZS;GO2S;H!%F~&fAf@!v/$FQ1Gfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfgf!/%|$?!%I->!#8L,:EfD!#5[31@Q6WQ!{>,!{H-M!u/+0Q1?Q4l!#6F%1F!,11$EaS;I!$4E$!{N0!{a_1O9S;J!#;i&!#7--lfkfjfi!vT$!vD7JfIfKfH!#;;%:uQ;3f4f3f0ORg03HIS;K!t1&!yM&kO2fHfKg03I[S;Lf0O1O6!#4M%kf1O5!#6I%5FQ2tO1S;M!yZ+0O2S;N!s5+FO2!$-n+dQ!yZ'FO2Q6QO2!s7+!s]$OO!%|f'oQ!/$%%!s@%P!s5+!sw,EQ6Zg016]S;Q!sQ-RQ!s5'!sQ+2x!za2!sO$SO2S;T!{l'!sC,FO2S;UO2!zv+2O2g01=HS;V!w~'!%'5$;UQ;SQ2c!#>{/3Q!#>]:;WO6!#8?&O2O2i3B3Σ!#84$BO2i3C3cf!s5%Ci3D2!,4O$3D!#8C$f@O:S;X!#zHI!s+\i3E2cfpB113Ei3F3PMc!s3$Fi3G2Σ!s2$GpB112zi3H1!#{2$Hi3I1!sN%I!sB$~i3J2f!s8%Ji3K1F!s1$Ki3L2t6!s2$Li3M2t5!s2$Mi3N2t4!s2$Ni3O2t3!s2$Oi3P3s1!#|9$Pi3Q3s10!s3$Qi3R2s9!s2$Ri3S2s!$D1$Si3T2s7!s2$Ti3U2s!t<%Ui3V2s!t<%Vi3W2s!t<%Wi3X2s!t<%Xi3Y2s2!s2$Yi3Z2a!sn%Zi3[2a!sn%[i3\2a!sn%\i3]2a!sn%]i3^2a!sn%^i3_2a!sn%_i3`2a!u7%`!s+$>i3a2s!s8%ai3b2s!uH%bi3c2t!s\%ci3d2t!sJ%di3e2t!sJ%epB112{i3f2gp!s8$!wp$2Zi3g2ra!s8$g!}\$of0Q6kp,5HcpcmO6!#>$T!s%P!#>U6Q!#>P:Q;5Q;6Q;7Q;:Q;;Q!#;2:;=Q;>Q;@Q;AQ;CQ!#8|{Q6k!#8},!|q~!|q&!wm$E!s+$!{}%!|^&!s2$H!s+$!|T&!s2$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$!#Y5$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$!zy&!s+$!y}%b!s+$!~@%d!s+$!z[&!s2$!zU&!s2$gg05cj!#<rF!#e`$!#<ujQ!#<p8!#<17!%_F2!'6F%;YO2S;Z!%_L+!%_C$p!%_2Q!$p{/S!$lg$!#<z5Q!#<u1Q;Z!$Qz+1SQ!#<w=;MQ;NQ2vO3S;[!#<]3p,!-sk$;\Q6QO2S;]Q;OO2S;^!#<]+;PQ1sO3S;_!#<K'Q!#<:+!sh+`O3S;a!#<C%!#<+%z!#;p+S;bO2S;cQ!#;q22n!#;q%!#;K0S;!'e2%3B!s-&C!#;:-!xz7!%e]>!$&E-2Q:iQ:j!#mx4f1Q28f0O:i3h2c!#<R$h!tD,2pp+01^f0!y&3!'PW%;eO2S;f!%eP0Jp+01Fp!&:;$!%eV&}fy!%eZ+!yJS!&Mi$fUp!%RZ&Wp+01N!$oC-lo!%g]-Vp+01a!%E1%g05e=!sW$!u<$KQ;fQ8ZQ2hQ1!--`&6`O2S;gg05fQS;hO3Q3cQ1N!--~&KO2S;i!zG'fO2S;jO2S;kQ3!%?R-pQ;iQ1R!,RZ$!#L&$!-NX$:zQ;!$<R$;lO2!%QK%6_Q1o!tT%f0Q;h!$S-%og05gbQ;gQ3mQ6_Q!%CK$!#b$~!#b$2tQ4wQ4xQ4y!#b4;5:Q4vQ!-H3$!%P53!$K\$!#b<+!-=}\!-BH7!%7W'!s;2!s+$!,Vn&!$q4;;mO2S;n!$E,&;o!tWA;nQ5iQ!->J,!#c$:!#3n&OQ!t0%pQ1NQ;m!-5h%f!-3$$9S;q!s/$!#k<$!#bS$!#bwLA!sb-!%NSy!u;'6_O2Q1NQ6_!u8&S;reO2O6Q87Q;kQ;!%YQ&1!%YQ$Nf0!-8;/!#3+$g!#3+%sO!#Zp+o!s_&;e!s_%Q1Jf0!sB+!{T~!{T:!%XZH!$m/,!$lAD!$kSD!$j~p!#k3DiQ!%W}'!#uHT!u|-!$i9&9nQ1Nf4Q1Qf5!xR&tO!$hpMf0!#tM'>!$h]%?!$hX']p+04eO!-Aa$!%WY~!%WYR;jQ3mQ;e!#7:~!#7:itQ!-G{-p+02Ap+04O!#<0'`p+04h!w'0!#4C~!#4Cg;e!#4C$;e!-E?+O6Q;iQ3mQ1J!w]~!w]j!#w,t9d!,Jl21\!,Jl,!#3JN!#==\!%sy';u!#49F!-S`1!#xBENQ9lQ1^O2Q7S!x}+!%_Y'!-Q#8!#x[$1Jp+04d!{S%!%6n-!{S~!{Sc5!{K$1J!{K/O3O4O5Q8Z!%?X5NQ2cQ;f!%?X-Q34!%2g$2eQ33p+02n!s4$pQ32p+02j!s4$rQ31p+02!#G5$wQ!,]r$b!$6i%!s$'Q3qQ1:Q6fO2g05i8!#md<Q;8!$w#%R!#mM$Q!#m]%p,2Σ!#m`0!#m[6pB013A!#GG'!#>`%!%=s%1df0!#mU7!#>x~!#>xe1!$8>,!&'u48z!&'5$;vO3S;w!$m]G!s+48{f5!$mY,!s2;!&'Z>!-gq25Q6?!&'ZI!$eME_Q8Q!$eB$!$m+%TO2S;x!#4SJK!sHC!&$yD!&$D-!$-l\!$gb&;x!#6`5!sfK8R!v+$!#Bm1!$gvZQ!z#2!#t6$!$yt$f3O2Q7!#6,$bf2!$96%`f4Q1df5!$fA&`f5Q1d!$gS$3!%,B%O!$99]2q!#?_%!/Au0!}r4p+02>!#@,'_!#D,1p,5HlenE!$9W~!$9WXQ;jp+01dO6!#4V0!#UZ%f0!#zX-y!#4L&b!sM$!${F-Q;s!${D-!s5$!${B&!s3,!${=,!s;'Q8j!#AJ+1p!#N&%!'|n%;z!${1$;{!#Ab%{!$F&/g05iYS;|Q!sN&Q1N!%p2%2S;!/qi$!s7%!s}'!'w]%;!$|B$S<!&%p$Q<0!sZ$!s}-j@S<1Q!sN&Q8d!u[&8f!so&j!so%<!#}o,!sb,fS<3Q!sA'!sb+1pQ;Y!s:%;Y!v#,f!s<+!sJ%!t-%!'lM%<4!sA+8bp+01m!w<1p+01n!%#\11n!w@,!s5/!%#Y0!s=&!wD2p+01!-s&%<!%wD$Q<!%?Q0Q;|!sK,Q!w'1p+02!yF%S<!-Ku%<6!vx0Q<1!sK,!vu/p!&+2,!vj+Q<3!s>-!vg-p!&@%'!s0$!vk-!s@,!s~$NQ1of5!%u<$Q!-|d%!v:%8jeS<7!#h8%`!,h=%!#UP%!sH$f=Q!sF1!%_Z&!sh'!$Be,26!$Be$<8eQ<8!#4s2!$M4+!$Lh%kLS<9!s1%l5Q1o!$Xm'2S<:Q!-XH$!#<>$@!$Mb&BQ!sX$Q<:Q!%rG$O3O3!sz+!%rw+!sL,@!sl+5B!sZ+Q5>Q;vQ5DO2S<;!u=$!#=5@6?!#<W78{!%C`0!%''~!%''A<O2O3Q7I!%&nd!#IfIc!#^|,!t6B!ula!uf%8Q!&1@$<<!uz=!%;4$5^!%qxj7I!%'&9!v=B!%o[/<=!#>Jp!$~n0!%k[$5O2f2!$~u2!,r~%!&-w%!}c%!sc'Q;t!sd,6!#?;$!%l;14!#;3$<>Q<>!#>pZf5f<p+028f4f;f:f2fAp+04K!&@3/!$F|$Si3i2H5pB213ii3j2!-uC$3ji3k2q!s2%ki3l2H8!s2$li3m2H7!s2$mi3n2H6!s2$n!sh%!sz$u!s2$6i3o1q!s1$o!s=$!$},;S<?!#>F+p+04Rg05lV!#n:+p!%`p$g05mj!s<1SO3f!#>y1!&qW%p+01Op,!&?G$4!wa$!/c]+!&3q%!#Cg$!#6r%S<@Q1mO2Q;!&e$%!#L|+Z!sy,!+@U%;e!sz4Q;eO2S<!/_&,!#@3&1mO2S<B!#<w,e!#9b+S<CO2S<DO2S<EO2fIQ8ZQ1tQ<Ep+045Q8ZQ<AQ<D!#NR~!#NR_!#Y{2!&?pa!%2{'7IO3S<F!%2s0!~iH!s[%<<O!$R$H!~`/!~Q-!y1%!~%$6NO!%1z&1!#Iq$SO2!}A;!%hi$>Q1u!%hl'L!$Q#%!&J<~!&J<SZQ<BQ<C!yn~!yn^!#`h3!-4CadQ!%~Z0!#;GL5l!&Uq'!sf+!yhI!y_,<@!#8`$!$Em$p!~[$f2!yY7f0Q1m!#O3$+04U!%o<~!%o<XQ<?!#]b'!#Nz+!/sy/+01N!#_%$loO5e!#\o1f0Q!$Ii%!$+%&<G!#\f~!#\fd!zJU8F!yxJl!ym0S<H!ypR!#4N%1`Q3pf2O2S<I!yj8<G!#Uw%6HceilE!yn~!yn[!yc,!xs%!$gs%{Q4;!%p{$<JQ!/]^,4>!#Sn$<K!/Sn+!$gA8<JQ<K!/]AP4B!%l8%9_!/\y04DO<!z]~!z]Q!%RtM!#dW'8CO3O3S<L!%k32<MQ!&BIF94O4S<N!%S=1!#NT'7Q90!&@J$!%SJC!t,88}O4S<O!&A?2!s27!#d{bh!#dp,!$-r&98O1S<PO1S<Q!#Rn$R!#e,I!#rOV<R!tQ-!tN$!tI%S!tI%T!tI'!%Rtj^Q<T!#:g1!s}`!%Qu-!vg+6DO1S<UO2Q5_!#Ov'S<V!t8C!%QXD!%Q',!udI5h!#=M3O!%P?s!};<!#Oo$6O2S<W!#J1$f7f6!%Ov/2f7!#g~%1`f6Q9oO2S<XQ9BQ9!$]Z%f!#]V$!%n0A!#O~I!s+$!%O//f0Q4MQ4FQ4?!$$l->!#5F+>f9fCfD!#gv1!&;S5!#95~!#95?!%n\+7Q1oQ3P!wC%f0Q;\!#?>~!#?>]!%VU$!#7eK!&Sc,;wO3S<YO3!#u2R!&R\,90!%c4/<Z!#6b4!#8C23O4S<[!#7j,<Nf!&Rs1J!s{1\f7Q:!&z#`:4!s@<9!$&?^!#6n&5W!#6f$]!#5b'!szc2Q<U!sz%!$'K'<_!s}Y!%|Y,!#_T%n!/YV&PO2S<`O3S<aQ<]O3Q<^O!%cg1!%2f9;O6S<bO7!s$'!#6pB!%2qf!#xza!#9Z%^!#UVP`!s[0!#8CuB0133i3p4__p3!s4$p!~3B1Mf7Q1Mf8!#a[+5O2S<cQ1MQ!#8p&!&#a$Q3Qf5O2!#aV&f9!#\}&O2!$>0%!#yp$7!-Ls$`Q3Pf5!#y[`!#8i4!s+$!$al$pf0Q3zQ4IQ4G!06E/!06Z$Q1J!06L/!#9=,;\fC!#z%34HcrEO!#8f$!#KG~!#KGR6Qp+01b!#KG-!#K1%3Q;FO2S<dQ;!'#g'Q43Q1R!#pF'e!sA%!&;q<9[Q<dQ<e!&;G_9\Q43!s%$8Q;F!tN'Q!&:XM9^!%,E'!sd'!&9d%!uB,fO<OBQ;GQ;G!sC&;GO2!#Lg~!#LgT!s%/!vn7!#<4,<Y!#;sL:1!&eN0<ZO!&g7$!#;D/!#L&9{!#Ks~5\Q!&bfK!#<?m<b!s@;!#9Z9<O6S<g!s[R=O6S<h!#;YG!#;J$uO2S<iQ9<!$4w-<QO2S<j!#8D&!#;,K!#Kcf!$5%b!#N`'j!#N`;!#LbH!$ZD'!~'&k!#Lr~!#Lr&B013!#;M%i3q4__p4!s4$qi3r4__p!sx$3r!}nH<W!#;m&f9Q1Mf:Q1Mf;Q1Mf<!#do&uf7O2S<lf5!#;`+!#M[$5Q!&bh,6O2!#M_+5f9!#<A$!#Mo+!vC'!#Mtz!#<1-!s+$!sJ$3r!0F0%LQ3K!#<C$Q3wQ1JQ3y!#<%-GQ43f>!#<-7lvEO!#;J$!#N@~!#N@Sf7Oh!$p27!$pE~!$pEI!+rm$O2S<m!$pBoV!$pBL<m!$pB,V!$pB'S<nO!$pE-!$n6@!+D5%3!v`~!v`4<4O2S<o!vVpT!vV55f4!vV9o!vV-T!$sr42!$sr$!$sd$!$s?$!$s1$!$rl$!$rQ>!%/D-4!%/D:!%/A0!wa%!$rJK4!$rJ;3Q28f2O:f0!x,|!{R~!{R&7f6!wz$!{&-4!wUi6!wUI!vP/1!vPL!%:J]2O9!#3uEo!#3u'p!wIpW!wI58f7!|E02!|E'p!|E-W!|E55!$}9-!%:s&1O2Q2!%L[&`Q;]!%:e'1!w4+!%:b/1O2Q1s!%:V,!%:B'1O2Q;`!%:E91O2S<qO2Q;bO2!y#7<q!y#37!y#G!}NL8!}N<7Q!1;@+!yo&3!yo~!yo+4!yoG21!yo+r!yopY!yo5:f9!yo04!yo'r!yo-Y!yo57!yo74!yo<4!yo94!yo<4!yo?4O2S<s!yo?s!yo3:!yoI!uH35!uH<5!uH95!uH<5!uH?5O2S<t!uH?t!uH3;!uHE!|7L<!|7<;Q!1Cm+!v807!v8<8!v898!v8<8!v8?8O2S<u!v8?u!v83>!v8G!u+39!u+99!u+<9!u+?9O2S<v!u+?v!u+3?!u+C!x<L@!x<<?Q!1HG+!ut0;!ut9<!ut<<!ut?<O2S<w!ut?w!ut3B!utE!tk3=!tk<=!tk?=O2S<x!tk?x!tk3C!tkA!w_LD!w_<CQ!1LD+!u[0?!u[<@!u[1;E!uG<;D!uG3F!uGC!t;3A!vp?AO2S<y!vp?y!tO3G!tO?!vnLH!vn<GQ!1OP+!u?0C!u??DO2S<z!u??z!u?3J!u?A!t36EO2S<{!t3?{!t33K!t3=!vJLL!vJ<KQ!1R8'!t{4G!x}$!tx;!sL'HO2!u%3N!u%>!/=A%fI!#BP~!#BP&J!#BPG!+G1&S<|!#BPoo!#BP4PfO!#BP/J!#BP&|!#BP,o!#BP4MfE!/:11!vPzK!vPHH!vP+}!vPo!uA$!vP2QfP!vP0K!vP'}!&uz,0!vP-S<~!vS&!/=I,fJ!z,07WfN!/=<;<~!s\+K!s\3O!/=9I!}3/Q!}3<PQ!-/o$f!{g'!x@wM!x@H!+J}%2S=0!x@p2!x@5SfR!x@0M!x@&=0!x@-2!x@-!wU+M!wU3Q!/:I&!vWwN!vWH!+LE&S=1!vWp3!vW5TfSf1!vW-!%L^&=1!vW-3Q;Lf1!vW2N!vW1ZfR!+7zA!z~/U!z~<TQ!1`]$f0!wGxP!wGHM!wG+2!wGp5!wG5VfUf3!wG-!'o|&=2!wG-5Q;Lf3!wG'!v5vQ!v5HN!v5+3!v5p6!v55WfVf4!v5-Q!v5'3!v5-6Q;Lf4O1!0:L+fR!zT1]fV!zTNY!zT<XQ!1gL$!#r1$f0!wHuS!wHH!/>M$O!zTq8!wE5YfXf6!wE-T!%O@42!/9e$O!zf/9Q;Lf7!wW0U!#Br0EQ1Ff8O2fYO5Q!,;]=!s/~!s/8=Q1=!s/$>Q1>Q!/0`'!#P2%FfK!+Df72e!{x+4!+H#,Af@!-=@&!2$_&!-Cw&!woS!,gK$f3OOf2g03<<Q6`O1S=5f1Q6mf0!+tg21Cf1!#m$$!zJ^hp,1cf!t+$!#HP,n!#HP:Q!us$!1]m0!'PI1fmp+02Mf0Q=4Q7<O7Q1Mg04EPS=6Q20Q8U!sF&O4!&5|CoQ!&5o0?Q!&5\&!&5I$:{!s+$|Q20f1!uj&!&4n;:}Q!&4O$!&5@'!&4O4!&3],=7O2S=8!#C6%U!s>'O!$ql&iO2i3s3f!%du%sO2i3t2F!s4%t!sz&L!s-&M!s-&N!s-&O!s-&Z!s-&!,4V%3!$Jo%3!,K>%3!,W9%3!,cV%3!,p=%3>!s-&!-?f%3!#xa&e!#5WK]!#5W;\Q!,}O$f2Q!}f~!}fmM!}f9g!}f+9!}f~!}f&Q!}\~RTfj!}\$o!}\2p!}\=9!}\Dop+02Of0Q=9!}\'Q!}W/O!}WHq!}W%!|5A!zX$s!s-&!|$~!|$;Q!{&~!{&jN!{&9h!{&+:!{&-B!{&~!{&}k!{&$p!{&2q!{&=:!{&Dpp+02Pf0Q=:!{&8P!{&Hr!{&~!{&j!#7|Ka!#7|;`Q!-%L$f!/3_~!/3_@!{oGP!{o9j!{o+;!{o-D!{o~!{o}m!{o$r!{o2s!{o=;!{oDrp+02Rf0Q=;!{o8R!{oHt!{o~!{od!zq~!zqbQ!zq9k!zq+<!zq-EfA!zq~!zq{n!zq$s!zq2t!zq=<!zqDsp+02Sf0Q=<!zq8S!zqHu!zq~!zqb!#7ZKe!#7Z;dQ!-,I$!#7Z~!#7Z<!{^CS!{^9m!{^+=!{^-!-iH,!{^~!{^sp!{^$u!{^2v!{^==!{^Dup+02Uf0Q==!{^8U!{^Hw!{^~!{^\!z`~!z`YT!z`9!$Ni'=>!z`-HfDf@!z`~!z`yq!z`$v!z`2w!z`=>!z`Dvp+02Vf0Q=>!z`8V!z`Hx!z`~!z`Z!#78Ki!#78;hQ!-1F$!#78~!#783!{MCV!{M830!{M+?!{M-!-l+,!{M~!{Mss!{M$x!{M2y!{M=?!{MDxp+02Xf0Q=?!{M8X!{MHz!{M~!{MT!zO~!zOPW!zO9!$Jy'=@!zO-KfGfC!zO&?!zO~!zOqt!zO$y!zO2z!zO=@!zODyp+02Yf0Q=@!zO8Y!zOH{!#jQ1@!#jQ$=7!zO+!za~!zaC!#7$Km!#7$;lQ!-5U$!#7$~!#7$&!{NCY!{N93!{N+A!{N-!-nz,fA!{N~!{Nqv!{N${!{N2|!{N=A!{ND{p+02[f0Q=A!{N8[!{NH}!{N2B!{N~!{NN!zP~!zPGZ!zP94!zP+B!zP-NfJfF!zP&B!/d}$!zP~!zPkw!zP$|!zP2}!zP=B!zPD|p+02\f0Q=B!zP8\!zPH~!zP2C!zP~!zPL!#6pKq!#6p;pQ!-9v$!#6p}!{=C\!{=96!{=+C!{=-!-qZ,!-@y%!{=~!{=ly!{=$~!{=1p+01@!{@=C!{@D~p+02^f0Q=C!{@8^!{@Gp+01A!{C2E!{C~!{CF!zE~!zE>]!zE97!zE+D!zE-QfMfI!zE&!-Ss$!zE~!zElz!yR$+01@!zH5A!zH=D!zHC!sy$p+02_f0Q=D!zK8_!zKKB!zK2F!zK~!zKD!#6`Ku!#6`;tQ!->Q$!#6`t!{8C_!{899!{8+E!{8-!-tL,!-Ug'!{8~!{8j|!{8'B!{85!$e3;Q!uo$!{8DBp+02af0Q=E!{88a!{8KD!{82H!{8~!{8>!z:~!z:5`!z:9:!z:+F!z:-TfPfL!z:&!-Wh&!z:~!z:j}!z:'C!z:5D!z:=F!z:GCp+02bf0Q=F!z:8b!z:KE!z:2I!z:~!z:<!#6DKy!#6D;xQ!-C2$!#6Dk!{#Cb!{#9<!{#+G!{#-!-wD,!-wA,!{#~!{#g!#=L$!{&&E!{&5!$r&;Q!ur$!{&DEp+02df0Q=G!{&8d!{&KG!{&2K!{&~!{&6!z+~!z++c!z+9=!z++H!z+-WfSfO!z+&!-l++!z+~!z+kA!z+'F!z+5!$w_;Q!ur$!z+DFp!1Vh%=H!z+8e!z+KH!z+2L!z+~!z+4!#6$K}!#6$;|Q!-G_$!#6$b!zqCe!zq9?!zq+I!zq-!-zB,!-z?/!zq~!zqiC!zq'H!zq5I!zq=I!zqGHp+02gf0Q=I!zq8g!zqKJ!zq2N!zq~!zq-!ys~f!ys9@!ys+J!ys-ZfVfR!ys&!-oL,!ys~!ysjD!ys'I!ys5!%+-;Q!ur$!ysDIp+02hf0Q=J!ys8h!ysKK!ys2O!ys~!ys+!#5^Jp!#V/$!#5a8p+01A!-NY+!#5gY!ziCh!zi9B!zi+K!zi-!-}I,!-}F0!zi~!zihF!zi'K!zi5L!zi=K!ziGKp+02jf0Q=K!zi8j!ziKM!zi2Q!zi~Z!#5VV!ybCi!yb9C!yb+L!yb-]fYfU!yb&Q!#<D/!yb~!ybgG!yb'L!yb5M!yb=L!ybGLp+02kf0Q=L!yb8k!ybKN!yb2R!yb~Z!#5ENF!#5E>!-O~,!#5EP!zXCk!zX9E!zX+M!zX-!/$P,!/$M0!zX~!zXhI!zX'N!zX5O!zX=M!zXGNp+02mf0Q=M!zX8m!zXKP!zX2T!zXy!yQll!yQ9F!yQ+N!yQ-`f\fX!yQ&T!/:1a!yQ~!yQ5J!yQ'O!yQ5P!yQ=N!yQGOp+02nf0Q=N!yQ8n!yQKQ!yQ2U!yQw!#4{NJ!#4{>I!-Ws+!#4{G!zGCn!zG9!%D_'=O!zG-!/'W,!/'T0!/;EW!zG~!zG3L!zG'Q!zG5R!zG=O!zGG!vN$0f0Q=O!zG730!zGKS!zG2W!zGq!y@co!y@9I!y@+P!y@-cf_f[!y@&W!/<]c!y@~!y@3M!y@'R!y@5S!y@=P!y@GRp+031f0Q=P!y@81!y@KT!y@2X!y@o!#4YNN!#4Y>M!-_|+!#4Y>!z6Cq!z69!%I>+Q!z6-!/-R,!/-O0!/=qY!z6~!z61O!z6'T!z65U!z6=Q!z6GTp+033f0Q=Q!z683!z6KV!z62Z!z6i!y/Zr!y/9L!y/+R!y/-ffbf^!y/&Z!/?1e!y/~!y/1P!y/'U!y/5V!y/=R!y/G!xl$4f0Q=R!y/84!y/KW!y/2[!y/g!#47NR!#47>Q!-h5+!#475!y}C!/;Z83!%Nn+S!y}-!/4%,!/3~0!/@B[!y}~!y}/R!y}'W!y}5X!y}=S!y}GWp+036f0Q=S!y}86!y}KY!y}2]!y}a!xvQu!xv9!-{U&S=T!xv-ifefa!xv&]!/AQg!xv~!xv/S!xv'X!xv5Y!xv=T!xvGXp+037f0Q=T!xv87!xvKZ!xv2^!xv_!#3mNV!#3m>U!-p`+!#3m+!ylCw!yl9!%UV&S=U!yl-kfgfc!yl&_!/B\j!yl~!yl+U!yl'Z!yl5[!yl=U!ylGZp+039f0Q=U!yl89!ylK\!yl2`!ylY!xeHx!xe9R!xe+!2rX,flfhfd!xe&`!/FMj!xe~!xe+V!xe'[!xe5\!xe=V!xeG[p+03:f0Q=V!xe8:!xeK]!xe2a!xeW!#3KNZ!#3K>Y!#3K%X!#3K$!y[@z!y[9T!y[+W!y[-!/<j,!/<g0!/Cr^!y[~!y[+X!y[']!y[5^!y[=W!y[G]p+03<f0Q=W!y[8<!y[K_!y[2c!y[Q!xT?{!xT9U!xT+X!xT-ofkfg!xT&c!#8r0!xTT!#n\%OOf3!xT~!xT&Y!xT'^!xT5_!xT=X!xTG^p+03=f0Q=X!xT8=!xTK`!xT2d!xTO!#3%N^!#3%>]!,7f&!#3%$!yJ7}!yJ9!/8/&S=Y!yJ-qfmfi!yJ&e!+IA&!#F-$!yJT!#|\%OOf5!yJ~!yJ&[!yJ'`!yJ5a!yJ=Y!yJG`p+03?f0Q=Y!yJ8?!yJKb!yJ2f!yJI!xC6~!xC9X!xC+!+UR,!/Gy-f!/N$kf6Q=5f2!xC;2!xCg\!xC'a!xC5b!xC=Z!xCGap+03@f0Q=Z!xC8@!xCKc!xC2g!xCG!~_Ob!~_?a!~_&!4[@$!y9-p+01A!y<9Z!y<+[!y<-tfpfl!y<&h!/q$$!#E4&!y<T!#z2%OOf8Q=5f4!y<;4!y<g^!y<'c!y<5d!y<=[!y<Gcp+03Bf0Q=[!y<8B!y<Ke!y<2i!y<A!x50B!x59!/DX&S=\!x5-ufqfm!x5&i!#7j0!x5T!#jL%OOf9Q=5f5Q6mf1!x565!x5g_!x5'df1!x53e!x5=\!x5Gdp+03Cf1Q=\!x58Cf1!x5If!x52j!x5%!,/+0!x3,!~CMf!~C?e!~C&!4ey$!y-+D!y-9!1\t$!&-:-fwfsfo!y'&k!/qp$!#D=&!y'T!#wc%OOf;Q=5f7Q6mf3!y'0!/q[<3!/I6&S=]!tm-xftf!&0/%!#R?$!#4'+!tmT!#e8%OOf<Q=5f8Q6mf4!tm,S=^Q1F!&0>&!~A$!&0A43_!tu+_!&0D+3G!&?~'!/L,'!,R{$!&<N/p+01h!&dS%Cf;!|%ge!|%'jf7!|%3k!|%<!uG/a!uG+`!|>Gjp+03If7Q=`!|>8If7!|>Il!|>2p!|>%!&+r78!v1&!&+rD!,<K'!&+r>!}H5S=a!}KQl!}K?k!}K&jO:S=b!&9g$i3u3HC'pB113ui3v4Haft!s4$vi3w3ms!tw%w!z>/b!&;x&]!z%-FQ;LQ=^!z&3c!&7K4!|v,=_!|a-yfufq!|a&m!#8W0!|aT!#h{%OOf=Q=5f9Q6mf5!~P-2p+01g!{Y+:!{Ygd!{Y'if6!{Y3j!{YH`!{Y+c!{YGip+03Hf6Q=c!{Y8Hf6!{YIk!{Y2o!{Y>7!{YL8!{YY!#?0%!#46$=aQ=bf0Q!,$C&!wjch!wj'mf:!wj3n!wjHd!wj+d!wjGmp+03Lf:Q=d!wj8Lf:!wjI!&:92s!wj>;!wjL<!wjY!wOei!wO'nf;!wO3o!wOH!&AV+e!wOGnp+03Mf;Q=e!wO8Mf;!wOH20!wO2t!wO><!wOL=!wOW!#8gM20!#8g>o!#8g%nO:f0!xHbk!xH&20f=!xH221!xHHg!#D<+!xEC21p+03Pf>!sg0!&4u&!xW8Pf>!xWI3!xW2w!xW>?!xWL@!xWY!ut92p+03Qf?!ut0i!ut?Qf?!utI4!ut2x!ut>@!utLA!utU!{KO4!{K>23!{K%22O:f0!vm84p+03SfA!vm0k!vm?TfB!vmI7!vm2{!vm>C!vmLD!vmW!u81UfC!u8I8!u82|!u8>D!u8LE!u8S!x}O8!x}?7!x}&!'5p$!v1/WfE!v1I;!v11p!%N<$!v4<G!v4LH!v4T!t|F<!t|5A!t|>H!t|LI!t|Q!x0O<!x0?;!x0&:!~/%!uo<>!uo5C!uo>J!uoLK!uoK!te8?Q:K!te2D!#4$$!s}-!,SI'!,e\-!s>$!s<&;0Q:z!s4%!u5%!tc/!u5AL!sP'2!,dgL!,eZ%2!,dd52!+p?,!,dd$!uw/!xbM@!xb??!xb&!'27%!vr3AQ:O!#Zm$!s>,Q:V!s4/!&~Z<p+02=!&~]$:tO6!#A>`2>!#A>&CfP!#A>-f!#A;G4:!#A;8!yB,J!yB17!yB%S=f!yE47!yE-!x8,7!x8&S=g!yX2!sI3!yX=R!sP'8!yXM8!yX=8!yX<S=h!y[Mf3!yX?!$ov%2!0@v'i3x5Henv!,T~$xi3y3LK!'^&$yi3z3ri!/&N$z!yQB<!yQ%!,t>44Q!,t>'!yld=!yl'BfO!t965!t9,!yd09!ydCI!yd16!#4$96!ya86!xA'!y^1P!sF2!y^=!z0/!y^A=g!yN67!#4$?MQ=fQ=h!yT@!-Neu8Q!-Ra4Q!-R\7!-C]H9O2f0!-C]&S=iO!-RL~!-RL6=iO4S=j!-RL~!-RLo;O2f2!vO,k!-RFRQ:S!ts$!-R/WQ!-R&]<O2!-R#/=lO!-R#7=l!-R#9!-DzT!-Qu6Q!-Qp7Q!-Qk4Q!-Qf4Q!-Qa~!vC$>O2S=m!-Qd/=nO4Q!-Q_4Q:`Q=n!sH%oO4Q=o!-QLYQ!-Pv~f?O2S=p!-K`w!w+6!-PZI@O2S=q!-P]-!-LS7!s-'!-OG@!s-$!-O?}:!-O?x=k!uj8!#?D$!-O1z=jQ=i!-O19!t6$;O9!#@\1!#|V%:p+01L!#=e09!#=e9:!#=e7:!#=e8T!sF2!#=e<U!sP';!#DEL;!#Ee'r!#=x5;!#=x;!uJ4;!uJ-=r!u:2U!t=2!u:=V!sP'<!u:M<!#FY<<!u7:!#?|~!#?|6<!#?|q=!#?|0s!#?|~!#?|8sO4S=t!#?|~!#?|f=p!#?r-u!#?r~!#?rf=q!#?h0v!#?h9v!#?h~!#?h~!#?heBO2S=w!#?h0x!#?h<x!sH%yO4Q=y!#?h~!#?h[CO2S=z!#?h~!#?hUDO2S={!#?h~!#?hd=m!#?^wu!#?^~!#?^:tQ=s!#?^E!%<7%2!%<7%!#<o-=!#?;7>!#?;8X!sF2!#=#<Y!sP'?!#=#L?!#?;'|!#=&5?!#=&;!#>{$|!tz2Y!s}2!tz=Z!sP'@!tzM@!#>{<@!tw8!#>y~!#>y6@!#>yqA!#>y0}!#>y~!#>y8}O4S=~!#>y~!#>ygz!#>y,>0!#>y~!#>yg{!#>y/>1!#>y8>1!#>y~!#>y~!#>yeFO2S>!/&I0>3!#>y;>3!sH%4O4Q>4!#>y~!#>y[GO2S>5!#>y~!#>yUHO2S>6!#>y~!#>yew!vSw>0!#>y~!#>y:~Q=}!#>yE!%FW%2L!#>y'!#;J'A!#>c8\!sF'B!#<gB]!sP'C!#<gLC!#<g<C!#<g9!tg']!sj2!tg=^!sP'D!tgMD!tg=D!tg6!#>N~!#>N6D!#>NqE!#>N/>7!#>N~!#>N7>7O4S>8!#>N~!#>Nf>5!#>N-9!#>N~!#>Nf>6!#>N0:!#>N9:!#>N~!#>N~!#>NeJO2S>;!#>N0<!#>N<<!sH%=O4Q>=!#>N~!#>N[KO2S>>!#>N~!#>NULO2S>?!#>N~!#>Nd>!#o%w>9!#>N~!#>N9>8Q>7!#>NE!%Pn%2!%Pn$!#<G$_!#;/&E!#<GBa!sP'G!#<GLG!#<G<G!#<G7!tJ:!s\+H!tJMH!tJ=H!tJ4!#=i~!#=i6H!#=iqI!#=i0@!#=i~!#=i8@O4S>A!#=i~!#=ig>!#=i-B!#=i~!#=ig?!#=i0C!#=i9C!#=i~!#=i~!#=ieNO2S>D!#=i0E!#=i<E!sH%FO4Q>F!#=i~!#=i[OO2S>G!#=i~!#=iUPO2S>H!#=i~!#=ie;!#=iwB!#=i~!#=i:AQ>@!#=iE!%Zj%2!%Zj$!#<&7d!#;<&J!#<&3!sV8e!sV'K!sV1!#<X<L!#<X<L!#<X~!#<XGL!#<XqM!#<X0I!#<X~!#<X8IO4S>J!#<X~!#<XgG!#<X-K!#<X~!#<XgH!#<X0L!#<X9L!#<X~!#<X~!#<XeRO2S>M!#<X0N!#<X<N!sH%OO4Q>O!#<X~!#<X[SO2S>P!#<X~!#<XUTO2S>Q!#<X~!#<XeD!#<XwK!#<X~!#<X:JQ>I!#<XE!%cw%2X!1kB-!#<$0g!#;<&M!#<$&Q!$ZX%!/LL,1!/LL'!s\&h!s\'NO1f1O4!#<V<P!#<V<P!#<V~!#<VGP!#<VqQ!#<V0R!#<V~!#<V8RO4S>S!#<V~!#<VgP!#<V-T!#<V~!#<VgQ!#<V0U!#<V9U!#<V~!#<V~!#<VeVO2S>V!#<V0W!#<V<W!sH%XO4Q>X!#<V~!#<V[WO2S>YO6S>Z!#<Y~!#<YSXO2S>[!#<Y~!#<YeM!#<YwT!#<Y~!#<Y:SQ>R!#<YE!%mO%2\!2I81!#<4,3!#<42k!#;P&QO1f4!#<4>S!#<4<S!#<4467Q1:!$ZB0!-$s$>!/gh$!%Ln'2\!%Ln>!$rA-!%j#'>!%Vf,p+023p+0!-\H$k!%M4%0p!%`v%1_p!&#2%1Wp+01Sp!&[a%1K!%MIRp+01Gp+01Cf~fzOOfvQ=5frQ!2@P2p+02`O5!%Ou,2]!%W544Y!uD+^O2S>_!%P5&4AQ;!4ON,>^!ub14p+0!-Ju$!%fV&!tg$!1xy$p+01\p!&6H%1Tp+01Pp!&X,$!ubUHp+01Dp+01@f{OOfwQ=5fsQ6mfo!ue-1!,$DA!#>%uV!#Ahh>Y!#A^-`!#A^~!#A^8`O4S>a!$st~!$stoYO2S>b!#Ak-c!#Ak~!#Akf!u2+Z!$sw1>d!#Au9d!#Au~!#Au~!#Aue\O2S>e!#Au0f!#Au<f!sH%gO4Q>g!#Au~!#Au[]O2S>h!#WM~!#WMU^O2S>i!#Ar~!#Are[!#Arwc!#Ar~!#Ar:aQ>`!#ArEc!#Ar%bO:S>j!%f]$!%fq&{2e!//B${!#@F-[!#@FJ!2Am4p!%QP%1np+01!2LH&>\p+01bp!&4@%1Zp+01Vp!&g?%1Np!&v0$!#=`T!%yg$f}fyOOfuQ=5fqQ6mfm!#@D2_!#@D0\!#@D%>!%i;,4@!#@+0!#BhB!#D00TO1!%h#$!#By~!#By<1O6Q1M!/ym&!#Bw$!#BJO!uD1U!uD'!#B[~!#B[@S>!0|0%3<Q20Q>kO2!-hF$Q>k!wy$Q>_O4O2Q>jf0!uo/_!uo0!zl/[!zl86!zq,!v%7W!v%'fp!{%A!v%V!/\},f}OOfyQ=5fuQ6mfq!xJ0!u~-!uR;\!#HB'l!uU17!z{,!uU7X!uU'gp!z{A!uUVKp!z{-OOfzQ=5fvQ!2]=11S>m!xJ,m!xJ%!}U&l!1FA$!uuE!&#'&S>n!uu18!{T,!uu7Y!uu'hp!{TA!uuVLp!{T1OOf{Q=5fwQ6mfs!ux1o!ux,o!ux0n!2_V$!#KM~!#KM4Z!#f7q[O2S>p!#KZ-q!#KZ~!#KZ8qO4S>r!#f:~!#f:gh!#KM-s!#f:~!#f:gi!#KC0t!#KC9t!#KC~!#KC~!#KCe`!0jw1>u!#K@<u!sH%vO4Q>v!#K@~!#K@[a!0dpy!#K=\b!0ij0!#K:~!#K:YeO6S>w!#K=us!#K=~!#K=:rQ>q!#K=Eg!#K=%fO:f0!#=UA_!#Bx7:!#B}+!#=R6[!#=R&jp!#B}@!#=RU!#KX%!#B}'OOf}Q=5fyQ6mfu!#B{/!#=O&!uR;!&1O'>x!uU1;!#B}+!uU7\!uU'kp!#B}@!uUV!#KR%!#B}'OOf~Q=5fzQ!2s211!#?s/x!0Wv$!-Nr$!#fu3!&<c$S>yO2S>zO2Q1o!v9Bb!xe8=p+02!yY$5!v67^!v6'mp!&4v%1ep!&R@%1]p+01Yp!&q-$!v6UQp+01Mp!'cv%1EOOS>{p+01AQ=5f|Q6mfx!v<4f0O!12/$of0Q>y!{6$O6!uq6>z!u_1<!#Ew+!u_7]!u_'lp!#Ew@!u_V!#N}%!#Ew'O!y$$@Q=5f{Q6mfw!xr5>y!xj&:Q=5!#oO1g!#V/Jc!x`8>!~L,!v#7_!v#'!#VR$p!~L<!v#V!#V~-+01!2qX$1Bf0f}Q6mfy!#VG2kO5i3|1!0vJ$|f:Q6`g05o?Q6_!/Jc-4!1n[%>|eS>}Q>|Q!7\R%!,n4-!vX$!~y%~!,n:$1`Q3vQ>~O1S?0Q<eO2S?1!-}_8>~Q?0!-W8%?0O2Q;b!-YG%!7^cGz!-Y/%!-XN2<fOBS?2O!zZ$OO4S?3Q?1!0u[14gO4S?!0u^55`O4S?5!-Xa?R!u{5n!u{$?6O1S?7Q1`Q!7UF$?6O1O2S?8!-Y>0R!#x?%LO2S?9O1S?:!sZ-9!sZ%;!-YfMfQ1YQ:yO2S?<!7Pf+:yO!/W&$OQ:zO!-M&%S?=!s/'>!7Pf/:y!7Pf3??!7Pf/:zO2S?@!-MT,2S?A!0x445!/QK$!s\%!s6$!0x435!1Wx$O!-Ng/!/rQRf<Q58O1Q?=Q;qi3}!7>&&!/EX$}pB!/nIbi3~!sz'!/G8$~!t$%i406cstr10pB2140i415cstr9!s5$!70<$!-NSqi423LV!t>%!0j^$PQ;reQ!}Q%!{I%!{6%!z{A?7Q!zL2?:Q!z&PqQ;m!0{f$;pQ4k!xD+!s='S?BO2S?C!xH0?<Q?>Q??Q!yF89!yF29!yF5;!yF8!1]u4b!tl+!08I+YQ1OO3S?DO1!s9&;m!/N5&YQ8f!u0,EO2Q?B!/aO1!|+$8iQ4h!3^D%?CQ1NQ?B!7XA&60Q8n!sk,FeQ?F!1_O:5!1^+$!/^q-5D!/^q15!7]a&!ur&!s5%S?G!/^t2!s@$!1_O1?G!~S%?G!sk'!1_O&5E!sn&HeQ?H!2PQ'<!2Oo-Q8tf=!|d%!2P:,B!sI1wfC!sI&if6!sI&G!sI04kQ?@pB112pfH!}['!-fYA!/\+'!/[{+BO!1&^%!sB+!2P5$9LO2Q8yO3Q!/[|G!-fX2!-|1,9!1xf$!2O8:<O!-fv2!-g['!2N2$!s1$<\!sJ1O!/\o~!to$X!2ML>2!%bM$3Q!2LrP!-h3<!tY@!/\t$!0=J&O!/\t[!2Q,Vn!2Q,1!v\I;n!v\4n!/8H0!8c#$!/][T!s=9;o!-gr`!/#y$n!-gg2;u!-fr$!t%A!2NjD!12Gq!/_N+O!/6Y~!/6Y-!/_q'2Q!2L:-Mf!2gT&!#7M$?D!2L'1!#8U-f8!/_d1!#:{$<c!#9g/::Q:;Q:<Q:=Q::!sA/!s+J!/75R?C!#8a%P!#9,$?E!#8b%!s6&!/7L+5PQ?Bf<fAfBfKp+07cp+07kp+07op+087!1^o/!#AM$!#@u$!1^o$!sD%;!s8-!#AS$!#A_$t!vP&?BQ1OO3epB213mp!/`x7!1^ne!02%,!#BR$4!#A0$!#B9wp!#B2-!#>q%pQ6_!#?,$!ue$O3!&fU/2f!#P<8!#Sp&6`!#Sp42p+02j!7:a%oQ6!2:]$!0XK$\f0O!0mx'p+02hO!$BP&op+02[Q3P!#TC&!sY'Q3P!sZ1gO2O2g060R!/by$4Lfz!#Qj%!&`D$S?IQ6pp+04Pp!3YVfS?Jp+03LQ1:!#?e&!t<$!5-w%?!-7c%f0O2S?L!#?|%LQ1QQ?KQ3vQ9q!t]&Q!t]h!#7Z$S?M!vZ$+06;!&R</op+04Nf|!#T{/!0Xx%?NO2S?OQ7<f1fj!/>x%?N!wh%f!0MS%!1~q$!w[%!#S//!2r3%?PeS?QQ?P!#S/:k!#P2$R!#S/-?RO1S?S!#S/%T!#S/8?RQ?S!#S/&S!#S/'!#RB&SO4S?UQ?T!#RB2kO4S?V!#RB5dO4S?W!#RBQ3!&?q$?XO1S?Y!#Qf,X!w>%Z!#RB2!xN+!4W8i1S?[O!8&',?[O1O2!#ST+QO2S?\O1S?]!sK-\!tl%^!#LPL!#Kr@=!#Gk%_!#Ku+=!#Ku4?!#Ku5S?`!/\NA5;!#GM/!/c{U!/'|9H!/'0:4O6S?!#?<-!/\aJ!#=%3!/pK+3oO2f1!/cX$Q!/\o6!#:|'1!-:s%fPO2S?b!/;5$!#Kp$3oO2!#3'-51p!#3'lO2Q?b!t6$fO!/kQ/!#;]$!-|nR!#V+&43!#Ul$1pB214!vY$!#:V~!#:V0eQ19Q?OO!~X$dO6Q60O;i443HyqpB0144i452!s2&5g061h!w~,?K!0,F+!#6?%B012X!#9=%O3eO7!3Xc%zQ?IQ?JO4g0635S?c!&[}$4Mf{!3^O$Q1JQ3efeg033MS?d!#6&/!1IW%?eeS?fQ?e!#6&:j!#3r$g!#6&/gO1S?h!#6&%i!#6&9gQ?h!#6&&h!#6&3RO4S?jQ?i!#6&2jO4S?k!#6&5cO4S?l!#6&R!y{$S?mO1S?n!#4<,m!#4<$o!#aF8OO2S?pO1S?q!sZ-p!sZ%r!#4pj!#YA$S?s!#4p+;!#4p4=!#4p7t!#4pF!#4j7!/xT,!#P^B!/IW/!1JRF!0c&$!0Pd'O1S?!#E`$!~4fp!}|~!}|467Q2s!2]tB!s%~!s%~3SQ9N!0ll>!s$~!s$<S?vQ2!{n%QQ1J!2Z^'Q3!5ly%30Q!#4V$!/It'!sL$Q?vO1S?wO2S?xQ1W!#4R$78!s1%!/Il??xQ78!/Ilb1J!tV$!/Hx$JO2Q?wQ77!/IoQ?vQ77!sk&77O2O<OBQ1WQ1W!t$'WO2S?yO<Q!#61$!#5v$!#5c@?nQ!#541?qQ!#4jf?sQ!#4+~!#4+%!/An0!v4$3S?zQ5\Q9d!#4BM!#A@$77O2S?{Q9l!#4N&Q!#4G~!#4Gv!/d}'1`Q?x!{~$eQ9qQ74O1g064LQ!7UG&!7?L/!7S}4!7?\fOHO6p+03EO<!3qY'!3w'&!#?o'Nf|!3qn$!#?o%fQ?dQ!#NW$!#M<$!#M%$!#Ln@?YQ!#L?4!#=;$PO2S?|O1S?}!#=;,|!#=;$~!#=;j<!#oy1<!#=84>!#oyH!#=5u?z!#=5OQ?{!{f~!{f~!#=/1g065^S@0g04<7S@1O1!#93+78!#938!z6$!#93'!sL$Q@0!1%n%<SO1O1S@2O1S@3O1S@4O2S@5!#9H'!sY$g066>S@6Q1OQ@2O2S@7O2S@!#9cF@5Q@!#9cc78!u-$!#8v$8O2Q@4Q@!#9cR@3!sZ&1o!s],@0!sL/!se$Q!u^$!1#['Xg066[Q@2Q@2!tQ&@2O2O<!#:K,!#:@$!~9^?}Q!}oNg067H!wR'Q3!9R&$N!wc,9!#az%@7Q@2!%eW&1`Q@2Q1OO2S@:!sG,1O!%}&%@!#\a$!~q@>!~q2>!~q5@!~qZ!/T//!#VuT!2Ns:!#W48?a!#3j@!0Nm%Y!x['S@;!#sd,!/pLU@;Q5\!0Of,9k!#tW0!#>PD?zQ7I!/Y0$!#>E'!#XvOB!2Oe3!yO$!7tf%of1!yB-@:f!&'/%!#EG$Qf1Q77!#YF%!8I:$V!xS0!#YO1!s+$!8;~%1of<!y|$Q@9f<Q1Jf=!3[u-!#j{$!#6P%!#6h$!#k_Mi463z!8H;$46i473H!s3&!s+%!#@&~!#@&3!#6[-@!#IT$2!#@<,9O1g067j!7hlJ!#?N$B!#?N'|!42%'!#?N'Of}!2nH$!#?N%gQ!#X:1g!#X:$@<eS@=Q@<!#X::!}h$S@>!#X:-@>O1S@?!#X:$@@!#X:8@>Q@!8oP&@?!#X:3TO4S@AQ@@!#X:2lO4S@B!#X:5eO4S@C!#X:R!zk$S@DO1S@E!#AI+@!86S$@F!#6j0]Q!#ebf?_Q!#d|HQ!#@{c9h!#@{P1Qf0Q9IO2S@G!#A,~!#A,~!#A,&!zv%!#@M$9R!#?}'9X!#?bE!31V$9`!#=<-!zM%!z:%!z#A@EQ!yP~!yP~!yP$!3$2$!#P@RQ@G!2~^$!#P>~!#P>~!#P>19R!#7$%!uT%9JQ9r!#7<&p+035!#6]'}!2}j+69<p+04Pf~!'D~%5fhg06:`O6Q:Af~O1Q8Z!%@-$p!,MF$!$M9$eO1fHO4!&&`$!s@3Q!%@r'HO2O1S@HO4fC!1Nj&:Q1o!s^,!'M{'f!%Vo$!wk$ofOQ@HfDO6O4!2|v%!tK6p+06C!#yl-33p+04R!s}&!3z|14!0vt%@IO2S@JQ7<Q5Eg03Z?S@KO1fn!tn&@IQ1oQ8L!tW%!#9Y/j!#9Y%LeQ@L!#9V:!$Yr$@M!#9V/MO1S@N!#9V%O!#9V9MQ@N!#9V&N!#9V3WO4Q@O!#9S2o!2Cd65h!2CdA!#9M56!u,%P!#xA-@P!#xA$!#TF6TO2S@Q!sT0Q!sT%!#T@h@!#HM1@!#HM4B!#T@]1!0];t^Q8P!/y05!0UlREQ1of0f1O3Q!0Ue91fp+05HfM!1<t5!#;,~!#;,j!#v;$@J!#v;$hO6!}#$WQ5EQ!}@$0!1U;$!7b|'XO<!'XP6!~L5!sg&O7Q67Q:BQ!2hd&!$vBQgQ6:O7S@R!$z/lhO2S@S!$z/,@T!$z/~!$z/7@TO4S@U!%Fc~!%FcojO2S@V!$z<,@WO4S@X!%Ff~!%FfmkO2S@Y!$zL/@Z!$zL8@Z!$zL~!$zL~!$zLemO2S@[!$zO+S@\O5S@]!$zR;@]!vk%^O4Q@^!$zR~!$zR[nO2S@_O6S@`Q!$zX~!$zXRoO2S@a!$z[+S@b!';k~!';kciO2S@cO6S@d!vfu@W!$zk~!$zk9@UQ@T!$zk?S@e!2bAF+035!${7$34!2bA&Q!2b<:!#7Z,@RQ@e!s\$!sd&3p,6FRESHAfgQ6:!sA%!sW&!sd%!1usA!#;c>@W!#;,~sQ@X!#:m~!#:molO2S@ff4!}2,g!%6'~!%6'J!#6l$h!#:79h!#:7~!#:7~!#:7@@bO5S@i!#9Y<i!#9Y$jO4Q@j!#9Y~!#9Y[pO2S@k!%50~!%50UqO2S@lf9!%53~!%53b@Y!vSw@g!#9C~!#9C:XQ@W!#9C9!2,d'!t?$!2,^233g02T_S@mQ6!0K:$eQ6XO1S@nfJO4S@o!$:{%!#UC$JO2Q2s!#vG%!#|g$Q6:O!0JS$0fFQ2yQ1oQ@oO2g06<E!s{&!ss%!9,Y$1og02jV!sM'!se$eg06<dfJO1!#[b&z!tZ$!#9cEf0!#MT~!#MT5!{f?@SQ!vg+@nfKO!#83,pO4S@q!#:D~!#:Df@V!u80M!u8/r!%IJ~!%IJf@Y!u30NO4O3S@s!u6'tO5S@u!#;#9u!#N8~!#N8~!#N8\@[!vM0P!xZ/vO5S@w!#;^<w!#;^$xO4Q@x!#;^~!#;^-!#M[~!#M[L@a!vU0R!vU/y!#;/~!#;/6!#L~wr!#:a~!#:a:qQ@p!#L~:!#LR5og06>>Q6zQ1OO2g06>`S@z!#:8%!s<%3S@{Q:H!sJ'S@|O2Q@|Q5qQ@zQ@{!#9VDf1!#9N~!#9N0@tO4S@}!#8o~!#8oJ@v!#88~!#88g_!}:0Q!}:/~O5SA0!#858A0!#85~!#85~!#85]k!vJ0S!vJ,O5SA1!#82;A1!sH%2O4QA2!#Lj~!#LjR@l!#L]~!#L]UrO2SA3!w,0U!w,/!#Lk~!#LkYf!#Lkwv!#90QSA4!#93g}Q@t!z\&SA5O7SA6!#9948!#99%7O:f1Q@{!#K2%2:Q!#K2A!#8Rw!8KF$!#89~!#892f2!#\T~!#\TIyO5SA7!#7D97!#7D~!#7D~!#7D]l!#3=/T!#7D08!#7D<8!sH%9O4QA9!#7D~!#7DRA3!#7D~!#7DUsO2!w&0V!#7A~!#7Ae[O6SA:!#7Du~!#7DQp+039!#63%8!#HF,?Cp!3EC%3!0e&06R!#6^$1fkfNp!9,W%!%hW$!%]@'2!s'$Fp+02Bp!%jJ0p!%^hE!,vQ&7g06@cSA;g06B8SA<fJQ!9MG&!tf41!%`f<o!%`f7!tr-!%`f6kO!%`f$!u3D!%`fU!uc3!%`f$NQ6`p+01J!5Kf937f<O6SA=f:fefCp+06L!$/J+!$/O&8!4;}&!2f'$F!$/T$7<p+03>f4O;SA>!-VK$f6!2F&%!&V8:l!&V8<lO!&V82g00mhg03oA!zZ6addr!:G6;7O1fHp,5HdisjO4SA?g04!2Fn'!$Za'!tS%NQ3bQ:z!tK-!5,i+!t5$!9g+/!+J`-kQ6:O4SA@O3O1SAAQ1QQAA!9gH/!sB$2O4!9je&iO1SABpB112Q!9jy+ABf0Q7<!3wB261Q1QQ61Q62O2O!1#A$1O3!}1$!9kG-p!9kG&Qi483mapp?1000148Q2c!$Ay$!'td/!zG$!'\|0kO!'\|,f]fYO4p,4HrngO6SAC!/>W$kp+02cp+02!%f{0o!$@#$ADeSAEQAD!$@&934O2O2SAFQ;bO2SAG!$@,%AFO1SAH!$@,$AI!$@,8AFQA!:?G&AHO2SAJ!$@0,SAKp+02\O4SALQAI!$@6154O4SAM!$@95mO4SAN!$@<R;!u?%OO1SAP!$?i+AOO1O2SAQ!$@B8YO2SARO1SAS!sZ-R!sZ%T!$@Hj!%ZV%AU!$@K+E!$@K4G!%'w6AV!$@N~!$@NA!1a@$^Q<`O3SAW!19n/SAX!$@_'AX!1v?R1df0Q3P!%9^$!s7&1!1Ri$AY!1vH;!%GS+3QO2SAZQ;\fY!$A&~!$A&}!}M%9TQAGQAIQAKQ!|5%!{z%!{gAAPQ!{82ASQ!zngAUQ!z0~!z0E!5Cy0<k!1h@+A[!z,,[!1vTS!$f5%!1>`&!z2$f1Q!4JP$!s<,!z4843Q!3Dh2!z@&O2O1SA\fL!zA~!zAx!1=x'ff0O`Q@}g06CNQ@s!&gXCA4!#T/1ei493Hd0pB0149f0O1Q8XQ@{!#xP$:Bg01KW!se,5O3!$4xG!#F+2~g06E1!#F+~!#F+IQA;QA<fJQ!#C$&Q!#BH/A?Q!#=16!~K%!~?~!~?t!1^=B!1iM6<L!1i?T!%kr&8!%k]&0f8!%kv/!s4-!2_K8!s+48}!s[0!t$'!5=4$8O2!t/5!sF$6?!s?23!tq:8{!sO1!1j2^!1TWU!1hQZ!1jL0!1iP%A!1jL`!1iM,<a!1i/$A]!1RP2<g!1TjL!t=@!#?i$!5V~K!u1A!v#%[O2SA!2av,6E!1{-/A_!t3agQ5\QA!1mT'A`!%kOM!#BzH!${]&!5X;+!%k~mi4:4__x!sF$4!$3>$!$|9&B!1jBFo!1UQ/!1j5,Of7!%&v'!1jB'6!1Ti$f1O2f:O!+oi,`QAYf3O2Q!1|;/d!5fP$!1UDG!%k}M4:pB!1jOU!%l3%MQAZ!1j\/Q;\fHfYp+07hp+07lp+084!%l:5!#F2~!#F2s2xQAF!3B1$!:{T2Aa!wy&HQ!1jt$3yO2SAbO2!#PT>AJQAaQAb!&8LR!:rA341OBO<!#<Y~!#<Y|!1_,?!2763J!#;I@!26y;!#:v37Q8|O4!1iKi!24U+!#67B!&$><!#;rm!1i0;!1hmH<i!25z'!5gt-!#:kI!#Kz,!sH;!#9VC!#9%m!#Ms0!2u}7!1gjx!s+$!sJ$!1gZh<lf!,%Y,!#O3$!5k[%!#OI-!%~$'!5Kc$Qf7!1F/$!#8|C!#9&S!1gBS!#8~,3yQ43QA\fAfHfL!#8v2!1g=-!#Pg~!#PgxA6p,9gret_mre!#Og&2!#PqB6!#Pq2p!#Pj'n10213|13601021112R1113!2bu$|!s+$6!$qI[gO2Q@oO3SAc!$3I%AdO4SAeg06FSQAc!#R|C!$^7'Ae!$KS~!$KS5!tx%f!$Jt~!$Jtgc!#wg/L!$7U,A!$^;~!$^;LrO5SA!$^;9Ah!$$e~!$$e~!$$e]f!wx0O!$$e0!$^o<A!$^o$AjO4QA!$^o~!$^o/!#|\v!$$?8@~!$#Y~!$#Y[S!$'9vA!$]a~!$]a:AfQAd!$I~=!$nl'O:eO9O;!#56R@RQ@eO9p,;gbind_mbind!sG54O6i4;3F!:l@$4;i4<3Bi!s3%<i4=3PM!s3%=i4>3ZQ!s3%>i4?3ZP!s3%?i4@3GH!s3%@i4A3FR!s3%Ai4B3CR!&#V$BpB213ui4C4STK!sG%CpB014Ci4D3MI2!s3$D!4p|&11!v1$10!5_7'pB012Ti4E4ART!sT%E!sT=!'&q~!'&q6U!'O@iV!%/[,Ak!%/[~!%/[7AkO4SAl!'&d~!'&dg[!%/N,Am!$O-~!$O-f>b!%/>/An!#<p9n!#<p~!#<p~!#<p\>p!'&Z/Ao!#<b<o!sH%pO4QAp!#<b~!#<b-!&~Uv!$={T>h!'%x~!'%x@!'l/vAm!#<b~!#<b:lQAk!'%OEb!'%O%a!#N[%3v!s+$up+01ffIfgfhO8i4F3DpipB014Fi4G3Hb!s3%Gi4H3Hl!s3%H!5r~1!#:m5I3bs!sS%I!sS7!3WN$!sS%!#;bDJ3Hw!ss%J!ss+!sS<K4Hpi!up$4K!sTEL4Hpi!#{O$L!sTEM3E!'Q/$4M!sSC!v{$x!s+$yp+02B!'iy%f@O8!un1!sh@=!sL7!v\%i4N5Hre!7/~$4Ni4O3Hk!#?$$O!uAEP4Hfr!sT%P!uBI!wnEQ4Hfc!sz%Q!szHu!s+$vp!/|i$f|f{!v;3!t;=R2m!t9%R!vA=!sR'S3!tf'S!sSET2F!sR%T!sREU2v6!sR$U!sREV2v5!sR$V!sREW2v4!sR$W!sREX2v3!sR$X!sREY2e7!sR$Y!sREZ2e!uR%Z!sRE[2e!uR%[!sRE\2e!uR%\!sRE]2e!uR%]!sRE^2e!w~%^!sRE_2e!|E%_!sRCpB013{!sxE`2v!tL%`!sREa2v!tL%a!sREb2v!s2$4b!sRA!|Z'i4c5Hpost!s[$c!s['1!#7P9!sFC!s{$w!tI?212R!#K]?!#H6-O!,oM:fNQ28fM!#::&yi4d3LV!vD%d!tM7!ts/i4e3VS!sS%e!sSEf3SP!sS%f!sSC!sL$B!syEg4FR!tO&g!sTEh2H!#P3$h!wE+!sR<i3Σ!t#%i!yCEj3cf!zD%ji4k3s!:\m$4kpB013zO=i4l2MCpB214l!s+%!#T2I!#ND1EQ:k!#T53!sJ74!#eSA!6z80\O:ei4m3PM!#Sd$mi4n3ZQ!s3%ni4o3F!;B4$4oi4p6Henv1a!s6$pi4q4ART!sD%qi4r3HA!vU%ri4s3MI!s3%si4t3WM!s3%t!vo+!#@U;u3MU!sS%u!sSEv3Z!yn&v!sSEw3G!;8|$4w!xsEx4STK!sT%x!yuEy3FR!sS%y!sSCfw!:CJ+!tU20!t#5z2u!#8`$z!s~20!zI5{2u!#8`${!sRE|2u!#8`$|!sRE}2u!#8`$}!sRE~2b!#;4$~!sRD502b!uR$50!sRE12b!uR$51!sRE22b!uR$52!sRE32b!uR$53!sRE42b!~H$54!sRE52b!x~$55!sRE62u!s~%6!sRE72u!s~%7!sRE82u!s2$58!sRE92m!s~%9!sRC!s+$j!sLC!sF'!#;'%!sF$!s/%!sl-m!sl?212Ri5:4HA!;BX$5:i5;2c!tt%;OCi5<3HAppB215<!s+%i5=3mo!sb$5=i5>3Mw2!s3$>i5?3INA!s3$?i5@4ESP1!s4$@i5A3ESP!s3$Ai5B3!;OD%5Bi5C5HAlo'!s5$Ci5D4Hout!s4$Di5E3Hlv!t\$Ei5F3Hcr!s3$F!uqCi5G4Hcre!sT$G!uy7!sT1H4HCRD!sT$H!sTEI3_H!xd%I!sSC!s+$w!sL?2!sy$J3_!;H@$5Ji5K3_!#6C$5!#OQ+!xR>5I!sLCi5L3H!-a6$5L!u%kM2MI!wn$M!u-%!u#X!tR\!uM%N3ST!wP%N!u#EO4HbdE!sT$Oi5P4Hcf!s4%P!v^EQ4Hcl!sT%Q!sTER6Hlive!sV%R!u=ES4Htp!sT%S!sTET6HenvE!un%T!unEU3Lcw!sS$Ui5V5Lcsep!s5$V!u@EW6Labov!|W%W!sVEX5Lmono!sU$X!sUEY6Ltrans!sV$Y!sVEZ5Lrefl!sU$Z!sUE[4Lloc!sT$[!sTE\4Lpo!v8%\!sTE]5Lpush!sU$]!w{E^4Lown!sT$^!sTE_5Lperm!sU$_!sUE`5Ls!xC'`!sUEa4Lstk!sT$a!sTEb3Lmi!sS$b!z&Ec4Hgo!t%%ci5d4Hw3!#3}$d!vpEe5Hwant!sU$e!sU?!t9%f3LR!#3U$fi5g3LOW!s3$g!t7Eh5USP1!#AN$h!sUEi4USPH!sT$i!vMEj4LO9!t&%j!sTEk3LOS!sS$k!sS'!#F#;5l3HA!z/%l!t$Em3HA!s3$5m!w}En2HA!sR$ni5o3Hf!|B%oi5p3H!:wv$5pi5q3Hfd!s3$!$;H$E!s+$F!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!tN$3!t:$3eo").
Qed.

End Z.

(** The handle's cells at the entry, then [giA_entry]. *)
Lemma giA_z : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (cf : config),
  fdfs_only PMc -> mat_stable PMc -> frm0 fc ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc GZI mE)) cf ->
  implMA (gz_init gops g) sE giA_Q cf.
Proof using HAlo HA16 Hmsgok Hout0 Hz0 Hain Hmode Hs0 HgfE HlvE HcrE HfkE HlenE HceilE HcallE HartE HenvE ERRA DINITA MSETA FRESHA FREEA MALLOCA Hheap HlawA Hres HPHI0 CRD fk_of Hnobs AF Hzrd_weak Hzrd Hlaws client Hstk Hcpcd Hcpcf Hcpcm Hpce cfk_of cstack_of cpc_of stack_of pc_of gbind_mbind gret_mret.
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
Proof using ERRA DINITA MSETA FRESHA FREEA MALLOCA Hheap Halign HlawA Hres HPHI0 CRD Hnobs AF Hzrd_weak Hzrd Hlaws client Hstk Hcpcd Hcpcf Hcpcm Hpce Hpc cfk_of cstack_of cpc_of gbind_mbind gret_mret.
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
