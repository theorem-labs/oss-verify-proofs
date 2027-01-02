(* SPDX-License-Identifier: MIT *)
(** * GzR.PLook — gz_look's contract on the empty-file paths

    [GzReadContracts.gz_look_stmt] on gzio's image, from the segments of [GzR.RLook] and the callees'
    contracts: [GzCallees] (malloc, free, gfresh), [GzReadCallsG.iinit2_specS] (1.4: the stream 8-aligned, from
    [law_owned_align]), [GzReadCallsG.ireset_spec]
    (1.4: a 'G' handle's first look resets the stream), [GzContracts.gz_error_stmt] and gz_avail's own contract
    ([GzReadContracts.gz_avail_stmt], proved in [GzR.PAvail]).  Section hypotheses beyond [env_laws] as in
    [GzR.PAvail], plus [rd_frame]: a call that frames the client leaves the file behind the handle at its end
    (read, malloc and free do not touch it).
    1.4's gz_look tests direct and junk once the buffers exist ([pl_tst], from both the entry with size <> 0 and
    inflateInit2's Z_OK return): auto-detect (junk -1, direct not -1) reads with gz_avail and returns on the empty
    input; a later member (junk 0) waits with gz_avail at the second call site; a 'G' handle (direct -1, junk -1)
    resets the stream and goes to GZIP with junk 0 ([pl_reset_call], the handle [LookKit14.reset_of]). *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts GzEnvLaws
  GzCallees GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import GiInit2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadContracts GzReadCalls GzRFrame RAvail RLook PAvail
  GzReadCallsG LookKit14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_PLook () := KReplay.lz_vm "#$ymI99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit2Gz6GzDefs4gzst00I47Corelib4Init5Logic2eq!s@/7Numbers7BinNums1Z00C!tTi6g_sizeK!t:?1!uhm_z!u0l3s_z!u{ntrmK!u]o1!tjnelf!y=29Datatypes4prod!y]4!sF-list!yEopath!stc5GzRel<ivs_disjoint!syi5gz_fp!v',5Lists7ListDef6Forall!}':3and00C56Stdlib6ZArith6BinInt1Z2ltC!w';3fs!sC>snd!s|<3pow!}3@2!sD=8positive!sKI3!sKG1!y_<6option!yal5g_msgK!t=C1K!{`A1!vy=add!tzj4zlen!#7P8or!yJ@eK!}OA2!tpj=GZ_STATE_SIZE!|[jfp_of!u7B1C!v576eq_ind!tVi:msg_allocsC:!sw^3GzR5PLook4Look;pl_fp_nobuf!u;88!u;%_r!xh84True!#3Q95False00K!s_=!vV99!s_$!vY$!sE77f_equal!s~82eq!|<4!#50,!sA-!#5l82!{,<>pow_pos_nonneg!sN<:pow!sJ&!#3M;:comparison!|G>7!sL%eI4!sG&9micromega:ZM!s1';!s\%!xv$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!#>#<uni!t\?4ki!xt%!t|D6!sJF4K!uHL!tA77EnvRing5PExpr!wd8!sI22!t?D3Op2!#;'-!v>8!t[F1!#:2C2!wj<8B!ul&!sH6!zw-CZ!sT$Checker_sou!xG?bool!#3R3!sF31!t@A=!t@0C!{7<4find!#30B!y[G5!wvI5!wVE7!#AV=N02I45stdpp9bitvector;definitions2bv00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!#:Q_3Lib4Step8rw_cells!sud5Image5psegsC!ua@;bv_unsigned!vQ>Z03I!tcdCells4cell00K!sto5!{M<3nat!#Fg-!sE71!tZp1C;!#?Tl5Paths5pl_O2!x6A7Z_to_bv!#F:jg_f!#Bgi7gz_hea!#G|j6x_have!#Ufjg_x!#Kajx_pos!#S9lmode!stmwant!#G-n5pl_pa!tnj8g_direct!svj7g_level!suj:g_strategy!wWmseek!z8kg_err!}di8msg_add!suj7pad0_14!sti;GZ_OFF_STRM!tnjzs!#4Kg!tn&ZSTREAM_PUB!#8Uxpm!tx`3Lib2FP4frm0!tou7pl_law!#5Zc9GzEnvLaws8env!sye3Lib3Mem7mem_inv!ssd5Frame3stk!#Na'7Sorting;Permutation!s2/!#^@a!tD,5munch!sskwmono!#md9x!u&l3ivl!sqj7outsi!#;`a4Spec5Monad5impl!#3SfOps5gfre!thl1MI!#KH9?!s<2>Riscv!sE+=machine_state!#eQd!uS%8gz_erro!#8gc!#:S%;Z_MEM_ERROR!syjAmsg_out_of_memory!z3d4Exec3ev!#@$c;GzContracts7gz_pos!szp5owne!#:e`3GzR?GzRead!s}+6rd!#FTc3Lib6MState2MS!#3YjmkR!udd5RLook;PC_GLK_MOUT!sy`6Common8PropExec7seg_rom!#<Xt;pl_er_part!#K8j5g_how!ssj4LOOK!tgks_ain!#B,xhA!#]k59SatDivModCZ_mod!#hk%!#i>B6modulo!#k+8or!#k+92or!#jb=3sub!upu6pl_sp'!#_RH!#d&E4!#;9j9implM_!#6mb!~9,6glk_at!#3/qF!#3/b!sy,7GI_FREE!ufoh!#Yakg_jun!#Q\j7g_againC!#gN:first!sE<5skipn!vFjDglk_fail_to_free_outK!#j&?!#s=/!#mnD5Psatz!#o|7!sO82!tLN1!$3:b!#>w/gz_fn0P!#3mt8pl_hd_of!w{j9!w{$rame!tz|to!t%u9pl_sub_O2!u~d8GzRFrame<in_gzfp_self!#:a'!|?%4List2In!#?\xown_step!vF}sb!#DQiB!#p]&_transportI!#lw?!$#@<6to_n!#9>b!tg+=!$9u&_from!tC=of!tC$!~w5;ZifyClasses;rew_iff_rev!#?-<max!snB8or_morph!sNB5mkrel!$-y8!tU%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!so?@!w-%_!xR%_eq!ve<8max_spec!#ziE3!yCeCells:!{%%siz!#l|c!$A7%!#cy%!sy%!x613Nat3ad!$>x+5!uw$8PeanoNa!sF5!v@&4Znat5Nat2Z7inj_add!#4,xpm_!#^>$!#5J5;!$#O$_impl!$2B<div_mo!$5@83not!|R>u!s}=3di!}4==mod_pos_bou!$%^-!$4S=2!yTd9LiaTuning9zify_don!yWj8gz_!#Vl$!xQt<!#9X$ed_out!#<y}1!$G^<app!#}Xy!$N[c!#C=-=call_c!s5&!t$o>!sZ$callee_pc!#EBn9gz!t#&0<!u%`!#PB,:!#PB$mon!#CBzp_mod!}Fd!#^@%6ret_pc!wwo5keeps!usu=pl_after!wz$!t-{!#N=$in!#:{i!$,C%!#;vd!wz-;!wz%_even!#NeM3!#ObJ4!#YY=3Po!$;AH7!#ZFD5!w&c6!#gD$7gz_look!#O>i7GZ_LOOK!$,un:pl_model!$`=d!#oe$7gmalloc!tso8pl_zcon!#]6j:!#i?&IN!sxcI7GiInit29GI_MALLOC!tsj@glk_to_!vm%!~Wc!#Mk+<munch_weake!szk6sub_fp!$RW9x!$eEa3Lib3Arr5u8a!$15kgz_bytes!#=My;!uheMem5wr_a!$cB<6length!t9h8!v+$!t<5!$Y%%proj1!{@jCglk!#;w%!{C,!#35m6pl_blk!syo<!sy%!#Mj&!#M%6if!$]>,7!#S[%9MorphismsDiff_im!#H#$relation!#N\6=!#N\%f!s,$!#PO=9i!$[9&!#<-J5!sOK7C3!$G&$7tactics<!$]q%_help!$5#xboth!wyw!#C{~!z{$fail".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** gz_look's frame back to stack. *)
Lemma pl_frame_stk : forall m lo sp j r1 r2 r3,
  stk psegs m lo (sp + -32) -> rw_cells psegs m (sp + -32) [CB 8 j; C8 r1; C8 r2; C8 r3] -> lo <= sp + -32 ->
  stk psegs m (sp - 32) sp.
Proof.
  intros m lo sp j r1 r2 r3 H1 H2 H3. pose proof (stk_release psegs m lo _ _ H1 H2 H3) as S.
  cbn [cells_size csize Nat.add] in S. replace (sp + -32 + Z.of_nat 32) with sp in S by lia.
  destruct (stk_split psegs m lo (sp - 32) sp S ltac:(destruct S as (S0 & S1 & _); lia)) as [_ S2]. exact S2.
Qed.

Section Look.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.
Variable stack_of : gz_fn -> Z.
Variable cstack_of : gz_callee -> Z.
Variable init2_stack : Z.
Hypothesis Hsl : 64 <= stack_of FGz_look.
Hypothesis Hsm : 32 + cstack_of CMalloc <= stack_of FGz_look.
Hypothesis Hsf : 32 + cstack_of CFree <= stack_of FGz_look.
Hypothesis Hsi : 32 + init2_stack <= stack_of FGz_look.
Hypothesis Hsa : 32 + stack_of FGz_avail <= stack_of FGz_look.
Hypothesis Hse : 32 + stack_of FGz_error <= stack_of FGz_look.
Variable reset_stack : Z.
Hypothesis Hsr : 32 + reset_stack <= stack_of FGz_look.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable rd_eof : St -> Z -> Prop.
Hypothesis LAWS : env_laws psegs addr env frame client.
Hypothesis law_img : forall c s m O sp tp lo, env c s m O sp tp lo -> 0x60000 <= lo /\ bv_unsigned sp < 2 ^ 63.
Hypothesis law_below : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => snd iv <= lo) (fp_of addr O).
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis zrd_keeps : forall b m m' S d, zrd b m S d ->
  keeps psegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) m m' -> zrd b m' S d.
Hypothesis zri_keeps : forall m m' S i, zri m S i ->
  keeps psegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) m m' -> zri m' S i.
Hypothesis rd_frame : forall c s s' m m' sp X fd, frame c s s' m m' sp X -> rd_eof s fd -> rd_eof s' fd.
Hypothesis MALLOC : malloc_spec psegs gops gzio_callee_pc cstack_of addr env frame.
Hypothesis FREE : free_spec psegs gops gzio_callee_pc cstack_of addr env frame.
Hypothesis FREE0 : free_null_spec psegs gops gzio_callee_pc cstack_of addr env frame.
Hypothesis FRESH : gfresh_spec psegs gops addr.
(** inflateInit2 at its S form (GzReadCallsG.iinit2_specS, the stream 8-aligned), as
    gz_look takes it: at 1.4 the instance's inflateInit2 is IRealS's, which stores the whole inflate state
    and needs the stream aligned (iinit2_specS_P (projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzI/IInitP.v)).  gz_look discharges the alignment from
    [law_owned_align] (gz_state is 16-aligned, [pl_A16]) and the stream's offset in it. *)
Hypothesis INIT2 : iinit2_specS psegs gops init2_stack addr zri i_tin i_tout iblocks env frame.
Hypothesis LALIGN : law_owned_align addr env.
Hypothesis AVAIL :
  gz_avail_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame rd_eof.
Hypothesis ERR : gz_error_stmt psegs gops gzio_pc stack_of addr env frame.
Hypothesis IRESET : ireset_spec psegs gops reset_stack addr zri i_tin i_tout iblocks env frame.

Local Notation gzh := (gzf psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation own := (owned dblocks iblocks).
Local Notation rres := (rd_res psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).
Local Notation rpos := (rd_pos psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).

Lemma pl_implM_gbind' : forall {A B} (x : @M St A) (f : A -> @M St B) s Q ms,
  implM psegs x s (fun a s' ms' => implM psegs (f a) s' Q ms') ms -> implM psegs (gbind gops x f) s Q ms.
Proof. intros A B x f s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'. Qed.

Lemma pl_implM_gret : forall {A} (a : A) s Q ms, evt psegs (Q a s) ms -> implM psegs (gret gops a) s Q ms.
Proof. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

Lemma pl_call_ret : forall {X} (a : X) s Q ms, implM psegs (gret gops a) s Q ms -> evt psegs (Q a s) ms.
Proof. intros X a s Q ms H. rewrite gret_mret in H. exact H. Qed.

(** [gbind (gret a) k] is [k a] (stated with [k] abstract, so the conversion is cheap). *)
Lemma pl_gbind_gret : forall {A B} (a : A) (k : A -> @M St B) s Q ms,
  implM psegs (gbind gops (gret gops a) k) s Q ms -> implM psegs (k a) s Q ms.
Proof. intros A B a k s Q ms H. rewrite gbind_mbind, gret_mret in H. exact H. Qed.

(** gz_look once the buffers exist, auto-detect (direct <> -1, junk <> 0): gz_avail, then return what it
    returned on an empty input. *)
Lemma pl_model_avail : forall (g : G) s (Q : G * Z -> St -> machine_state -> Prop) ms,
  g_size g <> 0 -> g_direct g <> -1 -> g_junk g <> 0 ->
  implM psegs (gz_avail gops gfuel g) s
    (fun z s' ms' => (snd z = 0 \/ snd z = -1) /\ s_ain (g_strm (fst z)) = 0 /\ evt psegs (Q z s') ms') ms ->
  implM psegs (gz_look gops gfuel g) s Q ms.
Proof.
  intros g s Q ms Hnz Hd Hj H. unfold gz_look.
  replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hnz). cbv beta iota.
  apply pl_implM_gbind'. apply pl_implM_gret. apply evt_done. cbv beta iota.
  replace (0 =? -1) with false by reflexivity. cbv beta iota.
  replace (g_direct g =? -1) with false by (symmetry; apply Z.eqb_neq; exact Hd).
  replace (g_junk g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hj). cbn [orb]. cbv beta iota.
  apply pl_implM_gbind'.
  eapply implM_mono; [exact H|]. intros [ga ra] s' ms' (Hr & Ha & Hev). cbn [fst snd] in Hr, Ha, Hev.
  cbv beta iota. destruct Hr as [Er|Er]; subst ra.
  - replace (0 =? -1) with false by reflexivity. cbv beta iota. rewrite Ha.
    replace (0 =? 0) with true by reflexivity. cbn [orb]. cbv beta iota.
    apply pl_implM_gret. exact Hev.
  - replace (-1 =? -1) with true by reflexivity. cbv beta iota.
    apply pl_implM_gret. exact Hev.
Qed.

(** ... a later member (junk = 0), no input pending: gz_avail at the second site, then return what it returned on
    an empty input. *)
Lemma pl_model_avail2 : forall (g : G) s (Q : G * Z -> St -> machine_state -> Prop) ms,
  g_size g <> 0 -> g_junk g = 0 -> s_ain (g_strm g) = 0 ->
  implM psegs (gz_avail gops gfuel g) s
    (fun z s' ms' => (snd z = 0 \/ snd z = -1) /\ s_ain (g_strm (fst z)) = 0 /\ evt psegs (Q z s') ms') ms ->
  implM psegs (gz_look gops gfuel g) s Q ms.
Proof.
  intros g s Q ms Hnz Hj Eain H. unfold gz_look.
  replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hnz). cbv beta iota.
  apply pl_implM_gbind'. apply pl_implM_gret. apply evt_done. cbv beta iota.
  replace (0 =? -1) with false by reflexivity. cbv beta iota.
  rewrite Hj, Eain. replace (0 =? 0) with true by reflexivity. rewrite orb_true_r. cbn [andb]. cbv beta iota.
  apply pl_implM_gbind'. apply pl_implM_gbind'.
  eapply implM_mono; [exact H|]. intros [ga ra] s' ms' (Hr & Ha & Hev). cbn [fst snd] in Hr, Ha, Hev.
  cbv beta iota. destruct Hr as [Er|Er]; subst ra.
  - replace (0 =? -1) with false by reflexivity. cbv beta iota. rewrite Ha.
    replace (0 =? 0) with true by reflexivity. cbv beta iota.
    apply pl_implM_gret. apply evt_done. cbv beta iota. apply pl_implM_gret. exact Hev.
  - replace (-1 =? -1) with true by reflexivity. cbv beta iota.
    apply pl_implM_gret. apply evt_done. cbv beta iota. apply pl_implM_gret. exact Hev.
Qed.

(** ... a 'G' handle's first look (direct = -1, junk = -1): the stream reset, GZIP, junk 0. *)
Lemma pl_model_reset : forall (g : G) (i : IS) s (Q : G * Z -> St -> machine_state -> Prop) ms,
  g_size g <> 0 -> g_direct g = -1 -> g_junk g = -1 -> s_z (g_strm g) = ZInf i ->
  evt psegs (Q (reset_of g (gi_reset gops i), 0) s) ms ->
  implM psegs (gz_look gops gfuel g) s Q ms.
Proof.
  intros g i s Q ms Hnz Hd Hj Hz H. unfold gz_look.
  replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hnz). cbv beta iota.
  apply pl_implM_gbind'. apply pl_implM_gret. apply evt_done. cbv beta iota.
  replace (0 =? -1) with false by reflexivity. cbv beta iota.
  replace (g_direct g =? -1) with true by (symmetry; apply Z.eqb_eq; exact Hd). cbn [orb]. cbv beta iota.
  replace (g_junk g =? 0) with false by (symmetry; apply Z.eqb_neq; rewrite Hj; discriminate). cbn [andb].
  cbv beta iota.
  apply pl_implM_gbind'. apply pl_implM_gret. apply evt_done. cbv beta iota.
  rewrite Hz. apply pl_implM_gret. exact H.
Qed.

(** The pointer malloc returned, as C sees it. *)
Definition pl_pa (r : option ptr) : Z := match r with Some p => addr p | None => 0 end.

(** The handle once both buffers are allocated: [in], [out], [size = want], [avail_in = 0], [next_in = NULL]. *)
Definition pl_gb (g : G) (i o : ptr) (inb outb : list Z) : G :=
  set_src (SrcIn 0) (set_ain 0 (set_size (g_want g) (set_out (mkBuf (Some o) outb) (set_in (mkBuf (Some i) inb) g)))).

(** What is left to show of gz_look with [size = 0] once both mallocs returned [pi] and [po]. *)
Definition pl_zcont (g : G) (pi po : option ptr) (s2 : St) (Q : G * Z -> St -> machine_state -> Prop)
    (ms2 : machine_state) : Prop :=
  match pi, po with
  | Some i, Some o =>
      implM psegs (gfresh gops i (g_want g)) s2 (fun inb s3 ms3 =>
        implM psegs (gfresh gops o (g_want g * 2)) s3 (fun outb s4 ms4 =>
          implM psegs (gi_init2 gops) s4 (fun ri s5 ms5 =>
            match ri with
            | inl is => implM psegs (gz_look gops gfuel (set_z (ZInf is) (pl_gb g i o inb outb))) s5 Q ms5
            | inr _ =>
                implM psegs (gfree gops (Some o)) s5 (fun _ s6 ms6 =>
                  implM psegs (gfree gops (Some i)) s6 (fun _ s7 ms7 =>
                    implM psegs (gz_error gops (set_size 0 (pl_gb g i o inb outb)) Z_MEM_ERROR (Some msg_out_of_memory)) s7
                      (fun g' s' ms' => evt psegs (Q (g', -1) s') ms') ms7) ms6) ms5
            end) ms4) ms3) ms2
  | _, _ =>
      implM psegs (gfree gops po) s2 (fun _ s6 ms6 =>
        implM psegs (gfree gops pi) s6 (fun _ s7 ms7 =>
          implM psegs (gz_error gops g Z_MEM_ERROR (Some msg_out_of_memory)) s7
            (fun g' s' ms' => evt psegs (Q (g', -1) s') ms') ms7) ms6) ms2
  end.

Ltac pl_fail_tac H2 :=
  let u := fresh "u" in let s6 := fresh "s6" in let ms6 := fresh "ms6" in let H6 := fresh "H6" in
  let u' := fresh "u'" in let s7 := fresh "s7" in let ms7 := fresh "ms7" in let H7 := fresh "H7" in
  let g' := fresh "g'" in let s' := fresh "s'" in let ms' := fresh "ms'" in let Hev := fresh "Hev" in
  apply pl_implM_gbind'; eapply implM_mono; [exact H2|]; intros u s6 ms6 H6; cbv beta;
  apply pl_implM_gbind'; eapply implM_mono; [exact H6|]; intros u' s7 ms7 H7; cbv beta;
  apply pl_implM_gbind'; eapply implM_mono; [exact H7|]; intros g' s' ms' Hev; cbv beta;
  apply pl_implM_gret; apply evt_done; cbv beta iota;
  replace (-1 =? -1) with true by reflexivity; cbv beta iota; apply pl_implM_gret; exact Hev.

(** gz_look with [size = 0]: malloc twice, then [pl_zcont]. *)
Lemma pl_model_z : forall (g : G) s (Q : G * Z -> St -> machine_state -> Prop) ms,
  g_size g = 0 -> 0 < g_want g ->
  implM psegs (gmalloc gops (g_want g)) s (fun pi s1 ms1 =>
    implM psegs (gmalloc gops (g_want g * 2)) s1 (fun po s2 ms2 => pl_zcont g pi po s2 Q ms2) ms1) ms ->
  implM psegs (gz_look gops gfuel g) s Q ms.
Proof.
  intros g s Q ms Hsz Hw H. unfold gz_look. rewrite Hsz. change (0 =? 0) with true. cbv beta iota.
  apply pl_implM_gbind'. apply pl_implM_gbind'.
  eapply implM_mono; [exact H|]. intros pi s1 ms1 H1. cbv beta.
  apply pl_implM_gbind'. eapply implM_mono; [exact H1|]. intros po s2 ms2 H2. cbv beta.
  unfold pl_zcont in H2.
  destruct pi as [i|]; destruct po as [o|]; cbv beta iota in H2 |- *.
  - apply pl_implM_gbind'. eapply implM_mono; [exact H2|]. intros inb s3 ms3 H3. cbv beta zeta.
    apply pl_implM_gbind'. eapply implM_mono; [exact H3|]. intros outb s4 ms4 H4. cbv beta zeta.
    apply pl_implM_gbind'. eapply implM_mono; [exact H4|]. intros ri s5 ms5 H5. cbv beta.
    destruct ri as [is|e]; cbv beta iota in H5 |- *.
    + apply pl_implM_gret. apply evt_done. cbv beta iota.
      unfold gz_look in H5. replace (g_size (set_z (ZInf is) (pl_gb g i o inb outb)) =? 0) with false in H5
        by (symmetry; apply Z.eqb_neq; cbn; lia).
      cbv beta iota in H5. apply pl_gbind_gret in H5. cbv beta iota in H5. unfold pl_gb in H5. exact H5.
    + pl_fail_tac H5.
  - pl_fail_tac H2.
  - pl_fail_tac H2.
  - pl_fail_tac H2.
Qed.

(** With no buffers, the in / out pointers in the head are free. *)
Lemma pl_fields_nobuf : forall (g0 : G) inp outp inp' outp' nxt start skip ni no how eof past rst ao,
  gz_fields addr g0 inp outp nxt start skip ni no how eof past rst ao -> g_size g0 = 0 -> s_ain (g_strm g0) = 0 ->
  gz_fields addr g0 inp' outp' nxt start skip ni no how eof past rst ao.
Proof.
  intros g0 inp outp inp' outp' nxt start skip ni no how eof past rst ao (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9) Hs
    Ha.
  refine (conj _ (conj _ (conj _ (conj F4 (conj F5 (conj F6 (conj _ (conj _ _)))))))).
  - intros H. contradiction.
  - intros [H _]. contradiction.
  - intros [H _]. contradiction.
  - intros H. contradiction.
  - intros [H _]. contradiction.
  - (* at size 0 only the size-0 half speaks, and it names no buffer *)
    intros Hw. split; [intros H; contradiction| exact (proj2 (F9 Hw))].
Qed.

(** A fresh block: writable, its bytes. *)
Definition pl_blk (m : mem) (p : ptr) (n : Z) (bs : list byte) : Prop :=
  wr_at psegs m (addr p) n /\ bytes_at psegs m (addr p) bs.

Lemma pl_blk_munch : forall m m' p n bs W, pl_blk m p n bs -> munch W m m' -> wmono psegs m m' ->
  Z.of_nat (length bs) = n -> disjoint_from W (addr p) n -> pl_blk m' p n bs.
Proof.
  intros m m' p n bs W [Hw Hb] Hmu Hwm Hl D. split; [eapply wr_at_transport; [exact Hw| exact Hwm]|].
  eapply bytes_at_transport; [exact Hb| exact Hmu|]. rewrite Hl. exact D.
Qed.

Lemma pl_blk_keeps : forall m m' p n bs K, pl_blk m p n bs -> keeps psegs K m m' -> In (addr p, addr p + n) K ->
  Z.of_nat (length bs) = n -> pl_blk m' p n bs.
Proof.
  intros m m' p n bs K [Hw Hb] HK Hin Hl. split.
  - eapply wr_at_agree; [exact Hw|]. eapply keeps_agree_iv; [exact HK| exact Hin| lia| lia].
  - eapply bytes_at_agree; [exact Hb|]. eapply keeps_agree_iv; [exact HK| exact Hin| lia| lia].
Qed.

(** The model's bytes for a block: what memory holds there. *)
Lemma pl_gz_bytes_of : forall bs : list byte, gz_bytes (map (fun b => bv_unsigned b) bs) = bs.
Proof.
  intros bs. unfold gz_bytes. rewrite map_map. rewrite <- (map_id bs) at 2. apply map_ext. intros b.
  apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap. apply Z.mod_small. apply bv_unsigned_in_range.
Qed.

Lemma pl_u8_blk : forall m p n bs, pl_blk m p n bs -> Z.of_nat (length bs) = n ->
  u8arr psegs m (addr p) (gz_bytes (map (fun b => bv_unsigned b) bs)).
Proof. intros m p n bs [Hw Hb] Hl. rewrite pl_gz_bytes_of. split; [exact Hb| rewrite Hl; exact Hw]. Qed.

Lemma pl_bytes_range : forall bs : list byte, Forall (fun c => 0 <= c < 256) (map (fun b => bv_unsigned b) bs).
Proof.
  intros bs. apply Forall_forall. intros x Hx. apply in_map_iff in Hx. destruct Hx as (b & <- & _).
  pose proof (bv_unsigned_in_range 8 b) as H. unfold bv_modulus in H. cbn in H. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* The handles gz_look builds, on an explicit record (cheap conversions)     *)
(* ------------------------------------------------------------------------- *)

Ltac pl_rec g :=
  destruct g as [gself gx gmode gfd gpath gsize gwant gin gout gdirect gjunk ghow gagain gstart geof gpast glevel
                 gstrategy greset gskip gseek gerr gmsg [gsrc gain gnout gaout gz]];
  cbn [pl_gb set_z set_size set_src set_ain set_out set_in set_strm g_self g_x g_mode g_fd g_path g_size g_want g_in
       g_out g_direct g_junk g_how g_again g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_msg
       g_strm s_src s_ain s_nout s_aout s_z b_ptr b_data] in *.

Lemma pl_gen_ok_g0 : forall (g : G) i o inb outb, gz_ok g -> g_size g = 0 -> gz_ok (set_size 0 (pl_gb g i o inb outb)).
Proof.
  intros g i o inb outb H Hs. unfold gz_ok, out_live in *. pl_rec g. subst gsize.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                 H19 & H20 & H21 & H22 & H23 & H24 & H25 & ?Hag).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj _ (conj H20 (conj H21
         (conj _ (conj _ (conj H24 (conj H25 Hag))))))))))))))))))))))))).
  - lia.
  - intros Hc. exfalso. apply Hc. reflexivity.
  - intros [Hc _]. exfalso. apply Hc. reflexivity.
Qed.

Lemma pl_gen_er_g0 : forall (g : G) i o inb outb, Forall (fun c => 0 <= c < 256) outb ->
  gz_er (Some g) -> g_mode g = GZ_READ -> g_size g = 0 ->
  x_have (g_x g) = 0 -> gz_er (Some (set_size 0 (pl_gb g i o inb outb))).
Proof.
  intros g i o inb outb Hob H Hm Hs Hh g1 E _. injection E as <-.
  destruct (H g eq_refl Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & _ & H14 & H15).
  pose proof (H10 Hs) as Ezn. clear H. pl_rec g. subst gsize gz.
  refine (conj H1 (conj H2 (conj eq_refl (conj H4 (conj _ (conj (or_introl eq_refl) (conj H7 (conj H8 (conj H9
         (conj (fun _ => eq_refl) (conj _ (conj H12 (conj Hob (conj H14 H15)))))))))))))).
  - intros Hc. exfalso. exact (Hc Hh).
  - intros Hc. exfalso. apply Hc. reflexivity.
Qed.

Lemma pl_gen_ok_g1 : forall (g : G) i o inb outb is, gz_ok g -> g_size g = 0 -> g_mode g = GZ_READ ->
  0 < g_want g < 2 ^ 30 -> zlen inb = g_want g -> zlen outb = g_want g * 2 ->
  gz_ok (set_z (ZInf is) (pl_gb g i o inb outb)).
Proof.
  intros g i o inb outb is H Hs Hm Hw Hi Ho. unfold gz_ok, out_live in *. pl_rec g. subst gsize.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                 H19 & H20 & H21 & H22 & H23 & H24 & H25 & ?Hag).
  refine (conj H1 (conj _ (conj H3 (conj H4 (conj H5 (conj _ (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj _ (conj _ (conj _
         (conj _ (conj _ (conj H24 (conj H25 Hag))))))))))))))))))))))))).
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - intros _. rewrite Hm, Z.eqb_refl. cbv iota. lia.
  - intros _. rewrite Hm, Z.eqb_refl. cbv iota. lia.
Qed.

Lemma pl_gen_er_g1 : forall (g : G) i o inb outb is, Forall (fun c => 0 <= c < 256) outb ->
  gz_er (Some g) -> g_mode g = GZ_READ -> x_have (g_x g) = 0 ->
  gz_er (Some (set_z (ZInf is) (pl_gb g i o inb outb))).
Proof.
  intros g i o inb outb is Hob H Hm Hh g1 E _. injection E as <-.
  destruct (H g eq_refl Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & _ & H14 & H15).
  clear H. pl_rec g.
  refine (conj _ (conj H2 (conj eq_refl (conj H4 (conj _ (conj (or_intror eq_refl) (conj H7 (conj H8 (conj H9
         (conj _ (conj _ (conj H12 (conj Hob (conj H14 H15)))))))))))))).
  - destruct H1 as [E|(E1 & E2 & _)]; [left; exact E| right; split; [exact E1| split; [exact E2| lia]]].
  - intros Hc. exfalso. exact (Hc Hh).
  - intros Hc. exfalso. lia.
  - intros _. exists is. reflexivity.
Qed.

(** At gz_error's entry on the inflateInit2-failure arm: the handle with size 0 again. *)
Lemma pl_gen_rel_g0 : forall (g : G) i o inb outb m A nxt inp outp start skip ni no ti to how eof past rst ao
    (pad0 pad1 p1 p2 : list byte) pin pout (j' : list byte),
  g_size g = 0 -> s_z (g_strm g) = ZNone ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  u8arr psegs m (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0])) ->
  (forall p bs, g_msg g = Some (p, bs) -> u8arr psegs m (addr p) (gz_bytes (bs ++ [0]))) ->
  rw_cells psegs m A (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) 0
                        (g_want g) pin pout (g_direct g) how start eof past (g_level g) (g_strategy g) rst skip
                        (g_seek g) (g_err g) (msg_addr addr g) (pad0_14 g pad0) pad1) ->
  rw_cells psegs m (A + GZ_OFF_STRM) (zs_head 0 0 ti no ao to p1 p2) ->
  rw_cells psegs m (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 j'] ->
  gz_rel psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m A (set_size 0 (pl_gb g i o inb outb)).
Proof.
  intros g i o inb outb m A nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 pin pout j'
         Hs Hz Hf Hd Hr Hp Hm GH ZS ZZ.
  pl_rec g. subst gsize gz.
  exists nxt, pin, pout, start, skip, 0, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact GH|]. split; [exact ZS|].
  split.
  { destruct Hf as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))).
    - intros H. exfalso. apply H. reflexivity.
    - intros [H _]. exfalso. apply H. reflexivity.
    - intros [H _]. exfalso. apply H. reflexivity. - exact F4. - exact F5. - exact F6.
    - intros H. exfalso. apply H. reflexivity.
    - intros [H _]. exfalso. apply H. reflexivity.
    - (* size 0, and pl_gb sets next_in = NULL (SrcIn 0) and avail_in = 0 *)
      intros Hw. split; [intros H; exfalso; apply H; reflexivity| intros _; split; reflexivity]. }
  split.
  { split; [intros H; exfalso; apply H; reflexivity|]. split; [intros [H _]; exfalso; apply H; reflexivity|].
    split; [intros H; exfalso; apply H; reflexivity|]. split; [exact Hp| exact Hm]. }
  split; [exists j'; exact ZZ|].
  split; [exact Hd| exact Hr].
Qed.

(** At gz_avail's call after inflateInit2 succeeded: the handle with both buffers and the inflate state. *)
Lemma pl_gen_rel_g1 : forall (g : G) i o bsi bso is m A nxt inp outp start skip ni no how eof past rst ao
    (pad0 pad1 p1' p2' : list byte),
  g_size g = 0 -> g_mode g = GZ_READ -> x_have (g_x g) = 0 ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  Z.of_nat (length bsi) = g_want g -> Z.of_nat (length bso) = g_want g * 2 ->
  rw_cells psegs m A (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g)))
                        (g_want g) (g_want g) (addr i) (addr o) (g_direct g) how start eof past (g_level g)
                        (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g) (pad0_14 g pad0) pad1) ->
  rw_cells psegs m (A + GZ_OFF_STRM) (zs_head 0 0 0 no ao 0 p1' p2') ->
  zri m (A + GZ_OFF_STRM) is -> i_tin is = 0 -> i_tout is = 0 ->
  u8arr psegs m (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0])) ->
  (forall p bs, g_msg g = Some (p, bs) -> u8arr psegs m (addr p) (gz_bytes (bs ++ [0]))) ->
  pl_blk m i (g_want g) bsi -> pl_blk m o (g_want g * 2) bso ->
  ivs_disjoint (gz_fp addr dblocks iblocks
                  (set_z (ZInf is) (pl_gb g i o (map (fun b => bv_unsigned b) bsi) (map (fun b => bv_unsigned b) bso)))) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63)
    (gz_fp addr dblocks iblocks
       (set_z (ZInf is) (pl_gb g i o (map (fun b => bv_unsigned b) bsi) (map (fun b => bv_unsigned b) bso)))) ->
  gz_rel psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m A
    (set_z (ZInf is) (pl_gb g i o (map (fun b => bv_unsigned b) bsi) (map (fun b => bv_unsigned b) bso))).
Proof.
  intros g i o bsi bso is m A nxt inp outp start skip ni no how eof past rst ao pad0 pad1 p1' p2'
         Hs Hmd Hh Hf Hli Hlo GH ZS Hz Hti Hto Hp Hm [Hwi Hbi] [Hwo Hbo] Hd Hr.
  pl_rec g. subst gsize.
  exists nxt, (addr i), (addr o), start, skip, 0, no, 0, 0, how, eof, past, rst, ao, pad0, pad1, p1', p2'.
  split; [exact GH|]. split; [exact ZS|].
  split.
  { destruct Hf as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))).
    - intros _. exists i. split; reflexivity.
    - intros _. exists o. split; reflexivity.
    - intros _ H. exfalso. exact (H Hmd Hh). - exact F4. - exact F5. - exact F6.
    - intros H. exfalso. apply H. reflexivity.
    - intros (_ & Hw & _). exfalso. cbn [g_mode] in Hw. rewrite Hmd in Hw. unfold GZ_READ, GZ_WRITE in Hw.
      discriminate Hw.
    - (* a read handle *)
      intros Hw. exfalso. cbn [g_mode] in Hw. rewrite Hmd in Hw. unfold GZ_READ, GZ_WRITE in Hw. discriminate Hw. }
  split.
  { split.
    - intros _. exact (pl_u8_blk m i _ bsi (conj Hwi Hbi) Hli).
    - split.
      + intros _. exact (pl_u8_blk m o _ bso (conj Hwo Hbo) Hlo).
      + split; [intros H; exfalso; apply H; reflexivity|]. split; [exact Hp| exact Hm]. }
  split; [split; [exact Hz| split; symmetry; assumption]|].
  split; [exact Hd| exact Hr].
Qed.

(* ------------------------------------------------------------------------- *)
(* Allocation lists                                                          *)
(* ------------------------------------------------------------------------- *)

Lemma pl_forall_perm : forall {T} (P : T -> Prop) l l', Permutation l l' -> Forall P l -> Forall P l'.
Proof.
  intros T P l l' Hp H. rewrite Forall_forall in H |- *. intros x Hx. apply H.
  eapply Permutation_in; [apply Permutation_sym; exact Hp| exact Hx].
Qed.

Lemma pl_disj_perm : forall l l', Permutation l l' -> ivs_disjoint l -> ivs_disjoint l'.
Proof.
  intros l l' Hp. induction Hp as [| x l l' Hp IH | x y l | l l' l'' H1 IH1 H2 IH2]; cbn [ivs_disjoint].
  - tauto.
  - intros [Hx Hl]. split; [eapply pl_forall_perm; [exact Hp| exact Hx]| exact (IH Hl)].
  - intros [Hy [Hx Hl]]. inversion Hy as [|y' l0 Hyx Hyl]; subst. cbv beta in Hyx.
    split; [constructor; [cbv beta; lia| exact Hx]|]. split; [exact Hyl| exact Hl].
  - intros H. exact (IH2 (IH1 H)).
Qed.

Lemma pl_disj_app : forall l1 l2, ivs_disjoint l1 -> ivs_disjoint l2 ->
  Forall (fun iv => Forall (fun jv => snd iv <= fst jv \/ snd jv <= fst iv) l1) l2 -> ivs_disjoint (l1 ++ l2).
Proof.
  induction l1 as [|a l1 IH]; intros l2 H1 H2 H12; cbn [app ivs_disjoint] in *; [exact H2|].
  destruct H1 as [Ha H1]. split.
  - apply Forall_app. split; [exact Ha|]. rewrite Forall_forall in H12 |- *. intros b Hb. specialize (H12 b Hb).
    inversion H12 as [|? ? Hba _]; subst. cbv beta in Hba |- *. lia.
  - apply IH; [exact H1| exact H2|]. eapply Forall_impl; [|exact H12]. intros b Hb. inversion Hb; subst. assumption.
Qed.

Lemma pl_rw_cells_app : forall m A cs1 cs2,
  rw_cells psegs m A cs1 -> rw_cells psegs m (A + Z.of_nat (cells_size cs1)) cs2 -> rw_cells psegs m A (cs1 ++ cs2).
Proof.
  intros m A cs1 cs2 [[W1 B1] (HA1 & HN1 & HW1)] [[W2 B2] (HA2 & HN2 & HW2)].
  pose proof (cells_bytes_length cs1 W1) as L1.
  unfold rw_cells, cells_at. rewrite cells_wf_app, cells_bytes_app, cells_size_app, bytes_at_app.
  split; [split; [split; assumption|] |].
  - split; [exact B1|]. rewrite L1. exact B2.
  - split; [lia|]. split; [lia|]. intros i Hi. destruct (Z_lt_dec i (Z.of_nat (cells_size cs1))).
    + apply HW1. lia.
    + replace (A + i) with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1))) by lia. apply HW2. lia.
Qed.

Lemma pl_cells_recast : forall m A cs cs', rw_cells psegs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs ->
  rw_cells psegs m A cs'.
Proof.
  intros m A cs cs' [[W B] R] W' E. split; [split; [exact W'| rewrite E; exact B]|].
  rewrite <- (cells_bytes_length cs' W'), E, (cells_bytes_length cs W). exact R.
Qed.

(** The z_stream's private 64 bytes as gz_look writes them (zalloc, zfree, opaque among them). *)
Lemma pl_split64 : forall m a j, rw_cells psegs m a [CB 64 j] ->
  exists zm zst za zf zo zr, rw_cells psegs m a [C8 zm; C8 zst; C8 za; C8 zf; C8 zo; CB 24 zr].
Proof.
  intros m a j H. pose proof H as [[Hwf _] _]. cbn [cells_wf cell_wf] in Hwf. destruct Hwf as [Hl _].
  exists (le_bytes_to_word (firstn 8 j)), (le_bytes_to_word (firstn 8 (skipn 8 j))),
         (le_bytes_to_word (firstn 8 (skipn 16 j))), (le_bytes_to_word (firstn 8 (skipn 24 j))),
         (le_bytes_to_word (firstn 8 (skipn 32 j))), (skipn 40 j).
  eapply pl_cells_recast; [exact H| |].
  - cbn [cells_wf cell_wf]. repeat split. rewrite length_skipn. lia.
  - cbn [cells_bytes cbytes]. rewrite !le8_le_bytes_to_word by (rewrite length_firstn, ?length_skipn; lia).
    rewrite !app_nil_r.
    replace (skipn 40 j) with (skipn 8 (skipn 32 j)) by (rewrite skipn_skipn; reflexivity). rewrite firstn_skipn.
    replace (skipn 32 j) with (skipn 8 (skipn 24 j)) by (rewrite skipn_skipn; reflexivity). rewrite firstn_skipn.
    replace (skipn 24 j) with (skipn 8 (skipn 16 j)) by (rewrite skipn_skipn; reflexivity). rewrite firstn_skipn.
    replace (skipn 16 j) with (skipn 8 (skipn 8 j)) by (rewrite skipn_skipn; reflexivity). rewrite firstn_skipn.
    apply firstn_skipn.
Qed.

(** A handle with no buffers and no stream state owns its block, its path and its message. *)
Lemma pl_perm_allocs : forall g : G, g_size g = 0 -> s_z (g_strm g) = ZNone ->
  Permutation (gz_allocs dblocks iblocks g)
              ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)]).
Proof.
  intros g Hs Hz. unfold gz_allocs, gz_owned, z_allocs. rewrite Hs, Hz.
  change (0 =? 0) with true. cbv beta iota. cbn [app]. rewrite app_nil_r.
  apply perm_skip. apply Permutation_cons_append.
Qed.

Lemma pl_fp_nobuf : forall g : G, g_size g = 0 -> s_z (g_strm g) = ZNone ->
  gz_fp addr dblocks iblocks g =
  (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE)
  :: (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1)) :: fp_of addr (msg_allocs g).
Proof.
  intros g Hs Hz. unfold gz_fp, gz_allocs, gz_owned, z_allocs. rewrite Hs, Hz.
  change (0 =? 0) with true. cbv beta iota. cbn [app]. rewrite app_nil_r. reflexivity.
Qed.

(** The footprint of a handle whose message was replaced (gz_error), from the old one's. *)
Lemma pl_fp_msg : forall (g0 g2 : G),
  g_size g0 = 0 -> s_z (g_strm g0) = ZNone -> g_size g2 = 0 -> s_z (g_strm g2) = ZNone ->
  g_self g2 = g_self g0 -> g_path g2 = g_path g0 ->
  ivs_disjoint (gz_fp addr dblocks iblocks g0) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g0) ->
  (forall p bs, g_msg g2 = Some (p, bs) -> 0 < addr p /\ addr p + zlen bs + 1 < 2 ^ 63
      /\ Forall (fun iv => addr p + zlen bs + 1 <= fst iv \/ snd iv <= addr p)
                ((addr (g_self g0), addr (g_self g0) + GZ_STATE_SIZE)
                 :: fp_of addr [(fst (g_path g0), zlen (snd (g_path g0)) + 1)])) ->
  ivs_disjoint (gz_fp addr dblocks iblocks g2)
  /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g2).
Proof.
  ltac2:(KReplay.run1z (kr_t_PLook ()) [] "#'15p%1p%2p%3p%4p%5p%6p%7p%8p'2g0000p,3ptrp,2DSp,2ISO3S10Q10g001>S11g001XS12g0026S13!sV3f1O4g003DS14O3Q!sW$3b!sv-2S15g0050S16!s=,g006;S17!su42O4O3g007I!sj18!t'$Q12Q!tR62O4Q!tM&Q15Q!t7/Q!t263O!sR$!sy%!sD%g008WS19!sR44O4Q!s=65O!ud+9eS1:!sl+:ES1;Q12O1O2S1<g00:eS1=!sg7Q!s=66!uu&<3S1>g00=FS1?!sL3p,4addrp,7dblocksp,7i!s0%f7O7O1g00>RS1@Q1:!vP$2O2S1AQ1Ag00?3S1Bg00?NS1CQ14g00?jS1D!sO%f0O3S1EO2Q1Cg00@GS1F!s@/Gg00@dg00AAS1Hg00A_S1Ig00BDS1JO1O1S1KQ!s@$BiS1LQ!s%0!sG$!s$%S1MO1S1NO2S1OO2O2i202ivpB0120S1PQ!umQ8O7O!y-&Q!wF&!wd%CNS1QQ1<O1S1Rg00D0S1S!w=4:!{'$E=S1TQ!w{$E_S1U!sv1f1f0O4O2S1VO3Q1BQ!v]$!tc&f!x_&W!s?%g00F?S1XQ1X!sG-g00F\S1YQ12f1O2O2Q1H!v3%2Q1OO2S1ZQ1@Q!wp'GhS1[g00HBS1\Q!ss03O1Q!sn%2!sn1S1]Q!x,%\Q1G!sU-O2O2!v{'^g00H^S1_!t9$U!xN%!sR&!{S7<O4S1`O1S1a!tU$ag00I>S1bO2!vV$JSS1c!s\'!sl&_Q!{{'!z=&dQ!vo,2Q1D!ws3=!tE9eO3S1f!tE$Y!s_$F!s_3eO3!ux1g!tc$K_S1hQ1dO1S1iO3!s$&!u|$1000i212bspB1121i221p!s1$2g00L?S1j!t,$AO1S1k!zHR:O7Q1kQ1>f0O1i231l!w=$3f2Q!w7L:O4O1S1l!um$lQ!w/%!se;!vhF:O4S1mO3O1S1n!s{$n!vp?m!vp1!tK%!xO1g00L[S1o!u18!w1$S1pg00MlS1qf:f8f7O3O6Q1>Q1pO1Q1jQ!vxT;O7S1r!s^$!|3%P!#4B$s!w#U;O4S1tO1S1u!v#$u!w&e!sy$v!w&%w!s{$w!w&?v!w&EQ!v}6;!v},xQ1qf;f9f8!vx%!v2&Q1xO3g00ODS1y!vK$x!s+$B!zQ&Q1s!~h&3Q1y!te'`!s/'B!wi$!u|7!sc%X!s40!vS@fO1S1z!u{$zQ1g!uYK<O4O3S1{O3S1|O3S1}O1!uT-}O3!u6&2Q1yQ1<Q1e!s+$!u0=!xp7=!|q%~!tm$~!u@&S20!xpJf0!xX$21Q1XQ!s+%!xX9!sO$!xW4{!x1$22!uP/22!uP/B!#8X'Q1[Q1\Q!#<v&Q20O3!#82,Q!#=Q&!s?$!#<8$42j!#<8$4Q1|!#:K%!st:!{QW=O4S23!uw%4!uw$4!{Q>!sP$!ux2S25!u;;5!#7L&!u5%{O3!xF${!#;l$!xS-!wr+25!vo+6!vo06O3O2f1!urM!y=5?!y=$27!u\$7!y=+8!u4;8!u41!#3T[>O4S29!w%%:!tK$:!w%?9!#3TX>!#3T&!y8s@O4S2;!u5%<!u5$<!u5?;!y87=!w&;=!w&1!u]E?O4O3S2>!ya%2>!ya%!y']A!y'%?!uO$?!y'+@!u#;@!u#11Q1kf1!y3^BO4S2A!v|%B!tS$B!v|?A!v|7C!vWGB!vW%DO3S2E!y<&!#6bMC!vF%F!tq$F!#<QdCO4S2G!un%H!s{$H!un?G!{{62D!#3/$I!#3//IO3O2S2J!#DI$f1!wj%Q1h!#D2$2K!#3p&=!vTG@!|d%S2L!#QH%kQ!sh+!umWAO4S2M!um%N!um$N!um?M!~jYA!xZ%OO3S2PO3!#C$%2K!v#$;Q1Ap-0f0g00ObS2Qg00P>S2Rn1011230002!s%$!s#$i251e!{T$5S2Sg00P[S2TQ2Ef0O6Q2Rg00Q7S2UQ2Jf0O2i262H0pB2126i271H!sa$7f0O1!s0%!vW$k!}_VF!z?%V!vS$V!}_+WO3!}T+f1O3S2X!}l&F!s;/Y!}y-W!}y%!#3<^H!t[%Z!t[$Z!t[+[!#3<:[!#3<-f1!yb+!y_$f3f2O3S2\!yn^HO4S2]!yn%^!td$^!yn?]!ynYH!#9Z+!u5-4f!|0$_!u5^IO4S2`!u5%a!u5$a!u5?`!u5YI!u5'g00QVS2b!u:$k!{|+Q1kf0f5f0!{p2122123!{k'c!um&5f!|s$d!um^JO4S2e!um%f!um$!#R|>2e!umYJ!~l%gO3!}j$!#:R$4Q2gO3Q!uz&A!uz-Af0f7f1!uz@h!uz&6f5O3S2i!uz^KO4S2j!uz%k!uz$k!uz?j!#;G6l!u}GK!xl%f1!uz&Af6Q2l!{2&Af7!u4XLO4S2!#T<$2n!u4$!#T<>2!#T<5O3f0!tQ&8!tQXMO4S2o!tQ%p!tQ$p!tQ?o!tQ7Q1y!x-[NO4S2q!tM%r!tM$r!tM?q!{&7A!zS&9!x6GO!#=%&s!tk31Q1RQ!#aH5QO4Q!#`w'!#`d$!#`''^!#A9LS!#8C$t!u[$t!#8C'uQ!#^o6!#^aTSO4S2vO3S2!#Vk>2!#Vk1S2xO4Q!#^T6!#^N$!#^I$S2y!#;+UQ!ug%z!ug$z!ug+{O3S2|!#<d+2O3S2}!#<d1!s;$~!#;I,{O3S30!#<g$!#EQPR!tU$31Q1XQ3!#WO&S32!#3{]RO4S3!#RT$34!s~$!#RT>3!#RT635!zkGQ!#[&'3!#R-/36O3O2i283HAP!wj$8i292Hm!s2$9!x0'!#V>$!|&$8!t=GN!#5:%0Q2sQ!#[y%!s\EP!~a%k!vV3!|^;R!|^iT!xF%7!wF$!#T>'38!|^jTO4S39O3S3!#Su>3!#Su1S3;!|^F!|[332!#E],Q35!sz%!sG/5!sG02!#EY&!#XR-u!vY:2wO1S3<!vE$<Q2x!vE%!#L,GRO4O3S3>!z@%?!z@0?O3!uQ$128!z3'0123Q!#31'!~B-!|sXQO4S3@!|s%A!u4$A!wO?@!|s7B!vh5BO3Q!#3O&!#b$'!#T6/38!vh:3:O1S3C!tZ$CQ3;!t2%D!vhGT!vh%E!vh%F!#SGTU!{T%G!tK$G!#SGdUO4S3H!v|%I!s{$I!v|?H!#<f5!uD'J!y-0JO3O2S3K!#SG%F!#RU2!#6w'35Q!yp'!#R|5!{5+!zhIS!v~%M!sv%N!#Qk-2SQ2TQ3F!#Q$%Q2UQ3Kf0O2!#Pu$!#Pp:!#w{%Q!#Ow$CQ2YQ!#z<$S3O!ue+f1O3S3!yW&Q!#NA<!x>5Z!x>%Q!wA$Q!x>eZO4S3R!x>%S!s{$S!x>?RO!#J&WZ!#:-&!ww,_!ujM[!uj%T!tm$T!uje[O4S3U!uj%V!s{$V!uj?U!ujY[!uj-!#OZ'2cQ!#Ny<!up5\!up%W!ts$W!upe\O4S3X!up%Y!s{$Y!up?X!upY\!#GQ%3Z!#Ob13Z!#Ob-2hQ!#O%<!v&5]!v&%[!u,$[!#=N'!#We^]O4S3!#We$3^!s~$!#We>3!#WeY]!xw'!#Oj/3\!#Oj>!uu5^!uu%_!tu$_!uu&!#O+@!sk5_!sk%`!sk$`!sk+!#NF:!sg5`!sg%a!sg$a!zO+!#M`,!wS\aO4S3b!wS%c!t-$c!wS?b!wSYa!#G@+dQ!#78-;!#<JTd!v'%e!t{$e!}TedO4S3f!ux%g!s{$g!ux?f!#@H6h!u{Gc!#;<$i!u~%j!#<v/j!#J@$:3Hr!#EL$:i2;3HrA!s3$;!#JA8!ui\`O4S3k!ui%l!ui$l!ui?k!xcY`!}8+0Q3d!#Kh&!u'\bO4S3!#Yt$3n!u'$!#Yt>3m!u'Yb!u'%!#?;/!#G?<9!xS81S3o!to$o!#6-'p!t\%C!#FY,pO3!#@2%Q3P!{kSe!t5%q!t5$q!{keeO4S3r!v{%s!s{$s!v{?r!{k7t!v~Gd!{k%u!{k%v!{k0v!#Kk':!{]'!$-l$!wOWb!v@%w!uC$w!wO+x!wO5x!wO,!#K&+!vh\cO4S3y!vh%z!tK$z!vh?y!#Hy6i!zA%!#L_8!tcWfO4S3{!tc%|!tc$|!tc?{!xM7}!xMGf!xM%~O3S40!#8&Tg!w{$41Q1XQ41!{=egO4S42!un$43!s{$3!un>!sP$!wS4~!zi$44!zi/44O3O2S45!#MN%0!#MN3hQ3uO3S46!#MC4!|7Ie!vh$47O3S48!#M8440!#M8,45!#M8C3OQ!#LhE!vqFlO4S4!$-_$4:!vq$!#Yh>4!$-_YlO!#t'0!#sw_mO4S4!$-S$4<!u%$!$-S>4;!u%Ym!u%+!#K>H!u/FnO4S4=!u/%>!u/$>!u/?=!u/Yn!z$%?!#JU14?!#JUK!uAFoO4S4!#[f$4A!uA$!#[f>4!#[f64B!uDGoO!#rX44BO!#rX`pO4S4C!u4%D!u4$D!u4?C!u45!#rXcqO4S4E!tQ%F!tQ$F!tQ?E!tQ7!#rX]rO4S4!$19$4H!tM$!$19>4!$1961!#rXOs!x6%S4I!#=+ftO4S4J!u5%K!u5$K!u5?J!|XYt!|X%L!u/%M!#],,}!#?[$2~!#?P'!#;_Pv!#;_$N!u1$N!#;_dvO4S4O!v-%P!s{$P!v-?O!}E7Q!v1Gu!v1%R!v1%S!#<3/S!#<3$Ti2<3Hr!#p$$<!#D-'!#ozWr!~\&0Q4I!#K8%4LQ1k!yZguO4S4!#]W$4V!vR$!#]W>4!#]W5S4WQ!v%%!#FR54Q!#Eq34Q!#Eq,!yGQw!yG%X!tv$X!yGewO4S4Y!us%Z!s{$Z!us?Y!|OYv!#<2&S4[!yA0[O!#J9&!y7+0123Q!|s/!vh,W!vh5W!vh-S!xI7Q1Rg00R3S4\Q1Rf0O!z6%!#uj7vO4f0O3Q1QQ1<!sM=x!sM%!v{31Q1Rf3!#vSf}!xS%]!wV$]!#LR&4^!w15!#vSW}O4S4_O3S4`!xZ?_!xZ1S4aO!#vSF!{6Q{!ua%b!ua$b!ua$S4c!{9`{O4S4d!{9%e!s~$e!u]?d!{93S4f!{<7!y&%;!$b`$4gf2!$d?,!sr'gf0!wZ5f!$VL+!z=%!t9+!vm%S4hi2=2p0n200112=0001!$6k%1Q1ii2>1x!$70$>000210!sJ$!|_'i!|_0i!|_+9i2?2E!$#r$?f1!u4$:!zr7!{I7zO4Q1TQ1<f0O2!{Q9!sF&!v[$!{Ydp+01@!xy%j!wy$j!#51'!{Yg!t,&S4kO!#P7?!#^P2!{VR4!ug;4`O1S4l!uP$lQ4a!uP9!ye62Q4h!y,7!xk'm!xk0m!xk,!xe&0!x_K}O!$+=$!xX=Q!$pN34f3O4!xml!$Pk$4n!vC$n!#5K'o!xpmCO4S4pO3S4q!xs?p!#5N2r!xvFf0f3f2Q4\!vN>3f2O4O2O2O!$su43O!$^M&CQ1]Q1OO!$Kb4!$s7-4O!$s7&!$,[%!t},s!$s754!#51$pB01!$dA<!w]8!$Xj$4t!w]$t!}LtAO4S4u!}LAu!}LB!vk44!vk-4s!vkE5!vk+4O2S4v!t</!vk65!vk\B!vk%w!vk$w!vktBO4S4x!vkAx!vk@!#4}0o!#4}:qO1S4y!u<$yQ4r!u<If5!sW$v!tK:S4z!#4{/zO3O2f0!xH16!|5/!x1/7!x1+6O!$|w4!xl@8!sa+7!|Y3{!xl68!xl\E!xl%|!u}$|!xltEO4S4}!xlA}!xlECQ4{!vSE9!vS+8O2S4~!|AB9!vS\!$[9$50Q1XQ50!vStFO4S51!vS@51!vS>!#FnQp+01G!uH%2!uH$2!#O%c!sy&S53O3O1S54!s~$!$FI>53O!#O+E!}u49!zv$~!}u;55!}u/55!}u-!yO/:!yO+9!}_S<!sa+;!sa3!z/4<!z/\I!we%6!ve$6!z/tIO4S57!z/A7!z/@!v@>=!v@+<!v@D=!v@1!#t:@!vH8L!vH%8!vH$8!#C8&59!{2aLO4S5:!{2%;!t%$;!vJ?:!{25S5<Q2K!zS%=!}YXM!uP%>!tM$>!}YhMO4S5?!uM%@!s~$@!uM??!}YX?!sy+f>!yX<S5A!}`0AO3O2S5B!#uJ:!vQIJ!vQ%!~L$5C!vQhJO4S5D!vQ%E!s~$E!vQ?D!vQ6!xu'FO3!uMYK!uM%G!tM$G!uMhKO4S5!$I'$5I!s~$!$I'>5H!uM>JO!#y735=!#y7,5B!$GID!#3L4B!#3L'A!#3L1!$pf&2Y!sR-O2!#7^AD!sv+C!#4DCD!#4D-!$p3,!$HdMp+01!$[u$5K!v}$K!w}hRO4S5L!w}%M!s~$M!w}?L!w}<O!$HDUp+01!$bY$5N!tJ$N!uJhSO4S5!#mE$5P!s~$!#mE>5O!uJ?!$G|Yp+01!$[K$5Q!tP$Q!uPhTO4S5!$M`$5S!s~$!$M`>5R!uP:S5T!#|,15T!$G\\p+01!$UY$5U!tb$U!#;{'V!ueaUO4S5W!ue%X!t%$X!ue?W!x7<!#|N/5VO!$G<Np+01V!uU%Y!tR$Y!uU&!$G?Qp+01W!sn%Z!sn$!$|K&O!$GBLp+01X!sj%[!sj$!$Kj&!se$!$GEbp+01YO4S5\!w9%]!t1$]!w9?\!#7m=^!#646L!#64'K!#640S5_!#7/5L!#7/EN!sy+MO2S5`!#72AN!#72-S5a!$HdUp+01!$S=$5b!vB$b!~<h\O4S5c!wB%d!s~$d!wB?c!#DR6e!#B-E!#6j$`!#B#;f!#B#/fO3O2i2@4Hpf'pB112@i2A3Hpa!s3$A!$H|p!{H&S5g!u~%h!tz$h!u~?g!~U=0Q5^!$HYbp+01ZO4S5i!t`%j!t`$j!t`?i!t`:!#@$9M!{#+L!#?02!$D1Lp+01!$][$5k!tp$k!#7+'l!t]%!$h8,5lO3!tL-!|qDO!tp+NO2S5m!|qBO!|q1n!#A$$!|qT!$Z+$5o!uE$o!|qh]O4S5p!x7%q!s~$!#jS>5p!|q7r!|qFO!t&$m!|q<s!|q0sO!#oH&@!|b'!$J%$!wP$5_!xvS!$f?$5t!tS$!$}e'5u!xv5u!xv,!#6i05a!w/a[O4S5!%U~$5w!tV$!$~9>5v!}z<!t^'n!#T{B!tfI^O4S5x!tf%y!tf$y!tf?x!xo7z!#A{%{!{<X!$^^$5|!tK$|!{<h_O4S5}!uK%~!s~$~!uK?}O!#T4VQ!sy+fP!se0!{@060!{@/60O3O2S61!#T4:5e!vj%62!#R%45r!sB&3!#Ov5{!#Ov,61!#OvVT!#5&'SO!#OvBT!#5zEV!sv+UO!#OvBV!#5w-!#OvG!xwIdO4S64!xw$65Q1XQ!s+%!xw:!sP$!}+;!$KOcp+01eO4S66!t^%7!t^$7!t^?6!t^=!$K+jp+01fO4S68!td%9!td$9!td?8!td:!%>q0K!$J^mp+01gO4S6!#ag$6;!ts$!#ag>6!#ag66!#ag$!#Lk/6<O!$J;_p+01hO4S6!$Ng$6>!ti$!$Ng>6!$Ng5!$J>bp+01iO4S6!#bY$6@!tT$!#bY>6!#bY5O!$JA]p+01jO4S6!%WG$6B!tP$!%WG>6!%WG5!tK$!#Nu%!#5B$C!#3j?_!#3j'^!#3j0S6D!#3m5_!#3m-!zMalO4S6!$NO$6F!ub$!$NO>6E!~$<S6G!uP&6D!$JH%\Q2~!u%2!#<FUnO4O1S6H!tk$HQ1bO2S6IO4S6J!uqanO4S6K!uq%L!t+$L!uq?K!uq3S6MO4S6N!#<RE!$?`+f_O2S6O!xP/P!#<X1Q!#<X/Q!#<X$Ri2B3Hp!%x6$B!#E&'!#N`4!#4p$Q6C!#M6%!%XQ%!z;>`O1Q6O!z41S!z46`!z4mmO4S6T!wA%U!wA$U!wA?T!#5[6V!#:q'!z4%S!#Gt+6NO3S6WO!#G;0!s<%X!uE2!zPVo!zP%Y!u/$!#[|$S6Z!#CsboO4S6[!v2%!wh$!s+%!v2;[!zM5]!#CvG!%Ve+f!#YI/S6^!zG2_!zG0_O!#L;&!z=+0123Q!~V/!wH,VO!#KZ26V!#KZ+!~l&g00RMS6`!wJ$!z`16Z!%\E-6Y!z8+4S6!#L1&6N!w89!{8$!{F2P!yK%b!#75%cO3S6dO3S6e!tK7!&,\-Q6\!tK/fQ!sc%g!s^6!tB,aO1Q6^O!#DR6a!|U-4S6h!t`&iQ2QO2S6jO2S6kO!$q|36JQ6d!{V$6`Q6eQ6kg00RhS6l!sD$aQ6NQ6cg00SIQ1KQ1NO2S6m!$Pc&KO2S6n!tW$4!sB$!s?'OO!$=u%S6o!s/'p!sN'!s\$qQ2Qg00T1!s}%f1O3pB!%dV$C2Ha!u>$CS6rQ!sP$!sa'!s~+!yB$CS6sf1Q4\g00TUg00U;!t/'O2Q6neO1S6tQ6o!yB&!s%&hg00U\S6uO1Q1;Q6uO1g00VHS6v!yh$vQ12g00VfS6wQ!$:n$f2g00WDS6x!|6$O4f1Q!sC%3!xp%yg00WbS6z!sF$g00X@S6{g00XdS6|!s;'YOS6}g00YnS6~Q6~g00ZNS70g00ZnS71Q!sQ&Q6}Q!sG$Q!sB$[RS72!sB:\6S73!u#%\aS74!s1%]DS75!uc$JO2S76Q!s4&I!}L'77O3S78g00]gS79!sF'L!sF+!&7c$^NS7;O7S7<Q!tP9Q!tK$Q!tF$Q7:!s/'!t<+!t?&!sy$=g00^nS7>!sC$!#3#'7?!z>$79Q76O4Q!t>%@O7S7Ag00_QS7BQ6~O1Q7AO8g00`3!tW+70O2S7Cg00`Uf0f2!xy%aGS7Dg00agS7!|6$1Q!s6$bGf0f2O2Q7EO3dg00c!u2$14f1O3O4S7Fi2D4__ffpB212Di2E8__varmap!s8$Ei2F5__wit!s5$Fi2G4__x!#PJ$Gi2H4__x!}9%Hi2I4__x!%`w$Ii2J4__x4!s4$JS7G!zP1!~E&f0f!v/$Hf2O2S7I!s<&2Q1Xf3!#7;/7Jf!%I/%!sa'1!sZ%Kf!#5w&!sY$Xf4!s^/!t,%LO2S7M!|V-G!s+$H!s+$I!s+$JS7Nf0!#8t:!#9`722O4S7OO3O2S7P!#:D;!sH$1S7QQ1b!#;V?22O4O1S7Rp+01PO5i2K7__arith!wD$Ki2L6__sat4!s6$Li2M!s6%3!s6$M!s<%!#6z&IQ!#=P&6XQ6H!vd%SeQ7SeQ!#5C+bQ2KQ6mQ6pQ6rQ6sQ!#3E6Q!#3@-Q6yQ!~T&Q6{!|19!~68!|_H!|e+=O3Q7?!|54TQ7<O7Q!|0/Q7CQ7F!{$%!zt%!zk%!zc%!z[%!zS%!zK%!zH8!z5$f!#>I/f!|z$UQ7IO2Q!yUC!yR'fcO2S7V!#:C&dO1Q1bQ7RfGO5!x4%!wl%!wx9!#>6+bO3S7!#BX3!s<$!x<,YeQ7Yeg00cRS7Z!xA%O2O6O6Q6`Q6gQ6j!xY'f!xY~!xY7T!x\H6!s/'7!xZ$O3S7[!x_$:!x_+\!x\/!t;:\Q7@O7!xxe7U!#4E&Q1Xf1!#4/0]!&GK&!#4/'!#4Y%!sK/^!yY$7L!#=L/!yE9!y;17PQ7Qf4!y;EMQ!y,'7XQ6L!tE%_eQ!s&$!xr%fO2!xp&iQ2Q!s<'hO2Q2TO4O4O4!y+&1P!#AE$!y+=!x~3!#>n$wQ!&JQ$f1Q!#>^'S7`!yBBg00d3S7a!~zV!#</$4O2g00dWS7b!~q/c!scB8Q7bg00e>!sq-K!sq$eaQ1MO1O3S7d!su&O7S7e!z/,e!ykIS7f!vP'!$VS%!#3C$gQ1CQ7H!$ql-!sC$1O2S7h!sC$K!sC&!yF5S7if0!#3D%~O3!y/=!$oY36!$zP%!$oY,6JO!$oY&e!xl-NQ6c!xlL!xPDQ!xK;!wiC[Q7bQ!wJ0j!wJ,j!wJKk!wJ,!w@&]!w@-!w6&^!w6>lf0!}?&k!w6G!#<N$CQ6X!vx6!#6l@!vxU!#6LE8!#;w%!vi-!vd+!s};c!w-0!w0I!u;'CQ1X!{D$!#5X&!$NK$7h!{O,!wB$CQ7J!w<3!wB2!#5f2fYf]O4!wIE!#5b$CQ7!wI,!#5E$1PO2S7mO6!s$$4Q6R!&3Q$B!s+$@f:f0O6i2N2H1!sz$N!s>$6f9f0O6!s8$!#p9/2126!s0,!s@'f9f2O!#Fo$7i2O2_!#9T$O!t8-!sD%>f3f2!&[@$n2002!&%T$0102014112>!s7&00Q1k!#\q%0Q6!$V$X!%Vd$7n!wd$n!#v?05z!#X$E!$=d+f!#]e/!#W}07o!#W}-7o!#W}%!#_0&3Q62O1f0Q4\Q1kQ63O2!v]&7!wI%!s+$A!wO%!wI^2!#SO%!s~2!wCd!$GL$!wC-!$QX'5<!vbF!#l`+f=!vb>p!vb0p!vb45F!vb-5J!vb,i2P3Hpf!sM$Pi2Q3Hp!#NT$Q!u`$2n2011!u]%12!s/$!sz&7i2R3Hp!s3%R!sS=i2S1a!t:$S!sQ$!%rB$?!s+$!t8%2!sc+01122!sc%!&1c,=!&U3$!$sB:wO4Q7B!&e&$7q!$sJ97q!%%Pf|!{x%r!{x$r!{x+!$Z;ff|O4S7sO!$Z8>7s!#bB1!$rwDQ!#`[74c!#_6-4bO!#^>+7t!#dd\fzO4S7u!#Q]$v!vC$v!uE?u!#gm57w!#_f$7xO3S7y!u37f!u30e!u3/!$+`%7{!#`K$7|O!%SDD9!u=7O1S7}!u8$}!#gv$7~O4S80Q7x!#a&&7yQ7|!#=?%7tQ!u/$!#=?57GQ!#UhPf!t8$1O3O2S8!wE=!sH$1S83!#Ue?f~!uB$84f\!#J1C7!&/R,7wO3S85O!#PF0!s<%6Q7}O2O2S87eQ87!#;p&7t!#JM&!wE$!s<'z!#JM'!#@c+!vf$!vJ7fQ!#F&&84fK!#F&O80!#F&380!#F&6!wo<kQ7lf0Q82Q83f8!tKG!v?%CQ86!#>t+!#>i$4!#8A/8!#qU&7w!#344!}x&S88!#7j-88O3O2e!#61-i2T1o!%0X$T01021!#6+$f0fWO!$0d$?!s+$TQ4T!s_%<!s+$:!#;bc!#@,,!s+$O!t+-!#;b^!%VA$!%6qPf!{7%9Q1XQ89!#?|03}Q47!vk%:!vk0:!#;W346!#;W,48!#?;1!%=_$;!#?;s!s~&!vWd!&$+$!vW-!&,F'3DQ!&$P%8;!uy0;!uy43L!uy-3N!uy28!s+$9!uyd?!yR88!uy<1!uyJ!&Ul$!yRQ!%%7$8<!yR$<!yR12CQ2O!vW%=!vW0=!vW42!vW/2P!vW2Oi2U3Hd!#Dh$U!#@j&1!#AO3Q1vf5O6Q1tf6O6Q1r!&pO$!&tI%i2V2Hr!s}$Vi2W2Hd!s2$W!w\%!s+$V!s+$Wi2X5Epath!s5$Xi2Y5Esel!#CY$Yi2Z3Hz!#;g$Zi2[3Hs!s3%[i2\3Hz!uJ%\i2]3Hs!s3%]i2^2g!sL%^i2_2g!s>%_o").
Qed.

(** 1.4: the string at 0x10427 is "1.4" ([GzDeflCalls.zlib_version14]). *)
Lemma pl_zver_cstr : forall m, mem_inv psegs m -> cstr psegs m A_ZVERSION_GZ zlib_version14.
Proof.
  intros m Hmi. split.
  - unfold A_ZVERSION_GZ. apply ro_bytes_at; [exact Hmi| lia| cbn; lia|]. apply ro_bytes_b_sound. vm_compute. reflexivity.
  - unfold zlib_version14. repeat (apply Forall_cons; [lia|]). apply Forall_nil.
Qed.

Lemma pl_oom_ro : ro_bytes psegs A_MSG_OOM (gz_bytes (msg_out_of_memory ++ [0])).
Proof. unfold A_MSG_OOM. apply ro_bytes_b_sound. vm_compute. reflexivity. Qed.

Lemma pl_oom_cstr : forall m, mem_inv psegs m -> cstr psegs m A_MSG_OOM msg_out_of_memory.
Proof.
  intros m Hmi. split.
  - unfold A_MSG_OOM. apply ro_bytes_at; [exact Hmi| lia| cbn; lia|]. apply ro_bytes_b_sound. vm_compute. reflexivity.
  - unfold msg_out_of_memory. repeat (apply Forall_cons; [lia|]). apply Forall_nil.
Qed.

(** What gz_error(state, Z_MEM_ERROR, msg) leaves of a read handle with x.have = 0. *)
Lemma pl_er_err : forall (g0 : G) have' err' msg', gz_er (Some g0) -> g_mode g0 = GZ_READ -> err' = Z_MEM_ERROR ->
  have' = 0 -> msg_ok (set_msg msg' (set_err err' (set_have have' g0))) ->
  gz_er (Some (set_msg msg' (set_err err' (set_have have' g0)))).
Proof.
  intros g0 h e ms H Hm -> -> Hmo g1 E _. injection E as <-.
  destruct (H g0 eq_refl Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15
                                 & H16).
  (* (R) slot 16: gz_error keeps [again] *)
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj _ (conj H6 (conj H7 (conj H8 (conj _ (conj H10 (conj H11
         (conj Hmo (conj H13 (conj H14 (conj _ H16))))))))))))))).
  - intros Hc. exfalso. apply Hc. reflexivity.
  - right; left; reflexivity.
  - intros Hc. exfalso. cbn in Hc. unfold Z_MEM_ERROR, Z_BUF_ERROR in Hc. discriminate Hc.
Qed.

Lemma pl_ok_err : forall (g0 : G) have' err' msg', gz_ok g0 -> have' = 0 -> err' = Z_MEM_ERROR ->
  gz_ok (set_msg msg' (set_err err' (set_have have' g0))).
Proof.
  intros g0 h e ms (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                    H19 & H20 & H21 & H22 & H23 & H24 & H25) -> ->.
  refine (conj _ (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj _ (conj H19 (conj H20 (conj H21
         (conj H22 (conj H23 (conj H24 H25)))))))))))))))))))))))); cbn; try unfold in_int; try unfold Z_MEM_ERROR; lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* The paths, for one call of gz_look                                        *)
(* ------------------------------------------------------------------------- *)

Section Paths.
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (lo : Z) (sE : St) (mE : mem) (g : G).
Local Notation A := (addr (g_self g)).
Hypothesis HenvE : env c sE mE (own (Some g)) sp tp lo.
Hypothesis HlenE : lo <= bv_unsigned sp - stack_of FGz_look.
Hypothesis HspE : bv_unsigned sp mod 16 = 0.
Hypothesis Hlo0 : 0x60000 <= lo.
Hypothesis Hsp63 : bv_unsigned sp < 2 ^ 63.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis HgfE : gzh sE mE A (Some g).
Hypothesis Hmode : g_mode g = GZ_READ.
Hypothesis Her : gz_er (Some g).
Hypothesis Hrok : rd_ok rd_eof (Some g) sE.
Hypothesis Hhave : x_have (g_x g) = 0.

Local Notation Q := (gz_post psegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c sE mE lo [] []
                       (fun r : G * Z => own (Some (fst r))) (rpos g A)).

Lemma pl_laws : env_laws psegs addr env frame client.
Proof. exact LAWS. Qed.

(** gz_state is 16-aligned (zlib 1.4: inflateInit2's S form needs the stream 8-aligned). *)
Lemma pl_A16 : A mod 16 = 0.
Proof. pose proof (LALIGN _ _ _ _ _ _ _ HenvE) as H. exact (Forall_inv H). Qed.

Ltac laws :=
  let L := fresh "L" in
  pose proof pl_laws as L;
  unfold env_laws, law_mem_inv, law_stk, law_stack_sep, law_perm, law_own_write, law_push, law_pop, law_frame_local,
         law_frame_refl, law_frame_trans, law_frame_mono, law_frame_above, law_client_sep, law_client_write in L;
  destruct L as (Lmi & Lstk & Lsep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).

Lemma pl_sp' : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp - 32.
Proof. rewrite unsigned_lit; lia. Qed.

Lemma pl_sp_mod : bv_unsigned (wz (bv_unsigned sp + -32)) mod 16 = 0.
Proof.
  rewrite pl_sp'. rewrite <- (Z.mod_add (bv_unsigned sp - 32) 2 16) by lia.
  replace (bv_unsigned sp - 32 + 2 * 16) with (bv_unsigned sp) by lia. exact HspE.
Qed.

Lemma pl_hA : 0 < A /\ A + GZ_STATE_SIZE < 2 ^ 63.
Proof. pose proof HgfE as H0. destruct H0 as [_ Hok]. destruct (Hok g eq_refl) as [_ H]. exact H. Qed.

(** The gz_error(state, Z_MEM_ERROR, "out of memory") call of the failure arms, and gz_look's -1. *)
Lemma pl_err_call : forall (g0 : G) (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (j : list byte),
  rw_cells psegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  env c s m (own (Some g0)) (wz (bv_unsigned sp + -32)) tp lo ->
  frame c sE s mE m sp [] ->
  gz_rel psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m A g0 ->
  g_self g0 = g_self g -> gz_ok g0 -> g_mode g0 = GZ_READ -> gz_er (Some g0) -> x_have (g_x g0) = 0 ->
  g_size g0 = 0 -> rd_ok rd_eof (Some g0) s -> same_pos g g0 -> frm0 fc ->
  implM psegs (gz_error gops g0 Z_MEM_ERROR (Some msg_out_of_memory)) s (fun g' s' ms' => evt psegs (Q (g', -1) s') ms')
    (MS (mkR (wz PC_GLK_ERR) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136))
             (wz A) (wz (-4)) (wz A_MSG_OOM) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_ERROR_FN) fc None m (seg_rom psegs)).
Proof.
  intros g0 s m F fc t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 j FR Henv Hfr Hrel Hself Hok0 Hm0 Her0 Hhv0 Hsz0 Hrok0 Hpos0 Hfc.
  laws. destruct pl_hA as [HA0 HA63].
  assert (EA : addr (g_self g0) = A) by (rewrite Hself; reflexivity).
  destruct (Her0 g0 eq_refl Hm0) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok0 & _).
  pose proof (Hz0 Hsz0) as Ezn.
  pose proof Hok0 as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25 & ?Hag).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  rewrite Eain in Hzs. unfold gz_zstate in Hz. rewrite Ezn in Hz. destruct Hz as [jz Hz].
  pose proof Hmem as (_ & _ & _ & Hpm & Hmsgm).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  pose proof (Lperm _ _ _ _ _ _ _ _ (pl_perm_allocs g0 Hsz0 Ezn) Henv) as Henv'.
  (* the path block lies outside the state block, a message is a block in range *)
  assert (HOr : Forall (fun iv => addr (g_self g0) + GZ_STATE_SIZE <= fst iv \/ snd iv <= addr (g_self g0))
                       (fp_of addr [(fst (g_path g0), zlen (snd (g_path g0)) + 1)])).
  { pose proof Hdisj as D. rewrite (pl_fp_nobuf g0 Hsz0 Ezn) in D. cbn [ivs_disjoint] in D. destruct D as [DA _].
    inversion DA as [|? ? Hp _]; subst. cbv beta in Hp. cbn [fst snd] in Hp.
    cbn [fp_of map fst snd]. apply Forall_cons; [cbv beta; cbn [fst snd]; lia| apply Forall_nil]. }
  assert (Hmr : forall p bs, g_msg g0 = Some (p, bs) -> 0 < addr p < 2 ^ 63).
  { intros p bs E. pose proof Hrng as R. rewrite (pl_fp_nobuf g0 Hsz0 Ezn) in R. unfold msg_allocs in R.
    rewrite E in R. cbn [fp_of map fst snd] in R.
    inversion R as [|? ? _ R1]; subst. inversion R1 as [|? ? _ R2]; subst. inversion R2 as [|? ? Hm _]; subst.
    cbv beta in Hm. cbn [fst snd] in Hm. unfold zlen in Hm. lia. }
  pose proof (ERR g0 Z_MEM_ERROR (Some msg_out_of_memory) A_MSG_OOM [(fst (g_path g0), zlen (snd (g_path g0)) + 1)]
                nxt inp outp start skip how eof past rst pad0 pad1 ltac:(unfold in_int, Z_MEM_ERROR; lia) Ok18
                ltac:(rewrite EA; exact HA0) ltac:(rewrite EA; exact HA63) Ok25 (or_introl eq_refl) HOr Hmok0 Hmr)
    as EC.
  cbv zeta in EC. unfold call_contract in EC.
  eapply implM_mono.
  { change (wz GZ_ERROR_FN) with (wz (gzio_pc FGz_error)).
    eapply EC; [exact Henv'| | rewrite pl_sp'; lia| exact pl_sp_mod| exact Hfc].
    cbv beta iota. rewrite EA.
    split; [exact Hhead|]. split; [exact (conj (proj1 Hpm) Ok24)|]. split; [reflexivity|].
    split; [rewrite pa_gzw_wz; reflexivity|].
    split; [exact (pl_oom_cstr m MI)|]. split; [exact pl_oom_ro|]. split; [vm_compute; discriminate|].
    split; [reflexivity| intros E; exfalso; exact (E eq_refl)]. }
  intros g' s' ms' Hpost. unfold gz_post in Hpost.
  destruct Hpost as (u0 & u1 & u2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Herr' & Hmo' & GH2 & Hmsg2).
  cbv beta.
  rewrite ret_pc_even by (unfold PC_GLK_ERR; lia).
  assert (FRE : forall x : word, bv_unsigned sp + -32 <= bv_unsigned x <
                  bv_unsigned sp + -32 + Z.of_nat (cells_size [CB 8 j; C8 s1; C8 s0; C8 ra]) -> m2 x = m x).
  { intros x Hx. eapply Labove; [exact Hfr2| rewrite pl_sp'; lia| exact I]. }
  pose proof (pa_rw_cells_eq psegs m m2 _ _ FR FRE) as FR2.
  pose proof (Lstk _ _ _ _ _ _ _ Henv2) as STK2. rewrite pl_sp' in STK2.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK2 by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  eapply evt_mono.
  { eapply glk_after_error with (A := A) (lo := lo) (j := j); first [exact FR2 | exact STK2 | exact MI2 | lia]. }
  intros ms3 H3. unfold glk_ret in H3.
  destruct H3 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 &
                  -> & MU30 & WM3 & MI3 & STK3 & _).
  assert (MU3 : munch [(lo, bv_unsigned sp)] m2 m3) by (eapply munch_weaken; [|exact MU30]; intros x _; exact I).
  destruct Herr' as (have' & err' & msg' & Eg' & Eerr' & Ehave'). subst g'.
  assert (Eh : have' = 0) by (destruct Ehave' as [Eh| Eh]; [exact Eh| rewrite Eh; exact Hhv0]).
  assert (Ee : err' = Z_MEM_ERROR) by (destruct Eerr' as [Ee| Ee]; exact Ee).
  subst have' err'.
  assert (Hsz2 : g_size (set_msg msg' (set_err Z_MEM_ERROR (set_have 0 g0))) = 0) by exact Hsz0.
  assert (Ezn2 : s_z (g_strm (set_msg msg' (set_err Z_MEM_ERROR (set_have 0 g0)))) = ZNone) by exact Ezn.
  assert (Eain2 : s_ain (g_strm (set_msg msg' (set_err Z_MEM_ERROR (set_have 0 g0)))) = 0) by exact Eain.
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc2|].
  (* env: the frame pops, then nothing written outside the free stack *)
  pose proof (pl_frame_stk m2 lo (bv_unsigned sp) j s1 s0 ra STK2 FR2 ltac:(lia)) as STKt.
  pose proof (Lpop c s' m2 _ sp (wz (bv_unsigned sp + -32)) tp lo sE mE _ Henv2 HenvE ltac:(rewrite pl_sp'; lia)
                ltac:(rewrite pl_sp'; exact STKt)) as Henv4.
  pose proof (Lperm _ _ _ _ _ _ _ _ (Permutation_sym (pl_perm_allocs _ Hsz2 Ezn2)) Henv4) as Henv5.
  assert (MU3' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some (set_msg msg' (set_err Z_MEM_ERROR
                   (set_have 0 g0)))))) m2 m3).
  { eapply munch_weaken; [|exact MU3]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [exact Hx| exact I]. }
  destruct (Lown c s' m2 m3 _ sp tp lo Henv5 MU3' WM3 MI3) as [Henv6 Hfr6].
  split; [exact Henv6|].
  pose proof (Lmono c s s' m m2 sp (wz (bv_unsigned sp + -32)) [] [] Hfr2 ltac:(rewrite pl_sp'; lia) (fun x H => H))
    as Fr2.
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr2) Hfr6)|].
  split; [apply keeps_nil|].
  (* the result: -1, the handle as gz_error left it *)
  rewrite EA in Hk2, GH2.
  destruct (pl_fp_msg g0 (set_msg msg' (set_err Z_MEM_ERROR (set_have 0 g0))) Hsz0 Ezn Hsz2 Ezn2 eq_refl eq_refl
              Hdisj Hrng (fun p bs E => proj2 (Hmsg2 p bs E))) as [Hdisj2 Hrng2].
  unfold rd_pos. split; [|split].
  2: { cbn [fst]. destruct Hpos0 as (P1 & P2 & P3 & _ & P5). refine (conj P1 (conj P2 (conj P3 (conj _ P5)))).
       rewrite Hhave. reflexivity. }
  2: { unfold look_res. cbn [fst snd]. split; [intros E; discriminate E|].
       intros _. split; intros Hc; cbn in Hc; discriminate Hc. }
  unfold rd_res, rd_after. cbn [fst snd]. split; [rewrite pa_gzw_wz; reflexivity|].
  split; [right; reflexivity|]. split; [exact Hm0|].
  split; [|split; [exact (pl_er_err g0 0 Z_MEM_ERROR msg' Her0 Hm0 eq_refl eq_refl Hmo')|]].
  2: { intros g1 E _. injection E as <-. eapply rd_frame; [exact Hfr2| exact (Hrok0 g0 eq_refl Hm0)]. }
  eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| | exact Eain| exact MU3| exact WM3|].
  2: { pose proof (law_below _ _ _ _ _ _ _ Henv5) as Hb.
       change (Forall (fun iv => snd iv <= lo) (gz_fp addr dblocks iblocks (set_msg msg' (set_err Z_MEM_ERROR
                 (set_have 0 g0))))) in Hb.
       eapply Forall_impl; [|exact Hb]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
       split; [lia| exact I]. }
  split; [split; [rewrite <- EA; reflexivity|]|].
  2: { intros g1 E. injection E as <-. exact (conj (pl_ok_err g0 0 Z_MEM_ERROR msg' Hok0 eq_refl eq_refl) (conj HA0 HA63)). }
  exists nxt, inp, outp, start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact GH2|].
  split.
  { rewrite Eain2. eapply pa_keeps_cells; [exact Hzs| exact Hk2| left; reflexivity| lia|].
    rewrite zs_head_size. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. lia. }
  split.
  { destruct Hfields as (F1 & F2' & F3 & F4 & F5 & F6 & F7 & F8).
    refine (conj F1 (conj F2' (conj _ (conj F4 (conj F5 (conj F6 (conj F7 F8))))))).
    intros [Hs _]. exfalso. apply Hs. exact Hsz0. }
  split.
  { split; [intros Hs; exfalso; apply Hs; exact Hsz0|].
    split; [intros [Hs _]; exfalso; apply Hs; exact Hsz0|].
    split; [intros Ha; exfalso; apply Ha; exact Eain|].
    split.
    - change (u8arr psegs m2 (addr (fst (g_path g0))) (gz_bytes (snd (g_path g0) ++ [0]))).
      eapply u8arr_agree; [exact Hpm|].
      eapply keeps_agree_iv; [exact Hk2| right; left; reflexivity| cbn [fst snd]; lia|].
      cbn [fst snd]. unfold gz_bytes. rewrite length_map, length_app. cbn [length]. unfold zlen. lia.
    - intros p bs E. exact (proj1 (Hmsg2 p bs E)). }
  split.
  { unfold gz_zstate. rewrite Ezn2. exists jz.
    eapply pa_keeps_cells; [exact Hz| exact Hk2| left; reflexivity| unfold GZ_OFF_STRM, ZSTREAM_PUB; lia|].
    cbn [cells_size csize]. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia. }
  split; [exact Hdisj2| exact Hrng2].
Qed.

Lemma pl_sub_nil : forall O, sub_fp [] (fp_of addr O).
Proof. intros O x _. exact I. Qed.

(** A write inside what the gz layer owns, between calls (gz_look's frame pushed). *)
Lemma pl_own_step : forall s m m1 O W, env c s m O (wz (bv_unsigned sp + -32)) tp lo ->
  munch W m m1 -> wmono psegs m m1 -> mem_inv psegs m1 -> sub_fp W (fp_of addr O) ->
  env c s m1 O (wz (bv_unsigned sp + -32)) tp lo /\ frame c s s m m1 sp [].
Proof.
  intros s m m1 O W Henv MU WM MI HW. laws.
  assert (MU' : munch ((lo, bv_unsigned (wz (bv_unsigned sp + -32))) :: fp_of addr O) m m1).
  { eapply munch_weaken; [|exact MU]. intros x Hx. apply HW. destruct Hx as [_ Hx]. exact Hx. }
  destruct (Lown c s m m1 _ _ tp lo Henv MU' WM MI) as [Henv1 Hfr1]. split; [exact Henv1|].
  exact (Lmono c s s m m1 sp (wz (bv_unsigned sp + -32)) [] [] Hfr1 ltac:(rewrite pl_sp'; lia) (fun x H => H)).
Qed.

(** The gz_avail call (at the first call site, or at the second when [two]), and gz_look's return with its result. *)
Lemma pl_avail_call : forall (two : bool) (g1 : G) (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (j : list byte),
  rw_cells psegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  env c s m (own (Some g1)) (wz (bv_unsigned sp + -32)) tp lo ->
  frame c sE s mE m sp [] ->
  gzh s m A (Some g1) ->
  g_mode g1 = GZ_READ -> gz_er (Some g1) -> rd_ok rd_eof (Some g1) s -> g_size g1 <> 0 -> same_pos g g1 ->
  frm0 fc ->
  implM psegs (gz_avail gops gfuel g1) s
    (fun z s' ms' => (snd z = 0 \/ snd z = -1) /\ s_ain (g_strm (fst z)) = 0 /\ evt psegs (Q z s') ms')
    (MS (mkR (wz (if two then PC_GLK_AVAIL2 else PC_GLK_AVAIL)) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A)
             (wz (A + 136)) (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_AVAIL) fc None m (seg_rom psegs)).
Proof.
  intros two g1 s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 j FR Henv Hfr Hgf Hm1 Her1 Hrok1 Hsz1 Hpos1 Hfc.
  laws.
  pose proof (AVAIL g1 A Hsz1) as AV. unfold gz_contract, call_contract in AV.
  eapply implM_mono.
  { change (wz GZ_AVAIL) with (wz (gzio_pc FGz_avail)).
    eapply AV; [exact Henv| | rewrite pl_sp'; lia| exact pl_sp_mod| exact Hfc].
    cbv beta. unfold rd_live. exact (conj (conj Hgf eq_refl) (conj Hm1 (conj Her1 Hrok1))). }
  intros [ga ra'] s' ms' Hpost. unfold gz_post in Hpost.
  destruct Hpost as (u0 & u1 & u2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres). destruct Hres as [Hres [Hposa Hlra]].
  destruct Hres as (Ec0 & Hr & Hmga & Hgfa & Hera & Hroka). cbn [fst snd] in Ec0, Hr, Hmga, Hgfa, Hera, Hroka.
  destruct (Hera ga eq_refl Hmga) as (_ & _ & Eaina & _).
  split; [exact Hr|]. split; [exact Eaina|].
  rewrite ret_pc_even by (destruct two; unfold PC_GLK_AVAIL, PC_GLK_AVAIL2; lia). subst c0. rewrite pa_gzw_wz.
  (* what the caller knew, across gz_avail *)
  assert (FRE : forall x : word, bv_unsigned sp + -32 <= bv_unsigned x <
                  bv_unsigned sp + -32 + Z.of_nat (cells_size [CB 8 j; C8 s1; C8 s0; C8 ra]) -> m2 x = m x).
  { intros x Hx. eapply Labove; [exact Hfr2| rewrite pl_sp'; lia| exact I]. }
  pose proof (pa_rw_cells_eq psegs m m2 _ _ FR FRE) as FR2.
  pose proof (Lstk _ _ _ _ _ _ _ Henv2) as STK2. rewrite pl_sp' in STK2.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK2 by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  pose proof Hgfa as Hgfa0. destruct Hgfa as [[Hfa Hrela] Hoka].
  destruct Hrela as (nx & ip & op & st & sk & ni & no & ti & to & hw & eo & pa & rs & ao & q0 & q1 & p1 & p2 &
                     Hh & Hzs & _).
  rewrite Eaina in Hzs.
  eapply evt_mono.
  { destruct two;
      [ eapply glk_after_avail2 with (A := A) (lo := lo) (r := ra') (ni := ni) (ti := ti) (no := no) (ao := ao)
          (to := to) (zp1 := p1) (zp2 := p2) (j := j)
      | eapply glk_after_avail with (A := A) (lo := lo) (r := ra') (ni := ni) (ti := ti) (no := no) (ao := ao)
          (to := to) (zp1 := p1) (zp2 := p2) (j := j)];
      first [exact FR2 | exact STK2 | exact Hzs | exact MI2 | exact Hr | lia]. }
  intros ms3 H3. unfold glk_ret in H3.
  destruct H3 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 &
                  -> & MU30 & WM3 & MI3 & STK3 & _).
  assert (MU3 : munch [(lo, bv_unsigned sp)] m2 m3) by (eapply munch_weaken; [|exact MU30]; intros x _; exact I).
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc2|].
  (* env: the frame pops, then nothing written outside the free stack *)
  pose proof (pl_frame_stk m2 lo (bv_unsigned sp) j s1 s0 ra STK2 FR2 ltac:(lia)) as STKt.
  pose proof (Lpop c s' m2 _ sp (wz (bv_unsigned sp + -32)) tp lo sE mE _ Henv2 HenvE ltac:(rewrite pl_sp'; lia)
                ltac:(rewrite pl_sp'; exact STKt)) as Henv4.
  assert (MU3' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some ga))) m2 m3).
  { eapply munch_weaken; [|exact MU3]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [exact Hx| exact I]. }
  destruct (Lown c s' m2 m3 _ sp tp lo Henv4 MU3' WM3 MI3) as [Henv5 Hfr5].
  split; [exact Henv5|].
  pose proof (Lmono c s s' m m2 sp (wz (bv_unsigned sp + -32)) [] [] Hfr2 ltac:(rewrite pl_sp'; lia) (fun x H => H))
    as Fr2.
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr2) Hfr5)|].
  split; [apply keeps_nil|].
  unfold rd_pos. split; [|split; [cbn [fst] in Hposa |- *; exact (same_pos_trans g g1 ga Hpos1 Hposa)| exact Hlra]].
  unfold rd_res, rd_after. cbn [fst snd]. split; [rewrite pa_gzw_wz; reflexivity|].
  split; [exact Hr|]. split; [exact Hmga|].
  split; [|split; [exact Hera| exact Hroka]].
  eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgfa0| exact Eaina| exact MU3| exact WM3|].
  pose proof (law_below _ _ _ _ _ _ _ Henv2) as Hb.
  change (Forall (fun iv => snd iv <= lo) (gz_fp addr dblocks iblocks ga)) in Hb.
  eapply Forall_impl; [|exact Hb]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
  split; [lia| exact I].
Qed.

(** gz_look's return with [r] from inside its frame at [m]: the frame popped, the writes since [m] the handle's own. *)
Lemma pl_ret : forall (g2 g' : G) (s : St) (m m3 : mem) (j : list byte) (W : list (Z * Z)) (r : Z)
    (w0 w1 w2 b1 b2 b3 b4 b5 b6 b7 w3 w4 w5 w6 : word) (F : bvmap 5 word) (fc : bv 32),
  rw_cells psegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  env c s m (own (Some g2)) (wz (bv_unsigned sp + -32)) tp lo ->
  frame c sE s mE m sp [] ->
  munch W m m3 -> wmono psegs m m3 -> mem_inv psegs m3 -> sub_fp W (fp_of addr (own (Some g2))) ->
  own (Some g') = own (Some g2) ->
  rpos g A (g', r) s m3 (wz r) ->
  frm0 fc ->
  Q (g', r) s (MS (mkR ra sp gp tp w0 w1 w2 s0 s1 (wz r) b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 w3 w4 w5 w6)
                  F (ret_pc ra) fc None m3 (seg_rom psegs)).
Proof.
  intros g2 g' s m m3 j W r w0 w1 w2 b1 b2 b3 b4 b5 b6 b7 w3 w4 w5 w6 F fc FR Henv Hfr MU WM MI HW Eown Hpos Hfc.
  laws.
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite pl_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (pl_frame_stk m lo (bv_unsigned sp) j s1 s0 ra STK FR ltac:(lia)) as STKt.
  pose proof (Lpop c s m _ sp (wz (bv_unsigned sp + -32)) tp lo sE mE _ Henv HenvE ltac:(rewrite pl_sp'; lia)
                ltac:(rewrite pl_sp'; exact STKt)) as Henv4.
  assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g2))) m m3).
  { eapply munch_weaken; [|exact MU]. intros x Hx. apply HW. destruct Hx as [_ Hx]. exact Hx. }
  destruct (Lown c s m m3 _ sp tp lo Henv4 MU' WM MI) as [Henv5 Hfr5].
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
  split; [cbn [fst]; rewrite Eown; exact Henv5|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr5)|].
  split; [apply keeps_nil| exact Hpos].
Qed.

(** The 'G' arm (direct = -1, junk = -1), from inflateReset's call: the stream reset, then direct = 0, junk = 0,
    how = GZIP and gz_look's 0. *)
Lemma pl_reset_call : forall (g1 : G) (i : IS) (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (j : list byte),
  rw_cells psegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  env c s m (own (Some g1)) (wz (bv_unsigned sp + -32)) tp lo ->
  frame c sE s mE m sp [] ->
  gzh s m A (Some g1) ->
  g_mode g1 = GZ_READ -> gz_er (Some g1) -> rd_ok rd_eof (Some g1) s -> same_pos g g1 -> g_size g1 <> 0 ->
  g_direct g1 = -1 -> g_junk g1 = -1 -> s_z (g_strm g1) = ZInf i -> frm0 fc ->
  evt psegs (Q (reset_of g1 (gi_reset gops i), 0) s)
    (MS (mkR (wz PC_GLK_GRESET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) (wz (A + 136))
             a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GLK_IRESET) fc None m (seg_rom psegs)).
Proof.
  intros g1 i s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 j FR Henv Hfr Hgf Hm1 Her1 Hrok1 Hpos1 Hsz1 Hd1 Hj1
         Hz1 Hfc.
  laws.
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g1 eq_refl) as [Hgok [HA0 HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite pl_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  destruct (Her1 g1 eq_refl Hm1) as (_ & _ & Eain & _).
  rewrite Eain in Hzs.
  unfold gz_zstate in Hz. rewrite Hz1 in Hz. destruct Hz as (Hzri & Eti & Eto). subst ti to.
  assert (L16 : (16 <= length pad0)%nat) by (eapply head_cells_pad0_len; exact Hhead).
  (* inflateReset(&strm) *)
  pose (O := (g_self g1, GZ_STATE_SIZE) :: noz g1).
  assert (Eown : own (Some g1) = O ++ iblocks i).
  { cbn [owned]. unfold gz_allocs, gz_owned, z_allocs, O, noz, msg_allocs. rewrite Hz1.
    replace (g_size g1 =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hsz1).
    cbn [app]. f_equal. rewrite <- !app_assoc. reflexivity. }
  destruct (noz_sep addr dblocks iblocks g1 Hsz1 Hdisj) as [Hnz Hzs_self].
  unfold z_allocs in Hnz, Hzs_self. rewrite Hz1 in Hnz, Hzs_self. rewrite <- Hfile in Hnz, Hzs_self.
  set (Kx := (A, A + GZ_OFF_STRM) :: fp_of addr (noz g1)).
  assert (Hdk : disj_all ((A + GZ_OFF_STRM, A + GZ_OFF_STRM + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) Kx).
  { unfold disj_all, Kx. constructor.
    - cbn [disjoint_from fst snd]. split; [unfold GZ_OFF_STRM; lia|].
      apply kit_disj_forall. eapply Forall_impl; [|exact Hzs_self]. intros [x y] H. cbn [fst snd] in H |- *.
      unfold GZ_STATE_SIZE, GZ_OFF_STRM in *. lia.
    - eapply Forall_impl; [|exact Hnz]. intros [x y] [H1 H2]. cbn [fst snd disjoint_from] in H1, H2 |- *.
      split; [unfold GZ_STATE_SIZE, ZSTREAM_SIZE, GZ_OFF_STRM in *; lia|].
      apply kit_disj_forall. eapply Forall_impl; [|exact H2]. intros [x' y'] H. cbn [fst snd] in H |- *. lia. }
  assert (Hoi : owned_in addr (O ++ iblocks i) [(A + GZ_OFF_STRM, A + GZ_OFF_STRM + ZSTREAM_SIZE)]).
  { constructor; [|constructor]. exists A, (A + GZ_STATE_SIZE).
    split; [| cbn [fst snd]; unfold ZSTREAM_SIZE, GZ_STATE_SIZE, GZ_OFF_STRM; lia].
    unfold O. cbn [app fp_of map fst snd]. rewrite <- Hfile. left. reflexivity. }
  assert (Hkx : kx_off addr (O ++ iblocks i) (wz (bv_unsigned sp + -32)) Kx).
  { apply kit_kx_owned. unfold Kx. constructor.
    - exists A, (A + GZ_STATE_SIZE). split; [| cbn [fst snd]; unfold GZ_OFF_STRM, GZ_STATE_SIZE; lia].
      unfold O. cbn [app fp_of map fst snd]. rewrite <- Hfile. left. reflexivity.
    - apply Forall_forall. intros iv Hiv. exists (fst iv), (snd iv). split; [| lia].
      unfold O. cbn [app]. right. unfold fp_of in Hiv |- *. rewrite map_app. apply in_or_app. left. destruct iv; exact Hiv. }
  pose proof (IRESET O (A + GZ_OFF_STRM) ni 0 no ao i p1 p2 Kx Hdk Hoi ltac:(unfold GZ_OFF_STRM; lia)) as IC.
  unfold call_contract in IC.
  eapply evt_cut.
  { apply (pl_call_ret (gi_reset gops i)).
    change (wz GLK_IRESET) with (wz GZC_INFLATERESET).
    eapply IC; [rewrite <- Eown; exact Henv| | rewrite pl_sp'; lia| exact pl_sp_mod| exact Hfc].
    cbv beta. split; [exact Hzs|]. split; [exact Hzri|]. split; [unfold GZ_OFF_STRM; reflexivity| exact Hkx]. }
  intros ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres).
  destruct Hres as (Ec0 & Hib & [p1' [p2' Hzs2]] & Hzri2).
  rewrite ret_pc_even by (unfold PC_GLK_GRESET; lia).
  cbv beta in Henv2. rewrite <- Eown in Henv2.
  assert (FR2 : rw_cells psegs m2 (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra]).
  { eapply pa_rw_cells_eq; [exact FR|]. intros x Hx. eapply Labove; [exact Hfr2| rewrite pl_sp'; lia| exact I]. }
  pose proof (Lstk _ _ _ _ _ _ _ Henv2) as STK2. rewrite pl_sp' in STK2.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK2 by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  assert (GH2 : rw_cells psegs m2 A
             (gz_head (x_have (g_x g1)) nxt (x_pos (g_x g1)) (g_mode g1) (g_fd g1) (addr (fst (g_path g1)))
                (g_size g1) (g_want g1) inp outp (g_direct g1) how start eof past (g_level g1) (g_strategy g1) rst skip
                (g_seek g1) (g_err g1) (msg_addr addr g1) (pad0_14 g1 pad0) pad1)).
  { eapply pa_keeps_cells; [exact Hhead| exact Hk2| left; reflexivity| lia|].
    rewrite gz_head_size. unfold GZ_OFF_STRM. lia. }
  pose proof (glk_hd_of g1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm1 GH2) as GG2.
  rewrite Hd1, Hj1 in GG2.
  (* direct = 0, junk = 0, how = GZIP; the return *)
  eapply evt_mono.
  { eapply glk_after_reset with (A := A) (lo := lo) (j := j);
      first [exact FR2 | exact STK2 | exact GG2 | exact MI2 | lia]. }
  intros ms3 Hret. unfold glk_ret in Hret.
  destruct Hret as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 &
                    -> & MU3 & WM3 & MI3 & _ & GH3).
  cbn [Z.eqb Pos.eqb] in GH3.
  set (g' := reset_of g1 (gi_reset gops i)).
  eapply pl_ret with (g2 := g1) (W := [(A, A + GZ_OFF_STRM)]);
    [exact FR2| exact Henv2| | exact MU3| exact WM3| exact MI3| | exact (own_reset dblocks iblocks g1 i _ Hz1 Hib)| |
     exact Hfc2].
  { pose proof (Lmono c s s m m2 sp (wz (bv_unsigned sp + -32)) [] [] Hfr2 ltac:(rewrite pl_sp'; lia) (fun x H => H))
      as Fr2.
    exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr2). }
  { intros x Hx. cbn [outside]. split; [|exact I].
    pose proof (outside_in _ _ _ _ Hx (in_gzfp_self addr dblocks iblocks g1)) as H. rewrite <- Hfile in H.
    unfold GZ_OFF_STRM, GZ_STATE_SIZE in *. lia. }
  unfold rd_pos, rd_res, rd_after. cbn [fst snd].
  split; [|split].
  2: { exact Hpos1. }
  2: { unfold look_res. cbn [fst snd]. split; [intros _; exact Hsz1| intros E; discriminate E]. }
  split; [rewrite pa_gzw_wz; reflexivity|].
  split; [left; reflexivity|]. split; [exact Hm1|].
  split; [|split].
  2: { exact (er_reset g1 (gi_reset gops i) Her1 Hm1 Hsz1 Hj1). }
  2: { intros g0 E _. injection E as <-. exact (rd_frame _ _ _ _ _ _ _ _ Hfr2 (Hrok1 g1 eq_refl Hm1)). }
  split; [split; [exact Hfile|]|].
  2: { intros g0 E. injection E as <-. exact (conj (ok_reset g1 (gi_reset gops i) Hgok Hm1) (conj HA0 HA63)). }
  rewrite Hfile.
  assert (Hmem2 : gz_mem psegs addr dblocks iblocks m2 g1 inp outp ni).
  { eapply gz_mem_keeps_noz; [exact Hfields| exact Hmem| exact Hsz1| | exact Hk2|].
    - intros Ha. exfalso. exact (Ha Eain).
    - intros iv Hiv. unfold Kx. right. exact Hiv. }
  eapply (rel_hd addr dblocks iblocks zrd zri d_tin d_tout i_tin i_tout zrd_frame zri_frame m2 m3 g1 g' nxt inp outp
            start skip ni no (i_tin (gi_reset gops i)) (i_tout (gi_reset gops i)) GZIP eof past rst ao pad0 pad1 p1' p2');
    [exact Hfields| exact Hmem2| | exact Hdisj| exact Hrng| | exact WM3| | | | | reflexivity| reflexivity| reflexivity
    | reflexivity| reflexivity| | reflexivity| exact Hm1| exact Hm1].
  - unfold gz_zstate, g', reset_of. cbn [set_direct set_junk set_how set_z set_strm g_strm s_z].
    rewrite <- Hfile. exact (conj Hzri2 (conj eq_refl eq_refl)).
  - eapply munch_weaken; [|exact MU3]. intros x Hx. unfold hz_iv in Hx. rewrite <- Hfile in Hx.
    cbn [outside] in Hx |- *. unfold GZ_OFF_STRM, ZSTREAM_PUB in *. split; [lia| exact I].
  - rewrite <- Hfile. apply (glk_hd_to g'); [exact Hm1| exact L16|].
    replace (g_junk g') with 0 by (unfold g', reset_of; cbn [set_direct set_junk g_junk]; rewrite Hj1; reflexivity).
    exact GH3.
  - rewrite <- Hfile. change (s_ain (g_strm g')) with (s_ain (g_strm g1)). rewrite Eain.
    eapply rw_cells_transport; [exact Hzs2| exact MU3| exact WM3|].
    rewrite zs_head_size. cbn [disjoint_from]. unfold GZ_OFF_STRM, ZSTREAM_PUB. split; [lia| exact I].
  - exact (fields_reset addr g1 (gi_reset gops i) inp outp nxt start skip ni no how eof past rst ao Hfields Hm1).
  - right. split; reflexivity.
  - unfold z_allocs, g', reset_of. cbn [set_direct set_junk set_how set_z set_strm g_strm s_z]. rewrite Hz1. exact Hib.
Qed.

(** At the direct / junk test (frame pushed, the buffers and the inflate state allocated): the three arms. *)
Lemma pl_tst : forall (g1 : G) (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (j : list byte),
  rw_cells psegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  env c s m (own (Some g1)) (wz (bv_unsigned sp + -32)) tp lo ->
  frame c sE s mE m sp [] ->
  gzh s m A (Some g1) ->
  g_mode g1 = GZ_READ -> gz_er (Some g1) -> rd_ok rd_eof (Some g1) s -> g_size g1 <> 0 -> same_pos g g1 ->
  frm0 fc ->
  implM psegs (gz_look gops gfuel g1) s Q
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_TST) fc None m (seg_rom psegs)).
Proof.
  intros g1 s m F fc ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 j FR Henv Hfr Hgf Hm1 Her1 Hrok1 Hsz1 Hpos1 Hfc.
  laws.
  destruct (Her1 g1 eq_refl Hm1) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok &
                                     Hob & Hjk & Hbuf).
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  rewrite Eain in Hzs.
  pose proof (glk_hd_of g1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm1 Hhead) as GH.
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite pl_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  assert (Hdi : - 2 ^ 31 <= g_direct g1 < 2 ^ 31) by (destruct Edir as [E|[E|E]]; rewrite E; lia).
  assert (Hfar : Forall (fun iv => disjoint_from [] (fst iv) (snd iv - fst iv)) (gz_fp addr dblocks iblocks g1))
    by (apply Forall_forall; intros iv _; exact I).
  destruct Hjk as [Ej|Ej].
  - destruct (Z.eq_dec (g_direct g1) (-1)) as [Ed|Ed].
    + (* a 'G' handle's first look: inflateReset *)
      destruct (Hz1 Hsz1) as [i Ei].
      apply (pl_model_reset g1 i s Q _ Hsz1 Ed Ej Ei).
      rewrite Ed, Ej in GH.
      eapply evt_cut.
      { eapply glk_tst_reset with (A := A) (lo := lo) (j := j);
          first [exact FR | exact STK | exact GH | exact MI | lia]. }
      intros ms1 Hat. unfold glk_at in Hat.
      destruct Hat as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                       -> & Ha0 & [j1 FR1] & STK1 & _ & MU1 & WM1 & MI1).
      subst b0.
      destruct (pl_own_step s m m1 _ _ Henv MU1 WM1 MI1 (pl_sub_nil _)) as [Henv1 Hfr1].
      eapply pl_reset_call; [exact FR1| exact Henv1| exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr1)| | exact Hm1| exact Her1|
                             exact Hrok1| exact Hpos1| exact Hsz1| exact Ed| exact Ej| exact Ei| exact Hfc].
      eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf0| exact Eain| exact MU1| exact WM1| exact Hfar].
    + (* auto-detect at the start: gz_avail *)
      apply (pl_model_avail g1 s Q _ Hsz1 Ed ltac:(lia)).
      eapply implM_evt.
      { eapply glk_tst_avail with (A := A) (lo := lo) (j := j);
          first [exact FR | exact STK | exact GH | exact MI | exact Ed | lia]. }
      intros ms1 Hat. unfold glk_at in Hat.
      destruct Hat as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                       -> & Ha0 & [j1 FR1] & STK1 & _ & MU1 & WM1 & MI1).
      subst b0.
      destruct (pl_own_step s m m1 _ _ Henv MU1 WM1 MI1 (pl_sub_nil _)) as [Henv1 Hfr1].
      eapply (pl_avail_call false); [exact FR1| exact Henv1| exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr1)| | exact Hm1|
                                     exact Her1| exact Hrok1| exact Hsz1| exact Hpos1| exact Hfc].
      eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf0| exact Eain| exact MU1| exact WM1| exact Hfar].
  - (* a later member: wait for input with gz_avail, the second site *)
    apply (pl_model_avail2 g1 s Q _ Hsz1 Ej Eain).
    rewrite Ej in GH.
    eapply implM_evt.
    { eapply glk_tst_avail2 with (A := A) (lo := lo) (j := j) (ni := ni) (ti := ti) (no := no) (ao := ao) (to := to)
        (zp1 := p1) (zp2 := p2);
        first [exact FR | exact STK | exact GH | exact Hzs | exact MI | lia]. }
    intros ms1 Hat. unfold glk_at in Hat.
    destruct Hat as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                     -> & Ha0 & [j1 FR1] & STK1 & _ & MU1 & WM1 & MI1).
    subst b0.
    destruct (pl_own_step s m m1 _ _ Henv MU1 WM1 MI1 (pl_sub_nil _)) as [Henv1 Hfr1].
    eapply (pl_avail_call true); [exact FR1| exact Henv1| exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr1)| | exact Hm1|
                                  exact Her1| exact Hrok1| exact Hsz1| exact Hpos1| exact Hfc].
    eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf0| exact Eain| exact MU1| exact WM1| exact Hfar].
Qed.

(** size <> 0: the frame, then the test. *)
Lemma pl_nz : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  g_size g <> 0 -> frm0 fc ->
  implM psegs (gz_look gops gfuel g) sE Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_LOOK) fc None mE (seg_rom psegs)).
Proof.
  intros t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hnz Hfc. laws.
  destruct (Her g eq_refl Hmode) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok & _).
  pose proof HgfE as Hgf0. pose proof HgfE as Hgf1. destruct Hgf1 as [[_ Hrel] Hok].
  destruct (Hok g eq_refl) as [Hgok [Hnz0 Hhi]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof (glk_hd_of g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hmode Hhead) as GH.
  assert (Hsz30 : 0 < g_size g < 2 ^ 30) by (destruct Hsize as [E|E]; [contradiction| lia]).
  pose proof (Lstk _ _ _ _ _ _ _ HenvE) as STK. pose proof (Lmi _ _ _ _ _ _ _ HenvE) as MI.
  eapply implM_evt.
  { eapply glk_nz_to_tst with (A := A) (lo := lo); first [exact GH | exact STK | exact MI | lia]. }
  intros ms1 Hat. unfold glk_tst in Hat.
  destruct Hat as (ra' & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                   -> & [j FR] & STK1 & GH1 & MU1 & WM1 & MI1).
  assert (MU1' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) mE m1).
  { eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [exact Hx| exact I]. }
  pose proof (Lpush c sE mE m1 _ sp (wz (bv_unsigned sp + -32)) tp lo HenvE ltac:(rewrite pl_sp'; lia) MU1' WM1 MI1)
    as Henv1.
  pose proof (Lloc c sE mE m1 sp [] lo MU1 WM1 ltac:(do 3 eexists; split; [eassumption| lia])) as Fr1.
  eapply pl_tst; [exact FR| exact Henv1| exact Fr1| | exact Hmode| exact Her| exact Hrok| exact Hnz|
                  exact (same_pos_refl g)| exact Hfc].
  eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf0| exact Eain| exact MU1| exact WM1|].
  pose proof (law_below _ _ _ _ _ _ _ HenvE) as Hb.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hb.
  eapply Forall_impl; [|exact Hb]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
  split; [lia| exact I].
Qed.

(* ------------------------------------------------------------------------- *)
(* size = 0: what the handle is at the entry                                 *)
(* ------------------------------------------------------------------------- *)

Variables (nxt inp outp start skip ni no ti to how eof past rst ao : Z) (pad0 pad1 p1 p2 jz : list byte).
Local Notation hd size inp' outp' :=
  (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) size (g_want g) inp' outp'
           (g_direct g) how start eof past (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g)
           (pad0_14 g pad0) pad1).
Hypothesis Hhead : rw_cells psegs mE A (hd (g_size g) inp outp).
Hypothesis Hzs : rw_cells psegs mE (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2).
Hypothesis Hfields : gz_fields addr g inp outp nxt start skip ni no how eof past rst ao.
Hypothesis Hpath : u8arr psegs mE (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0])).
Hypothesis Hmsg : forall p bs, g_msg g = Some (p, bs) -> u8arr psegs mE (addr p) (gz_bytes (bs ++ [0])).
Hypothesis Hzz : rw_cells psegs mE (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 jz].
Hypothesis Hdisj : ivs_disjoint (gz_fp addr dblocks iblocks g).
Hypothesis Hrng : Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g).
Hypothesis Hsz0 : g_size g = 0.

(** The head as [RLook]'s segments take it ([RLook.glk_hd]: junk and again as word cells), and back. *)
Local Notation ghd size inp' outp' :=
  (glk_hd (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) size (g_want g) inp' outp'
          (g_direct g) (g_junk g) how (g_again g) start eof past (g_level g) (g_strategy g) rst skip (g_err g)
          (msg_addr addr g) (firstn 4 pad0) (firstn 4 (skipn 12 pad0)) pad1).

Lemma pl_pad0_len : (16 <= length pad0)%nat.
Proof. eapply head_cells_pad0_len. exact Hhead. Qed.

Lemma pl_hd_of : forall m size inp' outp', rw_cells psegs m A (hd size inp' outp') -> rw_cells psegs m A (ghd size inp' outp').
Proof. intros m size inp' outp' H. exact (glk_hd_of g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hmode H). Qed.

Lemma pl_hd_to : forall m size inp' outp', rw_cells psegs m A (ghd size inp' outp') -> rw_cells psegs m A (hd size inp' outp').
Proof. intros m size inp' outp' H. exact (glk_hd_to g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hmode pl_pad0_len H). Qed.

Lemma pl_er_parts : g_how g = LOOK /\ s_ain (g_strm g) = 0 /\ 0 < g_want g < 2 ^ 30 /\ 0 <= g_fd g
                    /\ s_z (g_strm g) = ZNone.
Proof.
  destruct (Her g eq_refl Hmode) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok & _).
  destruct Ehow as [Ehow|(_ & _ & Hc)]; [|exfalso; exact (Hc Hsz0)].
  exact (conj Ehow (conj Eain (conj Hwant (conj Hfd (Hz0 Hsz0))))).
Qed.

Lemma pl_gok : gz_ok g.
Proof. pose proof HgfE as H0. destruct H0 as [_ Hok]. exact (proj1 (Hok g eq_refl)). Qed.

Lemma pl_fp_split : gz_fp addr dblocks iblocks g = (A, A + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g).
Proof. reflexivity. Qed.

(** What the handle owns besides its block lies below the stack and outside the block. *)
Lemma pl_owned_out : Forall (fun iv => snd iv <= lo /\ (A + GZ_STATE_SIZE <= fst iv \/ snd iv <= A))
                            (fp_of addr (gz_owned dblocks iblocks g)).
Proof.
  pose proof Hdisj as H. rewrite pl_fp_split in H. cbn [ivs_disjoint fst snd] in H. destruct H as [H _].
  pose proof (law_below _ _ _ _ _ _ _ HenvE) as Hb.
  change (Forall (fun iv => snd iv <= lo) ((A, A + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))) in Hb.
  inversion Hb as [|? ? _ Hb']; subst. rewrite Forall_forall in H, Hb' |- *. intros iv Hiv.
  pose proof (H iv Hiv). pose proof (Hb' iv Hiv). cbv beta in *. lia.
Qed.

(** The path and the message, unchanged. *)
Definition pl_pm (m : mem) : Prop :=
  u8arr psegs m (addr (fst (g_path g))) (gz_bytes (snd (g_path g) ++ [0]))
  /\ (forall p bs, g_msg g = Some (p, bs) -> u8arr psegs m (addr p) (gz_bytes (bs ++ [0]))).

Lemma pl_pm_keeps : forall m m' K, pl_pm m -> keeps psegs K m m' ->
  (forall iv, In iv (fp_of addr (gz_owned dblocks iblocks g)) -> In iv K) -> pl_pm m'.
Proof.
  intros m m' K [Hp Hm] HK HKi.
  assert (T : forall p n bs, In (addr p, addr p + n) (fp_of addr (gz_owned dblocks iblocks g)) ->
                n = Z.of_nat (length bs) -> u8arr psegs m (addr p) (gz_bytes bs) -> u8arr psegs m' (addr p) (gz_bytes bs)).
  { intros p n bs Hin En Hu. eapply u8arr_agree; [exact Hu|].
    eapply keeps_agree_iv; [exact HK| apply HKi; exact Hin| lia|]. unfold gz_bytes. rewrite length_map. lia. }
  split.
  - apply (T (fst (g_path g)) (zlen (snd (g_path g)) + 1)); [| rewrite <- zlen_app1; reflexivity| exact Hp].
    apply (in_fp addr _ (fst (g_path g), zlen (snd (g_path g)) + 1)). apply in_owned_path.
  - intros p bs E. apply (T p (zlen bs + 1)); [| rewrite <- zlen_app1; reflexivity| exact (Hm p bs E)].
    apply (in_fp addr _ (p, zlen bs + 1)). apply (in_owned_msg dblocks iblocks g p bs E).
Qed.

Lemma pl_pm_munch : forall m m' W, pl_pm m -> munch W m m' -> wmono psegs m m' ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (gz_owned dblocks iblocks g)) -> pl_pm m'.
Proof.
  intros m m' W [Hp Hm] Hmu Hwm HW. rewrite Forall_forall in HW.
  assert (T : forall p n bs, In (addr p, addr p + n) (fp_of addr (gz_owned dblocks iblocks g)) ->
                n = Z.of_nat (length bs) -> u8arr psegs m (addr p) (gz_bytes bs) -> u8arr psegs m' (addr p) (gz_bytes bs)).
  { intros p n bs Hin En [Hb Hw]. pose proof (HW _ Hin) as D. cbn [fst snd] in D. split.
    - eapply bytes_at_transport; [exact Hb| exact Hmu|]. unfold gz_bytes. rewrite length_map.
      replace (Z.of_nat (length bs)) with (addr p + n - addr p) by lia. exact D.
    - eapply wr_at_transport; [exact Hw| exact Hwm]. }
  split.
  - apply (T (fst (g_path g)) (zlen (snd (g_path g)) + 1)); [| rewrite <- zlen_app1; reflexivity| exact Hp].
    apply (in_fp addr _ (fst (g_path g), zlen (snd (g_path g)) + 1)). apply in_owned_path.
  - intros p bs E. apply (T p (zlen bs + 1)); [| rewrite <- zlen_app1; reflexivity| exact (Hm p bs E)].
    apply (in_fp addr _ (p, zlen bs + 1)). apply (in_owned_msg dblocks iblocks g p bs E).
Qed.

(** The allocations along the way: the entry's, then [in], then [out]. *)
Definition pl_O1 (rin : option ptr) : list (ptr * Z) :=
  match rin with Some p => (p, g_want g) :: own (Some g) | None => own (Some g) end.
Definition pl_O2 (rin rout : option ptr) : list (ptr * Z) :=
  match rout with Some p => (p, g_want g * 2) :: pl_O1 rin | None => pl_O1 rin end.

Lemma pl_sub_O1 : forall rin iv, In iv (gz_fp addr dblocks iblocks g) -> In iv (fp_of addr (pl_O1 rin)).
Proof. intros rin iv H. destruct rin as [pi|]; unfold pl_O1; [right; exact H| exact H]. Qed.

Lemma pl_sub_O2 : forall rin rout iv, In iv (gz_fp addr dblocks iblocks g) -> In iv (fp_of addr (pl_O2 rin rout)).
Proof.
  intros rin rout iv H. destruct rout as [po|]; unfold pl_O2; [right|]; apply pl_sub_O1; exact H.
Qed.

Lemma pl_sub_sb : forall O k, In (A, A + GZ_STATE_SIZE) (fp_of addr O) -> 0 <= k <= GZ_STATE_SIZE ->
  sub_fp [(A, A + k)] (fp_of addr O).
Proof.
  intros O k Hin Hk x Hx. cbn [outside]. split; [|exact I]. pose proof (outside_in _ _ _ _ Hx Hin). lia.
Qed.

(** After a callee returns to gz_look: its frame, the stack, cells in the state block and the path / message. *)
Lemma pl_after_call : forall s s' m m' O' K j,
  rw_cells psegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  frame c s s' m m' (wz (bv_unsigned sp + -32)) [] -> keeps psegs K m m' ->
  (forall iv, In iv (gz_fp addr dblocks iblocks g) -> In iv K) ->
  env c s' m' O' (wz (bv_unsigned sp + -32)) tp lo ->
  rw_cells psegs m' (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra]
  /\ stk psegs m' lo (bv_unsigned sp + -32) /\ mem_inv psegs m'
  /\ (forall a cs, rw_cells psegs m a cs -> A <= a -> a + Z.of_nat (cells_size cs) <= A + GZ_STATE_SIZE ->
        rw_cells psegs m' a cs)
  /\ (pl_pm m -> pl_pm m').
Proof.
  intros s s' m m' O' K j FR Hfr HK HKi Henv. laws.
  split.
  { eapply pa_rw_cells_eq; [exact FR|]. intros x Hx. eapply Labove; [exact Hfr| rewrite pl_sp'; lia| exact I]. }
  split.
  { pose proof (Lstk _ _ _ _ _ _ _ Henv) as S. rewrite pl_sp' in S.
    replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in S by lia. exact S. }
  split; [exact (Lmi _ _ _ _ _ _ _ Henv)|].
  split.
  - intros a cs Hc H1 H2. eapply pa_keeps_cells; [exact Hc| exact HK| apply HKi; apply in_gzfp_self| exact H1| exact H2].
  - intros Hp. eapply pl_pm_keeps; [exact Hp| exact HK|]. intros iv Hiv. apply HKi. apply in_gzfp_owned. exact Hiv.
Qed.

(** At gz_error's entry on a failure arm: the handle at [A] is [g] (no buffers), its head as the arm left it. *)
Lemma pl_rel_nobuf : forall m pin pout ni' j',
  rw_cells psegs m A (hd 0 pin pout) ->
  rw_cells psegs m (A + GZ_OFF_STRM) (zs_head ni' 0 ti no ao to p1 p2) ->
  rw_cells psegs m (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 j'] ->
  pl_pm m ->
  gz_rel psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m A g.
Proof.
  intros m pin pout ni' j' GH ZS ZZ [Hp Hm].
  destruct pl_er_parts as (Ehow & Eain & Hwant & Hfd & Ezn).
  exists nxt, pin, pout, start, skip, ni', no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [rewrite Hsz0; exact GH|].
  split; [rewrite Eain; exact ZS|].
  split.
  { pose proof (pl_fields_nobuf g inp outp pin pout nxt start skip ni no how eof past rst ao Hfields Hsz0 Eain) as F.
    destruct F as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9).
    refine (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj _ (conj F8 _)))))))).
    - intros H. contradiction.
    - (* size 0, so only the size-0 half, which names no next_in *)
      intros Hw. split; [intros H; contradiction| exact (proj2 (F9 Hw))]. }
  split.
  { split; [intros H; contradiction|]. split; [intros [H _]; contradiction|].
    split; [intros H; contradiction|]. split; [exact Hp| exact Hm]. }
  split; [unfold gz_zstate; rewrite Ezn; exists j'; exact ZZ|].
  split; [exact Hdisj| exact Hrng].
Qed.

(** The allocation-failure arm, from free(out) on (gz_error's call: [pl_err_call]). *)
Lemma pl_af_err : forall (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (j : list byte) (pin pout : Z),
  rw_cells psegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  env c s m (own (Some g)) (wz (bv_unsigned sp + -32)) tp lo ->
  frame c sE s mE m sp [] -> rd_eof s (g_fd g) ->
  rw_cells psegs m A (hd 0 pin pout) ->
  rw_cells psegs m (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2) ->
  rw_cells psegs m (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 jz] ->
  pl_pm m -> frm0 fc ->
  implM psegs (gz_error gops g Z_MEM_ERROR (Some msg_out_of_memory)) s
    (fun g' s' ms' => evt psegs (Q (g', -1) s') ms')
    (MS (mkR (wz PC_GLK_FIN) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136))
             a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_FIN) fc None m (seg_rom psegs)).
Proof.
  intros s m F fc t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 j pin pout FR Henv Hfr Hrd GH ZS ZZ PM Hfc. laws.
  destruct pl_er_parts as (Ehow & Eain & Hwant & Hfd & Ezn).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite pl_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  eapply implM_evt.
  { eapply glk_fail_to_error with (A := A) (lo := lo) (size := 0) (pin := pin) (pout := pout) (j := j)
      (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g)) (mode := g_mode g) (fd := g_fd g)
      (path := addr (fst (g_path g))) (want := g_want g) (direct := g_direct g) (jk := g_junk g) (how := how)
      (ag := g_again g) (start := start) (eof := eof) (past := past) (level := g_level g)
      (strategy := g_strategy g) (reset := rst) (skip := skip) (err := g_err g) (msg := msg_addr addr g)
      (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1);
      first [exact FR | exact STK | exact (pl_hd_of _ _ _ _ GH) | exact MI | lia]. }
  intros ms1 Hat. unfold glk_at in Hat.
  destruct Hat as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                   -> & (Ha0 & Ha1 & Ha2) & [j1 FR1] & STK1 & GH1 & MU1 & WM1 & MI1).
  apply pl_hd_to in GH1.
  subst b0 b1 b2.
  destruct (pl_own_step s m m1 _ _ Henv MU1 WM1 MI1 (pl_sub_nil _)) as [Henv1 Hfr1].
  assert (ZS1 : rw_cells psegs m1 (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2)).
  { eapply rw_cells_transport; [exact ZS| exact MU1| exact WM1| exact I]. }
  assert (ZZ1 : rw_cells psegs m1 (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 jz]).
  { eapply rw_cells_transport; [exact ZZ| exact MU1| exact WM1| exact I]. }
  assert (PM1 : pl_pm m1).
  { eapply pl_pm_munch; [exact PM| exact MU1| exact WM1|]. apply Forall_forall. intros iv _. exact I. }
  destruct pl_er_parts as (_ & _ & _ & _ & _).
  eapply pl_err_call; [exact FR1| exact Henv1| exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr1)|
                       exact (pl_rel_nobuf m1 pin pout ni jz GH1 ZS1 ZZ1 PM1)| reflexivity| exact pl_gok| exact Hmode|
                       exact Her| exact Hhave| exact Hsz0| | exact (same_pos_refl g)| exact Hfc].
  intros g1 E _. injection E as <-. exact Hrd.
Qed.

(** ... from free(in) on. *)
Lemma pl_af_free_in : forall (rin : option ptr) (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (j : list byte) (pout : Z),
  rw_cells psegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  env c s m (pl_O1 rin) (wz (bv_unsigned sp + -32)) tp lo ->
  frame c sE s mE m sp [] -> rd_eof s (g_fd g) ->
  rw_cells psegs m A (hd 0 (pl_pa rin) pout) ->
  rw_cells psegs m (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2) ->
  rw_cells psegs m (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 jz] ->
  pl_pm m -> frm0 fc ->
  implM psegs (gfree gops rin) s (fun _ s7 ms7 =>
      implM psegs (gz_error gops g Z_MEM_ERROR (Some msg_out_of_memory)) s7
        (fun g' s' ms' => evt psegs (Q (g', -1) s') ms') ms7)
    (MS (mkR (wz PC_GLK_FOUT) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136))
             a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_FOUT) fc None m (seg_rom psegs)).
Proof.
  intros rin s m F fc t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 j pout FR Henv Hfr Hrd GH ZS ZZ PM Hfc. laws.
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite pl_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  eapply implM_evt.
  { eapply glk_fail_to_free_in with (A := A) (lo := lo) (size := 0) (pin := pl_pa rin) (pout := pout) (j := j)
      (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g)) (mode := g_mode g) (fd := g_fd g)
      (path := addr (fst (g_path g))) (want := g_want g) (direct := g_direct g) (jk := g_junk g) (how := how)
      (ag := g_again g) (start := start) (eof := eof) (past := past) (level := g_level g)
      (strategy := g_strategy g) (reset := rst) (skip := skip) (err := g_err g) (msg := msg_addr addr g)
      (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1);
      first [exact FR | exact STK | exact (pl_hd_of _ _ _ _ GH) | exact MI | lia]. }
  intros ms1 Hat. unfold glk_at in Hat.
  destruct Hat as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                   -> & Ha0 & [j1 FR1] & STK1 & GH1 & MU1 & WM1 & MI1).
  apply pl_hd_to in GH1.
  subst b0.
  destruct (pl_own_step s m m1 _ _ Henv MU1 WM1 MI1 (pl_sub_nil _)) as [Henv1 Hfr1].
  assert (ZS1 : rw_cells psegs m1 (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2)).
  { eapply rw_cells_transport; [exact ZS| exact MU1| exact WM1| exact I]. }
  assert (ZZ1 : rw_cells psegs m1 (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 jz]).
  { eapply rw_cells_transport; [exact ZZ| exact MU1| exact WM1| exact I]. }
  assert (PM1 : pl_pm m1).
  { eapply pl_pm_munch; [exact PM| exact MU1| exact WM1|]. apply Forall_forall. intros iv _. exact I. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr1) as Hfr01.
  assert (Kin : forall iv, In iv (gz_fp addr dblocks iblocks g) -> In iv (fp_of addr ([] ++ own (Some g)))).
  { intros iv H. exact H. }
  destruct rin as [pi|]; [pose proof (FREE [] (own (Some g)) pi (g_want g)) as FC|
                          pose proof (FREE0 (own (Some g))) as FC];
    unfold call_contract in FC;
    (eapply implM_mono;
     [ change (wz GI_FREE) with (wz (gzio_callee_pc CFree));
       eapply FC; [exact Henv1| cbv beta; reflexivity| rewrite pl_sp'; lia| exact pl_sp_mod| exact Hfc]|]);
    intros u s7' ms7 Hpost; unfold gz_post in Hpost;
    destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F7 & fc7 & m7 &
                       -> & Hfc7 & Henv7 & Hfr7 & Hk7 & _);
    cbv beta; rewrite ret_pc_even by (unfold PC_GLK_FIN; lia);
    destruct (pl_after_call s s7' m1 m7 _ _ j1 FR1 Hfr7 Hk7 Kin Henv7) as (FR7 & STK7 & MI7 & Hcells & Hpm);
    (eapply pl_af_err;
     [ exact FR7| exact Henv7|
       exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr01
                (Lmono c s s7' m1 m7 sp (wz (bv_unsigned sp + -32)) [] [] Hfr7 ltac:(rewrite pl_sp'; lia) (fun x H => H)))|
       exact (rd_frame c s s7' m1 m7 _ [] (g_fd g) Hfr7 Hrd)|
       apply Hcells; [exact GH1| lia| rewrite gz_head_size; unfold GZ_STATE_SIZE; lia]|
       apply Hcells; [exact ZS1| unfold GZ_OFF_STRM; lia| rewrite zs_head_size; unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE; lia]|
       apply Hcells; [exact ZZ1| unfold GZ_OFF_STRM, ZSTREAM_PUB; lia| cbn [cells_size csize];
                      unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE; lia]|
       exact (Hpm PM1)| exact Hfc7]).
Qed.

(** The allocation-failure arm: in or out NULL; free(out), free(in), gz_error, -1. *)
Lemma pl_alloc_fail : forall (rin rout : option ptr) (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (j : list byte),
  (rin = None \/ rout = None) ->
  (forall p, rin = Some p -> 0 < addr p < 2 ^ 63) -> (forall p, rout = Some p -> 0 < addr p < 2 ^ 63) ->
  rw_cells psegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  env c s m (pl_O2 rin rout) (wz (bv_unsigned sp + -32)) tp lo ->
  frame c sE s mE m sp [] -> rd_eof s (g_fd g) ->
  rw_cells psegs m A (hd 0 (pl_pa rin) outp) ->
  rw_cells psegs m (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2) ->
  rw_cells psegs m (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 jz] ->
  pl_pm m -> frm0 fc ->
  implM psegs (gfree gops rout) s (fun _ s6 ms6 =>
      implM psegs (gfree gops rin) s6 (fun _ s7 ms7 =>
        implM psegs (gz_error gops g Z_MEM_ERROR (Some msg_out_of_memory)) s7
          (fun g' s' ms' => evt psegs (Q (g', -1) s') ms') ms7) ms6)
    (MS (mkR (wz PC_GLK_MOUT) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136))
             (wz (pl_pa rout)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_MOUT) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_PLook ()) [] "#4gLp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3p'4g00CNS10p,3ptrO1Q!s1,p,2Stg00f?S11g00eaS12g00A_S13Q!s%1g00BDS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q10Q11Q12Q16!sW%<O1S1=pB1000S1>g00fbQ!t;$BiS1?!t2$!t&&@O1Q1;O2S1A!sk'8!s@%BQ1;!s%Jg00:ES1CQ!tH%Dg00GhS1Eg001>S1F!u|-fDg00_QS1G!s8'O3Q!sH1CQ!sC/O2!s2%!sK2Fg00E=S1H!s8%f0O2S1IO3g00?3S1Jg00?NS1Kg003DS1Lp,4addrf1O1O2Q1K!s6-g00@dS1Mg00AAS1N!v=/OQ1NQ1?!s%1!sB$O1S1PO1S1QO1S1RO1S1SO2S1TO2O2S1U!wD%i201ppB1120S1VQ1Vg00gNS1Wg00h]S1X!v-$F?S1Yg00ijS1ZQ1:p,2spO2S1[g00jTS1\!w\$S1]O2S1^g00H^S1_g00k2S1`g00l@S1ag00mNS1bQ!s%7g00mmS1c!u0%dO1S1eO1S1f!s7%gO1S1hO1S1if3O2Q1_Q!t#$nLS1jp,2s1O1!s;%Q!s6%0!s61ra!vg$K_S1kQ1`!x$$3O3S1lO3O4p,3envp,1cfFfEg00oZS1mfHfGO2g0112S1nQ1:Q1^O2S1op,2tpp,2loO7p,5framep,1cp,2sEfGp,2mEfF!vD$Q1kg009eS1pg001XS1qQ1qO2S1rO1S1sO7p,6rd_eoffHg011X!yG%p,2DSp,2ISp,1gO4S1tO2Q1WQ1XfH!y3&g008W!sU9O1S1ug012dS1vg0142g015@!t&;wO1S1xp,3nxtg016KQ!s9%yg017!t`<zQ1t!tY,?jS1{!{r'CQ1q!w7$:e!to:3O1S1|Q1Lg018f!t1;}g01:4S1~fKO1p,4outpg01;F!sW:20p,3howp,5startp,3eofp,4pastg01<V!s_;1g01=!t{:S22p,3rstp,4skipg01?7!sQ;3g01@E!sD;4g01AR!sD5!vd$!sK$5S25g01Ba!si7!u@$d0O5S26!s2%1OHO4!y/&IQ1YQ!xf$CoS27O2S28g01EAp,2niQ1Lp,2tip,2nop,2a!{-$op,2p1p,2p2O8S29!ss+JQ1YQ!sf$FOS2:O2S2;!|`'aQ!}|:!s%~!s%Zi!#5c$O1S2<!s1'!s$~!s$$S2=p,2jzO2Q!#3t'S2>O4g01GaS2?fKO1g01I9S2@fJ!s2$JBg01K\Q1Xp,2St!xk+Cl!y3+!#4R$!#3u&6clientO8Q1J!sN&2StQ1>!}4$p!}@'qO2S2AO1S2!#;w'q!sq%f6f5f4f3f2f1f0O7S2Cg01LoS2DQ1Xf5O2S2E!#8u&12lopB1121i222t!#9&$2i232s!s2%3i241O!s1$4i251m!s1$5i261s!s1$6i271c!s1$7S2F!u+4!tn-Q!tX$N<S2G!tX$f1Q1ZQ1:f3O2S2HO4!td%!t^%!tX%!tR%!tM%!tH%!tC%!t>'I!t>D0>RS2JQ1r!s%$Eg00HBS2Kg00@GS2LQ1qQ1qf0O3S2Mf2O2Q2K!td&4O2S2NQ1{!sJ/OO2O2i282ivpB0128g00JSS2P!xH'!#=v$4O3S2QO3!uHUR!uH7!uK-g01OGQ2Af4f3O3!xa&8f7!xe$!xc$O7!s<&9!s>$!x{&O7S2S!t]+!tc8i292O'!s2$9!to=T!zW5!w<0!tK&!t_-f0O7g01P2S2UQ1_Q1rg00E_S2V!vx&1Q2HO4Q2QO3f6f5O3g01Q?S2WQ1Xf7f6O3Q!z{%7O2!tL$!t0$;f:!uo+4!#=H+!s>$:!us$6Q1sO7O2!um2!uy>!um%i2:2m!v#%:!uy7X!uyA!u|-!tn%4f3!u|%Q1JQ2K!uf%!z$$2HQ2NO2S2YO2Q!v<'Q!v7+2!zI&5O2O4Q!y{36O3O3f8f7O3Q!vJ%9f8!vJ+9O2S2Z!tV&=f<!v2$!vL$O7!v/>!v52i2;3sp!v&%;!vB/!v<=[!}J>!v9%!s=+!tl&:!zi/!z}+;!yT&!s>$O7!}O,!xt$!s0$8O2S2\O2Q!#3X$;Q2\!s@&9O2!#D-&f>!uu$!yE&!us=i2<2O!us%<i2=2m!s2%=i2>2s!s2%>!v9/!v2:!v+2]!yB71;Q1CQ1rO1S2^Q1q!xi60!u?&2O2S2_O4Q1sO3!~S%!x[&5f4!|8$RLS2`!#3+%2`!w,&2`!sn%!|=19f2f7!zI&2Kf0!yo$2pB0121!s-&!s6'4O2!|`+9f8!|x0!vY6?3lo!y<%?i2@1X!s1$@!v;-!yA8a!v;5;Q2^!tG+4f3!xs$!#3K%!s{4!su2b!su0!s',!w<'!t,3!}T2!uf-!s>'!#6M%!s>&:!s@/!u~4!ti+i2A2m!to%Ai2B2m!yA%Bi2C2m!yS%Ci2D2s!sJ%Di2E2s!sJ%Ei2F2s!sJ%F!uM'c!uM5!y^-;Q2^Q1Cg01RfS2dO1!uU25f4!u=%Q2Y!#96$T1S2ef3f0O2Q2ef5f1!#5y&i2G1x!tE$G!#6M/!}U%6!}S$!xk6H2X!xj%H!u}-!|$/!xk&i2I2s!sP%I!s+$!x$+f!uY?2^Q1;!t^+7!#@o-!~u%2H!|;&1O2!uJ%3Q2_O2Q1FQ1=!u-$1f7f3O1!#=$,!x%1G!u0-!zo5!t|2g!#?\?!s%$!#=/1!yH'!#Ce&!vp$5!u8$5Q!#@,,Q2KQ1Y!~E$2Q2O!#8s%Mf4!}^+8!#8U37O3!uM1i2J1n!tz$Ji2K1E!s1$K!s+$!#?kIh!#=w>!s%&2S!uD,:f9!uD,!#4y33Q1Y!uv$2!#4u&!#:F%WQ1Xf:f9!#:R':!#=v->f=!z;,!}<->f=!#7w%9!t836Q1Yf6!#;u%1sO3!#><A!xl'J!vAF!#4o7iO2S2jO2S2kO2S2lO2S2mO2S2nO2S2oO2S2pO2S2qO2S2rO2S2sO2S2tO2S2ug01U@S2v!w-&Xg00YnS2wg01VNS2xg01WZS2y!sF$O1!#Pl5gopsfQO6fPQ2w!sM$g01XdS2zQ!s},Q2wQ2xQ!snDUO6S2{f1!sq'Q!sl0g0000!sa3O3S2|g01Yk!t,Dp,1gg01[:Q1H!#VG+1\MO2O8f1Q2|!tC'g01]f!t@$1_0S2}!#MR7!#MK-Q1pQ2|!#M&%~p,2rap,2spp,2gp!#Zs&s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1!#[J'p,2mEp,2loQ1sQ1sQ2~g01`D!ui57dblocksp,7i!s0%Q1H!ts${!ty%f0O3O2O6i2L1r!~7$Lg01aV!uc4!#VI23zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&!tV5!#]-'p,1gQ1uOAQ2V!tb&2Q1\!#bF$4f1OQf0O3i2M3ms'!tp$M!s+$Ii2N2g!s8%Nf0O7i2O3ms7!s7$Oi2P2!s2&PpB0000S30!sL%Q3ms6!s@$Qi2R2!s2&R!sL%g01bnS31g01d9S32Q1nQ1:g01eDO2S33Q1o!x=,fLfKfJ!sI%Q1uO2S34!s4'YQ1uQ!#d|%!s%%?!#ho%!#Ts%35O2S36O2S37!s['~fQO1O2fIfHfGfFfEfDfC!yAWfBfAf@f?OOfNQ33fMQ1GQ1;O1S38fOg01fWS39Q1XO1O7O7f0Q2FQ2uQ1JQ2IQ2t!}m3{fT!}E9!~3KYO6S3:f1Q!wL%!wE%!w?/Q31Q32Q!w$3Pf!u8$4Q!vC/U!vC$M!wE%!vK%!vCX!w#&OOfRQ33fQQ38fSQ!v62!v,$1JQ2RQ2s!up23:fX!v6a]O6S3;!v6UTfSfR!v63Y!v6$Q!vS%!v>%!v6X!vr&OOfVQ33fUQ38fW!v63!v,$1JQ2TQ2r!v63;f\!v6aaO6S3<!v6UXfWfV!v63]!v6$U!vS%!v>%!v6X!vr&OOfZQ33fYQ38f[!v63!v,$1JQ2XQ2q!v63<f`!v6aeO6S3=!v6U\f[fZ!v63a!v6$Y!vS%!v>%!v6X!vr&OOf^Q33f]Q38f_!v63!v,$1JQ2[Q2p!v63=fd!v6aiO6S3>!v6U`f_f^!v63e!v6$]!vS%!v>%!v6X!vr&OOfbQ33faQ38fc!v63!v,$1JQ2]Q2o!v63>fh!v6amO6S3?!v6Udfcfb!v63i!v6$a!vS%!v>%!v6X!vr&OOffQ33feQ38fg!v63!v,$1JQ2aQ2n!v63?fl!v6aqO6S3@!v6Uhfgff!v63m!v6$e!vS%!v>%!v6X!vr&OOfjQ33fiQ38fk!v63!v,$1JQ2bQ2m!v63@fp!v6auO6S3A!v6Ulfkfj!v63q!v6$i!vS%!v>%!v6X!vr&OOfnQ33fmQ38fo!v63!v,$1JQ2cQ2l!v63Aft!v6ayO6S3B!v6Upfofn!v63u!v6$m!vS%!v>%!v6X!vr&OOfrQ33fqQ38fs!v63!v,$1JQ2fQ2k!v63Bfx!v6a}O6S3C!v6Utfsfr!v63y!v6$q!vS%!v>%!v6X!vr&OOfvQ33fuQ38fw!v63!v,$1JQ2gQ2j!v63Cf|!v6`p+01BO6S3D!v9Uxfwfv!v93}!v9$u!vV%!vA%!v9X!vu&OOfzQ33fyQ38f{!v93!v0$1JQ2hQ2i!v93Dp+01A!v<dFO6!v9U|f{fz!v92!w1%1O2fy!vY%!vD%!v<X!vx&OOf~Q33f}Q38p+01@!v?3hQ2ig01g!|g$1F!#cU$iJ!ue51gO4g01jWO3S3E!sT/kc!sN,g006;!sc9S3FO3Q1LO3S3G!sf$JQ1KQ1LQ1}O2!s1$}Q1MQ!$6i%3Q1P!#Pl$HO2S3IO2O2S3!s\$2!s\%tO2S3KQ1Fg003b!t=,O2g0050!s7,Q3FO3g007I!sK/O3S3LO2S3MO2S3NO2S3OO2Q1JQ3EQ3O!xzYGO6!y%$!ykdKO6S3P!ynT!yY$!{=$!x\&!yw4G!yw$~f}!zA%fyfx!ywX!z]&OOp+01DQ33p+01C!y}&E!y}2!vp%1JQ3GQ3N!}>3Pp+01J!vQdOO6S3Q!vQXF!u'$!u@&!vQ4KO1O2!uU$!v}2!ve%!v]X!wA&!v]%H!v]&G!v]&I!v]3!vT$1JQ3JQ3M!v]3Qp+01N!v]dSO6S3R!v]XJ!u'$!u@&!v]4O!v]'Gp!w11p!vq2!#b#V!wM,!vi%L!vi&K!vi&M!vi3!v`$1JQ3KQ3L!vi3Rp+01R!vidW!#8`Up+01N!u$$!u=&!vf4S!vf'Kp!w:1p!vz2!vfZ!wV3!vo%P!vo&O!vo&Q!vo3KQ3Lg01m0!#7w,uO2S3S!s4$!$;n$0I>S3TO2S3UQ1!s-$V!#6j%SQ3V!w+YX!#6j$W!wud\!wuZSp+01R!v3&!wu4X!wu'P!v]$p!xN1p!x6,!wuZ!xj3!wu%U!wu&T!wu&V!wu3!w6$!sn$ptrQ1E!$Me10!$N2/S3W!sF1p+01\!$NUF2Q1IO3Q!$Lm&pB1120S3X!#m~&1cp+01]!sv&mf!vH$^O2!w'%!$Ik'!$AY$!sQ$Q1uQ1vQ!$Gd&Q1yQ1zQ1tQ1|!#?'$Q1~f3O!$F;&Q!$Ex?Q21Q!$EB1Q23Q24Q25Q!$Cx1!#?W'~f4O!$PC$!s2&!#@=,9O1S3YO2S3Z!$:-$S2G!#}R$Si2T4Henv!s4$Ti2U4Hri!#yD$Ui2V5Hnull!s5$V!v,$!wa:Q1I!wb2[!wb5]!sI2\!we9Q!$S5'2O2S3]!ws9^!ws1^!t/&mQ3!w~$_!wt>^!wtG!tT,3O2S3_O1S3`!x,rf2f4g00R3S3a!uw84O2S3bO2!#4=$1KQ!$Uy+!x\'!s6-Q!$U,$g01nHS3cQ1[!xl$7O1S3dO2S3e!yC'[!$@G%LQ3d!s1'g01o9S3fQ1[!s<$S3gO2S3h!#|+-S3ig00SIS3j!yr$SO2S3k!#6W&OO2S3l!t2'S!zK&L!te$!sf'm!s/'n!sN'!s\$og00ObS3pg00T1S3q!t,%f1O3!#5?$i2W2HapB012WS3rQ3oQ3p!si'TO2S3s!y6-WS3tQ!tr%!{^%uQ!tg+3Y!tg+3ZO2S3v!ta'w!s/'x!t,&!tU%3Y!tU,!tO'y!tO0!sn%z!tO1{!tO'HO2S3|!tO-H!tO,I!v8,}!s/'~!tL1H!tL440!tL1IO2S41!tL042f1Q3ag00TUS43g00U;!w4'O2Q3leS44O1S45Q3}f4Q!s3%6Q3wf7!s3&7Q3mQ1q!$Wa$U\S48O1Q1CQ48O1g00VfS49Q1qf1O2S4:g00WbS4;!$UH&X@S4<g00XdS4=!s;'YOS4>Q2wQ2wg00ZNS4?g00d3S4@Q!sL&Q!sG'Q!sB$[RS4A!sB:\6S4BQ1qg00^nS4C!t{$LO2S4Dg00dWS4Eg00]DS4F!sA$4O2S4GO4g00^NS4HO7S4IQ!t,9Q!t$$Q4GQ!sk$e>S4J!s7$!t4%OO2S4KQ12Q1RO1O3O4Q!sv%LO7Q1GQ2wO1Q!uK9!t?BDg00]gS4MQ4G!s|+N!ttFQ!to&KQ1:O3S4O!sd&O7S4PO8g00`3!sj,?O2S4Qg00`Uf0f2!yA%aGS4Rg00agS4!}t$FQ!s6$bGf0f2O2Q4SO3dg00c3!w2%f!uq$S4Ti2X4__ffpB212Xi2Y8__varmap!s8$Yi2Z5__wit!s5$Zi2[4__x1!{6$[S4U!su$!#57%f0O2S4VQ1Kf0!~9%4W!#5V$!{U$f!#5M$f1!}+$O2S4X!{`-[S4Yf0!#5j&@O1f;O2i2\7__arith!tN$\i2]7__sat69!s7$]i2^!s7&7!s7$^i2_!s7&5!s7$_i2`!s7&4!s7$`!s='a!s=&6!s7$a!se'b!s=&8!s7$b!t5'c!s=%70!s7$c!s+$U!#=\-Q3bO1S4Z!#3%$4Z!u\&e!vI$S!s+$T!s+$U!s+$V!s+$0f0O1!#=&5G!s16O3S4!#=25[!#AnE!sw0!#=&54\!#=&0\!t#&m!s_-p+01]!#=2=\!#=2H!tz,1S4]!#=,oS4^O4Q3eQ3iQ3kQ3nQ3rQ3tQ3uQ3xQ3yQ3{Q3|Q3~Q40Q42Q45Q3}Q46Q3wQ!#63%kQ!#6'1WDS4_!}1&!#5y$!~|ZQ4MQ4D!~9&!sSEEQ!~f-Q4QQ4T!}Y%!}M%!}D%!z=-LO2Q3vO2f!z^%\!zu%!{:%!{W%!{c/!{X/!{M/!{B%!s},4]!{4&]!}j+`eS4a!{:;i2d1on10112d0102111200!yQ$!#PX+Cp+01@!#G%0!yW$!#G++!s5&!tC+b!#Jy<!#DE%!|40cQ3WO2Q!#J52!#E@'p+01`f2!{36!#Hc,3!#Hc,3!tZ-d!#H?&e5Hrout!s5$e!#H7Dp+01_!tw2eQ3[O2Q!#G92_!uK&!tw$aQ3!},5f1f3Q!#EQ03_!#ED73!#ED13!#ED'!|8`4UQ!#7V-?!#7V$!z:e!s+$e!wO,3`!wK%3`!wG+fe!z7-e!#6K63\Q4[O2Q!#5,2!#O~'!wR4!xx4!{J&!t30!{?9Hp!{?'DO3Q4bQ1EQ4cQ3\!xp'q!{7&_O1Q1L!$z,%!s;'^!s;&S4g!#U,$IQ4eg00ODS4h!#7h:!yj,!#8:5f!#819i!v&1`!uz&mf!u<$a!#8$=`!#S&G2!#S&t4d!vb/!#M?$!vJ$j!vb0d!s>+kO2i2f4Hp!#Rg%f!#S1$!}h%!#Ry&g3rin!x@$g!y84!}0+!#;?1`!v=>_Q1uQ4^O4Q4`g01oY!tk&4]!td&l!t|0c!t|+m!}x$!#Fy&nO3!tc$f!#6[5+01`f0p!#`-&Gp+01Df3O:i2h1H!sK$h!{c$4cQ!yMFQ!x{<p+01bf1!#5p@2!#5p,2!#5p'!{^$k!wt,3!u^&O2i2i5Hp!#6%&i!wT-ei2j4!#6C$012j!wU=p+01a!}gA`g0203Q4mQ4lQ!vl+i!}}0+01_!vf%I!vf$f2O9!v\,n20010!s#$211000!s'$!uN$g!x10]!uQ+f!#3b9p!#\e5p+01FO8!$cI$!sT$!$K$%ZQ1:Q1oO2S4oO4g00L?!yV$oQ1q!sT,^!sT$f0O4i2k1z!u,$kf0g020MS4p!#V2&8O1S4qO2S4rg020jS4sO6!sl,]!tB%4r!#A`bq!#Ac2Q4:!#AY+!#@m=g00\aS4tQ!#Ln%!#NV$]O2O3g022CS4ug022jS4v!sI0!uK%wO3S4x!#A}'!#AN8!v:$[!s~$!w|%Yf0!t1$Q4pf0!sp&yO!$UK$[f0Q1[O1S4z!#:]d!t?'^Q4rO3!}B$qQ4r!x70`!x7+!x2&1Q1^f0!wl/_!y0&^O4f~!yx'a!sc$!yx&!s8$b!yx6JO8!$YZ$!sT$O2g023M!#i4Uc!#i}$b!#i}cg!#i}?g024_S4{Q1u!uj&!$[//Q1uQ28!$[&%S4|g025mS4}g027@S4~!$n,,;!wB$;f3!#jM/gO1O2!#Y|,!s++i2l2a!#Z6$lQ1>!%%k%0Q1ug028OS50!#;6@p+01eO1!#9y,20g029]!v%51gO4S51!#;Z$g02:k!sJ;2!#;xL4Q25g02<:S53Q1<Q1f!%,2&3S54Q!s;'g02<YQ1<Q2<!sF+O3S55!#<V&J!zE&:!$YEu!#9P'!z}$OJ!#oZ<!#Hi$p+01\!#oZ5c!#oZ&[p+01Zp+01Yp+0!{J%Wp+01Vp+01U!ts[Tp!#q,0!#oZ$`!#oZ%_!#oZ%a!#oZ+g02=7!zq,!y>8}!x:QQ52Q54Q!w_+!#7D~<!#7D8I!#^?+IO8!#6[D4V!#[>%1!$eR,!#6O%ufD!#J,f!u|dq!v&6g00VHS56!u:$9Q1qf2O2S57f1!s5&3O2S58O4S59!vSD!#Tw?!#;''!#8d$!%C>%2S5:O3S5;Q4M!sA'?!sA+<!#as&5=!wV+5=!wVCi2m4__x!$mQ$mi2n4__x!#A9$n!v#,2KQ1Yf0f!t7$>!%/+'Yf1f2O2f3!x61!s+$!%1~$nf0!{R%3T!{]$4HAloO4!xOf!#I9,!~J'!#Je+Q!#64&p+01P!#4P7!#3C0p!#4_+!#35~!#350p!#5>0p+01Lf1!zyj_Q48g02>SS5?g02??S5@Q1qg02?hS5A!sJ$dO2S5BQ!s?$Q!s:&bQ!#65$!s6'cO2S5CO3S5DO3g02@QS5EO2!|&'O3!#30'!{[c!#CW$NQ!%PD3!s%F!%L+&S5FO1S5G!s2%HO!%<[>5IO2S5JQ!#k@/5K!#4{+!u;WG!su$v!vo$:Q5<!#m@'!s}a!v:$3YO2S5LQ4MQ!~L+!s},!teOL!te+O8O8!#3&B!~z%!~r65If0O2S5M!%3z$4pf!~j$!~|%3Yf4!s0$f3Q4pf4!u5$!$vk9!#3;58stack_ofg02A=S5NO1Q1[!#F,$,4Hlo0p,5HlenEp,3HslO6!#3[e!#<&~!#<&8L!x/,L!#<&GW!#oq$!#|P+!#KS,p,5Hsp63!#<0fg02BQp!#SE$L!#6l+!#6b%p+01HO5!vO~!vO;P!vO,P!vOCS5O!t4$!#sO&0O2!#sk$!#Vx%!#sO15Pf0!u`&oO1fB!#?o~!#?oG5OQ!tb-nO1fA!tbgf5f0OyQ2zQ!#MV,4|Q4}Q!#M0Eh!#M0:!#M&6Q!#L}Ff!#=['eO1!#=T-Q!#LGR!#G0/!#Ki~!#=G'`p+01bf0OK!%;a0!s/~!s/F!%5/$JQ1FQ2zfA!#MV%!x4%4}O2S5Q!#Ma/f?f>f=!#MX$!%@X%!%78&5!v=W!%6<'OS5Rp+02!tK+~O2S5Sp+021Q38f0!$=f,3!u$&1;f<!z0/25!z0%Q1Jg02ClS5Tf!x$$p!xF+!x7%O5S5!#|I$G!z>$!#X[+S5V!t'$!zVP26!zV'25!zVs!tt$UQ4|p+023f0!us%2!#gA%!s8&!%4a$0O2S5WO2!s$/!{=%O2i2o2t!%%]$oO2i2p2t5!s4$pO2i2q2t!{g%qO2i2r2t!#IN$rO2i2s2a!#YL$sO2i2t2a!sl%tO2i2u2a!sl%uO2i2v2a!sl%vO2i2w2a!sl%wO2i2x2a!tZ%xO2i2y2a!$'g$y!tp&lO2i2z2t!s4%zO2i2{2t!sJ%{O2i2|2t!#3=$|!#[jXf!#\[$e!#\[cjO6S5X!#\^=f2O7f0Q!~<~!~<[CQ31Q!|t%4Q!|i%3!|iL7!|i+Q!|I%!|7X8!|7+7!|7~025!|74!s8%!|,;!s-$o!s-&p!s-&q!s-&r!s-&s!s-&t!s-&u!s-&v!s-&wO!{I+!s-$!{C-!s-$z!s-&{O2!y2~!y2YD!#8H%!#8=2@!#8=z!wZ$!zD&4!zDL8!zDh9!zD+8!zD~026!zD46!zD~!zDS!#5V15Xp+01i!#5wcnO6S5Y!#5w>6!#5w~!#5wG!{b1F!{b:B!{b~27!{b&6!{bL:!{bh;!{b+:!{b~028!{b48!{b~!{bM!z3~!z3PG!z3:Cf?!z3}8!z3&7!z3L;!z3h<!z3+;!z3~029!z349!z3~!z3K!#6g2Yp+01m!#6gb22O6S5Z!#6g>:!#6g~!#6g>!{Q1I!{Q:EfA!{Q}:!{Q&9!{QL=!{Qh>!{Q+=!{Q~02;!{Q4;!{Q~!{QE!yz~!yzGJ!yz:FfBf>!yz{;!yz&:!yzL>!yzh?!yz+>!yz~02<!yz4<!yz~!yzC!#6E2Zp+021!#6Ec6O6S5[!#6E>>!#6E~!#6E5!{@1L!{@:HfDf@!{@{=!{@&<!{@L@!{@hA!{@+@!{@~02>!{@4>!{@~!{@=!yi~!yi>M!yi:IfEfA!yi&=!yis>!yi&=!yi>=!yi0A!yihB!yi+A!yi~02?!yi4?!yi~!yi;!#5{2[p+025!#5{c:O6S5\!#5{>B!#5{~!#5{+!{/1O!{/:KfGfC!{/&?!{/s@!{/&?!{/>?!{/0C!{/hD!{/+C!{/~02A!{/4A!{/~!{/5!yX~!yX5P!yX:LfHf!%@a%f@!&9h%!yXlA!yX&@!yX>@!yX0D!yXhE!yX+D!yX~02B!yX4B!yX~!yX3!#5Y2\p+029!#5Yc>O6S5]!#5Y>F!#5Y~!zv2R!zv:NfJfF!zv&Bf>!zvqC!zv&B!zv>B!zv0F!zvhG!zv+F!zv~02D!zv4D!zv~!zv,!yG~!yG+S!yG:OfKfG!yG&Cf?f;!yGoD!yG&C!yG>C!yG0G!yGhH!yG+G!yG~02E!yG4E!yG~!yG'!#572]p+02=!#57cBO6S5^!#57>J!#57v!ze1U!ze:QfMfI!ze&EfAf=!zeoF!ze&E!ze>E!ze0I!zehJ!ze+I!ze~02G!ze4G!ze~!#4~q!y61V!y6:RfNfJ!y6&F!#;@%!y6lG!y6&F!y6>F!y60J!y6hK!y6+J!y6~02H!y64H!y6~!#4m2^p+02!%mdc2FO6S5_!#4m>N!#4mm!zT1X!zT:TfPf!%]$%!#`>$f<!zTmI!zT&H!zT>H!zT0L!zThM!zT+L!zT~02J!zT4J!zTx!x}uY!x}:UfQfM!x}&I!#:e'!x}jJ!x}&I!x}>I!x}0M!x}hN!x}+M!x}~02K!x}4K!x}v!#4K2_p+02E!#4KcJO6S5`!#4K>R!#4Kd!zC1[!zC:WfSfO!zC&KfG!#Ik%!zCjL!zC&K!zC>K!zC0O!zChP!zC+O!zC~02M!zC4M!zCp!xll\!xl:XfTfP!xl&L!#:2,!xlhM!xl&L!xl>L!xl0P!xlhQ!xl+P!xl~02N!xl4N!xln!#4%2`p+02I!#4%cNO6S5a!#4%>V!#4%[!z21^!z2:ZfV!&Pw&!#]6$!#Hn%!z2hO!z2&N!z2>N!z20R!z2hS!z2+R!z2~02P!z24P!z2h!x[c_!x[:[fWfS!x[&O!#9W/!x[fP!x[&O!x[>O!x[0S!x[hT!x[+S!x[~02Q!x[4Q!x[f!#3_2ap+02M!#3_cRO6S5b!#3_>Z!#3_R!yy1a!yy:]fYfU!yy&QfM!#Gq,!yyfR!yy&Q!yy>Q!yy0U!yyhV!yy+U!yy~02S!yy4S!yy`!xJZb!xJ:^fZ!&_c&!#Zr$!#8|+!xJeS!xJ&R!xJ>R!xJ0V!xJhW!xJ+V!xJ~02T!xJ4T!xJ^!#3=2b!{}%!#3=bVO6S5c!#3=>^!#3=I!yh1d!yh:`f\fX!yh&TfP!#Ft-!yheU!yh&T!yh>T!yh0X!yhhY!yh+X!yh~02V!yh4V!yhX!x9Qe!x9:af]fY!x9&U!#8I0!x9X5!x9/V!x9&U!x9>U!x90Y!x9hZ!x9+Y!x9~02W!x94W!x9V!~s3c!vQ%!~scZO6S5d!~s?b!~sA!yW1g!yW:cf_f[!yW&WfS!#Ew-!yWX7!yW/X!yW&W!yW>W!yW0[!yWh\!yW+[!yW~02Y!yW4Y!yWP!x$Hh!x$:df`f!%S?%!#Wj$!#7n+!x$X8!'>I%!x$$Y!x$&X!x$>X!x$0\!x$h]!x$+\!x$~02Z!x$4Z!x$N!~Q3d!vQ%!~Qc^O6S5e!~Q?f!~Q8!yF1j!yF:ffb!&w;&!#V~$!#Dz+!yFX:f6!yF,[!yF&Z!yF>Z!yF0^!yFh_!yF+^!yF~02\!yF4\!yFH!wo?k!wo:gfcf_!wo&[!#7;0!woX;f7f3!wo'\!wo&[!wo>[!wo0_!woh`!wo+_!wo~02]!wo4]!woF!~/3e!s_$!~/dbO6S5f!~/?j!~//!y51m!y5:ifefa!y5&]fY!#C}-!y5X=f9f5!y5'^!y5&]!y5>]!y50a!y5hb!y5+a!y5~02_!y54_!y5@!w^6n!w^:jff!''c&!#Tb$!#6`+!w^X!#g6$2!w^%_!w^&^!w^>^!w^0b!w^hc!w^+b!w^~02`!w^4`!w^>!}e3f!yO$!}edfO6S5g!}e?n!}e%!x|-p!x|:lfhfd!x|&`f\!#C$-!x|X!#tB$4OOS5h!ud%!y#%`!y#>`!y#0d!y#h!%uU'2d!y#~02b!y#4b!y#8!wP,q!wP:mfife!wP&a!#600!wPX!#e-%!}N%b!wM&aQ38f1!wM9a!wM0e!wM-Tf1p!%Lz7!uo$GQ1X!sG$!%Lw%!wt,1!wtK!%TL'2e!wt~02cf1!wt2!s8%!%Lt$1!wy2!}t2g!tn$!}tdjO6S5i!}t?r!}t%!yD$s!yD:ofkfg!yD&cf_!#B_-!yDX!#rI%OOS5j!|D$!yG&cQ38f3!yG04hQ2z!te:pflfh!te&d!#3W0!teX!#`}%!{'%e!tb&dQ38f4!tb,Q2z!{+,e!{+0i!{+%S5k!{/&!tA$!{/?5!{/75!{/Kj!{/+i!{/~02gf5!{/2!s8%2E!z~,S5l!{'5i!tj$!{'dnO6S5m!{'>S5nf1O!'k/%i2}3ms!%TB$}!wq,d!wq0h!#3w/4!wnC4!wn74!wnKi!wn+h!wn~02ff4!wn2!s8%!#3w$4!#8r45kQ5l!w{:5!#CY:rfn!'Av&!#SE$!#C]+!}+X!#qo%OOS5o!yr$!}/&fQ38f6!~k-!#4V%1;fg!x:0k!x:08!x:C8!x:78!x:Km!x:+l!x:~02jf8!x:2j!+$8,8!x84T!#iR$!uo?9!uo79!uoKn!uo+m!uo~02kf9!uo2!s8%2ZO!#;q9m!tc$!#3lb32O6S5p!#3l=!{v:vfr!'G^&!#L]$!{x,!{vX!#\m%!#9|$k!{s&jQ38f:!{s25T!#h^$!xc62`Q1D!s%$!xT$=Q1^!+?Y,i!%s?$lO3S5qO4i2~1j!u`$~!yD,=!yD7=!yDJ32!yD'31!yD~02of=!yD2!s8%!|5%=!|3-!yK2p!tj$!yKd6O6S5r!yKUzfv!'Js&fn!yM1!yKX!#SZ%OOS5s!u|$!yN&nQ38f>!yN/!#;k$f0!y3,?Q1^Q5q!vx&!xk$@!xk7@!xkK5!xk+4!xk~032f@!xk1!s8&!xk%@!#5x0!uO%A!uO7A!uOK!%pN'3!%pN~033fA!uO2!s8%!uO%A!{:;r!th$!{:d:O6S5t!{:U~fz!'Ot&!#>c$!{<,!{:X!#[p%OOS5u!uz$!{:%32Q38fB!#5b1!xM%C!xM7D!xMK!%eF'3!%eF~036fD!xM2!s8%!xM%D!zt/!u8%E!u8K:!u8+9!u8~037fE!u82!s8%!u8%EO2S5v!z`7t!ti$!z`d>O6S5w!z`Tp+01Cf~!'TF&!#=P$!ze,!zcX!#Fx%OOS5x!u~$!zc&6Q38fF!#F<2!x<$G!x<K!%\}'3!%\}~03:fH!x<2!s8%!x<%H!#6B,!sX';fI!sX2!s8%!sX%IO2S5y!xl5wp+03!$y7c3BO6S5z!xlXG!xq&!xo&z!xq1!xoX!#Cq%OOS5{!v#$!xo&:Q38fJ!#4T2!v_'=fK!v_2>fL!v_+L!w7+!sD'?fM!sD+MO2S5!&#F25zp+03!$oEc3!'^'G!vx6K!v},!v{&~!v}1!v{X!#AI%OOS5}!u}$!v{&>Q38fN!v{3!vK'AfO!vK+PO2S5~g02E=fQ!|l$!|_$F!|i+EO1f9O5!}R&QQ!&qXE!sg4!&q^lhQ1;!#R;-3FO1O2Q1;!x<Y!']E$3!']Ec3K!y,ZPp!'L{&!'V8%!&mK$@f{fwfs!#b7$!y0X!#be%OOp+03!%1v%3CQ!+/=2i302b0pB0130g02F!y6$G!v2&!&dI,3UO4S60g02H4!u}6!+8W$!+8%61gO7O4g02IKS61Q1rQ60!+D^2!&h8$!tE&O2O3O3g02Ib!s6$!yY$fS!sJ&H!w|%2S62!#LP'7f3f2g02K@Q62Q27f0!'0inQ!'0dm!&NS$5O2S63!'0oG63!s^,!&RG/Q!&QK'64O2S65!'19M35O!&N-$5Q64O2!'1Ar27!t,%27Q3TO2O2eO4O:!+Gk'!&m{%3FfSQ6!&v[2!+u:/!xl'!xq'p!+u=$sO!+_Z-!sP'GfT!y9&I!y>$O!t%CG!z1,fT!t%,!~]YI!#3N$H!#3NcM!#3NYRp!'YU&!%0L%!#5{/IO!&iM%Bf}fyfufqfmfi!#3^We!#ue$!#3^$!%6o%3EQ38fU!#9e0!we1IfV!we&Kp+03J!weDJ!s'+I!+1%$!we%g02L\S66Q1X!#>h%JfXQ28Q29p+030f<f8Q4hg02N6S67g02NUS68Q2:O1Q!s6$O5S69Q4|Q28g02PJS6:f0!+T5$012Jg00RMS6;!+RX'Q28Q6:Q!sj&O1S6<O2S6=!'`s$6>!{Q$8Q28O2S6?O2S6@Q3pg02PjS6AQ6@!sp/g02QUS6B!|6$:O2S6CO2S6D!ss&EQ6?O2g02R2S6FQ6>Q6?Q!s<$g02RZS6G!&YA+1qf!&A@$G!s4%!&`9$S?S6HQ2Kf1f0O2O1i311ypB013!#l_$GS6IQ6=Q6Dg02S]S6J!&Z>+!s%,Y!t+/!s1:Y!sS&3a!tH%TC!tS+Tf!&fh$0O2O4!$&]%!&DN$JS6!vL&!',h%28O2Q6<Q6Cg02UJS6LQ67!tX,6:Q6:!tP:67!sj&!x/&2!uW'M!ws'Q6CQ6L!sI$!sz'68!si0:!s:$B!&UA%!sg'Ng02UoS6OQ2:Q2:!ty':O2O<O<OBQ1uQ1u!'/z&!x$$PO<Q6HQ6?O1O6g02V\S6Q!xT'Q1!'x~$K!s7,F!tG$CQ2:O3!#FI%KQ2:!'AU$!sD+!'+%$O2!s2$q!#:t^p-0!vt'!#:}1!&n\$!&nR$!#;0$O4S6RQ!'Sn+ZnS6S!#:C6g02W>S6T!sB7f4O6S6U!#:}@!&nW$5;!#:[C!w`$!&b5%i324__p!{6$32!uO-Ef2Q2KQ5>Q5>O2O2!&a]232f0!}@+f;O2!x&$Q27Q1uO3!#;I,c!#:},a!#;CFi33!'N3%1pB2133i343z!'O,$34i353H!s3&5O4g00P[S6VO4Q!#47&Q6<O3eg02WbS6WQ29O1S6Xg02Y4!,&/K6YO6O:!#Hu%!#5i%O4Q!#6%-KfYQ2;Q2>!#6%$=f9Q!#5?-1YQ36Q1NQ5HO1S6ZO2S6[Q6:g02ZGQ2=!&lI$6\O1S6]O2S6^!{c&_Q2KQ36Q6[O2S6`O2S6aQ3pQ6AQ6a!t-,6[!t1$Y!'9=$6bO2S6c!si&dQ6`O2Q6FQ6_Q6`Q!s7$Q!#5F<6IQ6^Q6cQ!#4o^6KQ6[Q6[!#3N&[O2Q6]Q6bQ!#45NMQ6\!sZ$JQ67!s%&!s`'g02Z^!se&6:Q1Yg02[>Q2=Q3Y!tD&!'ab$cQ1LQ4nOBO<OBS6e!#3i%!#3^'`O1O6!&dk}!~?9!&ykG!s+/GQ63O3S6f!#F2%!y[%gO3S6h!sJ&5LQ4DO!sL$i!&pX/!#G0AfQ4MQ6h!#31I!ue$!{?-1Yf0!#HH%j!td&kQ!zA%l!+n4$KQ6jQ6k!#3?+f0Q1uO1S6m!~y-!#GDYO4Q!~O$1J!#>L,;Q!|U%n!#46%!#;`$;O2O2Q3pO2e!~~';!yU$WQ2>!#?g$oO3e!~I+!~1&O4g02[ap+03LfZ!~O&0f>f:g02]?!+l=&!#9^$M!#BS$2!t[&3U!+lG,!t[$O2O2S6p!vj$8Q1r!tX'OQ4pQ2M!sU$!#Ah%!sE$1p!|8'p!sQ&!,,z'1O3S6q!s^$L!s9,Q6q!sh%!#p{&!|?%!tm%!sN&!+jc+1f0O4S6rO3S6s!u24!t9'Q6rO3!x9&s!u=+!#59-f2Q4p!'#i$S6t!#8O%S6u!#4n$f!sV%3p!|vMg02]_S6v!'o7'6wg02^@S6x!#=\%3d!'Gj$6yO1!s9&1[!~g%^YS6zQ3dg02_6S6{!sk,|O2Q3g!v?,S6}g02_SS6~!sK%Q3aQ43g02`:O2S70!'lZ&dO2eO3S71Q1JQ3hQ1KQ3g!s=$O2S72Q6Vg02``S73!t;+74eS75Q74f0!uq$of5!''>$i361apB0136Q3oQ41pB1136S76f6Q44O1Q3}f3!sZ&:!sZ%!sU,3z!sU'7f;!sU&wf6!sU&?!sU4s!sU'8f@!sU&!#@C-!#@F5!&~{D!#TW8!#@>95O6S79!#5_]5<Q65O3!#5&M5:!&}0/O7!&}4,!#77]G!&}N+4GO3!ta%!&~>+!uAJ3!uA2O7!&~4N!#B{3qQ1Jf3!}@/64O2!#6y%!}I%!#fS$!sG'!&~\%1O!'2N%!s=&3Q35O!s=&!&~L:!#Cs,fE!#35'ufEfFfDO5!#7u3bi372zhpB2137!#7i,a!s8-!#8;,37!tt,<Q4pf;f<!u2%!#7m%36!s7%ei382H!#DA$8i392H0!s2$!'m$$h!sx,!#YSC!#93,!#4\$28!#4\'!#8w'f2Q6tO3e!#7$1!,6z,f1O4S7:O3S7;!#78-Q7:O3Q7;O2O3ei3:3Hx!#PC$:p!#PI,!#O8$n200!'\B$012112k12k!}~&!#`e1g02b5!#X:4!#a\96O3g02cDO6O7Q2?fZO1p+02Hp,!+uA&+03N!s'%,2m!s5$M!+\d$pQ1!$,C$f3O;!,RE3!sY,!sT,O7Q1rQ61Q1rf0g00=F!#c[T3S7<g02dcp+03S!v;$!#;X$h!#;^+7<!t3&1!v;6f?S7=Q2AQ1kQ2AO1S7>g02f\S7?!sy$!,UQ&!{M-8!'h,?3S!'f4/!'h&73Sp+03R!#Z'%U!'h&6!']c0p+03WO!'aG%4jO!,U2&c!#lxJXO1Q1~f5!#lum!#goAYf6!#gl$!up1Xfe!sG&Z!,<_$!um1!#`>Sf8!#a+$!$q:c3^!#a+?S7@!#a/<!'\l+[!#a/1f8!#a+&Sp!+</&!#t4,f~fz!#a8W!#tb%!#a8$W!#a8%VQ38ff!#mp0;5Henv!#>u$;i3<4HinA!s4$<i3=3GH!sA%=i3>2H!#7[$!,?t$!'__/!s+$Vp+03Q!{`>T!{`2!'nk53T!|1&m!u#&!'xr54f!{a3XO!'j&/4Z!#Z3%!{l&d!{lK!%2H$!+65+5O2!{w~!{w2Z!tF,6O2!|&7Yff!sR&[!sR,7O!~|5p,4FREEQ7>Q!#4U$\O1f8Q6z!ua$OO2S7AO4g02h4S7BQ!,/OC2wg02iNS7Cg02jiS7DO1p,9c!'<{&Q7DO1Q!#5~$7>Q1_Q2AQ2!,^[%Q1qf8Q7AO4!t[,O3O3!}-G!u],8O2O6Q1s!v[4!tD+!t'2w!s@3]O1O3S7E!}f%!,D,3!s%<FQ1;f!}h&!'tO&!&81%!sq&!s+I12l!sD;!#4J'!tY%3p!sO;S7FO@g02lAS7G!#4rQ!vj,9O2S7H!#5n$[Q!,5@F2w!#5,2!#4v$!#4JV!{4'[fh!$:G%!xC6E!x18^O!+:a'Q7FOO!#7zc`O6S7I!#r'Wep!'8;&]!#7z1Q7HO1O2S7Jp+01Up!'O;&Mp!'m@&Ep+01A!+YKYxftfpfl!#8%$!%0\%3XQ38fh!#8%+f0!u&I!tr~pfl!tp$!tm$fh!xe+!xc$f1Q3a!$+U'!|e'9!vV%K!#j}%;Q7JQ7KO3e!'iq0K!yN%4pf0!#443O!$ri&k!'S8i!'S;%Q5?!'Rp0eO2!s7'BQ5CO3O3Q!'Ra:!#l+$!'[h,4O2f2!#l9+f1Q58O4!#S2B!'Q<p!'[q%5O2S7L!'QGi!#R:$wQ5<!#QO$7L!s}g!'R;$!sr6!udK!uj,wO3!'T,-!'RF$!#S:Ni3?4__x4pB013?Q!y>/!'RO/4O2!#Rm&Q4!x_%!$'X&Yf6!#SW$4Q4pQ4pf5Q4qO2!#>4$!'Rg7!s+%!#SG6?!'Rs/Q5N!#=/6!'S#=f!'S,%!+?E$!$,3`4oQ4sO6S7Mg02mTS7Np+03=OZ!#7M/!#9d~!#9d=^fk!#9d<!#9\0`!#?%;a!#9v/f!,[e$R!%BJ9!s/~!s/=AQ1A!s/$BQ1!,_}$!%,y0C!$Qm9Af@f?!$:;%!,c>+9f8f!w<Xf!,V{%OOf2g02o0Q5QO1S7Of!'IV2S7PO3S7QQ1JQ2@f1O1!$2T/fDf0!wL243!#CO$R!#J621J!$,v141fDf~f0Q1o!#VM%Jg030?S7SQ1X!xu5RO3f~f0O4Q3pO!$Y-'!~V$:O2i3@3fc'!~W$@O2i3A2F!s4%AO!%CL1!s-&!&hBe!s-$!'?:5!s-$!'GEX3bO6f3Q3!'F;~!'F;S!zvCEQ!y>%T!y>;F!y>55!y>%U!y>E3fF!#@|$!yA/Q!y<:UO3!sS&!y?:p!y8&p!y2~!y2?!x4~!x4B!x=L!'<t<!#45{Q!#4'5O3S7V!yh;G!yh56!yh%W!yhE4fGp+01B!yhHW!yh%B!yh~!yh_!#3lXfO6f7Q3!'D0~!'D0J!zLCH!zL:D!zL~!zL:X!zL;I!zL58!zL%Y!zLE6fIp+01D!zLHY!zL%D!zL~!zLY!yW~!yWb!';;>!yW~!yW7Z!yW;J!yW59!yW%[!yWE7fJp+01E!yWH[!yW%E!yW~!yWW!#4uXjO6f;Q3!'B>~!'B>A!z;CK!z;:GfC!z;~!z;8\!z;;L!z;5;!z;%]!z;E9fLp+01G!z;H]!z;%G!z;~!z;Q!yF~!yFY!'9ZF!yF~!yF/^!yF;M!yF5<!yF%_!yFE:fMp+01H!yFH_!yF%H!yF~!yFO!#4SXnO6f?Q3!'@L~!'@L8!z&CN!z&:JfFfB!z&~!z&6`!z&;O!z&5>!z&%a!z&E<fOp+01J!z&Ha!z&%J!z&~!z&I!y5~!y5P!'7yH!y5~!y5,b!y5;P!y55?!y5%c!y5E=fPp+0!,#h$!y5Dc!y5%K!y5~!y5G!#41W42O6fCQ3!'>Z~!'>Z/!yqCQ!yq:MfIfE!yq&A!yq~!yq-d!yq;R!yq5A!yq%e!yqE?fRp+01M!yqHe!yq%M!yq~!yqA!x|~!x|G!'6@J!x|~!x|'f!x|;S!x|5B!x|%g!x|E@fSp+01N!x|Hg!x|%N!x|~!x|?!#3gX6O6fGQ3!'<h~!y`GT!y`:PfLf!%'d&!%d1$!y`~!y`%h!y`;U!y`5D!y`%i!y`EBfUp+01P!y`Hi!y`%P!y`~!y`9!xk~!xk>!'4_L!xk~!xk%j!xk;V!xk5E!xk%k!xkECfVp+01Q!xkHk!xk%Q!xk~!xk7!#3EX:O6fKQ3!':vy!yOCW!yO:SfOfK!yO&!&eS&!yO~O3S7l!yO;X!yO5G!yO%m!yOEEfXp+01S!yOHm!yO%S!yO~!yO1!xZ~!xZ5!'2~N!xZ~O3S7n!xZ;Y!xZ5H!xZ%o!xZEFfYp+01T!xZHo!xZ%T!xZ~!xZ/!~{Y>O6fOQ3!'9+p!y>CZ!y>:VfR!-L1&!&e$,!y>~S7p!y>;[!y>5J!y>%q!y>EHf[p+01V!y>Hq!y>%V!y>~!y>%!xI~!xI+!'1EP!xI~S7r!xI;\!xI5K!xI%s!xIEIf\p+01W!xIHs!xI%W!xI~0!'7t4!~YJBO6fSQ3!'7:g!y,C]!y,:YfUf!,us%!&ux/!y,~t!y,;^!y,5M!y,%u!y,EKf^p+0!,:>$!y,Du!y,%Y!y,|!x8~!'/dR!x8~v!x8;_!x85N!x8%w!x8ELf_p+01Z!x8Hw!x8%Z!x8z!~7YFO6fWQ3!'5H^!xtC`!xt:\fXfT!xt&!&tr/!xt}x!xt;a!xt5P!xt%y!xtENfap+01\!xtHy!xt%\!xtt!x#u!'-'T!x#|z!x#;b!x#5Q!x#%{!x#EOfbp+01]!x#H{!x#%]!x#r!}mYJO6f[Q3!'3VU!xcCc!xc:_f[fW!xc&!&sl/!xc}|!xc;d!xc5S!xc%}!xcEQfdp!,Ui$!xcF}!xc%_!xcl!wnl!'+J~!'+J-!wnF~!wn;e!wn5T!wn$80!wnERfep!,^A$!wnE80!wn%`!wnj!}KYNO6f_Q3!'1dL!xRCf!xR:bf^!-n5&!&rf0f:!xRz81!xR;g!xR5V!xR%2!xRETfgp!,'I$!xRF2!xR%b!xRd!w]c!'&i~!'&i0!w]D3!w];h!w]5W!w]%4!w]EUfhp+01c!w]H4!w]%c!w]b!}%YRO6fcQ3!'/rC!xACi!xA:efaf!$wk%!&q`0f=!xAX9!xAE5!xA;j!xA5Y!xA%6!xAEWfjp+01e!xAH6!xA%e!xA\!wLZ!'%0~!'%02!wLB7!wL;k!wL5Z!wL%8!wLEXfkp+01f!wLH8!wL%f!wLZ!|_YVO6fgQ3!'-$:!x0Cl!x0:hfdf`!x0&!&pZ/f@!x0X<f8!x0C9!x0;m!x05\!x0%:!x0EZfmp+01h!x0H:!x0%h!x0T!w;Q!'#O~!'#O4!w;@;!w;;n!w;5!%88$8<!w;E[fnp+01i!w;H<!w;%i!w;R!|=YZO6fkQ3!'+61!wwCo!ww:kfgfc!ww&!&nx/!/?UY!'bC$!ww@=!ww;p!ww5_!ww%>!wwE]fpp+01k!wwH>!ww%k!wwL!w&HpQ31Q5h!up=?!up;q!up5!/r'$8@!upE^fqp+01l!upH@!up%l!upJ!zaY^O6foQ3!'%2'!vT@r!zX:nfj!/0o&!&je0!0%$$!zXT!']V%!zX?A!wf;s!wf5b!wf%B!wfE`fsp+01n!wfHB!wf%n!wfD!vq?s!zG$jf3!u_;C!u_;t!u_5c!u_%D!u_Eaftp+01o!u_HD!u_%o!u_B!z?YbO6fsQ3!&}U'!vC7u!z6:qfmfi!z6&e!'++0!z6X!#c/%OOf5!wU;E!wU;v!wU5e!wU%F!wUEcfvp+021!wUHF!wU$21!wU<!v`6v!y}$of6Q7Of2!uN6G!uN&2!uN3w!uN5f!uN%H!uNEdfwp+022!uNHH!uN%2!uN:!yuYfO6fwQ30fv!yu%!v2-x!yl:tfpfl!yl&h!'&m0!ylX!#_H%OOf8Q7Of!,Gb4S8I!wD&4!wD3y!wD5h!wD%J!wDEffyp+024!wDHJ!wD%4!wD4!vO,y!vO:ufqfm!vO&i!}?1!vOX!#SI%OOf9Q7Of5Q!'6;2S8K!vO&5!vO3zf1!vO3i!vO%L!vOEgfzp+025f1!vOFL!vO%5f1!vO0!zeYjO6f{Q30fz!ze%!w6${!w6:wfsfo!w6&k!'Ov$!#D=&!w6X!#\v%OOf;Q7Of7Q!'4&2S8M!'4,?xftf!%Ce%!'@h$!|B,!t_X!#Ob%OOf<Q7Of8Q!'4#0S8N!'4&%2@f9!xp3~f5!xp3m!xp%O!xpEkf~p+029f5!xpFO!xp%9f5!xp-S8P!xs[nO6S8Qp!/4}$0!'1~+pB012!%B;&8!uf3}f4!uf3l!uf%!%B;Ejf}p+028f4!ufFR!uf%8f4!{X1!wO,8P!up2!uE,Q31Q5sf>Q7Of:Q!'/70S8S!{]$2@f;!uU2p+01Bf8!uX250!uX%T!uXEnp!/+U%2<f8!u[FT!u[%<f8!u[-!ta4Cf9!ta31!ta%!%@8Eop!-]I%2=f9!taF!%@;$2=f9!ta+!ywX52!,e&$D!wU'ufBQ7Of>Q!'&q0S8VO!&O~21Ef;!uh33O1O3!ueD52p!-Wt%2@f<!ueE!t324O1O3!uw%@f<!uw,!t653p!%q%%2Af=!t6T5!t6,Af=!t6&!w,Y6!w,%H!w,'xfFQ7OfBQ!'$P0S8W!w,%!u=15p!%`L%2Cf?!u=T8!u=,Df@!u='!sdK9!sd,EfA!sd$!uyY:!uy%L!uy'{fJQ7OfFQ!&{70S8X!~W$!tkH;!tk,GfC!tk%!&h5$5QQ1!&g~X5>!tw%P!tw'}fNf0fJQ!&uJ0S8YO7i3B1bpB013Bg031QS8Z!te$p!%xB%2IfE!u&3=!~s%[!~35!%6_$2:p!#98$!-^q$\f9O<Q1!&{t,!'4[/!sW$O!'4^$!'-c-!/yN&^O4S8\Q1JQ5v!sl$qQ1CQ1`O1!sw%p+0!&Vo%4Q2KQ1uf2O2S8]!&1h'6:Q6Wf2O1O1O2Q3UO2S8^!t[&Jf4f3!0GN,000S8_!'E@%3C2c!&8g$C!s+$6Q2?p!+k,&?fFO!/#x%!#E'/!s}$F!uZ6;!uZ&S8`!u]/F!u]/a!s>$D!s>$O2S8b!ug;L!ug&8]Q!uB+K!uB7c!%`3+!u<2J!u<%G!u<1!z/Y?!z/%Q!z/&!#B+4p!&m~'p!/Ht+p!&n%2!/_|Y!#DW%OOfOQ5QfKQ38fG!{N/d!#EV$!vD$H!wa6=!z=6I!w^/e!z=$y!wT;O!wT6N!wT7f!wT<M!wT%J!wT2!t]+J!t]/g!y=,JO2S8h!tg;P!tg6O!tg7i!tg<N!tg%K!tg/!y;YC!y;%U!y;@!&t@3p!/FY&!&tCmfSQ5QfOQ38fK!y>/!#iH$!w7%L!w7/!'UH$|!w,;S!w,6R!w,7l!w,<Q!w,%N!w,0!xT+NO2S8m!tM;T!tM6S!tM7n!tM<R!tM%O!tM,!xRY!/Y7%Y!xR@T!xW,!xR,H!xW7!xUX!#PJ%OOfWQ5QfSQ38fO!xU/o!xU$5~!vn;W!vn6V!vn7p!vn<U!vn%R!vn-!t;:X!&Pm%8q!t>0W!t>7r!t><V!t>%S!t>'!x+YK!x+%]!x+@X!x1,!x+,L!x1:!x/X!#UU%OOf[Q5QfWQ!&~u0S8s!#7v$!vl6Z!x%6Y!vi7t!vi<Y!vi%V!vi'g0331S8up+05Np+01`fVf^fZp!-S?&Wp!&;'>!'03/+02K!&7--p+01kO2O1S8vf=fJp+04Fp,!&Di+5!vw$`!&EI&2!'BK%!&EI%1np+04B!#H3&!sR&!sM0oQ1sQ1kQ2dO1fF!&$<1f0Q1[!#bi%k!-oM~!-oM=Q4x!&Qj1!&_?B2KQ4y!&p?$112[Q!-nNg!%xq&8w!t1$e!vR+0!'$/$!&H#'GS8xO<O;p,8rd_!#LS/!wF0!wA'tfFp+053O:!'o%$!&=DE5NO1Q8v!/7Si8yp+01e!xM~!xMAG!xMTf0!xL-!&d-fS8zQ4hQ67!0ozQ!s%~!s%r2=O1!s$~!s$VS8{Q6!0bB$YQ1u!&{m'Q3U!#3x%JS8|Q6A!sI/Q8{O1S8}O2S8~!s<'4O2S9!&jC%36Q!s1$!&qQ?8~Q36!&qQb!&oh&Q8}Q35!&qIQ8{Q35!&pp&5O2O<OBQ90Q90!s;&90O2S91O<!}M~!}M@!&o7$!&pF+5O3S92!#7&N6j!&o=$!wf%3!}gp!#Ty$8~!yC$eS94Q6WQ8yO1g034QS95!#6B~!#6B4O6O5f1!'1^'21!#6K~!#6KD6f!#6KOQ6j!wcp!#Y\$Q28!wa$6!#6X%!'4T+!~/&28!~R7!~O,36!'4G%6ZO1S97O1S98O2S99Q!~L'!sL&BQ1L!&v4$9:O2S9;!~bF99Q9;!~bc36!s%$!}}%6O2Q98Q9:!~jR97!sZ&!'2#?6NQ6OQ6ZQ6Z!&~N&Z!'1g'!#3@$91O<Q!'1M$6ZO!'1M0!v<%<Q!&U}$9:Q6Z!'1P,6Z!'%'$9=!sG,!'1S'9:Q!'1Sc!'1V<!'1A+!&AW:!&n%:!&pM9U!&o;DuQ6g!&}?,!'FoU6gQ!/PU/79!&p+/!&DYE6fQ5:!&DY$!#6U'!&BlL32i3D4__p!$3L$D!w%1EQ1Jf!'6f%f1!xY-9=!-nM+!'#\$1!&nn$2O2!s4%!'GX$!#Lj+!'3g0!s+$D!#}A$1qf;!&\i$9<f;Q1uf<!&nz/!'3lSpB2133!s+$!'3S'!z[$=!#84$Q6XQ6YO6S9>!#6l$!'2I%20!#6l~!#6lEh!#6lQk!#6lw;O2eS9?!#6>%6^!#5{'6c!#5eE!'3t%e!#3Q-!#?`~!#?`>i!{{0!#?RHlQ!#?Hw6n!z:&2!'/:'o!#:M%eS9@O5!'Wv$oO1fNOOi3E3Hp!}W%Ei3F6Hcells!s6$F!&tM,00!&tM%00!&^`'hi3G3MI6!sS$G!sSEH4STK!sT%H!sT+1!sT;I3FR!sS%I!sS'1!sS62136Q7Og035dQ4}!'Vf~!'Vfc!'V-+?!/%793Q19!#KD;9AO2S9B!y{&S9C!tHA9B!/aAS!t0%DQ1KQ9A!-v`%f!/aLp!0AO%4}!/iZ&!wx'cQ9AQ1OO2Q9DQ3o!sV&3f!s='S9EO2S9F!#^2-!xVH6v!t$+!'2b'1O!'2b$9GO!'2b&9AQ1YQ6zQ1OQ6{!tD,HO2Q9E!'2X+Q6~!sC%Q70Q3le!'j3$9F!vS$E!/vj&6VQ73!sk,IeQ9IQ6wQ6}Q71Q72Q!'2?08!'14/76f9!'2-3=!sI17f>!'1z3B!sI18fC!'1n8!s%/!/3&$378S9J!&^a$g037d!s-%8M!sJ$!0rN%!/2n'gO2O3Q5CO3Q!s['!sA'i!sL,h!sL%?Q5DQ5!+An%!&_VB!}#%f2!s<84!&_v%7O2O4f7!&_x+!&_z$!sX-!s^13!s^&6!s^3f7!&`v/5O2!s|1!&`sD!s=9g038nS9K!#34U!'Pd$dO2S9LQ4u!#C6+O6!#C1I!/>m'@O1O2S9M!sm$t!x?%9RS9NQ1qQ9L!sP-?Q5FO1!+?:%!/?;+!sg&O!&_g,!&aPC!'8/O9O6!#@<DEQ4K!#4q+!tNC!s=9!wQXK!wFX9B!w6+Q!w1%4K!vr,5!,w+&4G!vtO!uL:C!&f~`!#:8$!v{'!sr,NO8!tbF!#Kx?!/<@$!y`+5!y`%P!t94!t&V9O!w^0!sraP!&hE+9MQ5:!&jxh!/=6%:!sr4!{RC!z-/8!s$1!'>#Q?i3J4__x5!s4$Ji3K4__x!#B-$Ki3L4__x7!s4$L!s+$2!#8p;6yg00P>S9Q!#;F%!#M_$4!#;t%3df7!&jM$!#;g'1Jf8!/:@%!#;S$9GQ!sd1!#<[-f8!'?4$!se+!#>=,f5O!&k&/Q!/?W$6O!#P8&9!#O5$2Kf8Q4pf9!'&?%!&l#$8!sM+8!sM$!sp/!s+J!&l47!s+$J!s+$K!s+$L!#Py$f0Q9FQ6|Q9HQ3g!&l7+!&l`0Q9Ef<f>f?fF!&lR'4HspE!/@Z1@!#BU3bp!'AEM!w,%E!uo$ei3M2H!#QX$Mi3N2H!#Qj$Ni3O2H2!s2$O!s+$8p!'ADW!s\$!'1G&3fQ4!'-7$!tK%O3S9RO6!#}UX=O6S9!#z#$!#}X?Jp!/vH&!&:H&!'pe,fefa!#}LW!$X,%OOfMQ7OfIQ38f!0[O,S9TO7ei3P2_H!|T$Pi3Q3Hk!|u%Q!#M$DR4Hfr!sT%R!sTES5Henv!sU%S!#M&>!sU%T4Hfc!sT%T!#N,Bf|f0O!/2]$h!t$EU2m!s~%U!s~712G!sR-V3!tS'V!sSEW2F!sR%W!sREX2!v%&X!sREY2v!#5_$Y!sREZ2v!&x~$Z!sRE[2v3!sR$[!sRE\2c!#6o$\!sRE]2!vR&]!sRE^2c!uR%^!sRE_2c!uR%_!sRE`2c!uR%`!sREa2c!#K<$a!sREb2c!'m?$b!sREc2c!s2$3c!sREd2v!tR%d!sREe2v!tR%e!sREf2v!tR%f!sR=i3g5Hpost!sO$g!sa$Qi3h3s6!&s{$hi3i1u!s1$iO:i3j2FCpB213j!s:$;!s+$<!s+$=!s+$>!sj$!/yx0B012Vi3k2po!sJ$k!0=W7p!'Jk$!'BZ-!0-O63Rp+03Q!'?I%T!/{fA!'Bb2VO!'KE&lO!'BW&b!'BWJWO1Q4]!'BH~!'BH-X!uQ0!'BF4Wfd!'Kk&!u{?p,5FREE0!$OV$3ZO1O1Q!'B,HQ7CQ!'A{9!sr'!#;UF!tl/6S9U!'%S7!tk+!'%H$!s5$[O1!'?=%!'A=W!#pv%V!'A8m7FO@Q!'@b09U!wI%!',I~!',I>Yff!$F\%!vt;[!vt1\!vt'!'@'$!'OxV4]O2S9!$;r@!#@FW!'OwG!'>t8!tz5!to~!tm$!tj$ff!wO+!wM$f!'>q&9V!#I<%;Q9WQ9VO3eQ7MQ!'3u$;!'3u~!'3uL\fi!yRB^!yR1_!yR-!'3_~!'3_t!'1rA?p+04!sA$!$gSA3ofDf|!$zOF!sz+O3f|f!%<|P!s-&!&M%e!s-$!'1YR7I!'11~!'11q!'0|A!wL$3!xHF41fF!'7-1!xH@3!xH$~!xH~!xHa!wr~!wrB!w{G!'/7@!w#$4!w{G2!'/%$@!w~M4O1!%8=$@!x%~!x%_!#VoW3d!'/0~!'/0j!',PA!wf$6!xeG4!',B$B!xeM6!xe'!'4o~!'4oX!wp~!wp]!''i@!vq$7!wpG5!''[$C!wpM7!wp'C!wp~!wpW!}OYh!''b~!''ba!'&&A!wU$9!xTG7!'%t$E!xTM9!xT'!'18~!'18P!w_~!w_T!'$C@!v`$:!w_G8!'$5$F!w_M:!w_'F!w_~!w_O!},Yl!'$<~!'$<X!&~\A!wD$<!xCG:!&~N$H!xCM<!xC'!',Y~!',YH!wN~!wNK!&|u@!vO$=!wNG;!&|g$I!wNM=!wN'I!wN~!wNG!%CGX0!&|n~!&|nO!&{6A!w3$?!x2G=!&{$$K!x2M?!x2'!'%z~!'%z@!w=~!w=B!&yO@!v>$@!w=G>!&yA$L!w=M@!w='L!w=~!w=?!|AY4!&yH~!&yHF!&whA!vz$B!wyG@!&wZ$N!wyMB!wy'!&~C~!&~C8!w+~!w+9!&v%@!v,$C!w+GA!&us$O!w+MC!w+'O!w+~!w+7!{wY8!&uz~!&uz=!&tBA!vi$E!whGC!&t4$Q!whME!wh'!&zd~!&zd0!vs~!vs0!&r[@!ut$F!vsGD!&rM$R!vsMF!vs'R!vs~!vs/!{UY<!&rT~!&rT4!&ptA!vX$H!wWGF!&pf$T!wWMH!wW'!&w,~!&w,$!vb~1JQ!&o5A!uc$I!vbGG!&o#$U!vbMI!vb'U!vb~0!&o-[@!&o-~!&o-'!&mNA!vG$K!wFGI!&m@$W!wFMK!wF'!&sN|!vQy!&kg@!uR$L!vQGJ!&kY$X!vQML!vQ'X!vQz!ziYD!&k`~!&j$A!v6$N!w5GL!&ir$Z!w5MN!w5'!&oot!v@p!&hA@!uA$O!v@GM!&h3$[!v@MO!v@'[!v@r!zGYH!&h:u!&fZA!u}$Q!v|GO!&fL$]!v|MQ!v|'!&l8l!v/g!&ds@!u0$R!v/GP!&de$^!v/MR!v/'^!v/j!y}YL!&dll!&c4A!ul$T!vkGR!&b~$`!vkMT!vk'!&hYd!uv^!&aM@!tw$U!uvGS!&a?$a!uvMU!uv'a!uvb!y[YP!&aFc!&_fA!u[$W!vZGU!&_X$c!vZMW!vZ'!&dz\!ueU7!ue;k!ue+X!ueGV!&]q$d!ueMX!ue'd!ueZ!y9YT!&]xZ!&\@A!uJ$Z!vIGX!&\2$f!vIMZ!vI'!&aCT!uTL!&ZY@!tU$[!uTGY!&ZK$g!uTM[!uT'g!uTR!xoYX!&ZRQ!&XrA!u9$]!v8G[!&Xd$i!v8M]!v8'!&]dL!uCC!&XE@!tD$^!uCG\!&X7$j!uCM^!uC'j!uCJ!xMY\!&X>H!&V^A!u$$`!v#G^!&VP$l!v#M`!v#'!&[?D!u2:!&V1@!t3$a!u2G_!&U{$m!u2Ma!u2'm!u2B!x'Y`!&V&?!&TJA!to$c!unGafvp!&XkJ!s}+!un%!&Xr<!ty1!&Su@!sz$d!tyGb!&Sg$0!tyMd!ty&20!ty:!waYd!&Sn6!&R6A!t^$f!u]Gd!&R$$2!u]Mf!u]'!&VM4!th$!&PO@!si$g!thGe!&PA$3!&PAF!s}+!th%3!&PHgh!&PH0!&Nh'!&M:D!t\$k!u[Gi!&M+$7!&M+F!s}+!u[%7!&M309X!u^[lO6S9Yp!&M3V!t`$j!u_Gh!&L}$6!&L}F!s}+!u_%6!&M+<9X!ui2!u>,Q!&LhE!t6$n!u5Glp!&LZ&:!&LZF!t$+!u8%:!&LaE!sX$o!tZGmp!&LS&;!&LSF!t$+!tZ%;!&LZc0!&LZ,!&L>;?p!&Nw$!uED50p!&L3&>!&L3G!t$$2!uE'>!&L$@!2-L'2?!&L$G!t'$3!t''?!&Kua4!&Ku,!&KY83p!&KY&A!&KYG!tn$!$VP&2B!&KNF!sY$!$R9&2C!&KC_8!&KC,!&K#@!tD$!$N%&2E!&Jtk<!&Jt,8Y!,3Z$3BQ!&JO$9p!&JO&GfE!tR&;O1!tl:;!tl'8p!#6M$!&JH$Z!&JHD8O!&C1-!&J6B!%YD$4Q!&II&p!&2M4G!&ICW9!tU1a!s+$!&H|;J!tU'!&H\<H!&H\F!%8k$Q!wG$!&FR3!&Ju&!&F'BM!t['!&Ec<K!&Ec;!&EQ$!&EG<N!t''!&E#<L!&E#kA!&E#,!&CB%!&C0BQ!tn'!&Bh<O!&Bh9!&B^<R!s{'!&B><P!&B>iE!&B>,!&@VCU!tf'!&@6<S!&@6KV!ss'!&?k<T!&?kgI!&?k,!&>$48qQ!&=R=W!&=R1Q!&=M$!&7?$!&=M_IQ4]!&=8&Dp,!&=8,Jp!&=8/X!&=80lp+04@!#9j&!sR&!sM0o!&=808wQ!&9W;!se0!s`'!&9W%1!&9WNL!%4DmS9!vr$eQ!&6c'8{Q8|Q!&'{$9ZO1Q!&'vF!tao!&'v11oQ96Q!%tE11nQ9?Q!%m:+m!%m:$pB013E!s+$!%m%C!sL$G!sLH!%lrC!sL$!%lkFQ!%J~\;!|h%OQ30Q9TO7e!tC$P!s+$Q!u=HR!sLHS!ucH!%Hvo!sx$!%HpC!sL$V!sLHW!sLHX!sLHY!sLHZ!sLH[!sLH\!sLH]!sLH^!sLH_!sLH`!sLHa!sLHb!sLHc!sLHd!sLHe!sLHf!sLA!%GX&!s2$!sX%iO:!%GFX!2M?73=p+03;p+039p!,Ry&df;f:f6O8i3l3Kin!t>$li3m5Hfr0!,s&$mi3n3PM!s3%ni3o3ZZ!s3%oi3p3ZS!s3%pi3q4Hfr!%Js$q!u&%!uj+!~v62136!s+$<!#<L$J!1ti$3=i3r3MI!sn%ri3s3WM!s3%s!su?012hi3t3MU!sS%t!sSC!vh%!sL'1!sy<u4STK!sz%u!x27!sT1v3FR!sS%vi3w2j!s2%w!y9C!t#Ex3H!2;v$3x!sSCft!#5xP2C!tmCi3y2u!%T=$y!sREz2u!%T=$z!sRE{2u!%T=${!sRE|2u!%T=$|!sRE}2b!#Q@$}!sRE~2b!uR%~!sRD402b!uR$40!sRE12b!uR$41!sRE22b!uR$42!sRE32b2!sR$3!sRE42b!zA$44!sRC!ux$!uLF52u!tL%5!sRE62u!tL%6!sRE72u!s2$47!sR=i483Hat!sM$8!s_$}O:i492MIpB2149i4:3STK!s3$:p!%fA'!s2%!s+%3>!s>$i!s+$fi4;4HA6!wB%;i4<3HA!tU%<!tU+!#4k9i4=3Ezn!sS$=i4>3Hfd!s3$>!s`?!uc%?5Hwan!u?%?!sUE@4Ea!2Y'$4@!v<7!sT1A4Ehow!sT$A!sT?!u;%B3Lc!sS%Bi4C5Lcsep!s5$!~t+!%d4;4D6Labove!sV$D!sVEE5Lmono!sU$E!sUEF6Ltrans!sV$F!sVEG5Lrefl!sU$G!sUEH4Lloc!sT$H!sTEI4Lpo!v8%I!sTEJ5Lpus!|c$4J!sUEK4Low!xO%K!sTEL5Lperm!sU$L!sUEM4L!xB'M!sTEN4Lstk!sT$N!sTEO3Lmi!sS$O!sS=i4P1L!}8$Pi4Q3Hf!w;%Qi4R2PM!s2$Ri4S2ZZ!s2$Si4T2ZS!s2$!#@g$Si4U3Hr!|m%Ui4V3Hfr!s3$!2hI$Ti4W2FR!s8$W!s8$!#AA$!2x:-~!s+$!z:$2!-D2$q!s+$!3~T$!yz$2!2^G$u!s+$!4JV$!|$$2x!s+$y!s+$!2[A${!s+$|i4X2!uD&Xi4Y1F!s1$Y!sC$!-[c$!#<v$!/;o$go").
Qed.

(* ------------------------------------------------------------------------- *)
(* size = 0, both buffers allocated                                          *)
(* ------------------------------------------------------------------------- *)

(** inflateInit2 failed: the handle gets size 0 back, its buffers freed. *)
Lemma pl_ok_g0 : forall i o inb outb, gz_ok (set_size 0 (pl_gb g i o inb outb)).
Proof. intros i o inb outb. exact (pl_gen_ok_g0 g i o inb outb pl_gok Hsz0). Qed.

Lemma pl_er_g0 : forall i o inb outb, Forall (fun c => 0 <= c < 256) outb ->
  gz_er (Some (set_size 0 (pl_gb g i o inb outb))).
Proof. intros i o inb outb Hob. exact (pl_gen_er_g0 g i o inb outb Hob Her Hmode Hsz0 Hhave). Qed.

Lemma pl_rel_g0 : forall i o inb outb m pin pout j',
  rw_cells psegs m A (hd 0 pin pout) ->
  rw_cells psegs m (A + GZ_OFF_STRM) (zs_head 0 0 ti no ao to p1 p2) ->
  rw_cells psegs m (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 j'] -> pl_pm m ->
  gz_rel psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m A (set_size 0 (pl_gb g i o inb outb)).
Proof.
  intros i o inb outb m pin pout j' GH ZS ZZ [Hp Hm].
  destruct pl_er_parts as (_ & _ & _ & _ & Ezn).
  exact (pl_gen_rel_g0 g i o inb outb m A nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
           pin pout j' Hsz0 Ezn Hfields Hdisj Hrng Hp Hm GH ZS ZZ).
Qed.

Ltac pl_cells Hc H :=
  apply Hc; [exact H| try unfold GZ_OFF_STRM; try unfold ZSTREAM_PUB; lia|
             first [rewrite gz_head_size| rewrite zs_head_size| cbn [cells_size csize]];
             try unfold GZ_OFF_STRM; try unfold ZSTREAM_PUB; try unfold GZ_STATE_SIZE; lia].

(** The inflateInit2-failure arm: free(out), free(in), size = 0, gz_error, -1. *)
Lemma pl_init_fail : forall (pi po : ptr) (inb outb : list Z) (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (j j' : list byte),
  rw_cells psegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  env c s m (pl_O2 (Some pi) (Some po)) (wz (bv_unsigned sp + -32)) tp lo ->
  frame c sE s mE m sp [] -> rd_eof s (g_fd g) ->
  rw_cells psegs m A (hd (g_want g) (addr pi) (addr po)) ->
  rw_cells psegs m (A + GZ_OFF_STRM) (zs_head 0 0 ti no ao to p1 p2) ->
  rw_cells psegs m (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 j'] ->
  pl_pm m -> Forall (fun c => 0 <= c < 256) outb -> frm0 fc ->
  implM psegs (gfree gops (Some po)) s (fun _ s6 ms6 =>
      implM psegs (gfree gops (Some pi)) s6 (fun _ s7 ms7 =>
        implM psegs (gz_error gops (set_size 0 (pl_gb g pi po inb outb)) Z_MEM_ERROR (Some msg_out_of_memory)) s7
          (fun g' s' ms' => evt psegs (Q (g', -1) s') ms') ms7) ms6)
    (MS (mkR (wz PC_GLK_INIT) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136))
             (wz (-4)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_INIT) fc None m (seg_rom psegs)).
Proof.
  intros pi po inb outb s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 j j' FR Henv Hfr Hrd GH ZS ZZ PM Hob Hfc.
  laws. destruct pl_er_parts as (Ehow & Eain & Hwant & Hfd & Ezn). destruct pl_hA as [HA0 HA63].
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite pl_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  (* free(out) *)
  eapply implM_evt.
  { eapply glk_init_fail_to_free_out with (A := A) (lo := lo) (r := -4) (pin := addr pi) (pout := addr po) (j := j)
      (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g)) (mode := g_mode g) (fd := g_fd g)
      (path := addr (fst (g_path g))) (want := g_want g) (direct := g_direct g) (jk := g_junk g) (how := how)
      (ag := g_again g) (start := start) (eof := eof) (past := past) (level := g_level g)
      (strategy := g_strategy g) (reset := rst) (skip := skip) (err := g_err g) (msg := msg_addr addr g)
      (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1);
      first [exact FR | exact STK | exact (pl_hd_of _ _ _ _ GH) | exact MI | lia]. }
  intros ms1 Hat. unfold glk_at in Hat.
  destruct Hat as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                   -> & Ha0 & [j1 FR1] & STK1 & GH1 & MU1 & WM1 & MI1).
  apply pl_hd_to in GH1.
  subst b0.
  destruct (pl_own_step s m m1 _ _ Henv MU1 WM1 MI1 (pl_sub_nil _)) as [Henv1 Hfr1].
  assert (ZS1 : rw_cells psegs m1 (A + GZ_OFF_STRM) (zs_head 0 0 ti no ao to p1 p2)).
  { eapply rw_cells_transport; [exact ZS| exact MU1| exact WM1| exact I]. }
  assert (ZZ1 : rw_cells psegs m1 (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 j']).
  { eapply rw_cells_transport; [exact ZZ| exact MU1| exact WM1| exact I]. }
  assert (PM1 : pl_pm m1).
  { eapply pl_pm_munch; [exact PM| exact MU1| exact WM1|]. apply Forall_forall. intros iv _. exact I. }
  pose proof (FREE [] ((pi, g_want g) :: own (Some g)) po (g_want g * 2)) as FC. unfold call_contract in FC.
  eapply implM_mono.
  { change (wz GI_FREE) with (wz (gzio_callee_pc CFree)).
    eapply FC; [exact Henv1| cbv beta; reflexivity| rewrite pl_sp'; lia| exact pl_sp_mod| exact Hfc]. }
  intros u st6 ms6 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F6 & fc6 & m6 &
                     -> & Hfc6 & Henv6 & Hfr6 & Hk6 & _).
  cbv beta. rewrite ret_pc_even by (unfold PC_GLK_IOUT; lia).
  destruct (pl_after_call s st6 m1 m6 _ _ j1 FR1 Hfr6 Hk6 (fun iv H => pl_sub_O1 (Some pi) iv H) Henv6)
    as (FR6 & STK6 & MI6 & Hc6 & Hpm6).
  assert (GH6 : rw_cells psegs m6 A (hd (g_want g) (addr pi) (addr po))) by pl_cells Hc6 GH1.
  assert (ZS6 : rw_cells psegs m6 (A + GZ_OFF_STRM) (zs_head 0 0 ti no ao to p1 p2)) by pl_cells Hc6 ZS1.
  assert (ZZ6 : rw_cells psegs m6 (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 j']) by pl_cells Hc6 ZZ1.
  pose proof (Hpm6 PM1) as PM6.
  pose proof (rd_frame c s st6 m1 m6 _ [] (g_fd g) Hfr6 Hrd) as Hrd6.
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr1)
                (Lmono c s st6 m1 m6 sp (wz (bv_unsigned sp + -32)) [] [] Hfr6 ltac:(rewrite pl_sp'; lia)
                       (fun x H => H))) as Hfr06.
  (* free(in) *)
  eapply implM_evt.
  { eapply glk_init_fail_to_free_in with (A := A) (lo := lo) (pin := addr pi) (pout := addr po) (j := j1)
      (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g)) (mode := g_mode g) (fd := g_fd g)
      (path := addr (fst (g_path g))) (want := g_want g) (direct := g_direct g) (jk := g_junk g) (how := how)
      (ag := g_again g) (start := start) (eof := eof) (past := past) (level := g_level g)
      (strategy := g_strategy g) (reset := rst) (skip := skip) (err := g_err g) (msg := msg_addr addr g)
      (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1);
      first [exact FR6 | exact STK6 | exact (pl_hd_of _ _ _ _ GH6) | exact MI6 | lia]. }
  intros ms2 Hat. unfold glk_at in Hat.
  destruct Hat as (w0 & w1 & w2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m2 &
                   -> & Hd0 & [j2 FR2] & STK2 & GH2 & MU2 & WM2 & MI2).
  apply pl_hd_to in GH2.
  subst d0.
  destruct (pl_own_step st6 m6 m2 _ _ Henv6 MU2 WM2 MI2 (pl_sub_nil _)) as [Henv2 Hfr2].
  assert (ZS2 : rw_cells psegs m2 (A + GZ_OFF_STRM) (zs_head 0 0 ti no ao to p1 p2)).
  { eapply rw_cells_transport; [exact ZS6| exact MU2| exact WM2| exact I]. }
  assert (ZZ2 : rw_cells psegs m2 (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 j']).
  { eapply rw_cells_transport; [exact ZZ6| exact MU2| exact WM2| exact I]. }
  assert (PM2 : pl_pm m2).
  { eapply pl_pm_munch; [exact PM6| exact MU2| exact WM2|]. apply Forall_forall. intros iv _. exact I. }
  pose proof (FREE [] (own (Some g)) pi (g_want g)) as FC2. unfold call_contract in FC2.
  eapply implM_mono.
  { change (wz GI_FREE) with (wz (gzio_callee_pc CFree)).
    eapply FC2; [exact Henv2| cbv beta; reflexivity| rewrite pl_sp'; lia| exact pl_sp_mod| exact Hfc6]. }
  intros u' st7 ms7 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (x0 & x1 & x2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & x3 & x4 & x5 & x6 & F7 & fc7 & m7 &
                     -> & Hfc7 & Henv7 & Hfr7 & Hk7 & _).
  cbv beta. rewrite ret_pc_even by (unfold PC_GLK_IIN; lia).
  destruct (pl_after_call st6 st7 m2 m7 _ _ j2 FR2 Hfr7 Hk7 (fun iv H => H) Henv7) as (FR7 & STK7 & MI7 & Hc7 & Hpm7).
  assert (GH7 : rw_cells psegs m7 A (hd (g_want g) (addr pi) (addr po))) by pl_cells Hc7 GH2.
  assert (ZS7 : rw_cells psegs m7 (A + GZ_OFF_STRM) (zs_head 0 0 ti no ao to p1 p2)) by pl_cells Hc7 ZS2.
  assert (ZZ7 : rw_cells psegs m7 (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 j']) by pl_cells Hc7 ZZ2.
  pose proof (Hpm7 PM2) as PM7.
  pose proof (rd_frame c st6 st7 m2 m7 _ [] (g_fd g) Hfr7 Hrd6) as Hrd7.
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ Hfr06 Hfr2)
                (Lmono c st6 st7 m2 m7 sp (wz (bv_unsigned sp + -32)) [] [] Hfr7 ltac:(rewrite pl_sp'; lia)
                       (fun x H => H))) as Hfr07.
  (* size = 0, gz_error *)
  eapply implM_evt.
  { eapply glk_init_fail_to_error with (A := A) (lo := lo) (pin := addr pi) (pout := addr po) (j := j2)
      (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g)) (mode := g_mode g) (fd := g_fd g)
      (path := addr (fst (g_path g))) (want := g_want g) (direct := g_direct g) (jk := g_junk g) (how := how)
      (ag := g_again g) (start := start) (eof := eof) (past := past) (level := g_level g)
      (strategy := g_strategy g) (reset := rst) (skip := skip) (err := g_err g) (msg := msg_addr addr g)
      (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1);
      first [exact FR7 | exact STK7 | exact (pl_hd_of _ _ _ _ GH7) | exact MI7 | lia]. }
  intros ms3 Hat. unfold glk_at in Hat.
  destruct Hat as (y0 & y1 & y2 & f0 & f1 & f2 & f3 & f4 & f5 & f6 & f7 & y3 & y4 & y5 & y6 & m3 &
                   -> & (Hf0 & Hf1 & Hf2) & [j3 FR3] & STK3 & GH3 & MU3 & WM3 & MI3).
  apply pl_hd_to in GH3.
  subst f0 f1 f2.
  destruct (pl_own_step st7 m7 m3 _ _ Henv7 MU3 WM3 MI3
              (pl_sub_sb _ GZ_OFF_STRM (in_gzfp_self addr dblocks iblocks g) ltac:(unfold GZ_OFF_STRM, GZ_STATE_SIZE; lia)))
    as [Henv3 Hfr3].
  assert (ZS3 : rw_cells psegs m3 (A + GZ_OFF_STRM) (zs_head 0 0 ti no ao to p1 p2)).
  { eapply rw_cells_transport; [exact ZS7| exact MU3| exact WM3|]. rewrite zs_head_size. cbn [disjoint_from].
    split; [lia| exact I]. }
  assert (ZZ3 : rw_cells psegs m3 (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 j']).
  { eapply rw_cells_transport; [exact ZZ7| exact MU3| exact WM3|]. cbn [disjoint_from cells_size csize].
    unfold GZ_OFF_STRM, ZSTREAM_PUB. split; [lia| exact I]. }
  assert (PM3 : pl_pm m3).
  { eapply pl_pm_munch; [exact PM7| exact MU3| exact WM3|]. eapply Forall_impl; [|exact pl_owned_out].
    intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from]. unfold GZ_STATE_SIZE, GZ_OFF_STRM in *.
    split; [lia| exact I]. }
  assert (E0 : s_z (g_strm (set_size 0 (pl_gb g pi po inb outb))) = ZNone) by exact Ezn.
  pose proof (Lperm _ _ _ _ _ _ _ _
                (perm_trans (pl_perm_allocs g Hsz0 Ezn)
                            (Permutation_sym (pl_perm_allocs (set_size 0 (pl_gb g pi po inb outb)) eq_refl E0)))
                Henv3) as Henv3'.
  eapply pl_err_call; [exact FR3| exact Henv3'| exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr07 Hfr3)|
                       exact (pl_rel_g0 pi po inb outb m3 (addr pi) (addr po) j' GH3 ZS3 ZZ3 PM3)| reflexivity|
                       exact (pl_ok_g0 pi po inb outb)| exact Hmode| exact (pl_er_g0 pi po inb outb Hob)| exact Hhave|
                       reflexivity| | exact (same_pos_refl g)| exact Hfc7].
  intros g1 E _. injection E as <-. exact Hrd7.
Qed.

(** Both buffers and the inflate state allocated: the handle gz_avail gets. *)
Lemma pl_perm_g1 : forall pi po inb outb i, zlen inb = g_want g -> zlen outb = g_want g * 2 ->
  Permutation (pl_O2 (Some pi) (Some po) ++ iblocks i)
              (gz_allocs dblocks iblocks (set_z (ZInf i) (pl_gb g pi po inb outb))).
Proof.
  intros pi po inb outb i Hi Ho. destruct pl_er_parts as (_ & _ & Hw & _ & Ezn).
  unfold pl_O2, pl_O1, owned, gz_allocs, gz_owned, z_allocs, buf_allocs, pl_gb.
  cbn [g_size g_in g_out b_ptr b_data g_strm s_z g_self g_path g_msg set_z set_src set_ain set_size set_out set_in
       set_strm].
  rewrite Hsz0, Ezn. replace (g_want g =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  change (0 =? 0) with true. cbv beta iota. cbn [app]. rewrite Hi, Ho, app_nil_r.
  eapply perm_trans; [apply perm_swap|]. eapply perm_trans; [apply perm_skip; apply perm_swap|]. apply perm_swap.
Qed.

Lemma pl_ok_g1 : forall pi po inb outb i, zlen inb = g_want g -> zlen outb = g_want g * 2 ->
  gz_ok (set_z (ZInf i) (pl_gb g pi po inb outb)).
Proof.
  intros pi po inb outb i Hi Ho. destruct pl_er_parts as (_ & _ & Hw & _ & _).
  exact (pl_gen_ok_g1 g pi po inb outb i pl_gok Hsz0 Hmode Hw Hi Ho).
Qed.

Lemma pl_er_g1 : forall pi po inb outb i, Forall (fun c => 0 <= c < 256) outb ->
  gz_er (Some (set_z (ZInf i) (pl_gb g pi po inb outb))).
Proof. intros pi po inb outb i Hob. exact (pl_gen_er_g1 g pi po inb outb i Hob Her Hmode Hhave). Qed.

Lemma pl_rel_g1 : forall pi po bsi bso i m p1' p2',
  Z.of_nat (length bsi) = g_want g -> Z.of_nat (length bso) = g_want g * 2 ->
  rw_cells psegs m A (hd (g_want g) (addr pi) (addr po)) ->
  rw_cells psegs m (A + GZ_OFF_STRM) (zs_head 0 0 0 no ao 0 p1' p2') ->
  zri m (A + GZ_OFF_STRM) i -> i_tin i = 0 -> i_tout i = 0 ->
  pl_pm m -> pl_blk m pi (g_want g) bsi -> pl_blk m po (g_want g * 2) bso ->
  ivs_disjoint (gz_fp addr dblocks iblocks
                  (set_z (ZInf i) (pl_gb g pi po (map (fun b => bv_unsigned b) bsi) (map (fun b => bv_unsigned b) bso)))) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63)
    (gz_fp addr dblocks iblocks
       (set_z (ZInf i) (pl_gb g pi po (map (fun b => bv_unsigned b) bsi) (map (fun b => bv_unsigned b) bso)))) ->
  gz_rel psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m A
    (set_z (ZInf i) (pl_gb g pi po (map (fun b => bv_unsigned b) bsi) (map (fun b => bv_unsigned b) bso))).
Proof.
  intros pi po bsi bso i m p1' p2' Hli Hlo GH ZS Hz Hti Hto [Hp Hm] Bi Bo Hd Hr.
  exact (pl_gen_rel_g1 g pi po bsi bso i m A nxt inp outp start skip ni no how eof past rst ao pad0 pad1 p1' p2'
           Hsz0 Hmode Hhave Hfields Hli Hlo GH ZS Hz Hti Hto Hp Hm Bi Bo Hd Hr).
Qed.

(** inflateInit2 succeeded: to the direct / junk test with the new handle ([pl_tst]). *)
Lemma pl_init_ok : forall (pi po : ptr) (bsi bso : list byte) (i : IS) (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (j p1' p2' : list byte),
  Z.of_nat (length bsi) = g_want g -> Z.of_nat (length bso) = g_want g * 2 ->
  rw_cells psegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  env c s m (pl_O2 (Some pi) (Some po) ++ iblocks i) (wz (bv_unsigned sp + -32)) tp lo ->
  frame c sE s mE m sp [] -> rd_eof s (g_fd g) ->
  rw_cells psegs m A (hd (g_want g) (addr pi) (addr po)) ->
  rw_cells psegs m (A + GZ_OFF_STRM) (zs_head 0 0 0 no ao 0 p1' p2') ->
  zri m (A + GZ_OFF_STRM) i -> i_tin i = 0 -> i_tout i = 0 ->
  pl_pm m -> pl_blk m pi (g_want g) bsi -> pl_blk m po (g_want g * 2) bso ->
  ivs_disjoint (fp_of addr (pl_O2 (Some pi) (Some po) ++ iblocks i)) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr (pl_O2 (Some pi) (Some po) ++ iblocks i)) ->
  frm0 fc ->
  implM psegs (gz_look gops gfuel
                 (set_z (ZInf i) (pl_gb g pi po (map (fun b => bv_unsigned b) bsi) (map (fun b => bv_unsigned b) bso)))) s Q
    (MS (mkR (wz PC_GLK_INIT) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136))
             (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_INIT) fc None m (seg_rom psegs)).
Proof.
  intros pi po bsi bso i s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 j p1' p2' Hli Hlo FR Henv Hfr Hrd GH ZS Hz
         Hti Hto PM Bi Bo Hd Hr Hfc.
  laws. destruct pl_er_parts as (Ehow & Eain & Hwant & Hfd & Ezn). destruct pl_hA as [HA0 HA63].
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite pl_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  eapply implM_evt.
  { eapply glk_after_init_ok with (A := A) (lo := lo) (j := j); first [exact FR | exact STK | exact MI | lia]. }
  intros ms1 Hat. unfold glk_tst in Hat.
  destruct Hat as (ra' & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                   -> & [j1 FR1] & STK1 & _ & MU1 & WM1 & MI1).
  destruct (pl_own_step s m m1 _ _ Henv MU1 WM1 MI1 (pl_sub_nil _)) as [Henv1 Hfr1].
  set (g1 := set_z (ZInf i) (pl_gb g pi po (map (fun b => bv_unsigned b) bsi) (map (fun b => bv_unsigned b) bso))).
  assert (Hli' : zlen (map (fun b => bv_unsigned b) bsi) = g_want g) by (unfold zlen; rewrite length_map; exact Hli).
  assert (Hlo' : zlen (map (fun b => bv_unsigned b) bso) = g_want g * 2) by (unfold zlen; rewrite length_map; exact Hlo).
  pose proof (pl_perm_g1 pi po _ _ i Hli' Hlo') as P1.
  pose proof (Lperm _ _ _ _ _ _ _ _ P1 Henv1) as Henv1'.
  assert (GH1 : rw_cells psegs m1 A (hd (g_want g) (addr pi) (addr po))).
  { eapply rw_cells_transport; [exact GH| exact MU1| exact WM1| exact I]. }
  assert (ZS1 : rw_cells psegs m1 (A + GZ_OFF_STRM) (zs_head 0 0 0 no ao 0 p1' p2')).
  { eapply rw_cells_transport; [exact ZS| exact MU1| exact WM1| exact I]. }
  assert (Hz1 : zri m1 (A + GZ_OFF_STRM) i).
  { eapply zri_frame; [exact Hz| exact MU1| exact WM1| exact I|]. apply Forall_forall. intros iv _. exact I. }
  assert (PM1 : pl_pm m1).
  { eapply pl_pm_munch; [exact PM| exact MU1| exact WM1|]. apply Forall_forall. intros iv _. exact I. }
  assert (Bi1 : pl_blk m1 pi (g_want g) bsi).
  { eapply pl_blk_munch; [exact Bi| exact MU1| exact WM1| exact Hli| exact I]. }
  assert (Bo1 : pl_blk m1 po (g_want g * 2) bso).
  { eapply pl_blk_munch; [exact Bo| exact MU1| exact WM1| exact Hlo| exact I]. }
  pose proof (Permutation_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) P1) as P2.
  assert (Hd1 : ivs_disjoint (gz_fp addr dblocks iblocks g1)) by exact (pl_disj_perm _ _ P2 Hd).
  assert (Hr1 : Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g1))
    by exact (pl_forall_perm _ _ _ P2 Hr).
  eapply pl_tst; [exact FR1| exact Henv1'| exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr1)| | exact Hmode|
                  exact (pl_er_g1 pi po _ _ i (pl_bytes_range bso))| | unfold g1; cbn; lia| exact (same_pos_refl g)|
                  exact Hfc].
  - split; [split; [reflexivity| exact (pl_rel_g1 pi po bsi bso i m1 p1' p2' Hli Hlo GH1 ZS1 Hz1 Hti Hto PM1 Bi1 Bo1 Hd1 Hr1)]|].
    intros g2 E. injection E as <-. exact (conj (pl_ok_g1 pi po _ _ i Hli' Hlo') (conj HA0 HA63)).
  - intros g2 E _. injection E as <-. exact Hrd.
Qed.

(** Both mallocs succeeded: the model learns the buffers' bytes, gz_look sets up the stream, inflateInit2. *)
Lemma pl_both : forall (pi po : ptr) (bsi bso : list byte) (s : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (j : list byte),
  Z.of_nat (length bsi) = g_want g -> Z.of_nat (length bso) = g_want g * 2 ->
  0 < addr pi -> addr pi + g_want g < 2 ^ 63 -> 0 < addr po -> addr po + g_want g * 2 < 2 ^ 63 ->
  Forall (fun iv => addr pi + g_want g <= fst iv \/ snd iv <= addr pi) (fp_of addr (own (Some g))) ->
  Forall (fun iv => addr po + g_want g * 2 <= fst iv \/ snd iv <= addr po) (fp_of addr (pl_O1 (Some pi))) ->
  rw_cells psegs m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  env c s m (pl_O2 (Some pi) (Some po)) (wz (bv_unsigned sp + -32)) tp lo ->
  frame c sE s mE m sp [] -> rd_eof s (g_fd g) ->
  rw_cells psegs m A (hd 0 (addr pi) outp) ->
  rw_cells psegs m (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2) ->
  rw_cells psegs m (A + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 jz] ->
  pl_pm m -> pl_blk m pi (g_want g) bsi -> pl_blk m po (g_want g * 2) bso -> frm0 fc ->
  pl_zcont g (Some pi) (Some po) s Q
    (MS (mkR (wz PC_GLK_MOUT) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136))
             (wz (addr po)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_MOUT) fc None m (seg_rom psegs)).
Proof.
  intros pi po bsi bso s m F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 j Hli Hlo Hpi0 Hpi1 Hpo0 Hpo1 Dpi Dpo
         FR Henv Hfr Hrd GH ZS ZZ PM Bi Bo Hfc.
  laws. destruct pl_er_parts as (Ehow & Eain & Hwant & Hfd & Ezn). destruct pl_hA as [HA0 HA63].
  unfold pl_zcont. cbv beta iota.
  (* the model learns the bytes of both buffers *)
  apply (FRESH pi (g_want g) s _ _ (map (fun b => bv_unsigned b) bsi)).
  { cbn [ms_mem]. rewrite pl_gz_bytes_of. exact (proj2 Bi). }
  { unfold zlen. rewrite length_map. exact Hli. }
  { apply pl_bytes_range. }
  cbv beta.
  apply (FRESH po (g_want g * 2) s _ _ (map (fun b => bv_unsigned b) bso)).
  { cbn [ms_mem]. rewrite pl_gz_bytes_of. exact (proj2 Bo). }
  { unfold zlen. rewrite length_map. exact Hlo. }
  { apply pl_bytes_range. }
  cbv beta.
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite pl_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  destruct (pl_split64 m _ jz ZZ) as (zm & zst & za & zf & zo & zr & ZQ).
  replace (A + GZ_OFF_STRM + ZSTREAM_PUB) with (A + 184) in ZQ by (unfold GZ_OFF_STRM, ZSTREAM_PUB; lia).
  (* out, size, zalloc / zfree / opaque, next_in, avail_in: then inflateInit2_ *)
  eapply implM_evt.
  { eapply glk_after_malloc_out with (A := A) (lo := lo) (pin := addr pi) (pout := addr po) (outp := outp) (ni := ni)
      (ai := 0) (zm := zm) (zst := zst) (za := za) (zf := zf) (zo := zo) (zr := zr) (j := j)
      (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g)) (mode := g_mode g) (fd := g_fd g)
      (path := addr (fst (g_path g))) (want := g_want g) (direct := g_direct g) (jk := g_junk g) (how := how)
      (ag := g_again g) (start := start) (eof := eof) (past := past) (level := g_level g)
      (strategy := g_strategy g) (reset := rst) (skip := skip) (err := g_err g) (msg := msg_addr addr g)
      (pa := firstn 4 pad0) (pd := firstn 4 (skipn 12 pad0)) (pad1 := pad1)
      (ti := ti) (no := no) (ao := ao) (to := to) (zp1 := p1) (zp2 := p2);
      first [exact FR | exact STK | exact (pl_hd_of _ _ _ _ GH) | exact ZS | exact ZQ | exact MI | lia]. }
  intros ms1 Hat. unfold glk_at in Hat.
  destruct Hat as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                   -> & (Ha0 & Ha1 & Ha2 & Ha3) & [j1 FR1] & STK1 & (GH1 & ZS1 & ZQ1) & MU1 & WM1 & MI1).
  apply pl_hd_to in GH1.
  subst b0 b1 b2 b3.
  pose proof (pl_sub_O2 (Some pi) (Some po) _ (in_gzfp_self addr dblocks iblocks g)) as HinA.
  destruct (pl_own_step s m m1 _ _ Henv MU1 WM1 MI1 (pl_sub_sb _ GZ_STATE_SIZE HinA ltac:(unfold GZ_STATE_SIZE; lia)))
    as [Henv1 Hfr1].
  (* what the state-block writes leave alone *)
  assert (Dpi' : addr pi + g_want g <= A \/ A + GZ_STATE_SIZE <= addr pi).
  { rewrite Forall_forall in Dpi. pose proof (Dpi _ (in_gzfp_self addr dblocks iblocks g)) as H. cbn [fst snd] in H. lia. }
  assert (Dpo' : addr po + g_want g * 2 <= A \/ A + GZ_STATE_SIZE <= addr po).
  { rewrite Forall_forall in Dpo. pose proof (Dpo _ (pl_sub_O1 (Some pi) _ (in_gzfp_self addr dblocks iblocks g))) as H.
    cbn [fst snd] in H. lia. }
  assert (PM1 : pl_pm m1).
  { eapply pl_pm_munch; [exact PM| exact MU1| exact WM1|]. eapply Forall_impl; [|exact pl_owned_out].
    intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from]. split; [lia| exact I]. }
  assert (Bi1 : pl_blk m1 pi (g_want g) bsi).
  { eapply pl_blk_munch; [exact Bi| exact MU1| exact WM1| exact Hli|]. cbn [disjoint_from]. split; [lia| exact I]. }
  assert (Bo1 : pl_blk m1 po (g_want g * 2) bso).
  { eapply pl_blk_munch; [exact Bo| exact MU1| exact WM1| exact Hlo|]. cbn [disjoint_from]. split; [lia| exact I]. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr1) as Hfr01.
  (* inflateInit2_: it keeps the head, the buffers and what the handle owns *)
  set (Kx := (A, A + GZ_OFF_STRM) :: fp_of addr ((po, g_want g * 2) :: (pi, g_want g) :: gz_owned dblocks iblocks g)).
  assert (HKx : disj_all [(A + GZ_OFF_STRM, A + GZ_OFF_STRM + ZSTREAM_SIZE)] Kx).
  { unfold disj_all, Kx. apply Forall_cons; [cbn [fst snd disjoint_from]; split; [left; lia| exact I]|].
    apply Forall_cons; [cbn [fst snd disjoint_from]; unfold GZ_OFF_STRM, ZSTREAM_SIZE, GZ_STATE_SIZE in *;
                        split; [lia| exact I]|].
    apply Forall_cons; [cbn [fst snd disjoint_from]; unfold GZ_OFF_STRM, ZSTREAM_SIZE, GZ_STATE_SIZE in *;
                        split; [lia| exact I]|].
    eapply Forall_impl; [|exact pl_owned_out]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
    unfold GZ_OFF_STRM, ZSTREAM_SIZE, GZ_STATE_SIZE in *. split; [lia| exact I]. }
  (* the stream lies in the handle's block, and every kept interval is owned *)
  assert (HOS : owned_in addr (pl_O2 (Some pi) (Some po)) [(A + GZ_OFF_STRM, A + GZ_OFF_STRM + ZSTREAM_SIZE)]).
  { apply Forall_cons; [| apply Forall_nil]. exists A, (A + GZ_STATE_SIZE).
    split; [exact (pl_sub_O2 _ _ _ (in_gzfp_self addr dblocks iblocks g))|].
    cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_SIZE, GZ_STATE_SIZE. lia. }
  assert (HKO : forall sp', kx_off addr (pl_O2 (Some pi) (Some po)) sp' Kx).
  { intros sp'. unfold kx_off, Kx. apply Forall_cons.
    - left. apply Forall_cons; [| apply Forall_nil]. exists A, (A + GZ_STATE_SIZE).
      split; [exact (pl_sub_O2 _ _ _ (in_gzfp_self addr dblocks iblocks g))|].
      cbn [fst snd]. unfold GZ_OFF_STRM, GZ_STATE_SIZE. lia.
    - apply Forall_forall. intros [x y] Hxy. left. apply Forall_cons; [| apply Forall_nil]. exists x, y.
      split; [| cbn [fst snd]; lia].
      cbn [fp_of map fst snd] in Hxy. destruct Hxy as [E|[E|Hxy]].
      + rewrite <- E. unfold pl_O2, pl_O1. cbn [fp_of map fst snd]. left. reflexivity.
      + rewrite <- E. unfold pl_O2, pl_O1. cbn [fp_of map fst snd]. right. left. reflexivity.
      + apply pl_sub_O2. rewrite pl_fp_split. right. exact Hxy. }
  pose proof (INIT2 (pl_O2 (Some pi) (Some po)) (A + GZ_OFF_STRM) 0 0 ti no ao to p1 p2 zm zst zr Kx HKx HOS
                    ltac:(pose proof pl_hA; unfold GZ_OFF_STRM; lia)
                    ltac:(pose proof pl_A16; unfold GZ_OFF_STRM; lia))
    as IC.
  unfold call_contract in IC.
  assert (ZP1 : rw_cells psegs m1 (A + GZ_OFF_STRM)
                  (zs_head 0 0 ti no ao to p1 p2 ++ [C8 zm; C8 zst; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 zr])).
  { apply pl_rw_cells_app; [exact ZS1|]. rewrite zs_head_size.
    replace (A + GZ_OFF_STRM + Z.of_nat (Z.to_nat ZSTREAM_PUB)) with (A + 184) by (unfold GZ_OFF_STRM, ZSTREAM_PUB; lia).
    exact ZQ1. }
  eapply implM_mono.
  { change (wz GI_INFLATEINIT2_) with (wz GZC_INFLATEINIT2_).
    eapply IC; [exact Henv1| | rewrite pl_sp'; lia| exact pl_sp_mod| exact Hfc].
    cbv beta. split; [exact ZP1|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity| exact (HKO _)]. }
  intros ri st5 ms5 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F5 & fc5 & m5 &
                     -> & Hfc5 & Henv5 & Hfr5 & Hk5 & Hres).
  cbv beta. rewrite ret_pc_even by (unfold PC_GLK_INIT; lia).
  (* across inflateInit2_ *)
  assert (FR5 : rw_cells psegs m5 (bv_unsigned sp + -32) [CB 8 j1; C8 s1; C8 s0; C8 ra]).
  { eapply pa_rw_cells_eq; [exact FR1|]. intros x Hx. eapply Labove; [exact Hfr5| rewrite pl_sp'; lia| exact I]. }
  assert (GH5 : rw_cells psegs m5 A (hd (g_want g) (addr pi) (addr po))).
  { eapply pa_keeps_cells; [exact GH1| exact Hk5| left; reflexivity| lia|]. rewrite gz_head_size.
    unfold GZ_OFF_STRM. lia. }
  assert (PM5 : pl_pm m5).
  { eapply pl_pm_keeps; [exact PM1| exact Hk5|]. intros iv Hiv. unfold Kx. right. right. right. exact Hiv. }
  assert (Bi5 : pl_blk m5 pi (g_want g) bsi).
  { eapply pl_blk_keeps; [exact Bi1| exact Hk5| unfold Kx; right; right; left; reflexivity| exact Hli]. }
  assert (Bo5 : pl_blk m5 po (g_want g * 2) bso).
  { eapply pl_blk_keeps; [exact Bo1| exact Hk5| unfold Kx; right; left; reflexivity| exact Hlo]. }
  pose proof (Ltrans _ _ _ _ _ _ _ _ _ Hfr01
                (Lmono c s st5 m1 m5 sp (wz (bv_unsigned sp + -32)) [] [] Hfr5 ltac:(rewrite pl_sp'; lia)
                       (fun x H => H))) as Hfr05.
  pose proof (rd_frame c s st5 m1 m5 _ [] (g_fd g) Hfr5 Hrd) as Hrd5.
  destruct ri as [i|rc].
  - (* Z_OK: gz_avail *)
    destruct Hres as (Ec0 & Hti & Hto & (p1' & p2' & ZS5) & Hz5 & Hdi & Hri & Hxi). subst c0.
    rewrite pa_gzw_wz.
    eapply pl_init_ok; [exact Hli| exact Hlo| exact FR5| exact Henv5| exact Hfr05| exact Hrd5| exact GH5| exact ZS5|
                        exact Hz5| exact Hti| exact Hto| exact PM5| exact Bi5| exact Bo5| | | exact Hfc5].
    + unfold fp_of. rewrite map_app. apply pl_disj_app; [| exact Hdi| exact Hxi].
      exact (conj Dpo (conj Dpi Hdisj)).
    + unfold fp_of. rewrite map_app. apply Forall_app. split; [| exact Hri].
      apply Forall_cons; [cbn [fst snd]; lia|]. apply Forall_cons; [cbn [fst snd]; lia|]. exact Hrng.
  - (* Z_MEM_ERROR: free both, gz_error *)
    destruct Hres as (Ec0 & Erc & ZS5 & [j' ZZ5]). subst c0 rc. rewrite pa_gzw_wz.
    eapply pl_init_fail; [exact FR5| exact Henv5| exact Hfr05| exact Hrd5| exact GH5| exact ZS5| exact ZZ5| exact PM5|
                          exact (pl_bytes_range bso)| exact Hfc5].
Qed.

(** size = 0: malloc(want), malloc(want << 1), then [pl_both] or the allocation-failure arm. *)
Lemma pl_z : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  frm0 fc ->
  implM psegs (gz_look gops gfuel g) sE Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_LOOK) fc None mE (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_PLook ()) [] "#=2rp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3p'4p'5g00f?S10g00eaS11g00A_S12Q!s%1g00BDS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%Ig00fbQ!tA$BiS1;!t8$!t0&<O1Q1:O2S1=Q10Q11Q!t4%>O1S1?g01I9S1@f0O1g01JBg01K\g00h]S1Ap,2Stp,3ptrp,2Clp,4addrp,3envp,5framep,6clientO8g00?3S1B!sS&2St!tk%CNS1C!tL'5!tf%DO1S1EpB1000S1Fg00:ES1Gg009eS1H!tD%g001XS1IO2S1JO1S1K!uj'I!tS%f6f5f4f3f2f1f0O7S1Lg01LoS1MQ1Af5O2S1N!t3%i202lopB1120i212tp!s2$1i222s!s2%2i231O!s1$3i241m!s1$4i251s!s1$5i261c!s1$6S1OQ!ua1FQ!tn-Q!tX$N<S1P!tX$f1g00ijS1QQ19f3O2S1RO4!ti%!tc%!t]%!tW%!tR%!tM%!tH%!tC'S!tCD0>RS1TQ1H!s7$!vZ$UQ1Ug00GhS1Vg00HBS1Wg00@GS1X!sL%f0O3S1Yf2O2Q1WQ!tt%4O2S1Zg00?jS1[!sO/\O2O2i272ivpB0127g00JSS1]!yD'!y?$f4O3S1^O3!u]U_!u]8!u`,g01OGQ1Jf4f3O3!x{&8f7!y#$!x}$O7!s<&9!s>$!y=&O7S1`!t]+!tc8i282O'!s2$8!to=a!to5!wQ0!tK&!t_-f0O7g01P2S1bg00H^S1c!w^%E_S1d!v}&1Q1RO4Q1^O3f6f5O3g01Q?S1eQ1Af7f6O3Q!{B%7O2!tQ$!t5$;f:!ut+4O7!}R'!s>$:!ux$6g00K_S1fQ1UO1S1gO7O2!v#2!v3>!v#%i292m!v9%9!v37h!v3A!v6-!t{%4f3!v6%Q1BQ1W!us%!z?%RQ1ZO2S1iO2Q1bQ!vI$Q!vD+2!z`&5O2O4Q!z536O3O3f8f7O3Q!vW%9f8!vW+9O2S1j!tV&=f<!v?$!vY$O7!v/>!v52i2:3sp!v&%:!vB/!v<=k!}q>!v9%!s=+!tl&:!z{/!{7+;!yf&!s>$O7!}f,!y%$!s0$8O2S1lO2Q!#4+$;Q1l!s@&9O2O4!so&>!uu$!yR&!us=i2;2O!um%;i2<2m!s2%<i2=2s!s2%=!v9/!v2:!v+2m!yB8:Q1G!z`&n!xZ$!xi40!u?&2O2S1oO4Q1gO3!~e%!x[&5f4!|E$RLS1p!#3>&p!w,'p!sn%!|J19f2f7!zI'Wf0!yo$2pB0120!s-&1!s-&3O2!|m+9f8!},0!vY6>3lo!y<%>i2?1X!s1$?!v;-!yA8q!v;5:Q1n!tG+4f3!xs$!#3]%!s{4!su2r!su0!s',!w<'!t,3!}T2!uf-!s>'!#6_%!s>&:!s@/!u~4!ti+i2@2m!x{%@i2A2m!t{%Ai2B2m!yM%Bi2C2s!sJ%Ci2D2s!sJ%Di2E2s!sJ%E!uM's!uM5!uE-:Q1nQ1Gg01RfS1tO1!uU25f4!u=%Q1i!#9H$T1S1uf3f0O2Q1uf5f1!#5y&i2F1x!tE$F!#6Z/!}U%6!}S$!xk6G2X!xj%G!u}-!|$/!xk&i2H2s!sP%H!s+$!x$+v!uY@nQ1:!t^+7!#AC-!~u&R!|;&1O2!uJ%3Q1oO2g001>S1wQ1E!u3$1f7f3O1!#=?,!x-1F!u5-!zt5!u%2x!#@0@I!#8S2!#=0'!#Dx'!vu$5!u=$5Q1T!~]$UQ1VQ1Wg00F?S1y!~O$2Q1\!#8}%Yf4!}h+7!#8_37O3!uR1i2I1n!u#$Ii2J1!yh%J!s+$!#4s-!#4m=z!#>;>!s%'`!uI,:f9!uI,!#5'33Q1y!u{$2!#5#&!#:P%eQ1Af:f9!#:\':!#>5->f=!zE,!}F->f=!#8%%9!t836Q1yf6!#<#&gO3!#>FA!xq'I!vAF!#4y7{O2S1|O2S1}O2S1~O2S20O2S21O2S22O2S23O2S24O2S25O2S26O2S27O2S28g01U@S29!w-&AQ1Hg0000!#K['DSp,2ISO3S2:!#Fk$2;g03:5g01WZS2<!s`$O1!sW3p,4gopsp,5gfuelp,1gO7S2=p,2sEg01_0S2>Q!#Lq6!#Lj-Q2;p,2rap,2spp,2gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1p,1c!tU$p,2mEp,2loQ1gQ1gQ2;g01`DS2?!uE57dblocksp,7i!s0%g00E=S2@Q2:Q1[!s+$If0O3O2O6i2K1r!|;$KS2Ag01aV!uc4!vH,!#O[%zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&!t^5p,6rd_eofp,1g!s|&g008W!t@51gO4O1S2BOAS2COOS2Dg01bnS2Eg01d9S2F!w>7fBfAf@!wD,g0112S2GQ19Q2BO2S2Hf?!#A+,9!weW!#4d&OOf4Q!t&$g03;DO2S2If3g00_QS2JQ1:O1S2K!x2$g01fWS2LQ1AO1O7O7f0Q1OQ28Q1BQ1SQ27Q!{I-2;Q!zF&Q2DQ2EQ!uc:FfEfD!uc,Q2HfC!ux%!u[%!uSX!v7&OOf8Q2If7Q!u9&Q!u42!u'$1BQ1_Q26!u4WJfIfH!u41G!uI%!u<%!u4X!up&OOf<Q2If;!u4;!u'$1BQ1aQ25!u4WNfMfL!u41K!uI%!u<%!u4X!up&OOf@Q2If?!u4;!u'$1BQ1hQ24!u4WRfQfP!u41O!uI%!u<%!u4X!up&OOfDQ2IfC!u4;!u'$1BQ1kQ23!u4WVfUfT!u41S!uI%!u<%!u4X!up&OOfHQ2IfG!u4;!u'$1BQ1mQ22!u4WZfYfX!u41W!uI%!u<%!u4X!up&OOfLQ2IfK!u4;!u'$1BQ1qQ21!u4W^f]f\!u41[!uI%!u<%!u4X!up&OOfPQ2IfO!u4;!u'$1BQ1rQ20!u4Wbfaf`!u41_!uI%!u<%!u4X!up&OOfTQ2IfS!u4;!u'$1BQ1sQ1~!u4Wffefd!u41c!uI%!u<%!u4X!up&OOfXQ2IfW!u4;!u'$1BQ1vQ1}!u4Wjfifh!u41g!uI%!u<%!u4X!up&OOf\Q2If[!u4;!u'$1BQ1xQ1|!u4Wnfmfl!u41k!uI%!u<%!u4X!up&OOf`Q2If_!u4;!u'$1BQ1zQ1{!u4Wrfqfp!u41o!uI%!u<%!u4X!up&OOfdQ2Ifc!u4;zQ1{g01gl!u9$w!#Sp$iJ!#C{8g01jWO3S2M!sT/kc!sN,g006;!sc9S2NO3g003DS2OO3S2P!sk$Bg00?NS2QQ2Og018f!sd;RO2Q2QQ2Rg00@dS2Sg00AAS2T!#p^,2UQ!s6&;!s%'!s?$O1S2VO1S2WO1S2XO2S2YO2S2ZO2S2[!#ce$!tN%1X!tN;\O2S2]Q1wg003b!#LK,2g0050!s7,Q!u_&7I!sK/O3S2^O2S2_O2S2`O2S2aO2Q1BQ2MQ2a!yOWwfvfu!yO1tfs!yf%fofn!yOX!z5&OOfiQ2Ifh!yO:!u'%1BQ2PQ2`!u4W{fzfy!u41x!uI%!u<%!u4X!up&OOfmQ2Ifl!u4;!u'$1BQ2[Q2_!u4Vp+01@f~f}!u71|!uL%!u?%!u7X!us&OOfqQ2Ifp!u7;!u-$1BQ2]Q2^!u7ZDp+01Cp+01B!u=0p+01A!uX+!uK%!uCX!v#&OOfuQ2Ift!uC;]Q2^g01m0!uH$QQ2O!#Ow%bQ2QQ1yQ2Bg00I>S2cO2S2dQ2SQ!~I&!~C$!~:%eO1S2fO1S2gO2S2hO2S2i!|q&bQ2i!vDZIp+01!v2$G!vD4Fp+01E!vj3!v]+!vSX!w9&OOfzQ2Ify!vS;bQ2ig03<S!#T_$!uAGLp+01Kp+01J!uA4!u]/!uP7!uAV!v+2f~OOf}Q2If|!uJ5p,4Hsz0g01nHS2j!#dG$!u9$O2S2k!xZ$6O1S2lO2S2m!#7V$Q2k!#b?$2OQ2l!s1'g01o9S2nQ2k!s<$S2oO2S2p!#^s-S2qg00SIS2r!y`$!yH$s!z:'UO2S2t!t#'g!#9o%OQ2h!#_s&S2u!s/'v!sN'!s\$wg00ObS2xg00T1S2y!t,%f1O3pB0000i2L2HapB012LS2zQ2wQ2x!si'!zr${!#`f,LS2|Q!tr&XO2S2}Q!tg,X!tg,Y!tg,~!s/&30!t&&!tR&X!tR,!tL&31!tL1YO2S32!tL033f1g00R3S34g00TUS35g00U;!uh'O2Q2teS36O1S37Q2~f4Q!s3%8Q2up-0Q1IQ1fg00U\S39O1Q1GQ39O1g00VfS3:Q1If1O2S3;g00WbS3<Q1I!sE$X@S3=g00XdS3>!s;'YOS3?g00YnS3@Q3@g00ZNS3Ag00d3S3BQ!sQ&Q3?Q!sG$Q!sB$[RS3C!sB:\6S3DQ1Ig00^nS3EQ1IQ2OO2S3Fg00dWS3Gg00]DS3!$':$3O2S3IO4g00^NS3JO7S3Kg02W>S3L!t27f3O6O7Q2JQ3@O1Q3KO8g00`3!sR,AO2S3Mg00`Uf0f2Q!w3$aGS3Ng00agS3OO2Q1wQ!s6$bGf0f2O2Q3OO3dg00c3!u%%f1O3O4S3Pi2M4__ffpB212Mi2N8__varmap!s8$Ni2O5__wit!s5$Oi2P4__x1!y,$Pi2Q4__p!s4%Q!x0'!#7>%f0O2S3Qf1!z9'!x&%R!yK-P!s+$Qf0Q2ZQ2RfBO3i2R7__arith!t@$Ri2S7__sat67!s7$Si2T!s7&5!s7$Ti2U!s7&4!s7$U!s='V!s=&6!s7$V!se'W!s=&8!s7$Wfs!#e~0Q!#ekHQ2@Q2:p,1gO2S3SO6S3T!#6F&tpp,2lop,5HenvEO8!#}T$!t,$!#g,$2kO4fx!tG2!sg@M!sg'O2p,5Hheadg00gNS3U!s@'Q2Bg012dS3Vg0142g015@!#Ez93WO1S3Xp,3nxtg016KQ!s9%Yg017!#FX:3ZQ2\!#fp%Q1[!sL%Q1G!}%':e!s_;[O3O1S3\g0026!sK;]Q2Rp,3inpp,4outpg01;F!sT;^p,3howp,5startp,3eofp,4pastg01<V!s_;_g01=!tx<`p,3rstp,4skipg01?7!sQ;ag01@E!sD;bg01AR!sD5!#kL%1gO5S3cg01Ba!si7!u@$d0O5S3d!s2%1OHO4g00L?Q1IQ3]!s+$!xl/Q3VQ!xB'Q3YQ!wu$Q3\f0!vw3Q!v\@Q3_Q!u~2Q3aQ3bQ3cQ!t\0i2X1z!~]$Xf0Q2O!#=2%O6!tgIQ2O!thyS3eO4g023MS3f!#CQ'1C!w/%O1g03=jS3gQ!#s^BQ2RO6S3h!}]$!sg-!s\$g01XdS3!#D]/!sI,Q!t,Fg02^YS3jQ2R!#>T$3kO6S3lf1!t:3Q3ig03?8S3mp,1g!#yy$Q2Df0O6i2Y3ms!#{z$Y!s+$Di2Z2po!s2$Zf0O7i2[3ms!#7P$[!s+$Ei2\2pi!s2$\S3ng024_S3oQ2B!#tY%!#yf/!#4f+S3pQ1gO3S3qg03@MS3rg03A_S3s!$4s,:Q1wQ1:f3!#pi$Q2RO2S3t!#?>,!s++i2]2a!#?P$]S3uQ1F!yT%f0Q2Bg028OS3v!yVNg029]!}L;w!yt%g02:k!sJ;x!z:MbQ3cg02<:S3yQ1Dg00mNS3zQ!s%'g00mmS3{O1O1S3|O1S3}O1S3~!~='3S40Q!sb$Q3~g02<Y!s1$z!s%:~O1S41O1S42O1S43O1S44!#W^$O1S45!s}+O3S46!{v'JS47O4S48!w'$9S49!#In7!#I_'p!#I9`,2mEOJ!#K#@Pp+01Op+01Np!#K#2Mp!#KH1!#Mr4!tlW!#Ko2O!tM$BQ2!t&$A!#K04g03C2!{v+!z?9R!yBQQ3xQ40Q!wa+Q2mQ2qQ2sQ2vQ2zQ2|Q2}Q30Q31Q33Q37Q2~Q38Q2u!$,d,fQ!#GE2HS4:Q1IQ!#GK$2O2S4;f1!s5&3O2S4<O4S4=Q!#GZ%Q3=!#EU6Q!#Fx8Q!#Fs&\aS4>!t6$IQ!#Fa%!#_7%2S4?O3S4@g00]gS4A!sF';!sF+BO4Q3JO7S4C!#F_'4CO8Q3MQ3P!#EW$!#EK$!#EB$!#E:&^4__x!#53$^i2_4__x3!s4$_!v1-WQ1yf0f!t7$D!uw%E!s<&1f2O2!u{%F!#ES3^!s+$_f0!#56%c!x]$4HAloO!#D}$RS4G!#Di$!#E-$!#E:-!#E/-!#D|$!x>R!x81Q3;!wgD!#K}7Q3K!x%@!wv$Gg00e>S4!w^$!#L&%UO2S4IQ11Q2WO1O3!wi&O7S4J!wk,J!wkCS4K!uE$BQ3QQ!#IG$YO!wK$L!s;$RQ2Qf1!s;&!wJ/S4Mf0Q2RfFO2!w4%!w1M!#8E2Q!#8&&!#3yO!#3v~!#3v1p!#5x0f3!~[XcQ39g02>SS4Ng02??S4O!}T$2?hS4P!xK$|O2S4QQ!s?$Q!s:&zQ3{O1O2!s6'{O2S4RO3S4SO3g02@QS4TO2!zR'O3S4U!zW+!#3@`!z+'TQ!$^D3!s%F!#k`,4VO1S4WO1S4X!#;;&!s$7S4YO2S4ZQ4AQ3I!#3~'[!#S_+!u;WIQ4Ag022jS4\!vw$?Q4B!|B+S4]!t,a!vB+8O1S4^O2S4_Q4AQ!#67,`!t0,!txDQ!ts,_!~7,8O8!~'C!#6h$!#6`54Yf0O2S4aQ1Wf1g020MS4bf2f3!~J%c!sK$^f4O2S4dQ1Wf3Q4bf4Q4^!~V0!$?60!#7-38stack_ofg02A=S4eO1Q2k!#Ro%4Hlo0p,5HlenEp,3HslO6S4!#Wf$RS4g!#3FL!#7Q~!ycG3GQ!#72$!#7#%f!}'%h!x\+i!#7$+i!w{C!yR$Qf0!#aO$4j!#6o%h!#6m0f0!vh$5Hsp63!#6p&S4k!vSMg02BQS4l!#A`%O!#7'/f0O5f2OsQ3iQ!#Jg,3qQ3rQ3sQ3uQ!#EPz!#nZ'mEf0O!$U=1!s/~!s/F!$J2$BQ1wQ3ifA!#G=$!#M+%3rO2S4m!s4&1yQ2kg00jTS4nQ17!#An$oO2S4!vK-!$:y$Q2H!s\-B!#6[0;!$j|%!#5d&qO2S4!t9$s!$=o&!$@L&!w7W!$Pj'OS4tp+01T!uE'sO2S4up+01SQ2Kf0!#nH,3!#~G&:f<Q3t!s6$g02ClS4vf!xk$p!y1+!xz%O5S4w!s\$PQ1A!#C%&4oO4S4xQ1BQ4!$An$bQ3q!xh'!t4%e!#Vz&!s8%M!se$O2S4yO2!s$'S4zO2S4{!$P:%9O2i2`2t6!s4$`O2i2a2t5!s4$aO2i2b2t4!s4$bO2i2c2t!#E[$cO2i2d2a7!s4$dO2i2e2a!sl%eO2i2f2a!sl%fO2i2g2a!sl%gO2i2h2a!sl%hO2i!t@$!s4$iO2i2j2a!#T]$j!tp&]O2i2k2t!s4%kO2i2l2t!sJ%lO2i2m2t!#SL$m!#W7:!#Wm%3nf2!$'Z$!|-~!|-ZCQ2EQ!yl%VQ!ya%U!ya5!w}/!ww'!wq'!wk'!we'!w_'!wY'!wS'!wM'!wG'!wA'!w;3!w5'!w/'!vQ~!vQY!#wq%Q4mQ!#3-/@!#3-&!~Tsp+01W!wc&V!wc~!wcT!{^E6!{^~!{^I!x&1F!x&:B!x&~1Y!x&&X!x&~!x&N!wR~!wRPG!wR:Cf?!wR}Z!wR&Y!wR~!wRL!|NE:!|N~!|N@!wq1I!wq:EfA!wq}\!wq&[!wq~!wqF!wA~!wAGJ!wA:FfBf>!wA{]!wA&\!wA~!wAD!|+E>!|+~!|+7!w`1L!w`:HfDf@!w`{_!w`&^!w`~!w`>!w0~!w0>M!w0:IfEfA!w0&=!w0s`!w0&_!#Mp==!#Mp$4z!$uZ'!wB|!{tEB!{t~!{t-!wa1O!wa:KfGfC!wa&?!wasb!wa&a!wa>?!wa~!wa+!w1~!w15P!w1:LfHfD!w1&@!%5m%!w1lc!w1&b!w1>@!w1~!w1&!{dEF!{d~!wP3R!wP:NfJfF!wP&Bf>!wPqe!wP&d!wP>B!wP~2!vx~!vx+S!vx:OfKfG!vx&Cf?f;!vxof!vx&e!vx>C!vx}!{BEJ!{Bw!w?1U!w?:QfMfI!w?&EfAf=!w?oh!w?&g!w?>E!w?w!vg~V!vg:RfNfJ!vg&F!~|&!vgli!vg&h!vg>F!vgu!zxEN!zxn!w-1X!w-:TfPfL!w-&HfDf@f<!w-mk!w-&j!w->H!w-o!vVuY!vV:UfQfM!vV&I!~I+!vVjl!vV&k!vV>I!vVm!zVER!zVe!vu1[!vu:WfSfO!vu&KfG!#:[%!vujn!vu&m!vu>K!vug!vEl\!vE:XfTfP!vE&L!}n-!vEho!vE&n!vE>L!vEe!z4EV!z4\!vd1^!vd:ZfVfR!vd&NfJ!#9^'!vdg21!vd%20!vd>N!vd_!v4c_!v4:[fWfS!v4&O!};0!v4f2!v4&1!v4>O!v4]!yjEZ!yjS!vS1a!vS:]fYfU!vS&QfM!#8a,!vSf4!vS&3!vS>Q!vSW!u{Zb!u{:^fZfV!u{&R!|`1!u{e5!u{&4!u{>R!u{U!yHE^!yHJ!vB1d!vB:`f\fX!vB&TfP!#7d-!vBe7!vB&6!vB>T!vBO!ujQe!uj:af]fY!uj&U!|,1!ujX5!uj/8!uj&7!uj>U!ujM!x~Eb!x~A!v11g!v1:cf_f[!v1&WfS!#6g-!v1X7!v1/:!v1&9!v1>W!v1G!uYHh!uY:df`f\!uY&X!{R1!uYX8!%cN%!uY$;!uY&:!uY>X!uYE!x\Ef!x\8!ux1j!ux:ffbf^!ux&ZfV!#5j-!uxX:f6!ux,=!ux&<!ux>Z!ux?!uH?k!uH:gfcf_!uH&[!zw1!uHX;!zw$!uH&>!uH&=!uH>[!uH=!x:Ej!x:/!ug1m!ug:ifefa!ug&]fY!#4m-!ugX=f9f5!ug'@!ug&?!ug>]!ug7!u76n!u7:jfffb!u7&^!zD1!u7X!#GF$2!u7%A!u7&@!u7>^!u75!wpEn!wp%!uV-p!uV:lfhfd!uV&`f\!#3p-!uVX!#M^$4OOS4|p+02C!uY&B!uY>`!uY/!u%,q!u%:mfife!u%&a!yl1!u%X!#E>%!wY%D!t~&CQ2Kf1!t~9a!t~%1BQ4vf1p!$Er9!%Jh$PQ1A!sJ$!$Er'~Q1B!$o$%1Q2BQ47O!%X7$!$F#+1!t<&!$F#+!s8$M!sZ$O2S50O!$F#'O2!x}Er!x}%!vt$s!vt:ofkfg!vt&cf_!#4M-!vtX!#Lc%OOS51p+02F!vw&EQ2Kf3!vw/g00ODS52Q3i!tj:!ze$!tj&d!ze1!tjX!#D_%!x`%G!tg&FQ2Kf4!tg,Q3i!xa,e!xa$S5!xd'!t2$!xd654!xd,5!xd-55!xd,5!xd:5!xd4!s8$N!xX,S56!x]G1!%y\+01!%Jt%!u<$d!zw/4!u9;7!u9,4!u9/8!u9,4!u9:4!u944!zw+4O2S59!zw01BQ53Q56!uID!y-:rfnfj!y-&ffb!#7G-!y-X!#N,%OOS5:p+02I!y1&HQ2Kf6!zr-!|]&1:fg!vq/8!vq;;!vq,8!vq/<!vq,8!vq:8!vq4!&3i+8O2S5=!vo14v!#J4$!tU7>!tU,9!tU/?!tU,9!tU:9!tU4!s8$j!#43K!x1:vfrfn!x1&j!x31!x1X!#DN%!~9%M!x-&LQ2Kf:!x-24v!#JJ$!vG7@Q1pQ1GQ1DO1S5AQ5A!v=&=Q4oQ1cg00k2S5Bg00l@S5CQ44!&+<$cQ!s;$nLS5D!st%1!s;%Q!s6%0!s61raO1Q1fQ5BO1O3O3O3S5EO3S5FO4i2n1j!}x$nS5G!x$,=!x$/H!x$,=!x$:=!x$4=!yW+=O2S5I!x2czfvfr!x2&n!x41!x2X!#B>%OOS5Jp+02Q!x5&PQ2Kf>!x5/!#5=$f0!wg,?Q4oQ5FO4S5K!vR,@!vR/L!vR,@!vR:@!vR4@!vR+@O2S5M!}%/!t2%A!t2/N!t2,A!t2:A!t24A!t2+AO2S5O!w\a~fzfv!w\&r!w^1!w\X!#Fv%OOS5Pp+02U!w\&TQ2KfB!#5s2!v1$C!v1/Q!v1,D!v1:D!v14D!v1+DO2S5R!w;,!sp%E!sp:E!sp4E!sp+EO2S5S!vy^p+01Cf~fz!v|&v!v~1!v|X!#:U%OOS5Tp+02!$T3%2XQ2KfF!v|2!ur%G!ur:H!ur4H!ur+HO2S5U!zw+!s[,I!s[4I!s[+IO2S5V!vM`G!vR&!vP&z!vR1!vPX!#8t%OOS5Wp+02!$I{%2\Q2KfJ!zN3!u`,K!u`4L!u`+LO2S5X!v;&!sG,M!sG+MO2S5Y!v#^K!v+,!v&&~!v+1!v&X!#6l%OOS5Zp+02a!v&&`Q2KfN!v&3!uO,O!uO+PO2S5[g02E=S5\fQ!$qs39O5!z6&QQ2BQ3eO4Q52Q1:Q3tQ1:!v1^Pp!%&>&H!v1&0p+01@f{fwfs!#K_$!v4X!#L5%!#>J$!$64%2eQ2KfS!v1/i2o2b!#GR$og03DJQ3q!%@,%3p!&=z2Q3TO3S5]O3S5^!vc%RQ1IQ1uQ5^!#>B$Bg02^@S5_!y\$Wp,2lo!%Q^%f1Q2kO2O2O1!sX$]!s>$1BQ!sS12!sS%2!sS,2xO2f0!sM23!sM%3!sz34O2g00RMS5`!sX25!sX%5!t#/f1g00P[S5aO4i2p2_H!v%$pi2q2Hx!s2$qf1f0O2n20010!s#$12!s/&Q1uQ3qf1O2e!sQ%!s+$Fg03E^Q3qQ5^O2ef6O6Q1bQ!vP+O3p+02L!%QX0fS!%QZ&!y9%!%Q]1!z+$IQ4bQ!%_l%7O1S5bO2S5c!wH$!u],!wM$Wf0!u]$S5!#{y&X!%/xV!%-eO!%+rD!%+5D!%'M-B!%,^Y!%'d+!%+f$!vE%eO3S5f!%##%!slA5f!sl$?!%7X'!%+I\4aQ4cQ4d!wg%!%'{&!t`%g!wo$Q5g!&G}&!%+2DQ!%'T&!%#|L!%fB$Q4pO2S5hg020jS5iO6f0f3f2O>!&BK&!zK&!zF$!zA0O7p+02E!zm2!zj&1g!z3%8f4g03FlS5j!&UcC!sp22!sp$!&Un,!tD%2S5!$nz&!&Ut3Q3TQ5j!t-I!|e'!t/&!s{5!u`$!su$!slF!#E4$!so1!#Cn$5`!s^D!vm&!}`'!u^&!~A+!%0Bk!|0E!%7_'!%?bA5l!t:$Wf0f!vN$1!s;$m!wj'1!zKSO4!s$&!&SX'!vM/!yr4O7g02L\S5nQ1A!#@R'U!%t:&1CoS5!y@$pg01EAp,2niQ2Op,2tip,2nop,2aop,2top,2p1p,2p2O8S5qp,3Hzsf9f5Q52g02N6S5rg02NUS5sg01FOS5tO1Q!s;$O5S5uQ3qQ5pg02PJS5vf0!&Tx$012IQ5`!&S>$Q1yQ4rQ5vQ5sQ2TQ4XO1S5wO1S5xO1S5yO2S5z!{E+{Q1WQ2kQ4rO2S5|O2S5}Q2xg02PjS5~Q5}!s}/g02QUS60Q2OQ5wO2S61O2S62!su'63Q5|O2g02R2S64Q5{Q5|Q!s<$g02RZS65!{H'WQ1If!#>2$F!s4%!%@s$S?S66Q1W!#;7$O1i2r1y!sM$!&L5$FS67Q5zQ62g02S]S68!#5?+!s%,y!t+0!s19y!sS&34!tH%TC!tS+Tf!%Jw$0O2O4!|q&!%+E$IS69Q4rQ4r!s^%!vW$Q5yQ61g02UJS6:Q5r!tX,5vQ5v!tP:5!sj'!x9&2!uW';Q5xQ61Q6:!sD$!su'5s!sd0vQ1IQ!wR$f0!sb,<g02UoS6=Q5wQ5w!t0'wO2O<O<OBS6>!~W,!sD%!x++?O<Q66Q5|O1O6g02V\S6@!xZ,A!xy$!%},&!s:%!#c_$IQ61Q5wO3!#I/%WQ5w!%pG$6C!sG,2OO!%?0$6DQ61Q1I!#3tLp-0!s%%Q!xX3cQ39Q4N!%G2/4!zT$E!%GF0~O2S6FQ4RO3S6GO3Q!%G40!#?J+!w;$!%Su-4O2S6Hf2g00WDS6IQ1IO1O4S6Jf1!sO05O2S6Kf3Q!sJ+O4!#@?Ag00ZnS6!%s37!#?d;!%sa87O6S6M!#6x@4?g022CS6N!#?~&!x4$O!%?z&6PO7!#A'W6OQ4AQ3F!so+Q!tu;8O6O7!%uZ-!%B<U!%WK+!%K?32e!%;]'6RO2S6SO3S6T!%H7/!tJaZ!srnB!#DY+!%YF%!z'$U!s4'<O2S6V!%IU'!t;a_Q4AQ6V!sr3!z;;!wGE!wM24qO2S6WO3S6XQ4?O3S6Y!vJ1!y%:9O6S6Z!#Fa&!#FePi2s4__x!#7D$si2t4__x!%=#$t!s+$Qi2u4__p!#5x$ui2v4__p!#;}$v!#3^<VQ1Bf5!#4k$f!#53$S6[!#56$6Cf6O!'%w&yf1Q!z$%\!&hx$WQ4Yf4!#Lo$5Q4bf6f7!sT'4^f8O2S6]!#<D+1yf5!vY$f6O2f7O2f<O!&e~F!#Hb/!s+$!'-9$t!s+$Q!s+$u!s+$vf0Q5|!uA&8Q2OO3S6^Q6B!%NJ,Q!%NE-f8Q2Bf9!%^f%!%NS8=!#BU,W!#BC,!#BO5i2w!%}%%9!s7$wi2x3z!%}d%xi2y3H!s3&yO4Q5a!#_6%!v?'5p!#@\%5t!~5%_O2S6`!#:T%!#@N%5p!#b,$xO2eQ!#A_&Q6_O3eg02WbS6aQ5qO1S6bg02Y4!#C,K6cO6O:!#Yo%U!t[$qO4Q!#D<0V!tv'tO2S6d!#mw&C!%lV<!s%~!s%K45O1!s$~!s$-S6ep,2jz!#<^$!#py$S6fp,3Hzzf:f6!#F</!#F?%wO2S6gQ5vg02ZGQ6e!%]i$6hO1S6iO2S6j!#@G'k!xt&6gO2S6lO2S6mQ2xQ5~Q6m!t$,6g!t'$^!#@%%nO2S6!#Lp&S6pQ6lO2Q64Q6kQ6lQ!s7$Q!#F0<67Q6jQ6oQ!#EY^69Q6gQ6g!#C-%6gO2Q6iQ6nQ!#DwM6;Q6h!sZ$8Q5r!s%&!s`'g02Z^!se&5vQ1yg02[>Q6eQ4^!#FB&^O2Q3{Q2O!s7&2OO2OB!#D]$q!#D],!#DP&6lO1O6!#CEO!t^'!#PA1!#BL%;f1!#Ak+S6r!%Yr_!#>+%?!#;/r6XQ6OO3S6s!s='_Q3FO3O3S6t!tA1!#;/94O6S6uO7!#;#MQ!vZ-!%ok$!#9d%v!#c@$!|D-1yf1!#<s%w!|N$Q6nO2!%p+&!#919Qf0Q6l!xM%!%p%3!#7l,!#S[C!#7_46dQ!}_%x!#7R06d!#7R36dQ5vQ6aQ6f!#37$yO3e!#6u'V!sq$fO4g02[aS6z!#6t$WQ3qQ5`g03GFS6{!#jr&Q3\g03HQS6|g02f?S6}!v\$!&4c%!&4=&Q3[O3Q1c!{V%Q1f!z<%3S6~O3O1O4!sU21wQ1CQ!'EG&!s='O2S70O1g00D0!#hu&!&#U0Q2@Q70Q1d!s_1f1f0O4O2O3Q!u1,!'$U&2O1Q6|Q!u/$f1Q!t`+!x1$i2z2b!#>&$zi2{1!'Ei${p,5Hpathp,4HmsgO4f;f7g02]?S71!'&8&B!wa$Y!wV+!wq$2d!'&=,Q2B!#x1$S7!#Ah$7S73Q1U!wo&1\Q4bQ1Y!sX$S74!#V~%7!t+$!'Dw%Q72!sT'!'D:&1O3S75!sa$X!s9,Q75O2S76!''9&f!{P+!tv%!sQ&!'$b+!vR$S77O3S78!u;5!t<&Q77!#Q@$WQ78!uF-9!#9]-f2Q4b!%y2$S7:O2S7;!zd0f!#~9%x!#5<@g02]_S7<!&J@'7=Q5_!#RR%2l!#BK$7>!yV&IQ2kQ1yQ3jQ2lg02_6S7?!sa,@O2Q2oO2!v-'S7Ag02_SS7B!sK%Q34Q35g02`!u$$C!&I&&lO2eO3S7DQ1BQ2p!s=$o!s=$O2S7EQ5ag02``S7F!t;,GeS7HQ7Gf0!u[$wf5!%|N$i2|1!&Js$|S7IQ2wQ3!#_[$|S7Jf6!&Ha$7KQ2~f3!s`&:!s`%!s['LQ2wQ2{!s['Mf;!s[&N!#Tx'!xG'!#8_5=!%{iZ!#RV@!%px07O!#7I:5O6S7P!#9+g3I!#lt,IO3O3!tS2!#S&;6O6!#8sO_!#8y%B01!w$6!'GX$!{P%R!#Kj$!{k'1Q4bf2!'8D$f3O2S7Sf5!#8z;_!#Jy-f0!|7&A!}:-!s3%Wf@!},&!#Jm$@fAf?O6!#9J3Vi2}2z!&I?$}!#9\3!#bX+f:Q4bf9f:!sy+!}\+!s9$ei2~2H!#g/$~i302H0pB2130i311H!s1$1p!#:]?!#:[$5uQ3qf2Q7:O3e!#4q1!'Jq,f1O4S7TO3S7U!#5%-Q7TO3Q7UO2S7VO3ei323HxypB013!|'%!#cI%!#ws,12{01012112X12X!|Q%!#{92g02b5!#9T4!'0H61gO6O3S7Wg02cDS7XO6O7g01GaS7YfWO1p,6MALLOCQ3TQ2R!#546rQ2U!#r}$7Z!&Uz+5b!&Ng&!&^r%!sH%[!yD'S7\!s/']!&V,/5b!&V,37^!&V,/!sk,!yq$LS7_!#Dx87\f7!#3R%`!%w^[!&-x,!&0<^!%x',>O3S7a!#wP,!%wrD!&/_07[!#v{/!%wp%Rp+02!%wm'!s+$w!zs-!&/eB!sV$i33!#T&$7!{y%3O3g02h4S7b!#?[$!':S>!$+u+g02iNS7cg03I`S7dO1p,9c!#V;'7dO1Q3TQ3hQ1gQ5]!$,W-!s1'Q1Kf0Q1cQ1J!#AC,I!u_$O4!$'\$7eQ3Tn10112K00021012{00S7f!vX$KS7g!'L[4!s%;wQ1:f7Q3!&E&7!s+>12]!sD;!uN-!tQ0!s<&p-0f!$4I$!tJ$1!%v4$!#C[&0!#D\$hO3S7i!#jf'!sD2j!s?&1y!s?-Q!&t`$hO2S7kQ1Bg03K8S7lQ1Af2!sN2!#HQ$pQ!$Fr$!tZ&IQ5vg03LCS7mQ1D!#ph$S7nQ2RO3S7og03LcS7pQ1Af3!sw'1O!#BM%q!#=q%zO2!'H31!tu-1!tu&S7r!#D|,!sD-O2S7s!sp&7Q5]O3S7t!#By$O2S7uO2!vU&0!&J0&OO2S7vO3S7w!y&/1!y&$i343a0'pB013!#a3$9!x0-KS7xO@g02lAS7y!$5->!'CCF!s]-!$5T1!$5E$p!$52U!$${+!#H\$!|G&7gQ7xOO!$6m?Vp+01Rp+01N!tN%Q3tp!&9F&Bf}fyfufqfm!teW!$fn$f]!$6q$!%6E%2kQ2KfY!$6q+f0!tf~!tf@!td$!ta$fY!#}M-lof5Q34!$:l$!ya'Q3t!~]$e!$4$%!$3m%!$%0$Q4bf0!#4t3O!$ez&XS7z!&<nW!#tB93}O2!s7'QQ4R!#D=$!#t1>!#se$<!#sICQ!&:Vf!#F$+6U!#n,i>!w9$eQ4B!#Fw$6U!#o+m!sr5!uYK5f!&=+-!#n/T!s+$s!x_0!&;8%!#Gr$4O!#m0'Q5bf4O2f5O!#lk&6O2S7{Q1Wf4Q4bQ4bf5Q5b!#lj$!#ld?!#l^7!&;T/Q4e!#=+6!&;`=m!#l9%!&i_$RS7|!#?DLQ5hQ5iO6g02mTS7}p+02jOZ!#;g33i!#6`~!#6`I\!#6`3f!'d>$R!$}v9!s/~!s/==!s%$pQ1?!s%$!$u73C!$U}9Af@f?!$HF%!'Qi,f8f7!vUWf!'_O%OOf2g02o0S7~Q4mO1S80f!%9l2S8!$oP&@f1O1!$9o/fDf0!#D+/EQ!#Cf9!$=A1!sl$!$6X1fDfof0Q4!$6P$!#A:$0?S82Q1AQ5]fof0O4!#Bg/E!#Bg+?Q7hO3S8!tx$!#BA$7k!s+$lQ!$r;$!#Ay@7oQ!#AR$2!#AR284!#AR,!#@],85O2S86!tN&>Q7vO3S87!#@U4!sX'!sm&9O2i353fc!#@g$5O2i362F!s4%6!sK&!%_Ae!s-$!&4zE!s-$!&8};lf3!~O7!&hP%7f!&hP+!sn$!&hI%!s+$Z!&9X~!&9XR!}0CEQ!{M?F!{M2G!{M_Ffq!{M0Q!{H+q!{H4GQ86Q!ykIp!yd&p!y^~!y^?!xJ~!xJB!xSL!&6h<!#6]{Q!#6P5!y~=G!y~2H!y~_Gfr!y~:r!y~4H!y~~!y~p!#4V<7!#4V=;!#4V@!&>P~!&>PH!zxCH!zx:D!zx~!zxPI!zx2J!zx_Ift!zx:t!zx4J!zx~!zxj!ym~!ymb!&<2>!ym~!ymMJ!ym2K!ym_Jfu!ym:u!ym4K!ym~!ymh!#5_<;!#5_=?!#5_@!&Ca~!&Ca?!zgCK!zg:GfC!zg~!zgNL!zg2M!zg_Lfw!zg:w!zg4M!zg~!zgb!y\~!y\Y!&ATF!y\~!y\EM!y\2N!y\_Mfx!y\:x!y\4N!y\~!y\`!#5=<?!#5==C!#5=@!&Hr~!&Hr6!zVCN!zV:JfFfB!zV~!zVLO!zV2P!zV_Ofz!zV:z!zV4P!zV~!zVZ!yK~!yKP!&FdH!yK~!yKCP!yK2Q!yK_Pf{!yK:{!yK4Q!vC&1:f@!#aM%8Q85!#yt'?!#`:%9!ym~!ymR!#5=<C!#5==G!#5=@!&N;~!&N;,!zgCQ!zg:MfIfE!zg&A!zg~!zgDR!zg2S!zg_Rf}!zg:}!zg4S!zg,B!zg&:!zg/A!zg&;!zg~!zgL!y\~!y\G!&LNJ!y\~!y\AS!y\2T!y\_Sf~!y\:~!y\4T!y\,C!y\&<!y\/B!y\&=!y\~!y\J!#5=<G!#5==K!#5=@!&Sl~!zVET!zV:PfLf!%@y&!%bi$!zV~!zV?U!zV2V!zV_Up+01A!zY9!sA&!z\2V!z\,E!z\&>!z\/D!z\&?!z\~!z\D!yQ~!yQ>!&R>L!yQ~!yQ?V!yQ2W!yQ_V!$81$!yQ<B!yQ4W!yQ,F!yQ&@!yQ/E!yQ&A!yQ~!yQB!#5#<K!#5#=O!#5#@!&YQw!zKCW!zK:SfOfK!zK&!&@4&!zK~!zK=X!zK2Y!zK_Xp+01D!zK=D!zK4Y!zK,H!zK&B!zK/G!zK&C!zK~!zK<!y@~!y@5!&X4N!y@~!y@=Y!y@2Z!y@_Yp+01E!y@=E!y@4Z!y@,I!y@&D!y@/H!y@&E!y@~!y@:!#4]<O!#4]=S!#4]@!&_6n!z:CZ!z::VfRf!$Jp%!&G8,!z:~!z:;[!z:2\!z:_[p+01G!z:=G!z:4\!z:,K!z:&F!z:/J!z:&G!z:~!z:4!y/~!y/+!&^&P!y/~!y/;\!y/2]!y/_\p+01H!y/=H!y/4]!y/,L!y/&H!y//K!y/&I!y/~!y/2!#4;<S!#4;=W!#4;@!&dse!z%C]!z%:YfUfQ!z%&!&WC-!z%~!z%9^!z%2_!z%_^p+01J!z%=J!z%4_!z%,N!z%&J!z%/M!z%&K!z%~!z%+!xv~!&cxR!xv~!xv9_!xv2`!xv__p+01K!xv=K!xv4`!xv,O!xv&L!xv/N!xv&M!xv~!xv&!#3q<W!#3q=[!#3q@!&jX\!ypC`!yp:\fXfT!yp&!&]l/!yp~!yp8a!yp2b!yp_ap+01M!yp=M!yp4b!yp,Q!yp&N!yp/P!yp&O!yp~2!xeu!&inT!xe~!xe7b!xe2c!xe_bp+01N!xe=N!xe4c!xe,R!xe&P!xe/Q!xe&Q!xe}!#3O<[!#3O=_!#3O@!&p=S!y_Cc!y_:_f[fW!y_&!&d=/!y_~!y_8d!y_2e!y__dp+01P!y_=P!y_4e!y_,T!y_&R!y_/S!y_&S!y_w!xTl!&od~!&od-!xT\e!xT2f!xT_ep+01Q!xT=Q!xT4f!xT,U!xT&T!xT/T!xT&U!xTu!#3,<_!#3,=c!#3,@!&uzJ!yNCf!yN:bf^fZ!yN&!&jf/f:!yN~!yN6g!yN2h!yN_gp+01S!yN=S!yN4h!yN,W!yN&V!yN/V!yN&W!yNo!xCc!&uZ~!&uZ0!xCZh!xC2i!xC_hp+01T!xC=T!xC4!&`5,X!xC&X!xC/W!xC&Y!xCm!~c=c!~c>g!~cA!&{_A!y=C!&dk:efaf]!y=&!&q7/!,I1Y9!y=[j!y=2k!y=_jp+01V!y==V!y=4k!y=,Z!y=&Z!y=/Y!y=&[!y=g!x2Z!&{P~!&{P2!x2Xk!x22l!x2_kp+01W!x2=W!x24!,8'':f[!x2&\!x2/Z!x2&]!x2e!~A=g!~A>k!~AA!'%D8!y+Cl!y+:hfdf`!y+&!&w`/f!,'wX<f8!y+Ym!y+2n!y+_mp+01Y!y+=Y!y+4n!y+,]!y+&^!y+/\!y+&_!y+_!wyQ!'%F~!'%F4!wyVn!wy2o!wy_np+01Z!wy=Z!wy4o!wy,^!wy&`!wy/]!wy&a!wy]!}w=k!}w>o!}wA!'/%/!xsCo!xs:kfgfc!xs&!&|W/f!,4LW!'J<%!xsVp!xs2q!xs_pp+01\!xs=\!xs4q!xs,`!xs&b!xs/_!xs&c!xsW!whHpQ2EQ4|!vVSq!vV2r!vV_qp+01]!vV=]!vV4r!vV,a!vV&d!vV/`!vV&e!vVU!|C=o!|C>s!|CA!'3T%!wP@r!|::nfjff!|:&!&}w/fF!|:X!'L~%!|:Us!xb2t!xb_sp+01_!xb=_!xb4t!xb,c!xb&f!xb/b!xb&g!xbO!wW?sQ2EQ51f3!vEQt!vE2u!vE_tp+01`!vE=`!vE4u!vE,d!vE&h!vE/c!vE&i!vEM!{y=s!{y>w!{yA!'6P%!w?7u!{p:qfmfi!{p&e!':W0!{pX!#n#%OOf5!xQQv!xQ2w!xQ_vp+01b!xQ=b!xQ4w!xQ,f!xQ&j!xQ/e!xQ&k!xQG!wF6v!{_$:f6Q80f2!v4;2!v43w!v42x!v4_wp+01c!v4=c!v44x!v4,g!v4&l!v4/f!v4&m!v4E!{W=w!{W>{!{WAv!{W%!w--x!{N:tfpfl!{N&h!'=E0!{NX!#j@%OOf8Q80f!']V9@f4!x@3y!x@2z!x@_yp+01e!x@=e!x@4z!x@,i!x@&n!x@/h!x@&o!x@?!w5,y!w5:ufqfm!w5&i!#3_0!w5X!#\I%OOf9Q80f5Q!'G-7@f5!w53zf!%rL0{!w5_zp+01ff1!w5;ff1!w52{!w5,j!w5&pQ!%mn,i!w5&q!w5=!|G={!|G=p+01@!|JAz!|J%!x5${!x5:wfsfo!x5&k!'U~$!#Jx&!x5X!#gq%OOf;Q80f7Q!'HD2Q!'H?>xftf!%_b%!'P0$!}|,!t\X!#W|%OOf<Q80f8Q!'H98@f9!yl3~f5!yl/!w4$!yo_~p+01jf5!yo;jf5!yo1!t@%!yr+n!yr&rQ!%\;76!%\;K7!%\;3!%uu&!%\;0!{#+m!{#&t!{#;S8u!{&>!u>&!{,?D!{,@S8v!'Jx1!$Y-$@f8!w{3}f4!~i0~!wx_}p+01if4!wx;if4!~i2~!wu,m!wu&w!wu95!wuL6!wu4x!wuAl!wu&y!#3v=!{Z,8u!x#B8!#@e$Jf>Q80f:Q!'KW6@f;!wP2p+01Bf8!|P3C!wV^p!,3m&mf8!wY;mf8!|S5C!w\,q!w\&z!w\99!w\L:!w\4{!w\Ap!w\&|!w\;!v]4Cf9!v]3D!v]bCp+01nf9!v];nf9!v]5D!v],r!v]&}!v]9:!v]L;!v]4~!v]Aq!v]%90!v]9!{&@D!#4'@H!#4'?!{c$PfBQ80f>Q!'O44!wz1E!%LW,!wz&F!wzbFp+021f<!wz:21f<!wz5G!wz,u!wz%91!wz9=!wzL>!wz392!wzAt!wz&3!wz:!ug:Gp+022f=!ug;2f=!ug5H!ug,v!ug&4!ug9>!ugL?!ug45!ugAu!ug&6!ug7!za@H!zaAL!zaETfFQ80fBQ!'Q`2f0!w+8Ip+024f?!w+;5f@!w+5K!w+,y!w+&7!w+9A!w+LB!w+48!w+Ax!w+&!%;p7!u=36fA!u=5L!u=,z!u=&:!u=9B!u=LC!u=4;!u=Ay!u=&<!u=5!yA@L!yAAP!yAEWfJQ80fFQ!'SE5!vZ/8fC!vZ5O!vZ,}!vZ&=!vZ9E!vZLF!vZ4>!vZA|!vZ&!%'f5!'J9%4mQ!'J9<!vf$P!vfAT!vfEZfNf0fJQ!'S-2i371bpB0137g031QS9@!},+!+'m$fE!#8t2!%L'<!#=0$kp!#JA$f1Q1Ug02IKS9AQ1Uf0g00=!,mb5!vo$!&N&;7O3S9B!&kO$3!,6i$7f9O!'g<,E!'bN$!&rn%44!tS$O2Q5EO3!x9&P!xT&!'Y`'9CQ1BQ5!%?$$IQ1GQ5BO1!sw%p+02<!&^G$Q1WQ2Bf2O2S9D!&S0%3!&dv$f2O1O1O2Q2dO2S9E!t[&!-{L$4!&3b-S9!,XC%i382cspB113!-zl$|Q7Y!w+$O1Q7YfFO1!sO%!yZ,!uZ'F!uZ6l!uZ6F!uZ/!#<I$M!s>$O2S9H!ud;=!ud&9DQ!u?+K!u?7I!&6++!u92;!u9%G!u91!{=@Q!{=AU!{=D!#TC4p!'S+'p+01!+j`%p!'S/2fc!#TOW!#Vk%OOfOQ4mfKQ2KfG!#4C1!vZ%H!wt6n!wt6I!wt/J!zP$V!wj;@!&eq%9K!wm0N!wm7L!wm<>!wm%J!wm2!t`+J!t`/M!yV,JO2S9N!tj;A!tj'O!tj0O!tj7P!tj<?!tj%K!tj/!yW@U!yWAY!yWZ!'Yb3p!,\-&!'YemfSQ4mfOQ2KfK!#QZ2!wP$L!wP/Q!y2$Y!wF;D!wF'R!wF0R!wF7S!wF<B!wF%N!wF0!xp+NO2S9T!tP;E!tP'U!tP0S!tP7V!tP<C!tP%O!tP,!xn@Y!xnA]!xnZT!xs,!xn,H!xs7!xqX!#c>%OOfWQ4mfSQ2KfO!xq25[!w/;H!w/'W!w/0V!w/7X!w/<F!w/%R!w/-!t>:!&rp&9Y!t>0W!t>7Z!t><G!t>%S!t>'!xE@]!xEAa!xEZX!xJ,!xE,L!xJ:!xHX!#hb%OOf[Q4mfWQ!'dt2f0!w&8K!#<m5Y!w#7[!w#<J!w#%V!w#'f1!'hO$p+01i!&SkM5lQ5mf0Q2BO1S9\!&K}%9]!&K}M1WQ2B!-II$9^eQ9^eQ52Q5rQ!'5WU!s%~!s%m6e!'6Z@!s$~!s$:S9_Q5r!&S$%2B!'Qt'Q!$xa'IS9`Q5~!sI/Q9_O1S9aO2S9b!s<&6RO2S9cO2S9dQ1WQ4rQ!s4%e!'6t@9bQ4r!'6tb!y\$!'5E&!ye$fQ9aQ4q!'6wQ9_Q4q!'6F&qO2O<OBQ9cQ9c!s;&!uI%gO<S9h!'_E~!'_E+6XQ4AQ6T!'4;'!&o3B!'3_&4qO2S9iQ6vO!'_N%Q!}\,j!}\M!#LI$9b!#L+%keQ!s&'6aQ3eO1g034QS9l!-8C~!-8C4O6!'v@'V!'v@&f2!'CY$p+01f!'d+~!'d+26X!weNf0Q9i!wZ6m!wZM!#68%4rO2S9ne!s5&5pO2S9o!#6C&!'H3%!~=,5p!~=9p!~=&5z!{F&q!}R$2!s4&r!}wA5zQ62Q6>!|6&!|'%sQ6AQ!'[`Z!t;'!wY2!'?/D!'YpP6uQ!'Xp>6QQ7P!'X'0!}^@Y!}^0!'>SOB012uS9t!uu1VQ1Bf2Q!'Q^,3!#H6$!'<~$wf2O2Q6\O!'>K;!s+$uS9uf0Q6^Q6B!'Oq%O!-Mb$!'OUG!s+$!&{/$x!s+$y!~n%5z!~n&ve!t_&4rQ6_!#X3'w!s=$6`!s5&xeQ6bQ6c!}l-W!'N=&S9yf3!'>S$!}o~!}o:s!}oQ1yQ9i!'L=$9z!}z6{!vZ-!}zI!'M7%tO2S9|O2S9}!~,'6!vX$~e!}T&6j!}F%:0!s4$o!s4&1!'LCGq!}T/:2!#:Y~!#:Y,t!#:YVQ9zQ6nO2S:3!#:Z7:4!w&M!zj%6j!zD%:5!zj'9|Q6i!zj':6!zj%x!s5&7!sL'6dQ6y!sL+8e!zy+X!'FA&S:9f3!zs$!#G{$YO!$6s+!#vB0ef[Q7f!#ut3!#hU+f1Q1!#hR%p+01V!#hU$:!#l19]!#hUK^!#hU2:!#l18S:<!#hX&p+01U!#h[$:!%ty5!ts/!/;P%1:4S:>f2O1O2S:?O3S:@i395Hre!/N|$39i3:5Henv!x>$3!se$e!vG7f!%Tw$!#y=3!tD4!uN-O2S:AO3S:BQ!''P2!sD&C!s?&7r!''@$:D!vj61!vjL2!vj'E!vj-!'&l;2!'&l&:F!'&l5!vS&G!sp&!'&l%:H!w_'O2g03N1S:I!uy,W!uy1!si&JO3S:K!uy4!sD&L!s?&:F!uy&M!uy,^!ty2!uy=_!sP'3!uy'N!uyG3!uy+O!uy6!-Db$:P!uy2Q!uw'f0!'K`$39!s+$:!sL${f0O1!yR1dfZ!+,B4!vT,!%-E%:R!#m9%!st&i3;1!$C|$3;01!{M'1fNfE!{x/S!'/0%:>!zz$O1O2O3S:S!#qR%!sC/f!uF%TQ1:!#sp2g!vl$iQ!||$!'/q6!#X>?g!#X>@k!#X>Ybp+01^p+01!%-T&1p!'+l'p!-A[&!'+h+!#XAWu!$Sy$OOfeQ4mfaQ2Kf]!#XA-!#3-&<2c!wf%<!v[3!%3n+!w50gO1O2!#6-%UQ!#6-7\!#6-K]!#6-3V!#w]?Q:!ym'!%-d5!u4%!sO$!w~,!,H8$!-f&%f0O2S:XO3S:Y!y`$!xa,!sI+!yc$!&}d0!{\/if_!#9QKQ:!&v}%:[!vG9a!vGLb!vG4\!vGA!wy'!#7:$!vS&!$yQ5Q!#4o24!#Kx$Q!s6-Q2h!#:S$^!yL%!#9K$i3=3rin!yS$=!vC1hf^!'@=5!uY&3TO3S:_!#9k:!u0+!wY,2O2!tc$!#6r$`Q1BQ!#6_$!#6T-_!#6TK`!#6T3a!vj-!#5_+!#eS%!tc:3O2S:bO1S:cO2S:d!#8s03!#4`&e!w#4!#6~%f!s?&:!-yh$!u?,`!#7m1!u?=a!wj-!u?%g!#8mF4!#8m%!#8j5!xk$S:h!#8j/!v++:^!$O1$!v-85O2S:iO1S:jO2S:k!v-15!v-'l!v-46!tB%mQ!'CE26!tv'!v>1c!sF2!v>=d!sP'7!v>'n!v>G7!#<,'o!vA6!->y$:p!vA9!uS3!sT&q!x['o!#>M%r!uF,d!tF2!uF=e!sP'8!uF's!uFG8!x^=8!tm%t!#>J1u!uD:8!~z28!~z-vf0!sS19!t&%w!xF4:!v~+x!v+&y!v+,g!sL2!v+=h!sP';!v+'z!v+G;!tL+{!v/6;!u'%|!v/2}!v/0:{!u-&~!u-,h!t-2!u-=i!sP'<!u-&;0!u-G<!x4=<!u'$;1!u'1;!x29<!x22<!x2,;3!x2%!tC,=!}9/S;4!uf,k!sI'>!ufC!04A&f?!uf'5!ufG?!wn';6!ui6?!ui%7!ui28!ui$!'v[V!s%+!+:t7!v<$9Q!+:[J!'w6%f2!s6'Hf5!+:8-f!sU14<f5!sP'K!sP2!s40S;:!'x,_!-h02!09|$<O1S;!{_%;<O3Q3GQ!-S1'!'EGCK!sHD!+TvVFQ3GQ;<!tS'6M!+90g!ul,!#;-$;=!'gv&;>!t,`;=Q!+9C1;;O2S;?Q4?!-]\+;@!'I5e!'{o'S;A!'_sE4iO7S;B!+8,+S;C!'I%T!s+$!+7z%!|B62Q!-m9$4!#=B&3R!#3}'f6O2S;D!0/^$WQ4Y!'II%f6Q4bf7!0+3$Q7{Q1BQ;DQ2Qf6!#4=%!#|Q-!s+5S;E!#e`9!+785f!/4u%!'II+!'Ir2!#3\$GO1f9f=p+048!+6z8<!#^V$!#^SLi3>3_H!#My$>i3?2H2!s2$?!'i@'11!+b+$!+b5'p!$AH+~!sLHp!sLB!#Tw&+01if0fRf2O8!se-{!#Hq%:YQ1BQ:C!#8k,1!#8k,!-r@-{S;G!#_b9hf^!#M7F!#M%:!#F|'!#M%Ca!ts-f0O4!#L~:!#Ld6!#P96f3Q:XO3Q!u_3!$B<$WQ2OQ:>!#I4$Q2Q!s2&!'l?%4^O2S;I!vG%Ji3@4HrinpB113@!#MJ-!v?$!vT7i!&$\$!#M&C:Z!tN$:AO3S;K!wv&1BQ!#_I-`!x+0!vaH2!va4!#^Q-!vL7Q:b!vM9Lf0f3Q34!sR1!#?q&:f!yt-3!yt+!'pZ;!vw%M!'pZ+4^O!'pZ&;IO2S;!0JY%S;O!s/'P!'pR/4^!'pR3;Q!'pR/!sn%!/A4-LS;S!#>r8;OQ!'pN];B!#7YC!#;]A!-q+/;T!'p{P9O3S;!'[E&O7S;V!'p~F!-yq$4j!x/%!vQ$!+r0+!{Z'W!#73-f0!#Cy-;O!'q=_pB2133!s+$@!}@-c!}<&c!tQ+XepB0!|~$!#cBDgf]!#cB:!#R9,!/do%O1O1S;YO2S;!%Sj%;[!{y8!sW,!|%$S;\!|+4]!{P6;MQ;PQ;QQ!z3E!#};2!#DI$!z5,!yk]!+V=&!#BwG!yZ,!yU;!wp,2OO2Q;NO2f0!xue!s},;Y!xo%;Y!xo+^!xo6!#h85Qf1!-iD'!#7|%p+01h!#8#+!s5&!t#&p+04;!$c?+!$Y=&h!+9,$+02S!,'K$pQ!#g>$np+047!$cp/h!sM04pQ1gQ1fQ1tO1fN!'k$/5d!zq$X!y=a!#y<\!#FB%IQ5e!'hI$!+mAI!tB$WQ4bf0!'el$!+mF'f0Q2k!+mA/!xj[!'df%S;!+v_$u!va+0!ys%!#@_'FS;`O<O;!$hD7!w~%!wy,O7p,8rd_!sP5ip+02Tf_!ww&2\fOp,4Hrokp,1!+JU$CQ2:O1Q3S!+q~$modeO3O:!06E+!$C,$\O2Q!/Fk7!#n$%j!#n$@n!#n$@!/DG;!$3m%!0?&$S;ag01eDS;bQ!/D=?3jQ2U!#T%%cO2S;d!'~D912]S;eQ!/DB/Q!/D=?!|j&lO1!/2z5Q!/CcR!/=D/OJO!'zj&!-{Ls!%1{$OJ!#r2<ep+01ap+01!%n+%!#pA/kO1O2p+01Up+01Qp!/5-&Ip!/44&Af|!tgXx!%>p$OOfhQ4mfdQ2Kf`!#rE+g03NL!/A\~!/A\7!#4Wk!#VqDK!#@OF3QQ!/]r0!zh$p+03f!#@%f!ux`!/@O%!tI~!tI=KQ!/=y%p+03o!v%h!{V+!/>@<+0!/K@<!|U-p!/>E/!|G{!%=5%GfC!viag!vT`!tI`k!tI`4lf`!,@=7!~5~!~59;V!~5+!#K^K!#KS$0!#KS$0!#C6%Q!#KS2!zT%26O1f=!{Lgf?OxQ3!/6F/;aQ!#<E$!#;VWm!#;V~!#;Vv!%MB$!/7s~!/7sq;bO2S;f!#=N/!/7S+!/6ys;gfzQ4ufv!%Sv8wQ1:f<Q;dO3S;hQ1BQ!/6K$!/69$!ySQ2=!ySz!tx$bQ;afr!/7c/!s5&!/7V-O!%an1!&~~d!s-&!'|Ud!|m$!#H+?21!%Q7@!/75~!/75d;gf|Q4ufx!z$8!ysd?!ys~!ys%t!ys1t!ys~!ysU!xb~!xbY!/9F&!#4y2!/9F{f}Q4ufy!yty@!yt~!yt%u!yt1u!yt~!ytS!#4a>21!#4a@5!#4a@!/<8~!/<8^!zt3!/<8~1@Q4uf{!zwyB!zw~!zw%w!zw1w!zw~!zwM!yf~!yfPG!yf:!/>L~1AQ4uf|!yfyC!yf~!yf%x!yf1x!yf~!yfK!#5W?5!#5W@9!#5W@!/AA~!/AAU!zf3!/AA~1CQ4uf~!zfyE!zf~!zf%z!zf1z!zf~!zfE!yU~!yUGJ!yU:!/CU~1!-Bb%1@!yXyF!yX~!yX%{!yX1{!yX~!yXC!#58?9!#58@=!#58@!/FM~!/FML!zX3!/FM~1!-FC%1B!zXyH!zX~!zX%}!zX1}!zX~!zX=!yG~!yG>M!yG:!/Hd~1!-J{%1C!#_l==Q;d!s6%!yQ^I!yQ~!yQ%~!yQ1~!yQ~!yQ;!#4{?=!#4{@A!#4{@!/KT~!/KTC!zQ3!/KT~1!-LC%1E!zQ>?!zQgK!zQ~!zQ$!#v{$!zT/!s8,!zW~!zW0!yF~!yF5P!yF:!/Mi~1J!yF&F!yF>@!yFgL!yF~!yF+B!yF4B!yF~!yF3!#4o?A!#4o@E!#4o@!/P_~!/P_:!zF3!/P_~1L!zF&H!zF>B!zFgN!zF~!zF+D!zF4D!zF~!zF,!y5~!y5+S!y5:!/Rt~1!-[2%1I!y5>C!y5gO!y5~!y5+E!y54E!y5~!y5'!#4M?E!#4M@I!#4M@!/Uj~!/Uj1!z53!/Uj~1O!z5&K!z5>E!z5gQ!z5~!z5+G!z54G!z5~!#4<q!x|1V!x|:!/X#~1P!x|&L!x|>F!x|gR!x|~!x|+H!x|4H!x|~!#4'?I!#4'@M!#4'@!/Zu~!/Zu$!y|3!/Zu~1R!y|&N!y|>H!y|gT!y|~!y|+J!y|4J!y|x!xkuY!xk:!/]2~1S!xk&O!xk>I!xkgU!xk~!xk+K!xk4K!xkv!#3a?M!#3a@Q!#3a@!/`${!yk3!/`$~1!-r&%1Q!yk>K!ykgW!yk~!yk+M!yk4M!ykp!xZl\!xZ:!/b=~!0RV'R!xZ>L!xZgX!xZ~!xZ+N!xZ4N!xZn!#3??!&Cj@2!&Cj@!/e3s!yZ3!/e3~1X!yZ&T!yZ>N!yZgZ!yZ~!yZ+P!yZ4P!yZh!xIc_!xI:!/gH~!0Tl'U!xI>O!xIg[!xI~!xI+Q!xI4Q!xIf!~u@!&I0@2!&I0@!/j>j!yI3!/j>~1[!yI&W!yI>Q!yIg]!yI~!yI+S!yI4S!yI`!x8Zb!x8:!/lS~!0W&'X!x8>R!x8g^!x8~!x8+T!x84T!x8^!~S@!&Nm@2!&Nm@!/oIa!y83!/oI~1^!y8&Z!y8>T!y8g`!y8~!y8+V!y84V!y8X!x#Qe!x#:!/q^~!0Y@'[!x#>U!x#ga!x#~!x#+W!x#4W!x#V!~1@!&TY@2!&TY@!/tTX!y#3!/tT~1!/=z%1]!y#>W!y#gc!y#~!y#+Y!y#4Y!y#P!wnHh!wn:!/vi~!0[D'^!wn>X!wngd!wn~!wn+Z!wn4Z!wnN!}g@a!}gAe!}gA!/y_N!xn3!/y_~1d!xn&`!xn>Z!xngf!xn~!xn+\!xn4\!xnH!w]?k!w]:!/{t~!0]6'!0ek>[!w]gg!w]~!w]+]!w]4]!w]F!}E@e!}EAi!}EA!/~jE!x]3!/~j~1g!x]&c!x]>]!x]gi!x]~!x]+_!x]4_!x]@!wL6n!wL:!0%#~!0_$'!0g;>^!wLgj!wL~!wL+`!wL4`!wL>!|{@i!|{Am!|{A!0'u<!xL3!0'u|;ip+01j!xO&f!xO>`!xOgl!xO~!xO+b!xO4b!xO8!w>,q!w>:!0-2~!0`u'gQ!0-2>!w;+}!s+$!0,]2!w;Gm!w;~!w;+c!0-}0!s8+!0-sH!|\$!%;t@3!%;tA!0/T6!x>3!0/T|;jp+01m!xA&iQ!'f6?!te3!0/O~!0`M'jQ!0/O?;dO3S;kQ1BQ!0/4$!0-z3!z%F31!z%~!z%+g!00B0!s8,!00B-;l!z+A3!%5?@3!%5?@S;m!'e++i3A3ms!&Vx$A!vr,d!}r+!00j$!00X3!voG0!vo~!vo+f!01x0!s8+!01n4;kQ;l!vuB;!#DX:!01n|;np+020!{P&lQ!01n=!wZ+;!s+$!01A2!wZG4!wZ~!wZ+j!02a0!s8+!02W2!02<$!02&3!u>G5!u>~!u>+k!03J0!s8,j!#8bF3!%1D@3!%1D@!zF:!04'~!0bT'0Q!04'5!03h$5AQ!028$!01~3!w|G9!w|~!w|+o!03F0!s8+!03<D!w|$!%$0@3=!w|W!03u|;op!0^P,4Q!03u>!03e$!03S3!x#G<!x#~!x#'22!04s0!s8+!04i0!04W3!u6G=!u6~!u6+3!05w0!s8+!05mB!z5$!$yB@3A!z5W!06N|;pp+02<!z5&8Q!'b/5!06<3!wnG@!wn~!wn+6!07\0!s8+!07R9!u-GA!u-~!u-+7!08r0!s8+!08h@!yt$A!ytAE!ytVp!09I~S;qp!0^m,<Q!09I@!wiGC!wi~!wi+:!0:i0!s8+!0:_/!sQ%;!0:_0!s8+!0:U>!x:$!$j4@3I!x:Z!0;6~S;rp!0]@,@Q!0;68!v7%=!0;60+02>fLO3Q!0;+0+02?fMO3Q!0:z<!vL$!$`U@3M!vLZ!0;[~ROOS;sp+02H!vO&DQ!0;[;+02AfOO3Q5[Q!0;L%!{W&M!{W+!0;P3V!|=EM!|=/!|:%!|7M!2Xi7!'#'%;dQ!'qW@3N!wyAR!wyZ!0=K~!0=K+!0To&IQ!0=K33B2d!&;w$Bg02Ib!w,$!xM$fR!ui+!'ru$3!-GR;S;t!|6&8!#xA$g02K@g02f\S;u!sa$O1Q5og02dcS;v!vo&!&::,2dO4S;wg02H!/UI%!'sEMS;xO3!&Gt~!&Gt]6W!&GtG6W!sS$S!&GtM4qO!&_-$qQ6RO2!&G|r5!/IU%5oQ2cO2O2eO4O:!+7~23MfRQ;t!{>%!&MU'!&BL/!yg&!yl+p!&BL'O2!su4N!,]p,!z4&O!+3yI!tC3N!s''2EfS!tC,!~D@O!~DAS!~DZ!&4],!~D%Q;dp!&4a$!&4,+!~EX!#cd%!~E%N!~E&JQ2KfT!#7@0!w,1PfU!w,3Q!w,ZQ!s''2H!#I8$!w,&!/qR$!~t%I!'JS&p+01af;f7!'RI45uQ;a!'RI,!05i36`!'[i$;y!zU$p!'S=$;zO2S;{!/m~%;{!&sC'Q5p!00f$!'Hr$;|O2S;}!si&~Q;z!/m|$;yQ;zQ!s7$!'H_A`Q;}!'^-b!u+$!02+&pO2Q6_Q;|!'^'Q!vS'!s_%!03b?6<Q6=Q5tQ5t!tD't!03J&Q!'_c$9f!/md$;zO1O6Q!031%tO!/VM$!&l%%!s7&wQ1IQ;|Q5t!03'-t!&U/$!sD+!03$&Q;|Q!'VC7!#7>K!'VRG!'V;96u!&R=A@Q4AQ4@!#6pC!vl$!/l{:Vf!#7&$DQ4DO2O!&RG%pB!/lH/!zN'f;O2!z?$Q5oQ2BO3!#7V+!&]m$!'U'L33i3C!/Pb%1!s7$C!sC$!'UB+!/YB&!|c%6_O3!'Ty+:Q9y!}W0J!'M1&!}W%<f8!}--j!|C%<!u?$4r!/x-$<1O2S<2!}-&<!/\k&6o!sS&3Q<1!|p%<0Q<1Q!s7$!'RQI!zW1<1!/u=9!&?lj!/b:V!'S%$!&X`,!sS@X!'WY/!&Y7G!vl$:!3u3%WQ9iQ9z!yw,!'S\'!y$,!#>&T!/s436x!z\%!#6]$!/s#2;a!'S_%3eO:Q:9Q6zp+02KfY!#cj%af=f9Q!/oM$!/nl';aQ1\Q!/na?;aQ75Q!/n?5!/mB-7;!yo&4!zD%!/m0>!y/;7=Q7AQ7DQ7EQ!/k<,7IQ7JQ!/jk,!/jZ$;R!w2$|S<5Q7NQ;Of6!/k0%?!/k0/<6Q7Mf@!/^P$<7Q2up+02>p+040O1!'wc%dO1!/k7x7P!/|@^BQ6SO!&`k0S<8Q7O!'dn/!t/:7Q!t2KW!t249!/jxW!/jo0f3!#>''f2Q6R!&bI$S<:Q7R!#X$$VQ7S!sG&3!07D$1O2S<;O!/jzAf0Q1W!+;o%O2Q2BfFfGfE!'eV&i3D4Hpm2!|U$D!}9-!|m%}!}#-V!s8-!}Q/!/ju,<Q4bf;f<!{6%!}6&4r!s7%e!sT$~!t8$!/ar$!/jbApB!#IC,!~=-!|F%5p!|F+!~4+!/k1-;aQ7UQ7VO3!&j_$!{J%!/jOJ7WQ!/ia$!'_9%!#E6&!'M\13W!&oz$<<!'MO1!'MB<3Xp+02O!'#4]p+0!&yd+!'#7Bp+02R!'#:]Q;HQ;J!#X+%a!#X+Ff4!#X%qS<=!48G&!vb']fb!#Ik-f5!#T};<>!w,4!vD11Bg03OgS<?fdf9Q2Rf0!vl%!'>1/9!'>1-!'=52:x!'<z5:O!/[B+!'G5-i3E3bsi!zR$EO2S<@i3F5Henv3pB113Fi3G3GH!s3%Gi3H4Hp!'&S%Hp!'&Y4B!'Pv33W!#MW$!'P[7!'P69!zQ$!'%m,!yiDP!'$|,!'&B2!'P9,!|E7!'M3+4O2S<A!'&O6Q!#Tj':>Q<AO1S<B!&tv$<B!&X_&!zQ%`!zQFj!#_Pq!w51\fa!'U,56Q!'U,'!wM61wQ!'P=77O2S<C!&wZ$!'P7-7!yc$3!w|$q!s+$r!x&0T!sO-!x&DU!sS'8!x&5u!~k+<@f4!tv<9O2S<DO1O2S<E!ty19!ty,!'H0/!{v$!u1$y!u10W!sG-!u1DX!sS';!u15}O!#zd,!tI0;!tI+~!tI0!st/!tID!'Jv-!tI2;!tG+!#3a2Q<?fhf=!#3\,;4!'IS<!'JS%2S<!'kk6>!#3W9!#3P&f!'Px1=!ul'2QQ<F!'V,0p+02[!tE2!ut@!'cC'?!ut58!w=0;6!t95!sd/!t9D!'d+'@!t94!vX<@O!'Om;@!vU8!wq9lfA!#8O:A!#8O-S<G!tZ=B!x4+H!t]6B!x4E<G!v[0_!t#2!v[@!';+'C!v[MC!u#+I!u#6C!u#4S<J!x^'!ts+`!ss2!ts@!'<O'D!tsMD!xP=D!tp6K!xQ;pfE!xQ;E!#=z>!sM,F!vM+L!t[6F!xN6S<M!xQ2!vV+b!tK2!vV@!'^R'G!vVMG!vV=G!vV6N!xF%!tP;!'_R'H!tPMH!tP=H!#98$O!tS0!w~9tfI!w~;I!w~IJ!w~+P!tY6J!w~8Q!w~2!v6;g!sm-!v63!sY:!'^Y'K!sY1!u7=L!vg=L!vg%R!vgFxfM!vg;M!vgIN!vg+S!tY6N!vg8T!vg/!$;;-!v42j!tZ-!v4%Q!#Ae%IQ5vQ!0,D$1O2O1S<UQ2RO3S<V!se,k!tT-!,=f$!u;;P!u;+W!u;6P!vn%X!vnF|fQ!vn;Q!vnIR!xF=R!}Y6Y!#9#0!#\W+!vC13!vC%Z!vC&[!vC,n!tn-!,5@$!th;S!vC+\!tk6S!tk4Q5j!v@5!#~C$T!vC;T!t2+]!vFBU!sP+^!t\6U!wy%_!vL2`!vL/!0`g%!vG16!1:T$R!#F2$<?f~fSQ2Rf6O4S<!3~F$QQ<\!#>7%b!tn3<]!t[6T!t[%!%DM&7S<d!t^&eO2S<fO2f2Q5`Q<aQ<fg03Q:p+030!tI+Q;aQ5`!#8u'30!wX24!x<+!sA0f6O4f=f1O4fbf^f2g03RSQ<eQ1UQ!+tD%!tU&g!w#7V!zG=V!xZ/f1!+Yo&pB112FS<hO!t:$lQ<`Q1UQ!t,9W!t,=W!t,?f0O3i3I5lemma!x7$Ig03S]!t8$!vv%f0O2Q<hf0Q;wQ;xO2!wc-!0GV&;!0~M%!0Tv,;wO3!wy0O2!#e}+<^!#e}%iQ1WQ4r!z#0O2Q2xg03T?!y\&8O2S<jO1Q!$#Y%vQ<jO1O2!#fRx!#fF0<6Q7MQ!#f-'`p+04R!#f-&3FO1Q!#f']!#d`94CQ<8!#e/D4CQ!#dOR!t{-VQ4EQ<:!x=%4FQ!#cu>!$m?$!#^&+kO1fF!0an-!#cec!t$'`!#7}'!#ch'!sA-O2O2ei3J2H!tJ$3Ji3K2H!'TY$Kp!#d''!#c}Hi3L4cstr!s4$L!#d3/!zT$5p!zT5!#d<'!#6613e!sl$1i3M2Hd!s2$MO;Q5`Q<bQ<efAf0!19@&!|s$Mi3N2H!,%f$Ni3O2Hl!s2$O!#dk,000!#dk$!'eT23E!sL712F!sL+!sF'1!sl:i3P2Hw!s2$P!'fH1!t@9?!sLG!'gb31!'gbG!sL3F!s+$G!s+$H!s+$!'YW0+03Xf0p+02Bp!+:;&ap+01`f:f6O<!t9-\!#[z%<<!#?F8]f2!#<%,:MQ:QO2S<k!#>B4!{n$\p+05i!'Np-3V!s'%!'TG&Mf[p!'TG,^f4!'Oz8!sY&!sT,O7!0TZ+!$:i$XO1Q3k!#5957ZQ7]Q7^Q7_!#zzJ7\f:Q36O1Q!0@L?g03TdS<l!s1%UMQ1!3[\%<mQ6EO3Q4RO!'z+&!'zS0!sZ$Q<mQ6F!sM&S<n!'zV1O!'zXK4!'zX@!sE-!sQ1!#6mB!0Uc-!'>Q9!'w<C!'vQD!'u|E!'^/Cg039RS<oQ!+W0%IO3S<p!$#+G<pQ3GQ!0WH/!0A+fLQ!'vJ$!#=}$f4Q4bf5!+\`%!1P<$!$1x$3jf4!yK&q!#g|%q!0XA2!s+5!0A$9!'v<:!'J`$5_!'v08!0@q%p!$-m+!$%0Y!sh%i3Q!$/h%!#wp$QO3Q!0YGPQ7cQ!0Y=8!~I-lQ1g!1]U3!sF+O!06{-!#qU/!0Y]83kO4S<!sg'Z!sg$!s2%YO1!#r%4!x`$K!0YeS!'Z]%kO2S<s!0Yp~!0Yp8!0YP$!0Y=93k!#b/'tQ!#_5&!0Y80!vC%!,zc$!#8m,!#L2$7nQ3kO3S<vQ!0Xc-S<w!#M\<1!tF&S<!#td%!0XS+S<y!xL:]!1yC%!#r7'!+O^7pB!0XJ8O@Q!0XB9l!yQ$!0H`R!$E,1!$Dv$!$DbV!#}%'f]!'a`%!{E;Y!{EG!{2+[!{2-Z!{2=!yZW!y?%!y#%!xU+!w~<^!w~a!$IzA\!$IzYZp!0Z;'!$Iz/!+TQ1fufq!xDW!%5q$fa!$J$$!3O^%2SQ!+T[0f0!ti~!tiC!tg$!td$f]!$+F+,2lof7g03V6Q1I!#vx'O1S<zQ<zQ;cQ3k!$F;%1:!#:7$Q<z!#PsO!'o~o!#>;$4IQ3IO3Q6NQ!#>>,!$=mCwQ1I!'ju$f0O2Q3jf0!4G]$!5&q$!0n0$!'p1fO8!#zf%;dQ<s!0_d/!0_97!vYM!0WG%!$V_Z!'qq%Q!0WT$G!0WTg!#5rs[f`!#5rA\!#5rO^!#5r,]!#5r~!#5rBa!#5r_f!0ZO~!0ZO~!$y~5!0ZO}Q7~Q;fO1S<{f!-8^2S<|!$m_%!-8a5!0ZJ4!y^140!y^-o!y^7!$0E4!$ZN2nfDfs!-0O6!yG9oO1O3fsf!-0e2E!s_$3!zF3!#CS$1!#CS4!2NE$!#CS,<vQ!0ZV-S<~!zzB!us%!zz0!0S}~!0S}l!s-$m!#?%,^f4f3Q2Df2O6f!'\?~!'\?M!|UCEQ!zw?!0Yt4!zw22!zw,41!zwX40fF!0DL8!yD91!zw$!0De4G!zw9!z_%!zCE!u?$S=0!zF~!zF{!ys~!ysB!y|L!'Uu<!#7S|!#7K5!{O=!0[E4!{O23!{O-2!{OY1fGfv!{O7=0fv!{64H!{6a3!#6S~!#6S{!#6K,bf8f7Q2Df6!#6K~!#6KG!{DCH!{D:D!{D~!{DP!0[i4!{D25!{D-4!{DY3fI!0Ft8!z^94O1O3!0G55J!{]a!u?$S=1!{`~!{`s!{>~!{>b!'X'>!{>~!{>M!0]:4!{>26!{>-5!{>Y4fJfy!#7\71fy!z}4K!z}a6!#7\~!#7\s!#7T,ff<f;Q2Df:!#7T~!#7T>!{3CK!{3:!0]^~!{3P!0]^4!{328!{3-7!{3Y6fL!0ID8!zM97O1O3!0I]5M!{La!u?$S=2!{O~!{Ok!{,~!{,Y!'Z6F!{,~!{,E!0_/4!{,29!{,-8!{,Y7fMf|!#7:72f|!zl4N!zla9!#7:~!#7:k!#72,j!#EM$Df>!#72~!#725!zzCN!zz:!0_S~!zzP!0_S4!zz2;!zz-:!zzY9fO!0K$8!z<9:O1O3!0KA5P!{;a!u?$S=!{>~!{>d!zt~!ztP!'\4H!zt~!ztC!0`|4!zt2<!zt-;!ztY:fPp+01@!#6s73!sA&!za2Q!sI$8!za[<!#6v4!0am~!0amR!#6n+nfDfCQ2DfB!#6n~!#6n+!zoCQ!zo:!0a+~!zoP!0a+4!zo2>!zo-=!zoY<fRp!0Ld:!z-9=O1O3p!0L}7S!sb$:!{0[!uE$S=4!{31!0b9~!0b9~!0b9v!zi3!0b9~!ziP!0b94!zi2?!zi->!ziY=fSp+01C!#6Z74!sA&!zP2T!sI$<!zP[?!#6Z4!0c&~!0c&J!#6R'42fHfGQ2DfF!#6R~!z^DT!z^:!0bA~!z^P!0bA4!z^2A!z^-@!z^Y?!0bZ$E!#6IL@!#6I&!0Na4V!sb$>!zw[!uE$S=5!zz1!0cH~!0cH~!0cHe!zX3!0cH~!zXP!0cH4!zX2B!zX-A!zXY@!0ca$F!#6875!sA&!z?2W!sI$@!z?[B!#684!0d3~!0d3B!#60+6fLfKQ2DfJ!#60v!zMCW!zM:!0cJ~!zMP!0cJ4!zM2D!zM-C!zMYB!0cc$H!#6#LC!#6#&!0PE4Y!sb$B!zf[!uE$S=6!zi1!0dQ~!0dQ~!0dQT!zG3!0dQ~!zGP!0dQ4!zG2E!zG-D!zGYC!0dj$I!#5n76!sA&!z-2Z!sI$D!z-[E!#5n4!0e<~!0e<:!#5f+:fPfOQ2DfN!#5fm!z<C!&@':!0dS~!z<P!0dS4!z<2G!z<-F!z<Y!0dl%K!#5]LF!#5]&!0R%4\!sb$F!zU[!uE$S=7!zX1!0eZ~!0eZ~!0eZC!z63!0eZ~!z6P!0eZ4!z62H!z6-G!z6YF!0es$L!#5L77!sA&!yu2]!sI$H!yu[H!#5L4!0fE~!0fE2!#5D+>fTfSQ2DfR!#5Dd!z'C]!z':!0e\~!z'P!0e\4!z'2J!z'-I!z'YH!0eu$N!#5;LI!#5;&!0Se4_!sb$J!zD[!uE$S=8!zG1!0fc~!0fc~!0fc2!y}3!0fc~!y}P!0fc4!y}2K!y}-J!y}YI!0f|$O!#5&78!sA&!yd2`!sI$L!yd[K!#5&4!0gN~!0gN&!#4z+BfXfWQ2DfV!#4z[!yrC`!yr:!0fe~!yrP!0fe4!yr2M!yr-L!yrYK!0f~$Q!#4qLL!#4q&!0UI4b!sb$N!z3[!uE$S=9!z61!0gl~!0gl}!yl3!0gl~!ylP!0gl4!yl2N!yl-M!ylYL!0h,$R!#4`79!sA&!yS2c!sI$P!yS[N!#4`4!0hW~!#4X+Ff\f[Q2DfZ!#4XR!yaCc!ya:!0gn~!yaP!0gn4!ya2P!ya-O!yaYN!0h/$T!#4OLO!#4O&!0W,4e!sb$R!yz[!uE$S=:!y}1!0hu~!0hul!y[3!0hu~!y[P!0hu4!y[2Q!y[-P!y[YO!0i6$U!#4>7!-iQ$!yB4f!sI$T!yB[Q!#4>4!0i`v!#46+Jf`f_Q2Df^!#46I!yPCf!yP:!0hw~!yPP!0hw4!yP2S!yP-R!yPYQ!0i8$W!#4,LR!#4,&!0Xi4h!sb$V!yi[!uE$S=;!yl1!0i~~!0i~[!yJ3!0i~~!yJP!0i~4!yJ2T!yJ-S!yJYR!0j?$X!#3t7;!sA&!y12i!sI$X!y1[T!#3t4!0jin!#3l+NfdfcQ2Dfb!#3l@!y?C!'GD:!0j$~!y?P!0j$4!y?2V!y?-U!y?YT!0jA$Z!#3cLU!#3c&!0ZM4k!sb$Z!yX[!uE$S=<!y[1!0k/~!0k/J!y93!0k/~!y9P!0k/4!y92W!y9-V!y9YU!0kH$[!#3R7<!sA&!xx2l!sI$\!xx[W!#3R4!0krf!#3J+RfhfgQ2Dff!#3J7!y-Cl!y-:!0k1~!y-P!0k14!y-2Y!y--X!y-YW!0kJ$]!#3ALX!#3A&!0]C4n!sb$^!yG[!uE$S==!yJ1!0l8~!0l89!y$3!0l8~!y$P!0l84!y$2!%`:,4Y!y$YX!0lQ$^!#307=!sA&!xg2o!sI$`!xg[Z!#304!0l{^!#3$+VflfkQ2Dfj!#3$-!xuCo!xu:!0l:~!xuP!0l:4!xu2\!xu-[!xuYZ!0lS$`!~wM[!~w'!0`94q!sb$b!y6[!uE$S=>!y91!0mA~2EQ;i!w]S!0mA4!w]2]!w]-\!w]Y[!0mZ$a!}T8>!sA&!wD2r!sI$d!wD[!%h14!0n+W!}L,ZfpfoQ2Dfn!}L%!wR@r!}C:!0mC~!xdP!0mC4!xd2_!xd-^!xdY]!0m\$c!}CM^!}C'!0au4!xk$8f!x}[!uE$S=?!y$1!0nJp;jf3!wLQ!0nJ4!wL2`!wL-_!wLY^!0nc$d!}28?!sA&!w32u!sI$h!w3[`!}25!0o5N!}&,^ftfsQ2Dfr!}&%!wA7u!|y:!0nL~!xSP!0nL4!xS2b!xS-a!xSY`!0ne$f!|yMa!|y'f!xl4w!sb$j!xl[!uE$S=@!xo1!0oS_;nf6Q<{!0oS_!w;2c!w;-b!w;Ya!0ol$g!|h8@!sA&!vz2x!sI$l!vz[c!|h5!0p>F!|`,bfxfwQ2Dfv!|`%!w0-x!|W:!0oU~<{!0oU_!xB2e!xB-d!xBYc!0on$i!|WMd!|W'i!x[4z!sb$n!x[[!uE$S=A!x^1!0p\Q!x<3!0p\~<{!0p\_!x<2f!x<-e!x<Yd!0pu$j!0pu6=A!sA&!w{2{!sI$p!w{4!%reH!u+%!wx1!0qG>!}P,ff|f{Q2Dfz!}P%!x4${!x4:!0p[~<{!0p[B!t\3!0p[~<{!0p[c!yn2j!yn-i!ynYh!0pt$n!0pt6!y,9i!~&%B!s]&!z21!tu&BQ!0q'-!z5%!%rT$6!ss&!%rT'!uv$!%rQ1!/JE4!zc<j!zc5!0q'<=C!zf0jp!7P5'Q2Df1O6!+29&R3ms!&Nj$R!wf&!0pFE!wc2i!wc-h!wcYg!0p_$m!0p_6!v,9h!#7i&m!0px8!0pk-!w]/5!w]Gx!w]7=B!wD1!0pRH=C!wN<Q2EQ;of>Q<{!0pJ46f!0pJP!wZ2m!wZ-l!wZYkp!0pc%21!0pc6!w]9l!w]&21!0p|;!0po-!w`/9!w`G{!|?M!uy$S=D!w|1!0pra!w,2n!w,-m!w,Ylp!0q3%22!0q36=D!sA&!vl5D!sL$}!vl9:!vlG~!vlMn!#4,3!0p~;!{V,np!7+<'!{V'pfBQ<{!0p=46!0p=G!wE15!&+/,4!&+/X4op!0pV&5!0pV6!v'8!tF%!sZ&!w^5GQ1BQ!0pb-!w^/=!w^F!0pK/!w^A51!{L%E!wa1!0peI+05!u$%p+026!0pe6=E!sA&!u]5H!u]$4!u]9>!u]G5!u]M2!z=5!0pX8!z;+52p!74A'!z;'qfFQ<{!0oo46!0oo1!sd/28!0oo6!tt94!y-'9!0p0;!0o{-!vO/A!vOG8!vOM!%r1%F!vR1!0o~A=!{o$:!0o~;9:!u39B!u3G;!u3M!%l?4!0oq7!xZ,6p!7:1'!xZ'rfJQ<{!0o046!0o0'!tJ97!x2'<!0oI;!0o<-!u}/E!u}G>!u}M!79I$=G!v$1!0o?<;fQ1:!v4-:p!'p<&P!v4's!0nV86pB0137Q9@p+05!$_H$p+02>!0nL6!#7'1:!#7'+59!#7'7=Gp+01op!#Gn$f1Q1UQ9BQ;vp+05;!/>4$!tO$!0n+Ko!0fZ/!0mr99KQ9!'II,!0eo8!0lqP20!tG1!#89$!0lU29OQ!0l#=?!0l#8!w},;p!0#\&Q!7sz'!#N~2p!0k>~!0k>-;f!0k>46!0k>>22!vA1!0k+89RQ!0jS=B!0jS;!0jA$!0j739UQ!0i^=C!0i^6!w6,?p!&T_&U!w6@!0hu~!0hu-;f!0hu46f0Q!0hc99WQ!0h2=F!0h29!0h$39YQ!0gO=G!0gO4!v_,Cp!&XE&Y!v_@!0ff~!0ff1;f!0ff46!0ff?L!0aJ&!0fC<J!0fCKM!ss'!0ex<K!0ex2!vn,Gp!03O&]!vn@!0e7~!0e74;f!0e746f!0e78O!uv'!0do<N!0do8!+9nD5J!'`kr=!vM$m!&Zf_!0f0%!&ZfZ!0f709_Q!0ad$9dQ9eQ!0^c7!tiNj!ti_O4Q!0]D1=HO1Q!0]??!woz!0]C2=H!0]C0!vEbm!vE_Q9neQ!0[|4!0[\$9qQ9rQ!0ZmC!tzNtQ9u!#h@$1If;Q2OO3Q6Bf;Q2Bf<!0W@-!+%ATpB!+%659veQ9weQ!0W%0!0Vq0!wEb{!tS,!wEW}eQ!0U<%:0Q:1Q:!&iI`!0R~%!|C]:5eQ:6eQ:7eQ!0RT$!0RD&h!0RDF!#eH-!&d/25!$k]%I!s5&!$n#H!#dP,1Q1BQ:!#O39]!#L4E:!#O3MQ!t{%J!#L4+S=KO2Q!0Rs7:@i3S5Hre!8zY$3Si3T5Henv4!s5$Tp!0RO>=I!#[64Q!0R+$!0Qq'<!04I%=L!uh61!uh>!0QZK3kO2S=M!&{`$!0QG+S=NQ!u{/O2Q:IQ!0Pw$!0Pd'=M!tl&O!tl,^!t'2!tl8!0PMK!tl%!'V}%!0P:+S=Q!x,:R!#T:0!#Nj'S!s+$T!se$!0PS9!sg%NO1!w]3!0PJ'!sk&!xw$!0PE6!0O~'!0Ol?!ye$!0Ol7!#B2+Qp!/fm%1g!#B2?!0O'~!0O'7;f!0O'46!{b'U2e!vG%U!ur3f!yN$!0Nf,!}y/\!}yGV!}yMP!#Z-3!0Ne=!0N@3!0N3A!#5@?!$hk,5S!#5=X[!vB9a!vBG\!vBMU!vB5!+$Z6!0N%%S!#4}$i3V4rout!xR$V!v:1!0N&:!tz$!}R-!#5J6!'|Q,!#3Q-_!#3QFa!uj4!~z<S!uj41BQ!0M0$!0Lu'=P!'qC0!0Lu0!tS;g!#4~F4!#4~%!#4{%!%uh&7!t|:!$mI1!0Ld$!0K~$!0Kk9!'5s'!u4,c!sF2!u48!0KTK!#74$R!u7&p!u7B!$c-1Q!'|y'2QQ=R!tw2d!t62!tw8!0K,K!w,-t!ttBX!tt/Q:vf0Q!0JJ9!v}6g!sF2!u+8!0J,K!v}%!'gI%!0Ir,!u/9[!u/0!vu&S!to2h!t-2!to7!0InL!vu,!0I[,!tl9\!tl,Q!0IF8!vm6!0IC/!t|;5!t|G?!t|17!t|B_!t|-!+Q%h!'NJ8Q;9Q<nO!0I3;!0G~j!'3m$;<Q4!5-3$!0Gq7!0B`|Q!'JD$hO2Q!0AUvJO1f<f@p+07d!0AUD!#M&YpB013>!s+$!0AZ~!0AZ2!#E~&!0AZ:Q;Gp+07cp,!'Vv+5Pp+01g!'WV'V!8xo$p!'WV%jp+07_!#xx&!sR&!sM/4p!0+w-MQ;_Q!0%/=!t6%!t1,!0%/4!#F>-2Wf^!t/&2\fNp+03X!0$g1h!0$g$!#Pk75Sp+04J!+CB`4L!yP'!+CBE4M!sS'!+CBap+02]Q2BQ!+B'35Xp+02^Q!+A`3!#An&!0D=/7!+=E$!t}21!'s/%2b!'^++!']y<!$qb&!s%z=Q1?Q1F!'Px-!9I-&2f1f3Q;uf\O1fSfQ!5|M$wQ1:fLQ<sO3S=TQ1Wf2Q4b!9KG%UO2!4w{7S=U!#\0$Q2n!sQ&VO2!8f&$2OO3S=V!$=h&!+km:f6!'>\Q!9-m'RfQf!99m1f@f?f7f6f8f5!'>&8fa!#8+$!tQ,!#J\;f!$UD&f!$UA7!zA$!'=y~Q;uf!$J74!'LjQ2EQ2F!92@+!91d&!93z&!968&!vg8!&Zr%OOf!+A5&!'YV%O2f9Q2Kf8!#Q$+S=W!9_fM!9J}%!s+$4i3W2fcpB113Wi3X1F!s1$!9Ya$`!s+$a!s+$b!s+$ci3Y3s1!1-L$Yi3Z3s1!#m4$Zi3[2s!+J2$[i3\2s8!s2$\i3]2s!0zu$]i3^2s!#R|$^i3_2s!tY$3_i3`2s!#[i$!tB%C!s+$D!s+$d!s+$e!s+$f!s+$g!s+$h!s+$i!s+$j!s+$]!s+$!9QG$!9_<$k!s+$l!s+$!9nP$1i3a2gppB113!uP%2i3b2r!s2$3b!#4F/22fh!z`/p+023!zc0!&em&f!&ejG!$-6:!sm%!#4k$iO!$-32!9@?%!+G-/p!/|f$O2S=!3#E$Q!#S'7k!#86-!#Dn97pQ!0g3-1!+6U9!|09;!#PP4!tv45!tv%!2zi$!#['6U!ty$!+U/G;!#nQr4!#\R%f<p+027!vv$!#\O>21p+01mp!,^E$H!09H12!0s]$=Zp!00>++01Yp!0096!#\hUp!00m,fxOOftQ;ffpQ2Kfl!#\n-i3c3GH!|_%!~:%Si3d3Hk!s9%!|`$3Ti3e3MC!#f#$ei3f4Bin!+UK$!|u$3!~i%G!s+$!+UO6+05S!y$'!#=d-Tp+04K!0Y,8!0Xj9!#?{/1!#?{N!0Xp@Q;LQ;X!#?f+^!y|E<B!+TZ~5Yp+02_!#[`55Q!+T]:!sJ'!+Wi/<C!#A=@c!#A=~!#A=l!+U#+\O2!#AH,=TQ=UQ!#@O~!#@OW!t},aO!'F;%[!#@]G!s_,cO2S=!%/^&!s=,bO2O1S=]!#@y~!#@y<!tV,f!uN'^!#A/^!#?v\pB113W!s+$!#?k;!sD$Y!s+$Z!s+$[!s+$\!s+$]!s+$!#e}$_!s+$!#?9~B!9fK&!#?3&!s2$!#?,13fi!#?,24!y30<DO1S=_!y%28O2!#?<\=_!#?8$cfj!#?84!9Z_$wQ1:Q=Z!#>~=l!#>~Km!#>~W!ub,;O2S=`!#?49=X!#>z@l!#>zFQ=`!#>{t!vv+!x^08fn!~hG>!|y'a!s=0=O2S=b!#p;op!x6Lq!x6b?O2S=c!uM%d!#p]D;H!#B^%!sh,@O2f!zx$;!#Bf?6p+022p!7VQ$!#Bf/!1<w%=ep+01fp!#xc0p!5NS0!#BcZ!#y</OOfyQ;ffuQ2Kfq!#Bf0g5H!#s#$113g!s+$!#sA%!y>$!yS79foQ=a!#AqA!$%5-p!#An-!xKI2!xK:=NQ!w|2;Lf:fA!0s=1!wr+AO2S=f!}`%!#?n9lfB!+N60<H!#d7$!+`Q$!#?~+!sh<mfC!sh2I!sh&K!sh/!y_4CO2Q:ip+02>!y`@9p+025p!7V?$!y`$:kp!0bE%!0RX/!#I@1!yQZ!0S/2OOf|Q;f!0>h$t!$F-2!v+4o!+at+!+`b$!sA$V!sG+30fFQ2R!${j$!vM%L!vM&N!sU$!vE3GO2Q<Dp!7:,$!vE>=!vJ,!vE&<!u7$m!vJB!vEZ!0VS2!-'u$AQ;f!0+[$x!vH2<[!uy,3!+`8$4O4Q<Q!v@&!s?$4fJQ2R!$wr$!v:%P!+UHAK!+P@<K!+V{3!v|6KO2Q=bp!76I$!v|>A!w%,!#4}1Q=bO!0c,$!#Q2-!w68!w1Z!#QP2!w1%EQ;f!w9%2Kf|!w43!vm$6fLQ2Rf7O4Q<T!vp'S!vpBO!vp=O!vp4!vn4OO2Q=fp!,Mn$!vn>E!vs,!vn4f!vn'5!vsB!vnZ!#UE2!vn%I!vn&EQ2K!vv&!vq02QQ<W!}`&!4HK+!+{@5D!1S<%!+{:/!+n@$3!wK&!+w%+!s>$Q!#}T2D!#ye7p+01D!sI2!#9C;!uA$!sS'E!+kRLE!#z#/!xm0E!xm0!#?L>RO!$m#1!y>4SO2!s3,EO2S=gp+02N!yK@I!yP,!yK4g!yK'9!yPB!yKZ!#9U2!yK%M!yK&I!yK&!9Vf-6f!y:=F!y:7F!y::G!y:8G!y:<G!sI2!y:@H!sS'!+qfQ!$+&$h!y=%!+qV,!y,?UO2S=iO!$043!ud0H!ud-=h!uT5H!tT2!uT@I!sS'I!uTMI!{h=I!{hLV!{h1!{f4W!{f/IO2S=jp+02R!{f@M!{k,!{f4j!{f'=!{kB!{fZ!#>v2!{f%Q!{f&M!{f&I!#634!xH,J!{-8K!{-<K!sI2!xX@!#b|'L!xXML!{-+k!{-&R!xKHYO2S=lO!$4=5k!u<5L!t<2!u<@!#de'M!u<MM!zn=M!znLZ!zn/!zl4[!zl/MO2S=mp+02V!zl@Q!zq,!zl4m!zl'A!zqB!zlZ!#BY2!zl%U!zl&Q!zl&M!zl5!vu,N!zV<!{7+O!x@F!,@U'P!x@MP!x@0!+yZ,!x0?]O2S=!%1},!u%0P!t%2!u%@!,Ip'Q!u%MQ!zC=Q!zCL^!zC,!zA4_!zA/QO2S=op+02Z!zA@U!zF,!zA4o!zA'E!zFB!zAZ!#F+2!zA%Y!zA&U!zA&Q!zA2!wx+!+nd'R!wxF!,B{'T!wxMT!y{1!&Op&7Q=[O!,h~&!t=:!,Ce'U!t=MU!t=1_!y#<=]!$=X$!xn%=\Q=ip!#rx$!xW>Y!x\,!xW4i!xW'I!x\B!xWZ!#E82!xW%]!xW&Y!xW&U!$qM2!vz:!,F''W!vz5!sY:!,E;'X!sY1!wS=Y!}d=Y!}d0=^!#OJ5gO2Q=lp+02b!w[@]!w`,!w[4l!w['M!w`B!w[Y!#A,3!w[%a!w[&]!w[&Y!$Zs1!,3:-!w$/Z!v<'Z!w$'Q!#Og%IQ<UQ3kO3!sS,!,Ft'[!,3$B]!wM=]!#63Kj!#63&!wn4kO2Q=np+02f!wn@a!ws,!wn4n!wn'Q!wsB!wnZ!#>/2!wn%e!wn&a!wn&]!wn8!wF&Z!wF2!$eg'^!,4'B`!wF=`!wFLm!wF'g03VSfnf`fYf6p+02!z8$`p!$c_&dp+02!s'$`p+02\p+02Tp+02Pp+02Lp+02Hp+02Dp+02@p+02<p+028p+02!%4K$p+01!-:q$fUf2Q:I!#H-0!wr$!1[,,nO!1[,$fkfn!#gH:nO2S=pO2O2O3fMfEfAfL!-5l$Gf_fqfpfb!:2u$g03Wmp!,b;%1`fnQ2RfY!v87=pO1O3fQfdg01oYS=q!wp$!9df-!sR%!9p<+I!$&H/nQ2RO4S=rO3O1S=sQ1yQ=s!6cT,IQ!sB$2O4!sz3!uj$!xO,n!#]b%O4S=tO3!,4P$Q=t!#]R%4!s4%!ur$UO:!,5f-1`!y;2!,5f+!sA0!,5f+p+01XOZi3h3D!9h5$3hi3i3Hb!s3%ii3j3Hl!s3%j!,%XBi3k3bs!sS%k!,%_dl3Hw!ss%l!,$lBi3m4Hpo!,%h$m!sTEn4Hpo!s4%n!,%pbi3o3D!9kG$3oi3p4Hpi!tW%p!vOEq3Bi!$Q|$q!u+Er3Hl!t6%r!u'G!,-',!sL-!wJ%i3s1!,/_$s!sQ$g!s+$!$q6-Z!$q6327fm!#3L/<O2!$q>4;[Q;]g03YFS=uQ=c!1^#,p+02:fpfxftp!#6E4!#o|=!1CQ8+02Zg0203!$441!tB0O!sD3!1_^,!sL/S=v!#3u2!sD,2S=wO3f<f0fWf2fBfAf3!$1^%hOQ!$2f-3@g01VNS=x!9tAE!t/,6S=y!v<$Q3@!+dQ+!s}/Q!sxH!w`'BO2O6f1!st:2:g01Yk!svDp,1gg01[:Q2@Q!9~\'1\MO2O8f1Q2:!t+'g01]f!t%$!:k&~!:k&XAQ2CQ1d!:jN%2Q4n!9\w$4f1OQ!,A{$t3ms!67b$!$^t$Hi3u2g!s8%uf0O7i3v3ms7!s7$v!s+$!+|0%S=z!sF%w3ms!%Kx$!,7C$^!+|>%!#@O;!{d-!#@O%;Z!{mG!#IgY!|I0OOfxQ;fftQ2Kfp!$Nq-{O7!'+/&!}r6Q2DQ={O6e!#3:4!$|]53f1f@!$}p%c!sR-d!#3l+!,y{%f!s+$!,94BB012\!#4D35Rp+04I!1kh5;[Q;]Q;^!$BH+\!$1JD;Y!%=^q|!$BK2!7jb%!7XH4!w0$Q;\!$$C;a!$Au~!$Aun!1or-=}!$Av~!$Avd=}O3S=~!$AgE!sP$>0Q=}!$5\4S>!#>f$!$AIo=~O3S>!$/^'!$A$~!$A$~!$A$~!$A$N1!4Jo,!$A$%2Q!x>:!#3R2!%bj%~!}=%hO!$@L34Q!$@L+Y!$@L=!,`X'!$;<C!$Xv'!$;<4!y&0!$X'4!2S\$!$@+?jQ2BQ=|O!$>l:6flQ>!#Cb3!$=rKn!u\Lo!u\J!$=@B!#3y'!$=>$9!#V;?!#QP,!#<j%!$=/$dp!#R[&\p!%R&0p!#o{$!#<jX!%RX/OOfwQ;ffsQ2Kfo!%6_3!$<~36!we77fmQ>!%sP5!$<~;n!w,-!wWJ!$<~>~!$<~1Q=!#8D-Q:bp!#IatQ=qQ=v!#ID1:b!#Ib0=wO3f>!#Hv,5!#Hv:!#GwG:bO6p!#HfAyf1Q!#D4$pB!#D,2S>3!#D0N:dp!#D0~!#D0F>4!#D0,!xA5Q2DQ>4!#D07p!#PD95fkQ=}!#B{8!yM1!#ED08fnfvfrp+023p!%kr&kp+0!s}$1_p+01[p+01Wp+01Sp!:+C&Kp!-ru,fzp+02X!yR&=vQ!#O/'Uf2f@f?f3!#>k%f!y75y!tU$Q!x2?!th-!#I</!tqC!x2Z!uM,OOfvQ;ffrQ2Kfn!x//5!x/9!v{2!x7$5!#IAN>!#IAl!t05p+04=p+03]p+03\p+03[p!$Mh/m!w'$fSfKf3f8O<i3x4Hrd!,b+$xi3y5Hfr0!s5%y!s+$!uK'!'?'$fFO7i3z3Ee!-GL$zi3{3PM!sW%{i3|3ZZ!s3%|i3}3ZS!s3%}!s+$ci3~4Hpm!&9M$~i403Hc!s3$40!#['C413MI!sS%1!sSE24STK!sT%2!#[YC433FR!sS%3!#_7'!sS6212|Q<{g035dS>6Q;b!-os~!-os]!7fg2;!s+:2Q18!3F'/>7!s518O2S>9!-P\&>:!tKA>9!29aS!t0%;Q2QQ>8!-As%!29lq!770%;b!t,&e!w{62jQ>8Q2UO2Q>;Q2w!sb&2n!s='S><O2S>=!#Il-!,pz<<!st+!7F\+U!%'?$>>O1S>?!s<&>8Q!7F_%UQ7?!t;,@O2Q><!7FZ+Q7B!sC%Q7CQ2teS>!/8|%>=!vY$<!:g:&5aQ7F!sn,BeQ>B!,rZ:2wf8!-YX/>CQ7Jf9!-YX$>D!7F3-=!sO/Q<5f>!,d}$!-ZL,C!sI07MfD!,eH&!%>&6!%>0+g0378S>E!,eY'7d!s-%8MQ1I!#\W'2Q;9!,eX&>!7t\044!:<w'43O2O3Q4NQ4SQ4T!#IS&!%>|&S>F!,eZ7!,ef67!7tV%6O2S>GO4f7!,eM,!,f',!s=-S>H!,f-4!s{03!s{&7O2S>I!s{27!2b0+!s=-!,fWF!s=9g038nS>J!#3MU!#3G$lO2S>KQ6N!2EC+O6S>L!,f^+!sk?;?Q6N!%BG%!%BD$>K!2`_+4!,~4$3!2`q,<O1S>MO2S>N!7$A,!2c4Y6Z!uYB!2N$$!-^i&O7S>O!t9D!s=9!w$W4I!vu4P!vuI>9!vu34!2cI&4WO2S>QO3!7MX$!v`L!uM::!s_D!#:%D!w#+!%Gr+TO8S>R!teE!2f`a>N!w$0!,o>p!ypB!xI0!2fE&>S!,nHZ!s+$ti444__x6pB0144i454__x7!s4$!7wi$Q!#6g;7>g00P>S>T!#9F%1wQ1If4!#9t&lf7!710$!#9g&S>UQ1Bf8!8I;%UO2O2S>VQ>>Q!sj'S>W!#:d4f8!7Ry%>X!#:Z'!#<@,!7S5+S>Y!tY'WQ4Yf6!#Yz%If9!%uJ$1Wf8!7R#$!7x^$6]Q6^!#_g:S>Z!sA;pB!%MdB44!s+$!#`H$Qf0Q>=Q7@Q>@Q2o!,q7;><f<f>f?fD!%Mm'4HspE!%Mt1@!#@Y+!%wV%!#@_$!-+KI!v}%<!v0$!#y_$J!s+$!-'r$?!sM$!-i'Y!s+$!836&2nQ;b!#@@$!t9$O3O!'%d,59p!#Z\&O!#[X>!$pJ-!#O-$!7@U+!,by%!#NpU!&iI&OOfMQ<{fIQ2Kf!$X|/!#MJ$!#Mb%!#IdD64Hfr!#Ie$6!#~@GT!#J3>!sz%74Hf!#L9%7!szCf|!,iJ&!$'F,!t$<82!#MF$48!$#n<!sR'93!tS'9!sSE:2F!sR%:!sRE;2!#3}%;!sRE<2!8,$$4<!sRE=2!8,b$4=!sRE>2!:c0$4>!sRE?2e!#5o$?!sRE@2e!uR%@!sREA2e!uR%A!sREB2e!uR%B!sREC2e!uR%C!sRED2e2!sR$D!sREE2e!{%$4E!sRC!s+$U!sxEF2!:gd$4F!sREG2!;-Z$4G!sREH2x!s2$4H!sR=i4I5Hpost!sO$I!sa$Ri4J3s2'!s9$J!s9$VO:pB213ei4K5Hfr03pB214!#62$fi4L3PM!s9%Li4M3ZZ!s3%Mi4N3ZS!s3%Ni4O4Hfr!w\%O!s~$!uh+!$6'6212|!#\E$JO6!t8$Gi4P3MI!sh%Pi4Q3WM!s3%Q!uY+!#Wf;R3MU!sS%R!sSC!s+$G!tj?!sy%S4STK!sz%S!w&7!sT1T3FR!sS%Ti4U2j!s2%!y7D!t#EV3H!/L7$4V!sSCft!#6#LpB012!}xFW2w!~L%W!sREX2w!~L%X!sREY2w!~L%Y!sREZ2w!vm%Z!sRE[2d!#4x$[!sRE\2d!uR%\!sRE]2d!uR%]!sRE^2d!uR%^!sRE_2d!uR%_!sRE`2d!#3R$`!sREa2d!#3R$a!sRC!s+$!#6rEb2w!tL%b!sREc2w!tL%c!sREd2w!s2$4d!sR=i4e3Ha!#4v$!#@L$AO:i4f4Hrd2pB214fi4g5Hfr0!s5%gpB213!7qT$!#g'&!#eh,4h3Ec0!sP$hi4i3PM!s]%ii4j3ZZ!s3%ji4k3ZS!s3%ki4l3GH!s3%!-Gb$Di4m3Hc!v3%!$CE+!#3W;n3MI!sS%n!sSEo4STK!sT%o!v67!sT1p3FR!sS%!$CD'!#eg;80Q>6Q3r!#eb~!#ebm!s%'!#eA2[O2S>\!#eA']!#R;A\!#eAT!t0$^Q2QQ>[!#eAw3r!#eA$3r!#eAA[!#eA%^!#eA0!s=%S>_O2S>!<J,/!#e53!sh'!#dw'[!#dw0!sq'aO2Q>_!#dw1[Q2UQ!#dp'`!v0$_!#dp1!sg'beQ>b!#dp:>CQ7JQ!#dX0>!#d52?!#d5C!#bsO!#al32Q!#bT6<!#b8<!s1%>G!#bC2!#bEZQ!#aG_>QO3Q!#a#O!#`6\!#_HJ\!#_H;1;Q>M!#c?&!#_Jf!8uv+!#^Q/!#[rbpB014!#=K$!#[bB>UQ>VQ!#Zk+[Q!#ZZ-^Q!#ZG'!#YZp`Q7@Q>a!#YZ?_f9f;f<f?!#YZJ!#4H%!#4T$!#YH=_!#YHp!#Y<+3r!#Y<2!/cM=1!-@Q@1!/cMG!2zy5!#Y}~!#Y}$80!#Y}47!#@W$9i4q3Hk!#=T$!$YED4r4Hfr!sT%!$YFH:!#>P>!sz%s4Hf!#@V%s!szC!#Z+N!w?$!#UQEt3!tM't!sSEu2F!sR%u!sREv2v!#IX$v!sREw2v!#IX$w!sREx2v!#33$x!sREy2v!#IX$y!sREz2c!#L+$z!sRE{2c!uR%{!sRE|2c!uR%|!sRE}2!#^R%}!sRE~2c!uR%~!sRD502!xR%50!sRE12c!yS$51!sRC!s+$!#^xD522v!tL%2!sRE32v!tL%3!sRE42v!s2$54!sRA!#Yu$2Yi553s1'!sY$!wY$3=O:i562MCpB2156i573PM1!s3$7i583ZZ!s3%8i593ZS!s3%9i5:3Fr!s3%:i5;5Henv!s5%;i5<4MU1'!s4$<!#Y\'i5=3G!8?o$5=i5>3MI!u]%>i5?3WM!s3%!#a8+!#Kb:5@3MU!sS%@!sSC!sL$!#c3'!#Yc;5A4STK!sT%!#367!sT1B3FR!sS%Bi5C2j!s2%!#aBC!t#ED3H!;Tz$5D!sSC!#YcS!#SiD5E2u!sx$5!#b]Ci5F2u!yV$5!#b7D5G2u!~1$5!#b7D5H2u!~1$5H!sREI2b7!sR$I!sREJ2b!uR%J!sREK2b!uR%K!sREL2b!uR%L!sREM2b!uR%M!sREN2b!#37$N!sREO2b!zA%O!sRCpB012o!sxEP2u!tL%P!sREQ2u!tL%Q!sRER2u!s2$5R!sRA!#Y\$2[O:i5S3G!8Ky$5S!s+%i5T2MI!s2$Ti5U3STK!s3$UO7i5V4HA6!w+%Vi5W3HA!t?%!#av+!#g49i5X3Ezn!sS$Xi5Y3Hfd!s3$Y!s`?!uM%Z5Hwant!sU$Z!sUE[4Ea!4&u$5!#a]7!sT1\4Ehow!sT$\!sT?!u;%]3Lc!sS%]i5^5Lcsep!s5$!#aC'!#Bf;5_6Labov!wB$5_!sVE`5Lmono!sU$`!sUEa6Ltrans!sV$a!sVEb5Lrefl!sU$b!sUEc4Lloc!sT$c!sTEd4Lpo!v8%d!sTEe5Lpush!sU$e!sUEf4Low!xO%f!sTEg5Lperm!sU$g!sUEh4L!xB'h!sTEi4Lstk!sT$i!sTEj3Lmi!sS$j!sS=i5k1L!}$$ki5l3Hf!w;%!#bt$W!s+$!/i1$`!s+$!8^n$b!s+$!sP$2!3SH$!~A%!8L'$g!s+$!v~$2!;jt$!9gB$!u/$2!t$$2mo").
Qed.

End Paths.

(* ------------------------------------------------------------------------- *)
(* gz_look                                                                   *)
(* ------------------------------------------------------------------------- *)

Theorem gz_look_ok :
  gz_look_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame rd_eof.
Proof.
  unfold gz_look_stmt, gz_contract, call_contract. intros g file Hhave.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as ([Hf Ha0] & Hmode & Her & Hrok).
  pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. subst file. subst a0.
  destruct (law_img _ _ _ _ _ _ _ Henv) as [Hlo0 Hsp63].
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hbelow.
  change (fp_of addr (owned dblocks iblocks (Some g))) with (gz_fp addr dblocks iblocks g) in Hbelow.
  assert (HAlo : addr (g_self g) + GZ_STATE_SIZE <= lo).
  { rewrite Forall_forall in Hbelow. exact (Hbelow _ (in_gzfp_self addr dblocks iblocks g)). }
  change (wz (gzio_pc FGz_look)) with (wz GZ_LOOK).
  destruct (Z.eq_dec (g_size g) 0) as [Hz0|Hnz0].
  - destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                      p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    destruct (Her g eq_refl Hmode) as (_ & _ & Eain & _ & _ & _ & _ & _ & _ & Hzn & _).
    rewrite Eain in Hzs. unfold gz_zstate in Hz. rewrite (Hzn Hz0) in Hz. destruct Hz as [jz Hz].
    destruct Hmem as (_ & _ & _ & Hpath & Hmsg).
    eapply pl_z; eassumption.
  - eapply pl_nz; eassumption.
Qed.

End Look.
