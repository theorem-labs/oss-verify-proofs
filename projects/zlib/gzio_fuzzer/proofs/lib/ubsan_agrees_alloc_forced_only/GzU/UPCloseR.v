(* SPDX-License-Identifier: MIT *)
(** * GzU.UPCloseR — U4, on the UBSan image ([usegs]), ported from GzR.PCloseR — gzclose_r's contract (step c4)

    [GzReadContracts.gzclose_r_stmt] on gzio's image, from the segments of [GzR.RCloseR] and the callees'
    contracts: [GzCallees.free_spec], [GzReadCalls.iend_spec] and [GzReadCalls.close_rd_spec], and
    gz_error's [GzContracts.gz_error_stmt2] (no message when msg = NULL).
    A read handle: inflateEnd, free(out), free(in) (when [size <> 0]), gz_error(state, Z_OK, NULL),
    free(path), close(fd), free(state); the gz layer owns nothing after.  NULL or a write handle:
    Z_STREAM_ERROR, nothing touched. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts GzEnvLaws
  GzCallees GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzI Require Import GiKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts GzReadCalls GzRFrame RLook RCloseR PAvail PFetch.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU UTrap UGiPcs UReadCalls URCloseR UReadKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_UPCloseR () := KReplay.lz_vm "#$T`I47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!tw,4Init9Datatypes6option00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!tAG1C;9OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3GzU8UPCloseR6!s,%5Paths7pcr_invK!uR;4list02!ur<4prod!wJ/!sF81C9!u?h2Gz6GzDefs6g_self!s~t=GZ_STATE_SIZEC!uM;3fstI!vRA0!ujwpathC56Stdlib6ZArith6BinInt1Z3add!tCt4zlen!u~=snd!}6>Z!|i/!vD8!y0u4g_f!u}k3Lib4Step8rw_cells!t#kGzU6UImage5usegs!u}m5GzRel7gz_hea!x~u5x_pos!s}t3g_x!|?wmode!#4'wiz!s~xwant!s~t8g_direc!t$u7g_level!t#t:g_strategy!#92xek!#4f?1!}Gtpad0_14!#4Hm2FP4frm!#9_m9GzEnvLaws8env_laws!#;+15Logic3and!#;#k3Lib3Mem7mem_inv!s}n5Frame3stkC!#Dv?;bv_unsigned!ug,5Lists7ListDef6Forall00!v082or00!#=0;2le!yfs5fp_ofI4!t@&7Sorting;Permutation!s2/!wtp!vu%5munch!s}uwmono!w'9ex!u>v3ivl!s{t7outside!u>:q!u>l4Spec5Monad5implMI!#6,r4gzst00C:!vAi!#KR58pcr_tai!#9=m;GzContracts7gz_post!t+y5owned!t&y3gzw!#Ie<opp!sC=po!s`=2l!v&k3GzR?GzRead!u'+8rd_afterK!#S7B!#Ist7GZ_READ!tID2!~Pn6MState2MS!#4JtmkR!#:Y@7Z_to_b!#;|k!}U$R!}N%:PC_GCR_ERR!#Ac?3!tKw<gcr_err_par!#F7t5g_err!s}j6Common8PropExec7seg_rom!v5w9gcr_frameC!#9Q66eq_ind!~v=sub!#\D~!#\D+sp'C!#@+&9micromega9SatDivModCZ_mod_nonneg!s,&!u,<6modulo!sF<>pow_pos!sn&!#<d74True!#C'=:pow!sf&K!#=L:1!#[;;:comparison!t2>7!sL%eI!v85:ZM!s1';!s\%!wa$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#^P<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!t^G4K!v<A1!v{<8B!um&C!yL@CZ!sT$Checker_sou!wX?bool!#f6>!sF$1!t@A=!t@0C!zH<4find!#4]78!#4]$_r!#G4t9implM_evt!#7,v6gcr_a!t%x<!#<d%FPATH!t/n6UGiPcs7GI_FREE!u1w?!v4$fter_errorK!yU@!#5=/2!|wD5Psatz06!sOK!#hI<3nat!sEC1!u2N1!#7I?3!sD@1!#7IE8!#43H5!sMI3K!#Lvxgz_fn0T!#5`D7I!#u~9?!s<2>Riscv!sE+=machine_state00!#@V~!#@V,eg!#RY}@pcr_!#4X$gbind'!#Fhl5GzOps5gfree!#6]t1M!txub!#?&>3sum!#vSn!tC%7c_close!s~s4gret!yN~!zY$va!#Y$y=call_c!s5&!#8xm5GzPcU@!s_$callee_pc_u!#4@x9gz!t3&0<!#z`<app!|+u:!~1%mono!#A-75proj!$'e~!$'e$:!#NG$_mo!#{Xn!#X>%6ret_pc!z@y5keeps!v?~!v?%>p!#@?'cal!#g,kGzR6PAvail>pa_!uA$!#~}$!#Pg8or!#H8,!#n4$4List2InI!#@3?!#Pw<6of_nat!#Hb5;ZifyClasses;rew_iff_rev!sQB5mkrel!#I;8!sh%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~E!~8m3Lib5Cells:!x5$!#~=q!#r0$<!$'9%!t'%<!{`~aths4Head6!~~$5!~zu;!~z%_even!#F_E5!#Y#<div_mo!#PL83not!#^$<mul!sC=div!sC<=mod_pos_bou!$4M-!#[8=2!~78!#\`$1!v}n9LiaTuning9zify_done!#KoM3!#MRJ4!#I<=3Pol!#K}G7!#J%D5!smF3!#`\75False!$;lvb_data!s~t4g_in!#3:r:msg!sE%!$6Qt6x_hav!#5=s8!u%$ddr!#=s~Paths6pcr_pm!#IQr8gz!#X+$!y9uZ_OK!#H<m!#Z6';!#\A&OUT!t-w!#s/&FIN!t,wB!#\E+free_out!yS~!yS%<!yS%_!$-c$!t<~!t<0!#Ft$!ynl7Gz!$/z$in_fp!#ES;2!#?T~!#?T22".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Lemma pcr_disj_forall : forall (L : list (Z * Z)) a n,
  Forall (fun jv => a + n <= fst jv \/ snd jv <= a) L -> disjoint_from L a n.
Proof.
  induction L as [|[x y] L IH]; intros a n H; cbn; [exact I|].
  inversion H as [|? ? H1 H2]; subst. cbn [fst snd] in H1. split; [exact H1| exact (IH a n H2)].
Qed.

Lemma pcr_disj_tail : forall l1 l2 : list (Z * Z), ivs_disjoint (l1 ++ l2) -> ivs_disjoint l2.
Proof. induction l1 as [|iv l1 IH]; intros l2 H; [exact H|]. cbn in H. exact (IH l2 (proj2 H)). Qed.

Section CloseR.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Variable stack_of : gz_fn -> Z.
Variable cstack_of : gz_callee -> Z.
Variables (end_stack close_stack : Z).
Hypothesis Hs64 : 64 <= stack_of FGzclose_r.
Hypothesis Hse : 32 + end_stack <= stack_of FGzclose_r.
Hypothesis Hsf : 32 + cstack_of CFree <= stack_of FGzclose_r.
Hypothesis Hsg : 32 + stack_of FGz_error <= stack_of FGzclose_r.
Hypothesis Hsk : 32 + close_stack <= stack_of FGzclose_r.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Hypothesis Halign : law_owned_align addr env.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable rd_eof : St -> Z -> Prop.
Hypothesis LAWS : env_laws usegs addr env frame client.
Hypothesis law_img : forall c s m O sp tp lo, env c s m O sp tp lo -> 0x3fae0 <= lo /\ bv_unsigned sp < 2 ^ 63.
Hypothesis law_below : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => snd iv <= lo) (fp_of addr O).
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis rd_frame : forall c s s' m m' sp X fd, frame c s s' m m' sp X -> rd_eof s fd -> rd_eof s' fd.
Hypothesis FREE : free_spec usegs gops gzio_callee_pc_u cstack_of addr env frame.
Hypothesis IEND : iend_spec usegs gops end_stack addr zri iblocks env frame.
Hypothesis CLOSE : close_rd_spec usegs gops close_stack addr env frame rd_eof.

(** gz_error with the "no message when msg = NULL" conjunct ([GzContracts.gz_error_stmt2]). *)
Hypothesis ERR : gz_error_stmt2 usegs gops gzio_pc_u stack_of addr env frame.

Local Notation gzh := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation own := (owned dblocks iblocks).

Lemma pcr_implM_gbind' : forall {A B} (x : @M St A) (f : A -> @M St B) s Q ms,
  implM usegs x s (fun a s' ms' => implM usegs (f a) s' Q ms') ms -> implM usegs (gbind gops x f) s Q ms.
Proof using gbind_mbind. intros A B x f s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'. Qed.

Lemma pcr_implM_gret : forall {A} (a : A) s Q ms, evt usegs (Q a s) ms -> implM usegs (gret gops a) s Q ms.
Proof using gret_mret. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

Ltac laws :=
  let L := fresh "L" in
  pose proof LAWS as L;
  unfold env_laws, law_mem_inv, law_stk, law_stack_sep, law_perm, law_own_write, law_push, law_pop, law_frame_local,
         law_frame_refl, law_frame_trans, law_frame_mono, law_frame_above, law_client_sep, law_client_write in L;
  destruct L as (Lmi & Lstk & Lsep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).

(** gzclose_r's result: Z_ERRNO if close failed, else Z_BUF_ERROR if that was the last error, else Z_OK. *)
Definition pcr_val (g : G) (rr : Z + Z) : Z :=
  match rr with inr _ => Z_ERRNO | inl _ => if g_err g =? Z_BUF_ERROR then Z_BUF_ERROR else Z_OK end.

(** close's C result. *)
Definition pcr_rc (rr : Z + Z) : Z := match rr with inl _ => 0 | inr _ => -1 end.

(** gzclose_r after gz_error returned [g1]. *)
Definition pcr_tail (g g1 : G) : @M St (option G * Z)%type :=
  gbind gops (gfree gops (Some (fst (g_path g1)))) (fun _ =>
  gbind gops (c_close gops (g_fd g1)) (fun rr =>
  gbind gops (gfree gops (Some (g_self g1))) (fun _ =>
  gret gops (None, pcr_val g rr)))).

Lemma pcr_model_nz : forall (g : G) (pi po : ptr) (i : IS) s Q ms,
  g_mode g = GZ_READ -> g_size g <> 0 -> s_z (g_strm g) = ZInf i ->
  b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po ->
  implM usegs (gi_end gops i) s (fun _ st1 ms1 =>
    implM usegs (gbind gops (gfree gops (Some po)) (fun _ => gfree gops (Some pi))) st1
      (fun _ st2 ms2 => implM usegs (gbind gops (gz_error gops g Z_OK None) (pcr_tail g)) st2 Q ms2) ms1) ms ->
  implM usegs (gzclose_r gops (Some g)) s Q ms.
Proof using gbind_mbind gret_mret.
  intros g pi po i s Q ms Hm Hsz Ez Ein Eout H. unfold gzclose_r. rewrite Hm.
  replace (negb (GZ_READ =? GZ_READ)) with false by reflexivity. cbv iota.
  replace (negb (g_size g =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hsz); reflexivity). cbv iota.
  rewrite Ez, Ein, Eout. cbv iota.
  apply pcr_implM_gbind'. apply pcr_implM_gbind'. apply pcr_implM_gbind'.
  eapply implM_mono; [exact H|]. intros u st1 ms1 H1. cbv beta.
  apply pcr_implM_gret. apply evt_done. exact H1.
Qed.

Lemma pcr_model_z : forall (g : G) s Q ms,
  g_mode g = GZ_READ -> g_size g = 0 ->
  implM usegs (gbind gops (gz_error gops g Z_OK None) (pcr_tail g)) s Q ms ->
  implM usegs (gzclose_r gops (Some g)) s Q ms.
Proof using gbind_mbind gret_mret.
  intros g s Q ms Hm Hsz H. unfold gzclose_r. rewrite Hm, Hsz.
  replace (negb (GZ_READ =? GZ_READ)) with false by reflexivity. cbv iota.
  replace (negb (0 =? 0)) with false by reflexivity. cbv iota.
  apply pcr_implM_gbind'. apply pcr_implM_gret. apply evt_done. exact H.
Qed.

Section Paths.
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (lo : Z) (sE : St) (mE : mem) (g : G).
Local Notation A := (addr (g_self g)).
Hypothesis HenvE : env c sE mE (own (Some g)) sp tp lo.
Hypothesis HlenE : lo <= bv_unsigned sp - stack_of FGzclose_r.
Hypothesis HspE : bv_unsigned sp mod 16 = 0.
Hypothesis Hlo0 : 0x3fae0 <= lo.
Hypothesis Hsp63 : bv_unsigned sp < 2 ^ 63.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis HA0 : 0 < A.
(** UBSan: the handle is 16-aligned (UTrap.handle_align), for gzclose_r's alignment check. *)
Hypothesis HAal : A mod 16 = 0.
Hypothesis Hgok : gz_ok g.
Hypothesis Hmode : g_mode g = GZ_READ.
Hypothesis Her : gz_er (Some g).
Hypothesis Hdisj : ivs_disjoint (gz_fp addr dblocks iblocks g).
Hypothesis Hrng : Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g).

Local Notation Q := (gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c sE mE lo [] []
                       (fun r : option G * Z => own (fst r))
                       (fun r s' m' a0' => a0' = gzw (snd r) /\ - 2 ^ 63 <= snd r < 2 ^ 63
                          /\ rd_after usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof A (fst r) s' m'
                          /\ (forall g0, Some g = Some g0 -> g_mode g0 = GZ_READ -> fst r = None))).

Local Notation PP := (addr (fst (g_path g))).
Local Notation PN := (zlen (snd (g_path g)) + 1).

Lemma pcr_sp' : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp - 32.
Proof using HA0 Hsp63 Hlo0 HlenE g lo addr Hs64 stack_of IS DS ptr. rewrite unsigned_lit; lia. Qed.

Lemma pcr_sp_mod : bv_unsigned (wz (bv_unsigned sp + -32)) mod 16 = 0.
Proof using HA0 Hsp63 Hlo0 HspE HlenE g lo addr Hs64 stack_of IS DS ptr.
  rewrite pcr_sp'. rewrite <- (Z.mod_add (bv_unsigned sp - 32) 2 16) by lia.
  replace (bv_unsigned sp - 32 + 2 * 16) with (bv_unsigned sp) by lia. exact HspE.
Qed.

(** Between gzclose_r's calls: what the gz layer owns, the client framed since the entry, the frame. *)
Definition pcr_inv (st : St) (m : mem) (O : list (ptr * Z)) : Prop :=
  env c st m O (wz (bv_unsigned sp + -32)) tp lo /\ frame c sE st mE m sp [] /\ gcr_frame m sp ra s0 s1 s2.

Lemma pcr_after_call : forall st st' m m' O O',
  pcr_inv st m O -> frame c st st' m m' (wz (bv_unsigned sp + -32)) [] ->
  env c st' m' O' (wz (bv_unsigned sp + -32)) tp lo ->
  pcr_inv st' m' O' /\ stk usegs m' lo (bv_unsigned sp + -32) /\ mem_inv usegs m'.
Proof using HA0 Hsp63 Hlo0 HlenE g LAWS client addr Hs64 stack_of IS DS.
  intros st st' m m' O O' (Henv & Hfr & FR) Hfr' Henv'. laws.
  split; [split; [exact Henv'| split]|].
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st' m m' sp (wz (bv_unsigned sp + -32)) [] [] Hfr'
                                            ltac:(rewrite pcr_sp'; lia) (fun x H => H))).
  - unfold gcr_frame in FR |- *. eapply pa_rw_cells_eq; [exact FR|]. intros x Hx.
    eapply Labove; [exact Hfr'| rewrite pcr_sp'; lia| exact I].
  - split.
    + pose proof (Lstk _ _ _ _ _ _ _ Henv') as S. rewrite pcr_sp' in S.
      replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in S by lia. exact S.
    + exact (Lmi _ _ _ _ _ _ _ Henv').
Qed.

Lemma pcr_seg : forall st m m' O, pcr_inv st m O -> munch [] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  gcr_frame m' sp ra s0 s1 s2 -> pcr_inv st m' O.
Proof using HA0 Hsp63 Hlo0 HlenE g LAWS client addr Hs64 stack_of IS DS.
  intros st m m' O (Henv & Hfr & _) MU WM MI FR. laws.
  assert (MU' : munch ((lo, bv_unsigned (wz (bv_unsigned sp + -32))) :: fp_of addr O) m m').
  { eapply munch_weaken; [|exact MU]. intros x _. exact I. }
  destruct (Lown c st m m' O _ tp lo Henv MU' WM MI) as [Henv1 Hfr1].
  split; [exact Henv1|]. split; [|exact FR].
  exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp (wz (bv_unsigned sp + -32)) [] [] Hfr1
                                          ltac:(rewrite pcr_sp'; lia) (fun x H => H))).
Qed.

(** The path's bytes, which gz_error reads. *)
Definition pcr_pm (m : mem) : Prop := u8arr usegs m PP (gz_bytes (snd (g_path g) ++ [0])).

Lemma pcr_pm_keeps : forall m m' K, pcr_pm m -> keeps usegs K m m' -> In (PP, PP + PN) K -> pcr_pm m'.
Proof using sp.
  intros m m' K Hp HK Hin. unfold pcr_pm in *. eapply GzCall.u8arr_agree; [exact Hp|].
  eapply keeps_agree_iv; [exact HK| exact Hin| lia|].
  unfold gz_bytes. rewrite length_map, length_app. cbn [length]. unfold zlen. lia.
Qed.

Lemma pcr_pm_munch : forall m m' W, pcr_pm m -> munch W m m' -> wmono usegs m m' -> disjoint_from W PP PN -> pcr_pm m'.
Proof using sp.
  intros m m' W [Hb Hw] Hmu Hwm D. split.
  - eapply bytes_at_transport; [exact Hb| exact Hmu|]. unfold gz_bytes. rewrite length_map, length_app.
    cbn [length]. replace (Z.of_nat (length (snd (g_path g)) + 1)) with PN by (unfold zlen; lia). exact D.
  - eapply wr_at_transport; [exact Hw| exact Hwm].
Qed.

Section Head.
Variables (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte).
(** The head as the handle has it, and as gz_error leaves it ([x.have], err, no message). *)
Local Notation hd0 :=
  (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g)
           inp outp (g_direct g) how start eof past (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g)
           (msg_addr addr g) (pad0_14 g pad0) pad1).
Local Notation hde h e :=
  (gz_head h nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g)
           inp outp (g_direct g) how start eof past (g_level g) (g_strategy g) rst skip (g_seek g) e 0 (pad0_14 g pad0) pad1).

(** close returned: free(state), and gzclose_r's return. *)
Lemma pcr_s6 : forall (rr : Z + Z) (st : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 x9 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  pcr_inv st m [(g_self g, GZ_STATE_SIZE)] -> frm0 fc ->
  implM usegs (gbind gops (gfree gops (Some (g_self g))) (fun _ => gret gops (None, pcr_val g rr))) st Q
    (MS (mkR (wz PC_GCR_CLOSE) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) x9 (wz (pcr_rc rr))
             a1 a2 a3 a4 a5 a6 a7 (wz (gcr_err_part (g_err g))) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GCR_CLOSE) fc None m (seg_rom usegs)).
Proof using HA0 Hsp63 Hlo0 HspE HlenE HenvE FREE LAWS client Hsf Hs64 cstack_of stack_of gbind_mbind gret_mret.
  intros rr st m F fc t0 t1 t2 x9 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Hinv Hfc. laws.
  pose proof Hinv as (Henv & Hfr & FR).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite pcr_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  eapply implM_evt.
  { eapply gcr_after_close with (A := A) (lo := lo) (rc := pcr_rc rr); first [exact FR | exact STK | exact MI | lia]. }
  intros ms1 H1.
  destruct H1 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                  -> & FR1 & STK1 & MU1 & WM1 & MI1).
  pose proof (pcr_seg st m m1 _ Hinv MU1 WM1 MI1 FR1) as Hinv1.
  apply pcr_implM_gbind'.
  pose proof (FREE [] [] (g_self g) GZ_STATE_SIZE) as FC. unfold call_contract in FC.
  eapply implM_mono.
  { change (wz GI_FREE) with (wz (gzio_callee_pc_u CFree)).
    eapply FC; [exact (proj1 Hinv1)| cbv beta; reflexivity| rewrite pcr_sp'; lia| exact pcr_sp_mod| exact Hfc]. }
  intros u st2 ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & _).
  cbv beta. apply pcr_implM_gret.
  rewrite ret_pc_even by (unfold PC_GCR_FST; lia).
  destruct (pcr_after_call st st2 m1 m2 _ _ Hinv1 Hfr2 Henv2) as ((Henv2' & Hfr02 & FR2) & STK2 & MI2).
  eapply evt_mono.
  { eapply gcr_after_free_state with (A := A) (lo := lo) (rc := pcr_rc rr) (err := g_err g);
      first [exact FR2 | exact STK2 | exact MI2 | (unfold pcr_rc; destruct rr; lia) | lia]. }
  intros ms3 H3.
  destruct H3 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 &
                  -> & MU3 & WM3 & MI3 & STK3).
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc2|].
  unfold gcr_frame in FR2.
  pose proof (pf_frame_stk m2 lo (bv_unsigned sp) 32 _ STK2 FR2 eq_refl ltac:(lia)) as STKt.
  pose proof (Lpop c st2 m2 _ sp (wz (bv_unsigned sp + -32)) tp lo sE mE _ Henv2' HenvE ltac:(rewrite pcr_sp'; lia)
                ltac:(rewrite pcr_sp'; exact STKt)) as Henv4.
  assert (MU3' : munch ((lo, bv_unsigned sp) :: fp_of addr ([] ++ [])) m2 m3).
  { eapply munch_weaken; [|exact MU3]. intros x _. exact I. }
  destruct (Lown c st2 m2 m3 _ sp tp lo Henv4 MU3' WM3 MI3) as [Henv5 Hfr5].
  split; [exact Henv5|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr02 Hfr5)|].
  split; [apply keeps_nil|].
  cbn [fst snd]. split; [|split; [|split]].
  - rewrite pa_gzw_wz. unfold pcr_rc, pcr_val, gcr_result. destruct rr; reflexivity.
  - unfold pcr_val. destruct rr; [destruct (g_err g =? Z_BUF_ERROR)|]; unfold Z_BUF_ERROR, Z_OK, Z_ERRNO; lia.
  - unfold rd_after. split; [exact I|]. split; intros g0 E; discriminate E.
  - intros g0 _ _. reflexivity.
Qed.

(** free(path) returned: close(fd), then [pcr_s6]. *)
Lemma pcr_s5 : forall (h e : Z) (st : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  pcr_inv st m [(g_self g, GZ_STATE_SIZE)] -> rd_eof st (g_fd g) -> rw_cells usegs m A (hde h e) -> frm0 fc ->
  implM usegs (gbind gops (c_close gops (g_fd g)) (fun rr =>
                 gbind gops (gfree gops (Some (g_self g))) (fun _ => gret gops (None, pcr_val g rr)))) st Q
    (MS (mkR (wz PC_GCR_FPATH) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) x9 a0 a1 a2 a3 a4 a5 a6 a7
             (wz (gcr_err_part (g_err g))) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GCR_FPATH) fc None m (seg_rom usegs)).
Proof using Her Hmode Hgok HA0 Hsp63 Hlo0 HspE HlenE HenvE CLOSE FREE LAWS client Hsk Hsf Hs64 close_stack cstack_of stack_of gbind_mbind gret_mret.
  intros h e st m F fc t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Hinv Hrd GH Hfc. laws.
  pose proof Hinv as (Henv & _ & FR).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite pcr_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  pose proof Hgok as (_ & _ & _ & _ & Okfd & _). unfold in_int in Okfd.
  destruct (Her g eq_refl Hmode) as (_ & _ & _ & _ & _ & _ & _ & Hfd0 & _).
  eapply implM_evt.
  { eapply gcr_after_free_path with (A := A) (lo := lo) (have := h) (nxt := nxt) (pos := x_pos (g_x g))
      (mode := g_mode g) (fd := g_fd g) (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g)
      (inp := inp) (outp := outp) (direct := g_direct g) (how := how) (start := start) (eof := eof) (past := past)
      (level := g_level g) (strategy := g_strategy g) (reset := rst) (skip := skip) (seek := g_seek g) (err := e)
      (msg := 0) (pad0 := pad0_14 g pad0) (pad1 := pad1);
      first [exact FR | exact STK | exact GH | exact MI | lia]. }
  intros ms1 H1. unfold gcr_at in H1.
  destruct H1 as (u0 & u1 & u2 & x9' & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                  -> & Hb0 & FR1 & STK1 & GH1 & MU1 & WM1 & MI1).
  subst b0.
  pose proof (pcr_seg st m m1 _ Hinv MU1 WM1 MI1 FR1) as Hinv1.
  apply pcr_implM_gbind'.
  pose proof (CLOSE [(g_self g, GZ_STATE_SIZE)] (g_fd g) ltac:(lia)) as CC. unfold call_contract in CC.
  eapply implM_mono.
  { change (wz GI_CLOSE) with (wz GZC_CLOSE).
    eapply CC; [exact (proj1 Hinv1)| cbv beta; split; [exact Hrd| reflexivity]| rewrite pcr_sp'; lia|
                exact pcr_sp_mod| exact Hfc]. }
  intros rr st2 ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres).
  cbv beta. rewrite ret_pc_even by (unfold PC_GCR_CLOSE; lia).
  destruct (pcr_after_call st st2 m1 m2 _ _ Hinv1 Hfr2 Henv2) as (Hinv2 & _ & _).
  assert (Ec0 : c0 = wz (pcr_rc rr)).
  { destruct rr as [v|v]; cbv beta iota in Hres; [destruct Hres as [_ E]; rewrite E; reflexivity|].
    rewrite Hres, pa_gzw_wz. reflexivity. }
  subst c0.
  exact (pcr_s6 rr st2 m2 F2 fc2 v0 v1 v2 x9' c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 Hinv2 Hfc2).
Qed.

(** gz_error returned (no message, the head as it left it): free(path), then [pcr_s5]. *)
Lemma pcr_s4 : forall (h e : Z) (st : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  pcr_inv st m [(g_self g, GZ_STATE_SIZE); (fst (g_path g), PN)] -> rd_eof st (g_fd g) ->
  rw_cells usegs m A (hde h e) -> frm0 fc ->
  implM usegs (pcr_tail g g) st Q
    (MS (mkR (wz PC_GCR_ERR) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) x9 a0 a1 a2 a3 a4 a5 a6 a7
             (wz (gcr_err_part (g_err g))) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GCR_ERR) fc None m (seg_rom usegs)).
Proof using Her Hmode Hgok HA0 Hsp63 Hlo0 HspE HlenE HenvE CLOSE FREE rd_frame LAWS client Hsk Hsf Hs64 close_stack cstack_of stack_of gbind_mbind gret_mret.
  ltac2:(KReplay.run1z (kr_t_UPCloseR ()) [] "#/=gp%1p%2p%3p%4p%5p'2p'3p'4g0000S10Q10p,2Stg000NS11g0011S12g001OS13Q!s%1g0024S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;g002YS1<Q11Q12Q16O1!s^%=pB1!tM$>g003;Q!t=$3gS1?!t4$!t+&@O1Q1;O2S1A!sh'8!s@%BQ1;!s%Pg004LS1CfCfBg0065S1Dg006US1Ep,3ptrQ10O2S1Fg0075S1G!s<+g007U!s4%p,2DSp,2ISp,1gO4S1Hg008mS1IO4S1JQ1DQ1FQ!sc1:LS1K!s7%g00:iS1LQ10O1g00;I!s~;MO3S1Ng00<aS1Og00=>!st%>TS1P!t,'!so%Q1MO3O2g00?1S1Q!v]%2S1RO4g00?OS1SQ1FO1S1TO3S1UO3S1VO3p,6rd_eoffDg00?o!tY;W!t%$AES1Xg00B^S1YfDp,4addrQ1HO1S1Zg00D6S1[fGp,3nxtg00ENg00Fe!s|9O1S1\g00H:S1]!tG;^Q1W!t6+NO1S1_g00IR!sV;`g00Jj!sD;ap,3inpp,4outpg00LB!sQ;bp,3howp,5startp,3eofp,4pastg00M\!s_;cg00O5!sD;dp,3rstp,4skipg00PQ!sQ;efFg00QiS1fg00RG!sN7!t_$d0O5S!s2'1OH!xa$S_S1hfCO1p,4LAWSg00U2Q1Y!~F$!sq+Cl!v{&p,3envp,5framep,6clientO8g00VOS1i!sS&2StQ1>!z4$!yd$j!|l'0!sh%f6f5f4f3f2f1f0O7S1kg00VjS1lQ1Yf5O2S1m!~W%i202lopB1120i212tp!s2$1i222s!s2%2i231O!s1$3i24!s`$124i251s!s1$5i261c!s1$6S1nQ!tv4!tn,Q!tX$XAS1o!tX$f1g00YVS1pQ1:f3O2S1qO4!ti%!tc%!t]%!tW%!tR%!tM%!tH%!tC'r!tCEZ@S1sQ1E!s7$0O2S1tQ1tg00ZaS1ug00[;S1vQ1P!sG%f0O3S1wf2O2Q1vQ!to%4O2S1xQ1K!sJ/yO2O2i272ivpB0127g00[WS1z!xO'!xJ$f4O3S1{O3!uSU|!uS8!uV,g00\mQ1Ff4f3O3!xq&8f7!xu$!xs$O7!s<&9!s>$!y3&O7S1}!t]+!tc8i282O'!s2$8!to=~!to5!wG0!tK&!t_-f0O7g00]XS20Q1DQ1tQ1G!vs&1Q1qO4Q1{O3f6f5O3g00^oS21Q1Yf7f6O3Q!{-%7O2!tG$!t'$;f:!uj+4O7!|S'!s>$:!un$6Q1SQ1tO1S22O7O2!up2!u|>!up%i292m!v&%9!u|623!u|A!v#-!tv%4f3!v#%Q1iQ1v!un%!z'%qQ1xO2S24O2Q!v?52!zL&5O2O4Q!y~36O3O3f8f7O3Q!vR%9f8!vR+9O2S25!tV&=f<!v:$!vT$O7!v/>!v52i2:3sp!v&%:!vB/!v<=6!}X>;!#A1&!s=%!tl&:!zl/!{$+;!yW&!s>$O7!}R,!x|$!s0$8O2S2!s5$oQ1Yf;Q27!s@&9O2O4!so&>!uu$!yM&!us=i2;2O!um%;i2<2m!s2%<i2=2s!s2%=!v9/!v2:!v+28!yB8;Q1L!z`&9Q10!xi60!u?&2O2S2:O4Q22O3!~V%!x[&5f4!|@$`FS2;!#3/%2!w,'2!#5e$0!|E19f2f7!zI'vf0!yo$2pB0120!s-&1!s-&3O2!|h+9f8!}$0!vY6>3lo!y<%>i2?1X!s1$?!v;-!yA8<!v;5;Q29!tG+4f3!xs$!#3N%!s{4!su2=!su0!s',!w<'!t,3!}T2!uf-!s>'!#6P%!s>&:!s@/!u~4!ti+i2@2m!x{%@i2A2m!t{%Ai2B2m!yM%Bi2C2s!sJ%Ci2D2s!sJ%Di2E2s!sJ%E!uM'>!uM5!y^-;Q29Q1Lg00``O1!uR25f4!u:%Q24!#96$b5S2?f3f0O2Q2?f5f1!#5v&i2F1x!tB$F!#6R/!}R%6!}P$!xh6G2X!xg%G!uz-!{}/!xh&i2H2s!sP%H!s+$!w}+@!uV?29Q1;!t^+7!#A#-!~r&q!|8&1O2!uJ%3Q2:O2g00cNS2AQ1=!u3$1f7f3O1!#=,,!x'1F!u5-!zq5!u%2B!#?l@0!#8P2!#<v'!#Cq'!vu$5!u=$5Q1s!~Z$tQ1u!uI$O!~G$2Q1y!#8u%wf4!}`+7!#8W37O3!uM1i2I1n!tz$Ii2J1!y`%J!s+$!#4k-!#4e=C!#=|>!s%'}!uD,:f9!uD+!#4{43Q1O!uv$2!#4w&!#:H$!#4w$:f9!#:T':!#>$->f=!z@,!}>->f=!#7y%9!t836Q1Of6!#;w%22O3!#>>A!xl'I!vAF!#4q7DO2S2EO2S2FO2S2GO2S2HO2S2IO2S2JO2S2KO2S2LO2S2MO2S2NO2S2OO2S2Pg00chS2Q!w-&YQ1EQ1<g00e@!#KE2O3S2RO1S2S!#FR$2Tg00fX!#K\$1gO2S2UfIg00h<S2V!#K@7!#K9-Q2Tp,2rap,2spp,2gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s!{S$s11p,1cp,2sEp,2mEp,2loQ22!s%$Tg00iZ!#Mj47dblocksp,7i!s0%Q1KQ!u[$f0O3O6i2K1r!{^$K!u&%!#8v'1iQ2AQ1;f0g00k6Q1P!s^&3O3S2WO1O3Q1i!#BQ$g00lPg00lmS2XQ1Q!#XA,2Y!s6$?!s%1!sB&ZO1S2[O1S2\O1S2]O1S2^O2S2_O1Q2!#TU$mJS2`Q2WQ2_O2!z}$g00mf!wI4!uj+!#Oh&zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&!vG5!#VK'Q1Z!vS,3O!#5r$CQ2RQ2AQ2Sg00oJS2aQ2R!y@%Q!s2$f0O2O3!va$0Q!#Uh4f1O4g00ol!sJ%2S!t1,6O3g011ES2bQ!zR%c!#4,2L2g!|T%LO2!#MK$M3a0'!x6$M!s+$9!s+$H!xH%OOS2dg011gS2eg013<S2fg014QS2gQ1:g0157O2S2hQ!s6$Q1O!#8C$!z}$O2S2ig016VS2jQ18O1S2kO2S2lO2S2m!{D,fEfDfC!si'ZO2S2nfBfAf@f?!#DT+Q!tA'74g018!#\v9O1O2S2o!|0R!#<;&OOfGQ2hfFQ2bQ1;O1S2pfHg019lS2qQ1YO1O7O7f0Q1nQ2P!{'$rQ2OQ!#32,2TQ2UfMQ2dQ2eQ2fQ2hQ!ud0IfHfGQ2nfF!uo%!ua,Q!u/U!v;&OOfKQ2hfJQ2pfLQ!tz2!tq$1iQ1|Q2N!tz5Q!tz=MfLfKQ2nfJ!u,%!u&,!tzV!u\&OOfOQ2hfNQ2pfP!tz3!tq$1iQ1~Q2M!tz5U!tz=QfPfOQ2nfN!u,%!u&,!tzV!u\&OOfSQ2hfRQ2pfT!tz3!tq$1iQ23Q2L!tz5Y!tz=UfTfSQ2nfR!u,%!u&,!tzV!u\&OOfWQ2hfVQ2pfX!tz2!tq%1iQ26Q2K!tz5]!tz=YfXfWQ2nfV!u,%!u&,!tzV!u\&OOf[Q2hfZQ2pf\!tz3!tq$1iQ28Q2J!tz5a!tz=]f\f[Q2nfZ!u,%!u&,!tzV!u\&OOf_Q2hf^Q2pf`!tz3!tq$1iQ2<Q2I!tz5e!tz=af`f_Q2nf^!u,%!u&,!tzV!u\&OOfcQ2hfbQ2pfd!tz3!tq$1iQ2=Q2H!tz5i!tz=efdfcQ2nfb!u,%!u&,!tzV!u\&OOfgQ2hffQ2pfh!tz3!tq$1iQ2>Q2G!tz5m!tz=ifhfgQ2nff!u,%!u&,!tzV!u\&OOfkQ2hfjQ2pfl!tz3!tq$1iQ2@Q2F!tz5q!tz=mflfkQ2nfj!u,%!u&,!tzV!u\&OOfoQ2hfnQ2pfp!tz3!tq$1iQ2BQ2E!tz5u!tz=qfpfoQ2nfn!u,%!u&,!tzV!u\&OOfsQ2hfrQ2pft!tz3!tq$1iQ2CQ2D!tz5y!tz=uftfsQ2nfr!u,%!u&,!tzV!u\&OOfwQ2hfvQ2pfx!tz3CQ2DfhQ1Cf|f{Q1VO3!#MG'p,1cf}f|Q1V!tt%tpp,2loO7!sI$!#n'&!#Hs%f}p,2mEf|p,2spQ22O7g01;KS2r!s:&!#J@'!#J1,O6O2!v@5~!v@=zfyfxQ2nfwfv!vM%!vJ'!v@V!v|&OOf|Q2hf{Q2pf}!v@1!v%,p+01@f~!v+Ip+01A!#K~$+01@!v2,Q2r!s8,!v0<!sx:B!sx+A!sx4A!sx>!w$4p+01C!w'=~!xe$2nf{!w6%!w3,!w'V!we&OO!tt$Q2h!uv$Q2p!uH$!w43!ul6D!ul+C!ul4D!ul>ff!w}'Fp+01E!x$3f5O8!#fi$!sE$!#Po$1pQ1:Q2mO2S2sO4g01<iQ10Q2sQ10!sT,G!sh%0O4i2N1zpB012Nf0g01=ES2tQ2iQ1Q!#J[%uO2S2vg01=bS2wO6!sl,F!#R3%v!t7$?KS2x!s`'7O1S2yO2S2zQ1vQ1fQ2i!#Z\%fQ!s?%{!s4%g01@<S2|Q2i!s?&}O2S2~!#MY-S30g01@\S31Q2YQ2^O2S32Q2`!st$YO2S33!t&'^O!s?+_!#X;&S3!#vZ%S35!sN'!s\$6g01ADS37g01A`S38!t,%f1O3pB0000i2O2Ha!v>$OS39Q36Q37!si'_O2S3:!#Y-,OS3;Q2xQ1Z!uA%3<!sQ&1ZO2Q!uh'Q2|!sH,=O2S3>!uc1?f2g01BDS3@g01B^S3Ag01CD!u-'O2Q33eS3BO1S3CQ34!xJ$Sg01CeS3DO1Q1LQ3DO1g01DQS3EQ10f1O2S3Fg01DoS3G!$+/%1EMS3Hg01F1S3I!s;'F\S3Jg01G;S3KQ3Kg01G[S3Lg01H;S3MQ10g01HfS3N!s1%IIS3O!tS$4O2S3Pg01IlS3Q!z8$kO2O3g01JOS3Rg01K6S3SQ10Q3PQ!sI&uO2S3TO3!y^$KYS3UO7g01L9Q!tc&Q3LO2S3Vg01L[f0f2Q!v9$MMS3Wg01MmS3XO2Q2AQ!s6$NMf0f!vE$XO3dg01O9!tl$ff1O3O4S3Yi2P4__ffpB212Pi2Q8__varmap!s8$Qi2R5__wit!s5$Ri2S4__x1!xw$!u3$!#V$%Of!uX%Q2tf!u?%O!#^]$Sf0Q2iO1i2T7__arith!sq$Ti2U7__sat67!s7$Ui2V!s7&5!s7$Vi2W!s7&6!s7$W!sN'X!s=&8!s7$X!tR&2lQ2v!w$$OXS3Z!s9$v!~L0I!~L+!~G&1Q2lf0!~%/H!~%&lO4fn!#3~&J!sc$!#3~39O8!#b~$!sE$O2g01P6!#7G4KQ2dg01QRS3[Q1Z!#^?&g01RmS3\g01TNS3]Q2o!#uf+!#]Y$2!#W;&!|o$^!}B'!}H'Y2a0!u?$YS3_Q1>Q1XQ1Yf0Q1ZQ1[p+01N!$1{$Q1\Q1^Q1WQ1_Q1`Q!$0Q1Q!$06?Q1cQ!$/X1Q1ep+01M!~0$!$-q-!#Zb%!#ayt!x'$!we$+01JOK!#;78!#7x$!#8w+2np+01Dp+01Cp+01Bp+01Ap!#>?$f}f|f{!#;OU!#<9%!#;O$I!#;O%H!#;O%J!#;O+g01Uh!x_'!vN$!wT~01L!wT0!uo$Q2o!ur?!wn8!va1p!w}`!vI'p!x,1f5f1Q2zQ30Q32Q35Q39Q3;Q3<Q3?Q!#7n+!s%+DQ3Dg01WLS3`g01X8S3a!#6n$XaS3b!s1%YJS3cQ3cg01YiS3dO1O1S3eO2S3fQ!sV$Q!sQ$Q3cQ!sD$2!s6'dO2S3gO3S3hO3g01ZHS3iO2Q1SQ3D!#gV$!#9<'[4S3j!s\$EQ10f2O2f1Q!s8&!s>-4O2S3kf4g01[RS3lQ10O1O4f3Q!s2+O4Q!#9t+\0S3m!#82+JQ3K!s%$LQ3H!s=9M!t;$Q!v>$fO2S3ng01\TS3oQ!#9x%?Q15O1O2S3pO4Q3UO7S3qQ2bQ3KO1Q!t=^Q!$Dw1!#j>,3!s+,2]!$DQ$!s$7S3rO2S3sg01];S3tQ3P!tq+u!tqaPQ3tQ!#<E%!u~%!#lA%2S3v!v9-!s9&wO3!tH&!v8j9O1S3xO2S3y!tX$w!t,4!u5LvQ3y!tm+O8!s$%Q3VQ3Y!#=D$!#=8$!#=/$!#=#$i2Z4__x!#x`$Zi2[4__x3!s4$[i2\4__x!#7J$\Q!|p/2`Q1f!#yQ$vQ3r!#AY$zQ1vf2Q2tf3!#y]$!sC$xf5!s0$f4Q2tf5Q3x!#yx$!#vC=S!s+$Z!s+$[!s+$\f0Q1Zp,8stack_ofg01]bS3{O1Q2i!#6-$,3HA0p,4Hlo0p,5HlenEp,4Hs64O!#>6$T!#>M$!#>j$!#>_-!#>T&!#3hC!~?%!~='Q3F!}I'!z:\og01_@S3|!y+,!#H/$}Q12!{z%!x@'S3~!y',~!xHC!wm%f0Q2_O2Q2`f1!#IM,!#BG,p,5Hsp63O2!vBGftf0Otg01_cS40Q!#@-/Q3\Q!#?|$!#?C9O!#:m~1N!#?C~!#?C3J!#:A'Kf0OL!$5H0!s/~!s/O!$&N$iQ2AQ40fB!#A9&gQ1:Q3\O2S41!#UU0!#r3%n!$:G'!$1&&5!#A+U!$0+&OS42p+01\!tH']O2S43p+01[Q2pf0!#U`,3!#||+<Q3^O3S44!s9$rf!wu$!#UG9S45Q1i!$<l%0!#H_+S46!s>$!zG3`!zG~01_!zG4!u9$0Q2!u~$]f0!u^&1!#J$%!s8&l!tt$O2S47!#{4$!s$'!{-%O2i2]2t6!s4$]O2i2^2t5!s4$^O2i2_2t!{X%_O2i2`2t!#7m$`O2i2a2a7!s4$aO2i2b2a!sl%bO2i2c2a!sl%cO2i2d2a!sl%dO2i2e2a!sl%eO2i2f2a!tZ%fO2i2g2a!#O<$g!tp&YO2i2h2x!#}%$hO2i2i2t!sB%iO2i2j2t!sX%jO2i2k2t!#KS$k!#]<7NQ2df2!#tf$!|d~!|dcDQ2eQ!{G%^Q!{<%]!{<8!{/%!zg%!zU:b!zU~01a!zUA_!zU4!s8%!zK;!s-$]!s-&^!s-&_!s-&`!s-&a!s-&b!s-&c!s-&d!s-&eO!yg+!s-$!ya-!s-$hO!yU+!s-$jO2!xy~!xybE!#6_%!#6T2A!#6Tw!#3p$!z0%^!z0[c!z0~01b!z0A`!z04`!z0~!z0[!#4K7RQ2df6!#4K~!#4KP!zG1G!zG:C!zG|a!zG&`!zG[e!zG~01d!zGAb!zG4b!zG~!zGU!yw~!ywYH!yw:Df@!ywzb!yw&a!yw[f!yw~01e!ywAc!yw4c!yw~!ywS!#587VQ2df:!#58~!#58G!z61J!z6:FfB!z6zd!z6&c!z6[h!z6~01g!z6Ae!z64e!z6~!z6M!yf~!yfPK!yf:GfCf?!yfxe!yf&d!yf[i!yf~01h!yfAf!yf4f!yf~!yfK!#4n7ZQ2df>!#4n~!#4n>!y}1M!y}:IfEfA!y}xg!y}&f!y}[k!y}~01j!y}Ah!y}4h!y}~!y}E!yU~!yUGN!yU:JfFfBQ2nf>!yUsh!yU&g!yU[l!yU~01k!yUAi!yU4i!yU~!yUC!#4L7^Q2dfB!#4L~!#4L5!yl1P!yl:LfHfDQ2nf@!ylsj!yl&i!yl[n!yl~01m!ylAk!yl4k!yl~!yl=!yD~!yD>Q!yD:MfIfEQ2nfA!$p2-!yDgk!yD&j!#m:==Q3^!yT&!yN?o!yN~01n!yNAl!yN4l!yN~!yN;!#447bQ2dfF!#44~!#44+!ye1S!ye:OfK!$gQ$Cf?!yeqm!ye&l!ye>?!yeH21!ye~020!yeAn!ye4n!ye~!ye5!y=~!y=5T!y=:PfLfHQ2nfDf@!%8`%!y=jn!y=&m!y=>@!y=I2!y=~021!y=Ao!y=4o!y=~!y=3!#3t7fQ2dfJ!#3t~!yT2V!yT:RfNfJQ2n!#[}$!yTn20!yT&o!yT>B!yTI4!yT~023!yT@21!yT3!s8&!yT~!yT$!y+~!y++W!y+:SfO!$xH$G!#9s%!y+l1!y+%20!y+>C!y+I5!y+~024!y+A2!y+42!y+~!y+'!#3R7jQ2dfN!#3Rv!yC1Y!yC:UfQfMQ2n!#Za$f=!yCm3!yC&2!yC>E!yCI7!yC~026!yCA4!yC44!yC~!#3Aq!xs1Z!xs:VfRfNQ2n!#Z#$f>!%T~+!xsc4!xs&3!xs>F!xsI8!xs~027!xsA5!xs45!xs~!#307nQ2dfR!#30m!y21\!y2:XfTfPQ2n!#YE$f@f<!y2k6!y2&5!y2>H!y2I:!y2~029!y2A7!y247!y2x!xbu]!xb:YfUfQQ2n!#Xc$!#8e%!xbh7!xb&6!xb>I!xbI;!xb~02:!xbA8!xb48!xbv!~f722Q2dfV!~fe!xy1_!xy:[fW!%:M$OfK!#E#'!xyh9!xy&8!xy>K!xyI=!xy~02<!xyA:!xy4:!xyp!xQl`!xQ:\fXfTQ2n!#W3$!#82'!xQf:!xQ&9!xQ>L!xQI>!xQ~02=!xQA;!xQ4;!xQn!~D86Q2dfZ!~D\!xh1b!xh:^fZfVQ2n!#VG$!#D&'!xhf<!xh&;!xh>N!xhI@!xh~02?!xhA=!xh4=!xhh!x@cc!x@:_f[!%I$$S!#7W1!x@d=!x@&<!x@>O!x@IA!x@~02@!x@A>!x@4>!x@f!}z8:Q2df^!}zS!xW1e!xW:af]fYQ2n!#To$!#C,,!xWd?!xW&>!xW>Q!xWIC!xW~02B!xWA@!xW4@!xW`!x/Zf!x/:bf^fZQ2n!#T'$!#6|-!x/c@!x/&?!x/>R!x/ID!x/~02C!x/AA!x/4A!x/^!}X8>Q2dfb!}XJ!xF1h!xF:df`f\Q2n!#S?$!#B0-!xFcB!xF&A!xF>T!xFIF!xF~02E!xFAC!xF4C!xFX!wvQi!wv:efaf]Q2n!#RS$!#6I-!wvV5!wv/C!wv&B!wv>U!wvIG!wv~02F!wvAD!wv4D!wvV!}68BQ2dff!}6A!x51k!x5:gfc!%_9$[fW!#A30!x5V7!x5/E!x5&D!x5>W!x5II!x5~02H!x5AF!x54F!x5P!weHl!we:hfdf`Q2n!#P{$!#5n-!weV8!&/j%!we$F!we&E!we>X!weIJ!we~02I!weAG!we4G!weN!|l8FQ2dfj!|l8!w|1n!w|:jfffbQ2n!#P7$!#@6-!w|V:f6!w|,H!w|&G!w|>Z!w|IL!w|~02K!w|AI!w|4I!w|H!wT?o!wT:kfg!%kP$_!#5;2!wTV;f7f3!wT'I!wT&H!wT>[!wTI!%H7~02L!wTAJ!wT4J!wTF!|J8JQ2dfn!|J/!wk1q!wk:mfifeQ2n!#N_$!#?9-!wkV=f9f5!wk'K!wk&J!wk>]!wkI!%95~02N!wkAL!wk4L!wk@!wC6r!wC:nfjffQ2n!#Ms$!#4`-!wCV!#^H$2!wC%L!wC&K!wC>^!wCIP!wC~02O!wCAM!wC4M!wC>!|$8NQ2dfr!|$%!wZ-t!wZ:pflfhQ2n!#M/$!#><-!wZV!#hh$4!wZ%N!wZ&M!wZ>`!wZIR!wZ~02Q!wZAO!wZ4O!wZ8!w2,u!w2:qfmfiQ2n!#LC$!#4,-!w2V!#\=%!w2%O!w2&NQ2pf1!w29a!w2+2rf1p!%pZ=1!%?H&1!%?H+!w^,1!w^,S!w^~02R!w^APf1!w^2!s8&l!tt$!wc2!|97RQ2dfv!|9$!x#%w!x#:sfo!%~K$gfc!#=u0!x#V!#fq%!x#%Q!x#&PQ2pf3!x#03ZQ40!t_:tfpflQ2n!#I/$!}n/!t_V!#XN%!t_%R!t_&QQ2pf4!t_,Q40!ya,e!ya$S48!yd&!t2$!ydD5!yd75!yd,W!yd~02V!ydATf5!yd2!s8&m!y[,S49!y`:VQ2df1!&T^&i2l3ms!%D0$l!vT,d!}7/4!vQH4!vQ74!vQ,V!vQ~02U!vQASf4!vQ2!s8&!}7$4!#5t448Q49!v^<!{Q:vfrfnQ2n!#L\$!#>w-!{QV!#fC%!{Q%T!{Q&SQ2pf6!}2-!~o&1;fg!wy/8!wyH8!wy78!wy,Z!wy~02Y!wyAW!&h~$!wy-W!&i8,8!ww32rf9!ukH9!uk79!uk,[!uk~02Z!ukAX!&X=$!uk-!s8%25O!#8l>Z!zR=zfvfrQ2nf!zT4!zRV!#Ta%!zR%X!zR&WQ2pf:!zR3rf;!wUH<!wU7<!wU,^!wU~02]!wUA[f<!wU2!s8&!zB$<!z@1!uF%=!uF7=!uF,_!uF~02^!uFA\f=!uF2!s8&!uF$=!yz@^!yz=~fzfvQ2nfr!y|3!yzV!#M}%!yz%\!yz&[Q2pf>!yz2!w7%?!w77@!w7,b!w7~02!%To@2_f@!w72!s8&!w7$@!yU0!u/$A!u/,!%On~02!%On@2`fA!u/2!s8&!u/$A!y>>b!y><p+01Cf~fzQ2n!#;r$!yC/!yAV!#TB%!yA%`!yA&_Q2pf!&:$1!v{&C!v{,!%LJ~02!%LJ@2cfD!v{2!s8&!v{$D!y&,!sX+dfE!sX2!s8&!sX$EO2S4:!wV:f!wV@G!w[&Q2n!#8y$!w[/!wYV!#@~%!wY%!%C/%2cQ2pfF!#8p2!uR'ffG!uR2gfH!uR+H!v&+!sD'hfI!sD+IO2S4;!un8j!un@K!us,Q2n!#4p$!us/!uqV!#<E%!uq%!%1d%2gQ2pfJ!uq3!uA'jfK!uA+LO2Q3ZQ1;Q3^Q1!uJ9n!uJ@O!uO,!&/[%Cf0!uO1!uMV!#7p%!uM%l!uM&kQ2pfN!uM/i2m2b!%gb$mg01`jp+02m!sZ$fMQ1Vp+02Yf5f1f0fAO9Q1C!sG$!sB$O3g01bSQ3KQ2Tg01d?S4<g01eUS4=!u|$O1!&jI5gopsQ2a!s@%Q1NO2O6S4>!&=9$fiS4?Q!seCg01h?!%|-$O2S4@!tN%h^!s_DQ1WO6Q4@Q!t3F!uN%Q4<Q!uDNHO2O6!uA%j6!s_FTQ1G!&kJ$Q2cg01kKp,1gf1O2O4O7!&8{$O9i2n2r!&pA$nO9S4A!&9B%!yrWQ3^!ys~!ys-S4Bp,4FREE!'H_&JQ1TO3S4CQ1TQ1NQ!'GB$1lnQ!&u2C!vp$nRg0204S4DO1p,9c!&$P&Q4DO1g021VS4EQ1FQ4CQ1UO3Q4>Q22!&|J2Q!sJ,!t\$FO3S4GQ3KQ4F!vv%S4H!'-A3!s%;!#O+$7Q3!&=x1!s+D12Y!sD;Q3K!tI/37!sO;S4IO@g0223!#3{'3KQ4>p+02oQ!&y&F3K!yM3!&<g&!y,U!&BP%2ofO!&$V'4GQ4HQ4IOO!uK+40!#5{14Af1Q2df0O7i2o3ms!&s[$o!s+$Hi2p1!&L&$p!{N=Pp+01Lp!&=b$!u6&3^f{fw!#_@$!#v7$!{NT!#_o%!{N%!%/]%2lQ2pfO!{N,f0!t`~!t`:!#7L,O!w=+!w;$g023Pp!&Y#-2ofO!&Y#K!sl$mE!x0$!&U<+!s5&!&Xy:f1O3Q3@!#;K$O2!{z%Q3!#ou$eQ!&IE/v!y1&tf0!}y4O!#n6&N!&?HN!&?K%Q3`!&>i3eO1S4JO2!s?'fQ3gO3O3Q!&>b8!&>K0kf2!&>0+!&>h75O2f5Q!&>`A!&4=;!&=fD!&<=m!&<,'5O2S4K!&<$iN!s+$TQ3wO3Q3tQ4K!s}hy!sr:!udL!uj+TO3Q!&>f,!&<w&!&7WB!s+$Z!s+$[!s+$\i2q4__x!&'d$qQ!z?2!&<r$4O2Q!&<h/5!#G'$vQ1OQ2u!yE$6!&<y'7!&<y$5Q2tQ2tf6Q2uO2f7!{j%!&=$;!s+%!&=-7!s+$qf0!&=40Q3{!#;s5!&=@A3Hsf!&=F&:!&:&FQ2sQ2wO6g023kp+02XOZ!#8?/!#:%^G!#:%[32fR!#:%3f!'Di$R!$D+B!s/~!s/4AQ1A!s/$BQ1B!s/$!$$~0C!#Za9Af@f?!vE&Z!'LD,9f8f7!#9UU!'?}%OOf2g025WQ41O1S4Lf1!#|Q71hf1O1!&nk0Df0Q4F!#9dA+03EfDfef0Q2m!#9\$1ig0270S4MQ1YQ4Gfef0O4Q3!#{J,!$+?&i2r3fc!#>d$rO2i2s2F!s4%s!$?\4!s-$!%P;e!s-$!%dW&!&/k,!s-$k!#@a43Q!&63~!&63T!yyCE!yyF\!yyqQ!yoPF!yoJGfFfg!yo0Q!yj+g!yj<!s-$r!s-&!y]~!y];!y/~!y/B!s/+!y8CF!y8:B!y8-]!y8~!y8DG!y8JHfGfh!y8:h!y8~!y8_!#3g47Q!&5O~!&5OK!yLC!&-_>!yL'_!yL~!yLDI!yLJJfIfj!yL:j!yL~!yLY!y#~!y#bI!y#:EfA!y#+`!y#~!y#DJ!y#JKfJfk!y#:k!y#~!y#W!#3E4;Q!&3\~!&3\B!y;C!&+}Bp+01b!y;~!y;DL!y;JMfLfm!y;:m!y;~!y;Q!xn~!xnYL!xn:HfDf@!xn&c!xn~!xnDM!xnJNfMfn!xn:n!xn~!xnO!~{5?Q!&1i~!&1i9!y&C!&'CBp+01e!y&~!y&DO!y&JPfOfp!y&:p!y&~!y&I!x]~!x]PO!x]:KfGfC!x]&ff?!x]~!x]BP!x]JQfPfq!x]:q!x]~!x]G!~Y5CQ!&/v~!&/v0!xqC!&%aBp+01hfA!xq~!xqBR!xqJSfRfs!xq:s!xq~!xqA!xL~!xLGR!xL:NfJfF!xL&ifB!&<B0!xL~!xL4S!xLJTfSft!xL:t!xL~!xL?!~75GQ!&,y~!x`H!&#kBp+01k!$[4%!x`~!x`=U!x`JVfUfv!x`:v!x`~!x`9!x;~!x;>U!x;:QfMfI!x;&l!%4y%!x;~!x;=V!x;JWfVfw!x;:w!x;~!x;7!}m5KQ!&'rz!xOC!%}uBp+01!%}z+!xO~!xO;X!xOJYfXfy!xO:y!xO~!xO1!x&~!x&5X!x&:TfPfL!x&&o!%DH'!x&~!x&;Y!x&JZfYfz!x&:z!x&~!x&/!}K5OQ!&%kq!x>C!%|#Bp+021!%O&,!x>~!x>9[!x>J\f[f|!x>:|!x>~!x>%!wq~!wq+[!wq:WfSfO!wq&2!%^Y,!wq~!wq9\!wqJ]f\f}!wq:}!wq~0!%t#44AfSQ!&#dh!x,C!%z1Bp+024!%^//!x,~!x,7^!x,J_f^p+01@!x09!sA&!x3z!wf~^!wf:!$hG%!wf$5!%]f/!wf~!wf7_!wfJ`f_p+01A!wf=A!wfz!|k5WQ!%}i_!wzC!%xGBp+027!%xL1!wz~!wz5a!wzJbfap!$_G$!wz;C!wzt!wUua!wU:]fYfU!wU&8!%lD1!wU~!wU5b!wUJcfbp+01D!wU=D!wUr!|I5[Q!%{nV!wiC!%v]Bp+02:!%vb2!wi~!wi4d!wiJefdp+01F!wi=F!wil!wDl!${8:`f\fX!wD&;!%j|e!wD\e!wDJffep+01G!wD=G!wDj!|#5_Q!%ysM!wXC!%tsBp+02=!%tx2!wX~!wX4g!wXJhfgp+01I!wX=I!wXd!w3cg!w3:cf_f[!w3&>!%i\g!w3Zh!w3Jifhp+01J!w3=J!w3b!{]5cQ!%wxD!wGC!%s1Bp+02@!%s62!wGV9!wG[j!wGJkfjp+01L!wG=L!wG\!vzZj!vz:!$~>%!vz$A!%h<i!vzXk!vzJlfkp+01M!vz=M!vzZ!{;5gQ!%u};!w6C!%qGBp+02C!%qL2!w6V<f8!w6Ym!w6Jnfmp+0!+:K$!w69O!w6T!viQm!vi:ifefa!vi&D!%ftk!viVn!viJofnp+01P!vi=P!viR!zq5kQ!%t&2!v}C!%o]Bp+02F!%ob2!v}V!&@^$!v}Vp!v}I41fpp+01R!v}=R!v}L!vXH!$|H9flfhfd!vX&G!%eTn!vXSq!vXJ2fqp+01S!vX=S!vXJ!zO5oQ!%r/+!vl@!%msBp+02I!%mx2!vlV!&=D%!vlUs!vlJ4fsp+01U!vl=U!vlD!vG?s!vG:ofkfg!vG&J!%cVnf3!vGQt!vGJ5ftp+01V!vG=V!vGB!z,5sQ!%p4+!v[7!%l1Bp+02L!%l62!v[V!#\/%OOf5!v[Qv!v[J7fvp+01X!v[=X!v[<!v66v!v6:rfnfj!v6&M!%`7nf6Q4Lf2!v6;2!v63w!v6J8!+Gb$Y!v6=Y!v6:!yc5wQ!%m^'!vJ/x!vJ:!%l'&p+02O!%l02!vJV!#YZ%OOf8Q4Lf4!vJ;4!vJ3y!vJJ:fyp+01[!vJ=[!vJ4!u},y!u}:ufqfm!u}&P!#C+$!|[,!u}V!#OO%OOf9Q4Lf5Q!%ua61hf5!u}3zf1!u}H;fzp+01\f1!u};\f1!u}0!yA5{Q2dfz!yA$!v<%{!v<:wfsfo!v<&R!#BC$!#7P+!v<V!#W0%OOf;Q4Lf7Q!%svOxftf!%+_%2S!#@G$!zs,!t\V!#L7%OOf<Q4Lf8Q!%ss71hf9!ws3~f5!wsH?f~p+01`f5!ws;`f5!ws-S4N!wv6p!+kO$!%r:/t3ms!~i%t!ts&8!ts3}f4!tsH>f}p+01_f4!ts;_f4!yh1!v5,4N!t}<!x4:!%i,&p+02U!%b4nf>Q4Lf:Q!%pV51hf;!v=2p+01Bf8!v@HBp!+YW&cf8!vC;cf8!vC-!t:4Cf9!t:HCp!+Zp&df9!t:;df9!t:+!wF8D!%fQDp+02Y!%`9nfBQ4Lf>Q!%mJ4!v$1Ef;!v$HFp!+]=&gf<!v$;gf<!v$,!sj5!sJ$!s'$hf=!sj;hf=!sj&!vj8H!%c}Gp+02]!%_MnfFQ4LfBQ!%j=4!u[3Ip!+LK&jf?!u[;kf@!u['!s@2lfA!s@$!us8L!%bBJp+02a!%_RnfJQ4LfFQ!%fr5!u4/nfC!u4%!%_H$41Q1;!u@8P!%alMp+02e!%aq2!uCV!%XS'fNf0!,A4$!%d[/i2u1bpB012ug028Lp+04Op!%Z3%20fEQ1VQ!{o%Rf5f9O9Q1i!%_G$1OfEQ4F!#?7%oQ1Yf!,MR&lO4Q4:!#7O'!sT$PfF!sT2F!sT-!%c-$F!#3U;Q!vZ@!%Qy$p!#3}$!vZ$fp+01@!%SblfOQ41fKQ2pfG!#8%2!uU$RfH!uU2I!v'/;!%wn-J!uo4J!um:U!um@!%Tm32jp!+nM&!ur0!upV!#BE%OOfSQ41fOQ2pfK!up3!uD$L!uD4MO2g02:<!|2+29fN!%p-'4!&+%~04!&+%2S4O!,~X'!-&:%Q10Q1JO3O1S4PQ1OQ4PQ!-%`+!sB&2S4Qp+01ef:g02;]Q2A!,ZP-Q4PQ4QO4S4RQ4RO3g02<7Q1tQ4R!%`Z91TQ1TO3!%U1$@!sQ%!,R%$!+a}^!%P}E!+iq&!+a6D1vf0f0O2!+`}'1ZO1S4S!%MtG1v!vf$ZO2eQ3Zg02<NS4TQ3c!s%~!s%~!s%~!s%~!s%D4J!+p2'4UO1S4VO1S4W!+pY<!s$~!s$~!s$QS4XQ4T!%XS%1!zz$mS4Yf0O1O2!s:%Q1IO2S4Z!#XM%Ig02=M!sX+Q4YQ4XO1S4[O2S4\!sZ'!+tx,2\!t<,]O2S4^!%Ym'!sP21?Q16O1S4_!sX,`O2S4aQ4^O2g02>8!%Zu&vQ10f!%kp$F!s4%Q10g02>]Q1vf1f0O2O1i2v1y!sJ$!-+-$FQ4\Q4ag02?;!%[l210!t`$!s{-!s19!%`7$0Q3@!t?%?a!tJ+@DQ1O!tJ&4!vN&!+aZ$I!ua$Z!s[%!,6i$4[Q4`g02@h!wH$!tR'4YQ4Y!tJ:4T!sg&!wh'!s>'XQ4`!sA'`O2O<OBQ4^Q4^!s;'^O2O<!#6n}!%bI$!,6'&!tR$3Q3t!s?4]O2!%cc+!#7<E!,4l$4`!zK$f!sg&!#7L%Q!#7EHO4Q1v!xf$ZO2eg02AMQ4OO1S4bg02Bi!#=/~!#=/8O6!|M1b!|{$4QO2eO=!&/|%N!sC$OO4g02DFp+04!#?$%+01YfO!%m|%1T!#AD/2n!#D=+!#D55f_f[f6p,8rd_!#L4/Y!s|$p+02:fO!#L4$Q1Wf?p+04DO:f0fGOJi2w3GH!+uR$wi2x3_H!zV%xi2y2_!,g?$y!{d%n200100001012!s/$00i2z1!sK%zi2{5Hinv!z~%{!sZ=!t;$pQ4Lg02F3Q3\!{%71Q2YQ3xO2Q!,B@'!s4$!,B@%X!sE'S4cO!,BK&4d!s/%!,Ac%!,B3$3x!,B3+!th$O!,B&/!se,!,B#$!|K,4df5Q3BO1!|U$!|R3!%n3$!,,i+2GQS4e!%k?Un!|`$!,+X4!,+O'!,+a:3!,p0+!s$AS4fO2S4g!}X&S4h!taA4gQ3oQ!+}%%}Q1:!%l:+!~=<Q1i!vo'!t;$iQ2`Q4!v}%O2f!xb%Ti2|!,?0%9!s7$|!~CA!sJ%i2}!s[%7!sl%}!t:,3\!y$%3\!t7&e!#5d;2xQ4!,FC$Q4iQ3!}c%fQ2|!s='S4jO2S4k!%le-g02H5S4l!sJ'g02HVS4mQ2!,A7$YQ1fO3S4nO1!s9&4fQ1Og02HoS4oQ2Yg02ILS4p!t4,qO2Q4j!,C5%!t2%IiS4r!sH%Q3@Q3Ag02JPO2S4sQ33e!#ND$4k!vq$j!,HW%g02K6S4tg02KRS4u!t/,veQ4vQ4lQ!,Ia%Q!t~,y!t~&wO1S4x!s<&1ZQ1OQ4oQ2yQ4p!s\'O2Q3=!tt,Q4r!s@%Q4s!}:'yO2eS4y!tm%3>!wO$=!sc'4tQ4u!ss'S4zeQ4zQ4l!,N'&Q!tM+2i!tM0!,NK&4{O2Q2}!tP1!sC$Q!tA'2~Q2`Q2}!tA1!sg+|eQ4|f0!~h$6f=f0f!#<J&p!~`$!-/C$pf>!~C'p-!#>z4!s%+!,;Z$2M1S4}!%zy$g02M]!s-%NF!u@$j!,5=%!%{T%4U!#;w$gO3Q!s['!sA'W!sL,V!sL%`Q3hQ3i!#ct&!%{n@!%{t&8!%{P,2!%{n/6O2!sD/!%|<4!sR-8!%|B18!s21!sP%!s8%f3!sZ&7O2O4!%|bG!s=8g02NgS4~!#6/U!,2C$yO2S50Q3RQ3n!#4L&6!%zUI!#Cs$6O2S51!sh$!,P\$2OKS52Q10Q5!sK'4_!wc%p!%zm,!%|VB!#8T8g02On!s?7f:O6!,5>EQ3}!#7'+!%~$B!tg:!w4W}!w%X4g!vv+Q!vq%3}!vq&2[!vq%P!vqN!uG;h!&%&`!#<i$!vv'!ySJn!#W'/O8!u4F!svCo!,Aq,@O1O2O!&'Xfs!tw$!w:%ZO2S5!&,Vhp!y#0!sr`53!&+n+51Q3v!&/Ii!,D8$v!xFQP!{O18!s$3!&-<R!s+$qi2~4__x!,36$~i304__x7pB0130i314__x8!s4$1i324__p1!s4$2!#:&>4wg02PRS5!,b:%!#<7$f4!#<6'!#7w$!#<%,1if9!,@R%!,`T$4nQ!sd1!#@G$!se$Yf9O2f3!#<h-!#Ag+f5O!&/Q/!&0U%9!&01%rf7O!&9B$0f:Q1fO3Q1vf9Q2tf:!&go$!sM$x!sW$!sM%9!sM$!sz/!s+P!&0e=!s+$~pB113!sP$31!s+$2f0Q4kQ4{Q4qQ1ZQ2}!&0h+!&190Q4jf6f;f<f=!&1'14HspE!,GL2B!#Fc$!#F:,Ui332zhpB213!-7J&4j!ug$ei342H7!sA$4i352H6!s2$5i362H5!s2$6i372H4!s2$7i382H3!s2$8i392!#Ns$39i3:2H1!s2$:i3;2H0!s2$;!tO$zp!#H%?!#Ba&|Q3\!#GB$!ti$O3!,oa3!#l-$O!#l-?Jp!#yV&!%[`%2df}fy!$21$!$N/&!#l$S!$2[%OOfMQ4LfIQ2pfE!#l$-e!#QZ$i3<3Hk2!|M$<!#Q3>012zi3=4Hfr!sT%=!sTE>5He!#R8%3>!sU'11!sU;?4Hfc!sT%?!t'+!sT:f|f0O!~~%z!t$C!s+$A!sx712F!tN-@3!tM'@!sSEA2F!sR%!t#FB2v!ty$3B!sREC2v5!sR$C!sRED2v4!sR$D!sREE2v3!sR$E!sREF2c!#6k$F!sREG2c!uR%G!sREH2c!uR%H!sREI2c!uR%I!sREJ2c!uR%J!sREK2!xR&K!sREL2c!#9O$L!sREM2c!s2$3M!sREN2!{{&N!sREO2v!tR%O!sREP2v!tR%P!sR=i3Q5Hpost!sO$Q!sa$ti3R3s!,G[$3Ri3S1u!s1$SO:i3T2FCpB213TO8!#551!&a&,4BO7ei3U5Hinv!#6V$Uf}fEO6i3V3MI!u:%Vi3W3WM!s3%W!ts+!#3G;X3MU!sS%X!sSEY3GH!sS%Y!sS'1!sS<Z4STK!sT%Z!vK7!sT1[3FR!sS%[!sSE\3H!&bF$3\!sSCfx!#4tQ!#3GE]2u!}G%]!sRE^2u!}G%^!sRE_2u!}G%_!sRE`2u!}G%`!sREa2b!#3s$a!sREb2b!uR%b!sREc2b!uR%c!sREd2b!uR%d!sREe2b!uR%e!sREf2b!|c%f!sREg2b!yy%g!sRC!s+$m!sxEh3x9'!sy$h!sSEi2u!ty%i!sREj2u!ty%j!sREk2u!s2$3k!sRA3:!sX$lO:i3l2MIpB213li3m3STK!s3$m!#Bz+!s2%3mi3n2FR!se$n!se$!#k:=!t_'o4Henv!sZ$o!sT'1!#k48zi3p3Lcw!sS$pi3q5Lcsep!s5$q!sb+1!t8;r6Labove!sV$r!sVEs5Lmono!sU$s!sUEt6Ltrans!sV$t!sVEu5Lrefl!sU$u!sUEv4Lloc!sT$v!sTEw4Lpo!v8%w!sTEx5Lpush!sU$x!sUEy4Low!xO$3y!sTEz5Lperm!sU$!#6TCi3{4L!xB'{!sTE|4Lstk!sT$|!sTE}3Lmi!sS$}!sS=i3~1L!{6$~i403Hf!w;$40i412GH!s2$1i423Hrd!s3$2i434Hi!{&%4!,^h$]!s+$^!s+$_!s+$`!s+$!&gu$!$=2$!s}$2!sj$2!#It$f!s+$g!s+$Y!s+$!wY$2!u%$2j!s+$ki442!ta&4i451F!s1$!&[e$4i462!#?1$46i471!s~$47i481!sq$48o").
Qed.

(** At gz_error(state, Z_OK, NULL): the call, then [pcr_s4]. *)
Lemma pcr_s3 : forall (st : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 x9 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  pcr_inv st m ((g_self g, GZ_STATE_SIZE) :: (fst (g_path g), PN) :: msg_allocs g) ->
  rd_eof st (g_fd g) -> rw_cells usegs m A hd0 -> pcr_pm m -> frm0 fc ->
  implM usegs (gbind gops (gz_error gops g Z_OK None) (pcr_tail g)) st Q
    (MS (mkR (wz PC_GCR_ERR) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) x9 (wz A) (wz 0) (wz 0)
             a3 a4 a5 a6 a7 (wz (gcr_err_part (g_err g))) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_ERROR_FN) fc None m (seg_rom usegs)).
Proof using Hrng Hdisj Her Hmode Hgok HA0 HAlo Hsp63 Hlo0 HspE HlenE HenvE ERR CLOSE FREE rd_frame LAWS client Hsk Hsg Hsf Hs64 close_stack cstack_of stack_of gbind_mbind gret_mret.
  intros st m F fc t0 t1 t2 x9 a3 a4 a5 a6 a7 t3 t4 t5 t6 Hinv Hrd GH PM Hfc. laws.
  pose proof Hinv as (Henv & _ & _).
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25 & ?Hag).
  destruct (Her g eq_refl Hmode) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hmok & _).
  pose proof Hdisj as D.
  change (ivs_disjoint ((A, A + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))) in D.
  destruct D as [Dself _]. cbn [fst snd] in Dself.
  assert (HOr : Forall (fun iv => A + GZ_STATE_SIZE <= fst iv \/ snd iv <= A) (fp_of addr [(fst (g_path g), PN)])).
  { constructor; [|constructor]. rewrite Forall_forall in Dself. apply Dself.
    exact (in_fp addr _ _ (in_owned_path dblocks iblocks g)). }
  assert (Hmr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
  { intros p bs E. rewrite Forall_forall in Hrng.
    assert (Hin : In (addr p, addr p + (zlen bs + 1)) (gz_fp addr dblocks iblocks g)).
    { change (In (addr p, addr p + (zlen bs + 1)) ((A, A + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))).
      right. exact (in_fp addr _ (p, zlen bs + 1) (in_owned_msg dblocks iblocks g p bs E)). }
    pose proof (Hrng _ Hin) as R. cbn [fst snd] in R. unfold zlen in R. lia. }
  pose proof (Lperm _ _ _ _ _ _ _ _ (perm_skip (g_self g, GZ_STATE_SIZE)
                (Permutation_cons_append (msg_allocs g) (fst (g_path g), PN))) Henv) as Henv'.
  pose proof (ERR g Z_OK None 0 [(fst (g_path g), PN)] nxt inp outp start skip how eof past rst pad0 pad1
                ltac:(unfold in_int, Z_OK; lia) Ok18 HA0 ltac:(lia) Ok25 (or_introl eq_refl) HOr Hmok Hmr) as EC.
  cbv zeta in EC. unfold call_contract in EC.
  apply pcr_implM_gbind'.
  eapply implM_mono.
  { change (wz GZ_ERROR_FN) with (wz (gzio_pc_u FGz_error)).
    eapply EC; [exact Henv'| | rewrite pcr_sp'; lia| exact pcr_sp_mod| exact Hfc].
    cbv beta iota. split; [exact GH|]. split; [exact (conj (proj1 PM) Ok24)|]. split; [reflexivity|].
    split; [rewrite pa_gzw_wz; reflexivity| reflexivity]. }
  intros g' st2 ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (u0 & u1 & u2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Herr' & Hmo' & Hnone & GH2 & Hmsg2).
  destruct Herr' as (have' & err' & msg' & -> & _ & _).
  pose proof (Hnone eq_refl) as En. change (msg' = None) in En. subst msg'.
  cbv beta. rewrite ret_pc_even by (unfold PC_GCR_ERR; lia).
  destruct (pcr_after_call st st2 m m2 _ _ Hinv Hfr2 Henv2) as (Hinv2 & _ & _).
  exact (pcr_s4 have' err' st2 m2 F2 fc2 u0 u1 u2 x9 c0 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6 Hinv2
           (rd_frame c st st2 m m2 _ [] (g_fd g) Hfr2 Hrd) GH2 Hfc2).
Qed.

(** free(in) returned: the error part into s2, gz_error's call ([pcr_s3]). *)
Lemma pcr_s2 : forall (st : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 t3 t4 t5 t6 : word),
  pcr_inv st m ((g_self g, GZ_STATE_SIZE) :: (fst (g_path g), PN) :: msg_allocs g) ->
  rd_eof st (g_fd g) -> rw_cells usegs m A hd0 -> pcr_pm m -> frm0 fc ->
  implM usegs (gbind gops (gz_error gops g Z_OK None) (pcr_tail g)) st Q
    (MS (mkR (wz PC_GCR_FIN) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) x9 a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GCR_FIN) fc None m (seg_rom usegs)).
Proof using Hrng Hdisj Her Hmode Hgok HA0 HAlo Hsp63 Hlo0 HspE HlenE HenvE ERR CLOSE FREE rd_frame LAWS client Hsk Hsg Hsf Hs64 close_stack cstack_of stack_of gbind_mbind gret_mret.
  intros st m F fc t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 t3 t4 t5 t6 Hinv Hrd GH PM Hfc. laws.
  pose proof Hinv as (Henv & _ & FR).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite pcr_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Okerr & _).
  unfold in_int in Okerr.
  eapply implM_evt.
  { eapply gcr_after_free_in with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g))
      (mode := g_mode g) (fd := g_fd g) (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g)
      (inp := inp) (outp := outp) (direct := g_direct g) (how := how) (start := start) (eof := eof) (past := past)
      (level := g_level g) (strategy := g_strategy g) (reset := rst) (skip := skip) (seek := g_seek g)
      (err := g_err g) (msg := msg_addr addr g) (pad0 := pad0_14 g pad0) (pad1 := pad1);
      first [exact FR | exact STK | exact GH | exact MI | lia]. }
  intros ms1 H1. unfold gcr_at in H1.
  destruct H1 as (u0 & u1 & u2 & x9' & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                  -> & (Hb0 & Hb1 & Hb2) & FR1 & STK1 & GH1 & MU1 & WM1 & MI1).
  subst b0 b1 b2.
  pose proof (pcr_seg st m m1 _ Hinv MU1 WM1 MI1 FR1) as Hinv1.
  assert (PM1 : pcr_pm m1) by (eapply pcr_pm_munch; [exact PM| exact MU1| exact WM1| exact I]).
  exact (pcr_s3 st m1 F fc u0 u1 u2 x9' b3 b4 b5 b6 b7 u3 u4 u5 u6 Hinv1 Hrd GH1 PM1 Hfc).
Qed.

(** free(out) returned: free(in), then [pcr_s2]. *)
Lemma pcr_s1 : forall (pi : ptr) (st : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 t3 t4 t5 t6 : word),
  inp = addr pi ->
  pcr_inv st m ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g))) :: (fst (g_path g), PN) :: msg_allocs g) ->
  rd_eof st (g_fd g) -> rw_cells usegs m A hd0 -> pcr_pm m -> frm0 fc ->
  implM usegs (gfree gops (Some pi)) st
    (fun _ st' ms' => implM usegs (gbind gops (gz_error gops g Z_OK None) (pcr_tail g)) st' Q ms')
    (MS (mkR (wz PC_GCR_FOUT) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) x9 a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GCR_FOUT) fc None m (seg_rom usegs)).
Proof using Hrng Hdisj Her Hmode Hgok HA0 HAlo Hsp63 Hlo0 HspE HlenE HenvE ERR CLOSE FREE rd_frame LAWS client Hsk Hsg Hsf Hs64 close_stack cstack_of stack_of gbind_mbind gret_mret.
  ltac2:(KReplay.run1z (kr_t_UPCloseR ()) [] "#-u1p%1p%2p%3p%4p%5p'2p'3p'4p,3ptrp,2Stg000NS10g0011S11g001OS12Q!s%1g0024S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002YS1;Q10Q11Q15O1!s^%<pB1000S1=g003;Q!t=$3gS1>!t4$!t+&?O1Q1:O2S1@!sh'7!s@%AQ1:!s%Sg00cNS1Bg0!tH$Cp,3inpp,4addrfEO1O3g004LS1DfEfDg0065S1Eg006US1F!vI%Q1CO2S1Gg0075S1H!s<+g007U!vm+DSp,2ISp,1gO4S1Ig008mS1JO4S1KQ1EQ1GQ!sc-fFg00=>S1L!sp$2Po!sA%g02RG!s{9O2O2S1MO4!st5g00:LS1N!sj'0:iS1OQ1CO1g00;I!tt;PO3S1Qg00<aS1RQ!t[&0>TS1S!t''!sm%Q1PO3O2g00?1S1T!ww%2O4S1Ug02S]!t0;VO3S1WO3O3O3p,6rd_eof!us$?o!sZ;X!t6$AES1Yg00B^S1ZfF!w|&Q1IO1S1[g00D6g02U8g00Fe!sq;\O1S1]p,3nxtg00ENQ!s9%^g00H:S1_!s_;`Q1X!tA+QO1S1ag00IR!sV;bg00Jj!sD;c!z8+outpg00LB!sQ;dp,3howp,5startp,3eofp,4pastg00M\!s_;eg00O5!sD;fp,3rstp,4skipg00PQ!sQ;gg018!{?<hg02VP!sD5!vI$!sK$5S1ig00!{,9!u@$d0O5S1j!s2%1OHS1kO4g02WiS1lfG!zs$S_S1mfFO1p,4LAWSg00U2Q1Zp,2St!t$+Cl!tH+3envp,5framep,6clientO8g00VOS1n!sS&2StQ1=!{<$GO1S1o!#33&C!sh%f6f5f4f3f2f1f0O7S1pg00VjS1qQ1Zf5O2S1r!#4y$i202lopB1120i212tp!s2$1i222s!s2%2i231O!s1$3i241m!s1$4i251s!s1$5i261c!s1$6S1sQ!tv4!tn,Q!tX$XAS1t!tX$f1g00YVS1uQ19f3O2S1vO4!ti%!tc%!t]%!tW%!tR%!tM%!tH%!tC'w!tCEZ@S1xQ1F!s7$CO2S1yQ1yg00ZaS1zg00[;S1{Q1S!sG%f0O3S1|f2O2Q1{Q!to%4O2S1}Q1N!sJ/~O2O2i272ivpB0127g00[WS20!xO'!#7P$4O3S21O3!uST22!uS8!uV,g00\mQ1Gf4f3O3!xq&8f7!xu$!xs$O7!s<&9!s>$!y3&O7S2!t],!tc8i282O'!s2$8!to=4!to5!wG0!tK&!t_-f0O7g00]XS25Q1EQ1yQ1H!vs&1Q1vO4Q21O3f6f5O3g00^oS26Q1Zf7f6O3Q!{-%7O!v8%!t'$;f:!uj+4O7!|S'!s>$:!un$6g00?OS27Q1yO1S28O7O2!uu2!v%>!uu%i292m!v/%9!v%79!v%A!v+-!t{%4f3!v+%Q1nQ1{!us%!z0%vQ1}O2S2:O2Q!vD52!zQ&5O2O4Q!z'36O3O3f8f7O3Q!vW%9f8!vW+9O2S2;!tV&=f<!v?$!vY$O7!v/>!v52i2:3sp!v&%:!vB/!v<=<!}]>!v9%!s=+!tl&:!zq/!{,+;!y\&!s>$O7!}W,!y%$!s0$8O2S2=O2Q!#3p$;Q2=!s@&9O2O4!so&>!uu$!yR&!us=i2;2O!um%;i2<2m!s2%<i2=2s!s2%=!v9/!v2:!v+2>!yB8:Q1O!z`&?Q1C!xi60!u?&2O2S2@O4Q28O3!~[%!x[&5f4!|E$`FS2A!#34%2!#ES&2A!sn%!|J19f2f7!zI'{f0!yo$2pB0120!s-&1!s-&3O2!|m+9f8!},0!vY6>3lo!y<%>i2?1X!s1$?!v;-!yA8B!v;5:Q2?!tG+4f3!xs$!#3S%!s{4!su2C!su0!s',!w<'!t,3!}T2!uf-!s>'!#6U%!s>&:!s@/!u~4!ti+i2@2m!x{%@i2A2m!t{%Ai2B2m!yM%Bi2C2s!sJ%Ci2D2s!sJ%Di2E2s!sJ%E!uM'D!uM5!y^-:Q2?Q1Og00``O1!uR25f4!u:%Q2!#9;%b5S2Ef3f0O2Q2Ef5f1!#5v&i2F1x!tB$F!#6W/!}R%6!}P$!xh6G2X!xg%G!uz-!{}/!xh&i2H2s!sP%H!s+$!w}+F!uV?2?Q1:!t^+7!#A+-!~r&v!|8&1O2!uJ%3Q2@O2Q1BQ1<!u-$1f7f3O!#=,-!w~1F!u0-!zl5!t|2G!#?l@C!#8K2!#<v'!#Cq'!vp$5!u8$5Q1x!~U$yQ1z!uD$R!~B$2Q1~!#8p%|f4!}[+7!#8R37O3!uM1i2I1n!tz$Ii2J1!y[%J!s+$!#4f-!#4`=H!#=|>!s%&23!uD,:f9!uD+!#4v43Q1R!uv$2!#4r&!#:C$!#4r$:f9!#:O':!#>$->f=!z;,!}9->f=!#7t%9!t836Q1Rf6!#;r&8O3!#>9A!xl'I!vAF!#4l7IO2S2JO2S2KO2S2LO2S2MO2S2NO2S2OO2S2PO2S2QO2S2RO2S2SO2S2TO2S2Ug00chS2V!w-&Zg01G;S2Wg01d?S2Xg01eUS2Y!sF$O1!#L55gopsg00oJS2Z!sE%fMO2O6fLQ2W!s]$g01_cS2[Q!t5,Q1FQ1;g00e@!sy3O3S2\O1S2]!#Ga$2^g01fiQ!tRCQ2\Q2^g02YQ!sRDp,1gg02Zjg011ES2_!#Td&O1O8g00fXp,1gO1O9S2`f1g00h<S2a!#Md7!#M]-Q2^p,2rap,2spp,2gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1p,1cp,2sEp,2mEp,2loQ28!s%$^g00iZ!u[57dblocksp,7i!s0%Q1NQ!vp$f0O3O6i2K1r!~&$K!u&%!#;='1nQ1BQ1:f0g00k6Q1S!s^&3O3S2bO1O3!sJ$nQ1{g00lPg00lmS2cQ1T!#]/,2d!s6$>!s%1!sB&e!s,%fO1S2gO1S2hO2S2iO1Q2bO2g00mJS2jQ2bQ2iO2!}F$g00mf!wF4!#SS23zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&!vD5!#Yg'Q1[!vP,3O!#86$CQ2\Q1BQ2]Q2ZQ2\!y:$2!s2%f0O2O3!vY$CQ!#Xt4f1O4g00ol!sJ%2]!t+,6O3Q2_Q2\!#8h2i2L2g!~h%LO2!#O_$M3a0'!w~$M!s+$9!s+$H!x8%OOS2kf0O7i2N3ms!sN%Ni2O3st!s3%OpB0000S2lg011gS2mg013<S2ng014QS2oQ19g02\@O2S2pQ!s6$Q1R!#:y$!{<$O2S2qg016VS2rQ17O1S2sO2S2tO2S2u!{[,fHfGfF!si'[O2S2vfEfDfCfBfAf@f?!#G8$!{tR!#75&OOfJQ2pfIQ2_Q1:O1S2wfKg019lS2xQ1ZO1O7O7f0Q1sQ2U!zo$wQ2T!#43-2WQ2X!#3_E!#5-&QO2O6fPQ2lQ2mQ2nQ2pQ!ui0LfKfJQ2vfI!ut%!uf/!u^S!v=&OOfNQ2pfMQ2wfOQ!uQ2!uH$1nQ22Q2S!uQ_U!uQ$T!uQ=Pf!tW$vfM!u\%!uY/!uQS!v0&OOfRQ2pfQQ2wfS!uQ2!uH%1nQ24Q2R!uQ_Y!uQ$X!uQ=TfSfRQ2vfQ!u\%!uY/!uQS!v0&OOfVQ2pfUQ2wfW!uQ3!uH$1nQ29Q2Q!uQ_]!uQ$\!uQ=XfWfVQ2vfU!u\%!uY/!uQS!v0&OOfZQ2pfYQ2wf[!uQ3!uH$1nQ2<Q2P!uQ_a!uQ$`!uQ=\f[fZQ2vfY!u\%!uY/!uQS!v0&OOf^Q2pf]Q2wf_!uQ3!uH$1nQ2>Q2O!uQ_e!uQ$d!uQ=`f_f^Q2vf]!u\%!uY/!uQS!v0&OOfbQ2pfaQ2wfc!uQ3!uH$1nQ2BQ2N!uQ_i!uQ$h!uQ=dfcfbQ2vfa!u\%!uY/!uQS!v0&OOffQ2pfeQ2wfg!uQ3!uH$1nQ2CQ2M!uQ_m!uQ$l!uQ=hfgffQ2vfe!u\%!uY/!uQS!v0&OOfjQ2pfiQ2wfk!uQ3!uH$1nQ2DQ2L!uQ_q!uQ$p!uQ=lfkfjQ2vfi!u\%!uY/!uQS!v0&OOfnQ2pfmQ2wfo!uQ3!uH$1nQ2FQ2K!uQ_u!uQ$t!uQ=pfofnQ2vfm!u\%!uY/!uQS!v0&OOfrQ2pfqQ2wfs!uQ3!uH$1nQ2GQ2J!uQ_y!uQ$x!uQ=tfsfrQ2vfq!u\%!uY/!uQS!v0&OOfvQ2pfuQ2wfw!uQ3!uH$1nQ2HQ2I!uQ_}!uQ$|!uQ=xfwfvQ2vfu!u\%!uY/!uQS!v0&OOfzQ2pfyQ2wf{!uQ3HQ2IfiQ1Dp+01@f~!$#9&!$$85p+01AQ!$#^$!#}_%!#VO'p,1c!sF$!sm$!skBB!sk/!uv%tpp,2loO7!sx$!#wb&!#P-&!t#$,2m!s0$@p,2spQ28O7g01;KS2y!s=,!#Q\'!#QM,O6O2!w{^p+01CO2O6!u1%!x%<}f|f{Q2vfzfy!x6%!x3,!x%S!xb&OO!vm%2pf~Q2w!wG%!x/0!wD1!v|'!wD@D!wDVD!wD+C!wD,Q!w?%C!w?A!sx:E!sx+D!sx4D!sx>!x7bG!x7'F!x7<!vb$p!{2,2vf~!xK%!xH/p!x@R!xw&!x@%DQ2!t5$C!xC&E!xC3!vO6G!vO+F!vO4G!vO>ff!y4'Ip+01H!y4BJ!y4<f5O8!#rg$!sn$!#ZN$1uQ19Q2uO2S2zO4g01<iQ1CQ2zQ1C!sT,J!sh%0O4i2P1zpB012Pf0g01=ES2{Q2qQ1T!#S{%|O2S2}g01=bS2~O6!sl,I!#[j%}!t7$?KS30!s`'6O1S31O2S32!#Z^$QiS33Q2q!#fd$33Q!sD%4!s4%g01@<S35Q2q!s?&6O2S3!#kG/S38g01@\S39Q2dQ2hO2S3:Q2jQ33Q2dO2S3;!t&&2hO2!s?'i!#dC&S3!$:H&3=!sN'!s\$>g01ADS3?g01A`S3@!t,%f1O3!#Wm$i2Q2Ha!vC$QS3AQ3>Q3?!si'iO2S3B!#e6,QS3CQ30Q1[!uA&D!sQ&1[O2Q!uh'Q35!sH,EO2S3F!uc1Gf2g01BDS3Hg01B^S3Ig01CD!u-'O2Q3;eS3JO1S3KQ3<!xU$7g01CeS3LO1Q1OQ3LO1g01DQS3MQ1Cf!t<$Ng01DoS3!$9=&1EMS3Pg01F1S3Q!s;'F\S3R!~1$Wg01G[S3Sg01H;S3TQ1Cg01HfS3U!s1%IIS3V!yw$3O2S3Wg01IlS3X!ta$sO2O3g01JOS3Yg01K6S3ZQ1CQ3WQ!sI&|O2S3[O3!y^$KYS3\O7g01L9Q!t^&Q3SO2S3]g01L[f0f2Q!v4$MMS3^g01MmS3_!#oi$!s6$NMf0f!v@$_O3dg01O9!t?$3f1O3O4S3`i2R4__ffpB212Ri2S8__varmap!s8$Si2T5__wit!s5$Ti2U4__x1!xr$U!u`$!#_g$Rf0!uX$Q2{f0!u?$O!#j`$Uf0Q2qO1i2V7__arith!sq$Vi2W7__sat67!s7$Wi2X!s7&5!s7$Xi2Y!s7&6!s7$Y!sN'Z!s=&8!s7$Z!tR&2tQ2}!w$$OXS3a!s9$}!~L0L!~L+!~G&1Q2tf0!~%/K!~%&tO4fn!#4O&M!sc$!#4OAN!#4O<9O8!#oR$!sn$O2g01P6!#8|^O!#8|&NQ2lg01QRS3bQ1[!#hz&g02]`S3cg01TNS3df}!$&g,BQ1:f2!#a^$!$=L$O2S3e!~C'!~I'[2a0!vE$[S3fQ1=Q1YQ1Zf!~-$1kO4S3g!#d@$S3h!#kJu!wu$!wW$+01MOK!#;Z<Jp!#9:+2vp+01Gp+01Fp+01!#=_%!#?i'p!#<,'f~f}!tbR!#<Y&!#;r$L!#;r%K!#;r%M!#;r+g02_?!wU+!$B|&Q1^Q1`Q1XQ1aQ1bQ!$Aj1Q!$AO?Q1eQ!$@q1Q1gQ1hQ1iQ!$?O'!us$f}!uuH!wz8!vm1p!x1`!vM'p!x91f5f1Q32Q38Q3:Q3=Q3AQ3CQ3DQ3GQ!#7g'!s%,EQ3Lg01WLS3ig01X8S3j!#6l$XaS3k!s1%YJS3lQ3lg01YiS3mO1O1S3nO2S3oQ!sV$Q!sQ$Q3lQ!sD$2!s6'mO2S3pO3S3qO3g01ZHS3rO2Q27Q3L!#q3$!#95'[4S3s!s\$MQ1Cf2O2f1Q!s8&!s>-4O2S3tf4g01[RS3u!#u?$4f3Q!s2+O4Q!#9m+\0S3v!#80+!#9c%Q3SQ3P!s=9T!t;$X!s+$3O2S3wg01\TS3xQ!#9v%>Q14O1S3yO2S3zO4Q3\O7S3{Q2_Q2WO1Q!t@]!#s}%!s%/!#sv'2!s+,2g!$Rw$!s$7S3|O2S3}g01];S3~Q3W!tq'40!tqaWQ3~Q!#<F%!v%%!#uy%2S41!v<-!s9&2O3!tH&!v8j8O1S43O2S44Q3~Q42!t,4!u5K41Q44!tm+O8!s$%Q3]Q3`!#=E$!#=9$!#=0$!#=$$i2\4__x!$+d$\i2]4__x3!s4$]i2^4__x!#;B$^Q!|s/2jQ33!$,U${Q3|f!v9$5Q1{f2Q2{f3!$,a$Q1{Q43f5!s0$f4Q2{f5Q43!$,|$!$&G=U!s+$\!s+$]!s+$^f0Q1[p,8stack_ofg01]bS46O1Q2qp,2lop,3HA0p,4Hlo0p,5HlenEp,4Hs64O!#>7$V!#>N$!#>k$!#>`-!#>U%!#3kC!~B&!~@'Q3N!}L'!z:\xg01_@S47!y+,2dO2S48Q11!{z%!x@'S49!y'+49!xHC!wm%f0Q2iO2Q2jf1!#II,!#BH,p,5Hsp63O2!vBGfuf0OtQ2[Q!#>~/Q3cQ3df~Q3fQ!#=tzM!#8f'Nf0OL!$?i0!s/~!s/O!$4t$nQ1BQ2[fB!#?j&oQ19Q3cO2S4:!#Yb0@f?f>Q2v!$Dh'!$;K&5p+01Q!vER!$:O'Op+01_!tG'!yf$;p+01^Q2wf0!#TS,3!$+}+<Q3eO3S4<Q1nQ2yf!wt$!#T:9S4!u]%tQ1Z!sO$!#G%%S4>Q1nQ3g!sj$5Q28p+01`f0!t7%26!#FR%!s8&q!se$O2S4?!$%v$!s$'!#DW$O2i2_2t6!s4$_O2i2`2t5!s4$`O2i2a2t!#4K$aO2i2b2t!#4g$bO2i2c2a7!s4$cO2i2d2a!sl%dO2i2e2a!sl%eO2i2f2a!sl%fO2i2g2a!sl%gO2i2h2a!tZ%hO2i2i2a!#L7$i!tp&[O2i2j2x!$'k$jO2i2k2t!sB%kO2i2l2t!sX%lO2i2m2t!#GH$m!#[CaR!#IE&QQ2lf2!$#P$!{o~!{ocD!{o&!{dQS!{d`aQ!{Y%`!{Y8!{L%!{+%!zr8b!zr4!s8%!zh;!s-$_!s-&`!s-&a!s-&b!s-&c!s-&d!s-&e!s-&f!s-&gO!z++!s-$!y~-!s-$jO!yr+!s-$lO2!xc~!xcbE!xc:A!xc@T!xc`b!xc&a!xcYc!xc4c!xc~!xc[!#3CaV!#3C&UQ2lf6!#3C~!#3CP!yU1G!yU:C!yU@V!yU`d!yU&c!yUYe!yU4e!yU~!yUU!xR~!xRYH!xR:Df@!xR>W!xR`e!xR&d!xRYf!xR4f!xR~!xRS!~ybZ!~y'YQ2lf:!~y~!~yI!yD1J!yD:FfB!yD>Y!yD`g!yD&f!yDYh!yD4h!yD~!yDM!xA~!xAPK!xA:GfCf?!xA<Z!xA`h!xA&g!xAYi!xA4i!xA~!xAK!~Wb^!~W']Q2lf>!~W~!~W@!y31M!y3:IfEfA!y3<\!y3`j!y3&i!y3Yk!y34k!y3~!y3E!x0~!x0GN!x0:JfFfBQ2vf>!x07]!x0`k!x0&j!x0Yl!x04l!x0~!x0C!~5bb!~5'aQ2lfB!~5~!~57!xz1P!xz:LfHfDQ2vf@!xz7_!xz`m!xz&l!xzYn!xz4n!xz~!xz=!ww~!ww>Q!ww:MfIfEQ2vfA!$pI-!ww'`!ww`n!ww&m!#c-==Q3e!x/&!x%=o!x%4o!x%~!x%;!}ubf!}u'eQ2lfF!}u~!}u-!xs1S!xs:OfKfGQ2vfCf?!xs5b!xs_20!xs&o!xs>?!xsF21!xs3!s8&!xs~!xs0!wp~!wp5T!wp:PfLfHQ2vfDf@!%6[%!wp-c!wp`1!wp%20!wp>@!wpG2!wp42!wp~!wp3!}]bj!}]'iQ2lfJ!}]~!xb3V!xb:RfN!$nd$FfBf>!xb3e!xb`3!xb&2!xb>B!xbG4!xb44!xb~!xb,!w_~!w_+W!w_:SfOfKQ2v!#R?$f;!w_1f!w_`4!w_&3!w_>C!w_G5!w_45!w_~!w_'!};bn!};'mQ2lfN!};w!xQ1Y!xQ:UfQfMQ2v!#Q]$f=!xQ1h!xQ`6!xQ&5!xQ>E!xQG7!xQ47!xQ~!}&r!wN1Z!wN:VfR!$zm$J!#5\'!wN-i!wN`7!wN&6!wN>F!wNG8!wN48!wN~!|qa22!|q&21Q2lfR!|qn!x@1\!x@:XfTfPQ2v!#PA$f@f<!x@/k!x@`9!x@&8!x@>H!x@G:!x@4:!x@x!w=u]!w=:YfUfQQ2v!#O_$!#5%%!w=+l!w=`:!w=&9!w=>I!w=G;!w=4;!w=v!|Ob6!|O'5Q2lfV!|Oe!x/1_!x/:[fWfSQ2v!#Ns$!#?_%!x/+n!x/`<!x/&;!x/>K!x/G=!x/4=!x/p!w+l`!w+:\fXfTQ2v!#N/$!#4N'!w+&o!w+`=!w+&<!w+>L!w+G>!w+4>!w+n!|,b:!|,'9Q2lfZ!|,\!wv1b!wv:^fZ!%5O$RfN!#>b,!wv%21!wv`?!wv&>!wv>N!wvG@!wv4@!wvh!vscc!vs:_f[fWQ2v!#LW$!#3s,!vs$2!vs`@!vs&?!vs>O!vsGA!vs4A!vsf!{cb>!{c'=Q2lf^!{cS!we1e!we:af]fYQ2v!#Kk$!#=e,!we$4!we`B!we&A!we>Q!weGC!we4C!we`!vbZf!vb:bf^!%?<$V!#3@2p+025!vb`C!vb&B!vb>R!vbGD!vb4D!vb^!{AbB!{A'AQ2lfb!{AJ!wT1h!wT:df`f\Q2v!#J;$!#<h-p+027!wT`E!wT&D!wT>T!wTGF!wT4F!wTX!vQQi!vQ:efaf]Q2v!#IO$!~e/p+028!vQS5!vQ/F!vQ&E!vQ>U!vQGG!vQ4G!vQV!zwbF!zw'EQ2lff!zwA!wC1k!wC:gfcf_Q2v!#Hc$!#;k-p+02:!wCS7!wC/H!wC&G!wC>W!wCGI!wC4I!wCP!v@Hl!v@:hfdf`Q2v!#Gw$!~2/p+02;!v@S8!%s_%!v@$I!v@&H!v@>X!v@GJ!v@4J!v@N!zUbJ!zU'IQ2lfj!zU8!w21n!w2:jff!%N&$^fZ!#:n0p+02=!w2S:f6!w2,K!w2&J!w2>Z!w2GL!w24L!w2H!v/?o!v/:kfgfcQ2v!#FG$!}W/p+02>!v/S;!}W$!v/&L!v/&K!v/>[!v/GM!v/4M!v/F!z3bN!z3'MQ2lfn!z3/!vy1q!vy:mfifeQ2v!#E[$!#9q-p+02!%d'S=f9f5!vy'N!vy&M!vy>]!vyGO!vy4O!vy@!uv6r!uv:nfj!%US$b!||3p+02A!uvS!#Qb$2!uv%O!uv&N!uv>^!uvGP!uv4P!uv>!yib!$hT&2QQ2lfr!yi%!vh-t!vh:pflfhQ2v!#D'$!#8t-p+02C!vhS!#ZF$4!vh%Q!vh&P!vh>`!vhGR!vh4R!vh8!ue,u!ue:qfmfiQ2v!#C?$!|I/p+02!%jyS!#OW%!ue%R!ue&QQ2wf1!ue9a!ue+2yf1p!%Jp=1!$r0&1!$r0+!s;$Y!s;$!%7/&!vF0Sf1!vF2!s8&q!sZ$!vK2!z/a!$c@&2UQ2lfv!z/%!wB$w!wB:sfofkQ2v!#C>$!#8b-p+02F!wBS!#X\%!wB%T!wB&SQ2wf3!wB03aQ2[!ta:tfpflQ2v!#A_$!{f/p+02G!taS!#MD%!ta%U!ta&TQ2wf4!ta,Q2[!x~,e!x~$S4@!y%&!t2$!y%D5!y%75!y%8Wf5!y%2!s8&r!xx,S4A!x}dZO2O6S4Bp+02YQ2lf1!&8G&i2n3ms!$vx$n!up,d!{p/4!umH4!um74!um8Vf4!um2!s8&!{p$4!#3=44@Q4A!uz2!uD,!yU:vfr!%cT$jff!#:%0p+02I!yUS!#XK%!yU%W!yU&VQ2wf6!{8-!|w&1:fg!va/8!vaH8!va78!va8Z!&J5$!va-Z!&JG,8!v_32yf9!tQH9!tQ79!tQ8[!&87$!tQ-!s8%2;O!#4sh!$Ya&2]!xS=zfv!%fV$n!xU3p+02M!xSS!#J2%!xS%[!xS&ZQ2wf:!xS22yf;!vpH<!vp7<!vp8^f<!vp2!s8&!xC$<!xA1!t+%=!t+7=!t+8_f=!t+2!s8&!t+$=!w{j!$SO&2a!w{=~fz!%i$$r!w}3p+02!%1AS!#E3%!w{%_!w{&^Q2wf>!}P3!vR$?!vR7@!vR8bf@!vR2!s8&!vR$@!wV0!sm$A!sm8cfA!sm2!s8&!sm$A!w?h!$Lq&2e!w?<p+01Cf~fzQ2vf!wD4p+02U!wBS!#IQ%!wB%c!wB&bQ2wfB!wB3!v>$C!v>8ffD!v>2!s8&!v>$D!w',!sX+gfE!sX2!s8&!sX$EO2S4C!vqd!$F,&2i!vq@G!vv&Q2v!#4>$!vv/p+0!tB$!vtP!#:F%!vt%!$pg%2fQ2wfF!#452!v/'ifG!v/2jfH!v/+H!v_+!sD'kfI!sD+IO2S4D!vKb!$?=&2m!vK@K!vP,Q2v!~i%!vP/p+02!$c]S!#8A%!vN%!$c]%2jQ2wfJ!vN3!uv'mfK!uv+LO2Q3aQ1:Q3eQ1:!v#a32!v#&31!v#@O!v+,!%Xj%Cf0!v+1p+02a!v&S!#6H%!v&%o!v&&nQ2wfN!v&/i2o2b!%;j$og01`jp+030!sZ$fM!%_6@31!%_6-S4Ep+02Zf5f1f0fAO9!%xh$30fMQ4EO3g02`f!s7%N!zk&Xf6f2g02K6S4FO7Q1lfNO1p,4FREE!tK,27!&p7$4GO3S4HQ1Wp+033!tL$g01lnQ!&JcDWg01nRg0204S4IO1p,9c!%LI&Q4IO1g021VS4JQ1GQ4H!ug93!%aw0!y#R3O2O6Q28!&U@2Q!tC,WO3S4KO3S4LQ2WQ4K!&E3%4M!&_23!s%<BQ1:f7!%as&!&I<$+03?O1!%fp$!%ax+!s+D12[!sD;!&Q?&!t\&3?!sO;S4NO@g0223!|[_4!|['3Q!&PBGW!|y3!|j&!zb$!$ZaR!%h3%33fP!%N='4LQ4MQ4NOO!~<@Qp!%M^&I!tP'Q3ef|fx!#R5$fhfd!taW!#Rf&!~=$3!$\D%30Q2wfP!~=,f0!tb~!tb<!t`$!~G%P!vY+!vW$g023P!&#^/33fP!#3lA4!&#[T!t=$mE!&@C$!%{5'!s5&!&#U:f2!#W-$1C!|D-4O1Q!%pQ%:!|a%!&e5$!|k25!|k%i2p3inp!|H$pQ3H!s[+!sx1O2S4OO2!%h&%+02^O6!t1&3eQ4OO3eQ!%p+/{!z5&{f0!#4f3O!#b{&P!%f1N!%f4%Q3i!%eR3nO1S4PO2!s?'oQ3p!wA$!%eK8!%e40tf2!%dq+!%eQ75O2f5Q!%eIA!%Z{;!%dLC!%b{m!%bk+4O2S4Q!%bfiU!s+$[Q4!z-$~Q4Q!s}g!%cR%Q!%cR[!uj,[O3Q!%eL,!%c]&!%^=B!s+$\!s+$]!s+$^i2q4__x!%UP$qQ!z?2!%cX$4O2Q!%cN/5!#Ey${Q1RQ2|!yE$6!%c_'7!%c_$5Q2{Q2{f6Q2|O2f7!{j%!%cf;!s+%!%cl7!s+$qf!%cr1Q46!#>`5!%c~A3Hsf!%d+&:!%`hFQ2zQ2~O6g023kp+02YOZ!#<E'2[!#;/`Hp+02!$dMR!#7;&6fS!#;/3f!&wP$R!$0aB!s/~!s/4@Q1@!s/$!s%$2!#tH3C!#Vw9Af@f?!vG&[!'#',9f8f7p+039!vWRf!&rk%OOf2g025WQ4:O1S4Rf1!#pe8mf1O1!&@Q/fDf0Q4K!#;#A+03IfDfff0Q2u!#:w$1ng0270S4SQ1ZQ4Lfff0O4Q3!#q,,!#wc&i2r3fc!&c>$rO2i2s2F!s4%s!$-R4!s-$!%&je!s-$!%;}&!%Y>,!s-$!%_~0^Q2`f3Q2k!%_H~!%_HR!y{CE!y{F]!y{7;!y{^Q!yqPF!yqJKfFfh!yq0Q!yl+h!yl<!s-$r!s-&!y_~!y_;!y1~!y1B!y:LF!y::B!y:-^!y:7<!y:~!y:1G!y:JLfGfi!y::i!y:~!y:_!#3k47Q2k!%_p~!%_pI!yNC!%ZM>!yN'`!yN7>!yN~!yN1I!yNJNfIfk!yN:k!yN~!yNY!y%~!y%bI!y%:EfA!y%+a!y%7?!y%~!y%1J!y%JOfJfl!y%:l!y%~!y%W!#3I4;Q2k!%`@~!%`@@!y=C!%[-Bp+01c!y=7A!y=~!y=1L!y=JQfLfn!y=:n!y=~!y=Q!xp~!xpYL!xp:HfDf@!xp&d!xp7B!xp~!xp1M!xpJRfMfo!xp:o!xp~!xpO!#3#4?Q2k!%`h~!%`h7!y+C!%[gBp+01f!y+7D!y+~!y+1O!y+JTfOfq!y+:q!y+~!y+I!x_~!x_PO!x_:KfGfC!x_&gf?!x_5E!x_~!x_1P!x_JUfPfr!x_:r!x_~!x_G!~]5CQ2k!%a8~!%a8-!xsC!%\HBp+01ifA!xs5G!xs~!xs1R!xsJWfRft!xs:t!xs~!xsA!xN~!xNGR!xN:NfJfF!xN&jfB!%ll0p+03H!xN~!xN1S!xNJXfSfu!xN:u!xN~!xN?!~;5GQ2k!%aV~!xbF!%\mBp+01l!$Qd%!xb0J!xb~!xb1U!xbJZfUfw!xb:w!xb~!xb9!x=~!x=>U!x=:QfMf!$'-&m!$yn%!x=0K!x=~!x=1V!x=J[fVfx!x=:x!x=~!x=7!}q5KQ2k!%ajx!xQC!%]:Bp+01o!%7i'!xQ-M!xQ~!xQ1X!xQJ]fXfz!xQ:z!xQ~!xQ1!x+~!x+5X!x+:TfPfL!x+%20!%/t'!x+-N!x+~!x+1Y!x+J^fYf{!x+:{!x+~!x+/!}O5OQ2k!%a~o!x@C!%]_Bp+022!%9f,!x@+P!x@~!x@1[!x@J`f[f}!x@:}!x@~!x@%!ws~!ws+!$lL:WfSfO!ws&3!%G$,!ws+Q!ws~!ws1\!wsJaf\f~!ws:~!ws~0!%YG2!},$SQ2k!%b:f!x/C!%^+Bp+025!%GJ/!x/&S!x/~!x/1^!x/Jcf^p+01A!x29!sA&!x5z!wh~^!wh:ZfVfR!wh&6!%HP/!wh&T!wh~!wh1_!whJdf_p+01B!wh=B!whz!|o5WQ2k!%bZ]!w|C!%^]Bp+028!%^b1!w|$V!w|~!w|1a!w|Jffap+01D!w|=D!w|t!wWua!wW:]fYfU!wW&9!%Ue1!wW$W!wW~!wW1b!wWJgfbp+01E!wW=E!wWr!|M5[Q2k!%bzT!wkC!%_6Bp+02;!%_;2p+03Y!wk~!wk1d!wkJifdp+01G!wk=G!wkl!wFld!wF:`f\fX!wF&<!%V`53Z!wF~!wF1e!wFJjfep+01H!wF=H!wFj!|'5_Q2k!%cBK!wZC!%_gBp+02>!%_l2p+03\!wZ~!wZ1g!wZJlfgp+01J!wZ=J!wZd!w5cg!w5:cf_f[!w5&?!%W[53!$u-S7!w5[h!w5Jmfhp+01K!w5=K!w5b!{a5cQ2k!%cbB!wIC!%`@Bp+02A!%`E2p+03!&X4S9!wI[j!wIJofjp+01M!wI=M!wI\!v|Zj!v|:ffbf^!v|&B!%XV53!&W9S:!+SA$!v|Uk!v|I40fkp!'?n$!v|;N!v|Z!{?5gQ2k!%d&9!w8C!%`qBp+02D!%`v2p+03!&UVS<f8!w8Ym!w8J2fmp+01P!w8=P!w8T!vkQm!vk:ifefa!vk&E!%YQ53!$uOS!%YQ$!vkVn!vkJ3fnp+01Q!vk=Q!vkR!zu5kQ2k!%dJ0!w#C!%aJBp+02G!%aO2p+03!&RnS!&%I$!w#Vp!w#J5fpp+01S!w#=S!w#L!vZHp!vZ:lfhfd!vZ&H!%ZL53!&QiS!%ZL'!vZSq!vZJ6fqp+01T!vZ=T!vZJ!zS5oQ2k!%dj&!vn@!%a{Bp+02J!%b$2p+03!&P-S!&$J%!vnUs!vnJ8fsp+01V!vn=V!vnD!vI?s!vI:ofkfg!vI&K!%Z\53!&O%S!%Z\'f3!vIQt!vIJ9ftp+01W!vI=W!vIB!z15sQ2k!%e2&!v]7!%bTBp+02M!%bY2p+03!&MFS!#\K%OOf5!v]Qv!v]J;fvp+01Y!v]=Y!v]<!v86v!v8:rfnfj!v8&N!%Y;53!&LAS!%Y;'f6Q4Rf!&dH9mf2!v83w!v8J<fwp+01Z!v8=Z!v8:!yg5wQ2k!%dj&!vL-x!vL:!%c5&p+02P!%c:2p+03!&J^S!#Yv%OOf8Q4Rf4!vL;4!vL3y!vLJ>!'ra$\!vL=\!vL4!v#,y!v#:ufqfm!v#&Q!#C<$!|a,p+03!&IYS!#Og%OOf9Q4Rf5Q!%l27mf5!v#3zf1!v#H?fzp+01]f1!v#;]f1!v#0!yE5{Q2kfz!yE%!v>${!v>:wfsfo!v>&S!#BS$!#7Z+p+04!&GyS!#WL%OOf;Q4Rf7Q!%k-Oxftf!%,U%2T!#@W$!zy,p+04!&EdS!#LO%OOf<Q4Rf8Q!%k'8mf9!ww3~f5!wwHCf~p+01af5!ww;af5!ww-S4T!wz6p!+<\$k!%j--t3ms!~q%t!ts&8!ts3}f4!tsHB!'~-$`f4!ts;`f4!yl1!v5,4T!t}<!x6:!%d:&p+02V!%_@544!x6S!%_@'f>Q4Rf:Q!%id6mf;!v?2p+01Bf8!vBHFp!+%4&df8!vE;df8!vE-!t:4Cf9!t:H!%Vu$p+01ef9!t:;ef9!t:+!wH8D!wH=!%c_&p+02Z!%_F548!wHS!%_F'fBQ4Rf>Q!%hY4!v&1Ef;!v&HJp!+,`&hf<!v&;hf<!v&,!sj5!%Zj+if=!sj;if=!sj&!vl8H!vl<p!%c4,p+02^!%_A54!%&FS!%_A'fFQ4RfBQ!%gM4!u]3!%MI$p+01kf?!u];lf@!u]'!s@2mfA!s@$!uu8L!uu@!%b8,p+02b!%^k54!&2nS!%^k'fJQ4RfFQ!%f'5!u6/ofC!u6%!%^a$4!#Zf$!uB6P!uB@!%a/0p+02f!%a42p+04!$h}S!%^-'fNf0fJQ!%dS2i2u1bpB012ug028Lp+04Sp!%_g%21fE!%Q=@4T!%Q=/!{Z%Sf5f9O9Q1n!+Wl%OfEQ4K!#?n%tQ1Zf!,#C&tO4Q4C!#8&'!sT$PfF!sT2F!sT-!%br$F!#4-;Q!w,@!wy$Hp!#4V$!w,$gp+01@f{!#?^$!#?V$p+04!$gNS!#@2%OOfOQ4:fKQ2wfG!#8\2!uW$RfH!uW2I!v,/D!%tp-J!uq4J!uo:U!uo@P!ut,!uo&kp!+;i&!ut0p+04!%~<S!#C$%OOfSQ4:fOQ2wfK!ur3!uF$L!uF4MO2g02:<!|a+2:fN!%on$!,ZD'N!z2+Q1KO3O1S4UQ1RQ4UQ!,]d+!sB&2S4Vp+01ff:g02;]S4WQ1B!,5O-Q4UQ4VO4S4XQ4XO3g02<7S4YQ1yQ4X!%bf:G!%bf%Z!%UL$H!sT%O2O3!+0~`!%Q@E!+8r&!+07D1{f0f0O2!+/~'1[O1S4[!%N7G1{!vo$[O2eQ3ag02<NS4\Q3l!s%~!s%~!s%~!s%~!s%D4P!+?3'4]O1S4^O1S4_!+?Z<!s$~!s$~!s$QS4`Q4\!%Xn%1[g02<mS4af0O1O2!s:%Q1JO2S4!$79&Ig02=M!sX+Q4aQ4`O1S4cO2S4d!sZ'!+Cy,2f!t<,eO2S4f!%Z0'!sP21>Q15O1S4!+D8'S4hO2S4iQ4fO2g02>8!%[8&{Q1Cf!%ml$F!s4%!,mL$>]Q1{f1f0O2O1i2v1y!sJ$!,_3$FQ4dQ4ig02?;!%\/21C!t`$!s{-!s19R!sS&3H!t?%?a!tJ+@DQ1R!tJ&4!vN&!+3a$I!ua$[!s[%!+]f$4cQ4hg02@h!wH$!tR'4aQ4a!tJ:4\!sg&!wh'!s>'`Q4h!sA'hO2O<OBQ4fQ4f!s;'fO2O<!#6n}!%bd$!+],&!tR$3Q3~!s?4eO!+Gf,!#7<E!+[n$4h!zK$f0!sg%!#7L%Q!#7EHO4Q1{!xf$bO2eg02AMQ1kO1S4jg02Bi!+Su~!+Su2OHO6!|I1j!|w$4VO2eO!+Y$&!#=\%O4g02bTp+02;fO!#^x';g02dB!#<Y1KQ1Ug02e!+]q$!#EM$UO3Q4Y!s4$UQ4ZO3Q!#=h%!s7$!sE11V!#=2%GQ1U!wj$3O5O6Q1lfOO1g02f4p+01ZfP!%qI%1Up!%rZ-30p!#L<&!+u;$!%r^+p+04N!#[D'7p,8rd_!#Lx/^!t%$p+02<fP!#Lx$Q1Xf@p+04GO:f1f0fHOJi2w3PM!+E|$wi2x3GH!s3%xi2y3_H!|4%yi2z2_!,Af$z!}B%n200100001012!s/$00i2{1!sK%{i2|5Hinv!|\%|!sZ'1!sZ6}1a!t@$}Q4Rg02F3Q3c!|d79Q2dQ43O2Q!+jx'!s4$!+jx%c!sE'S4kO!+k'&4l!s/%!+jC%!+jk$43!+jk+!tm$Q!+jb/!se,!+j_$!~-,4lf5Q3JO1Q3<!~55!%p1$!+VP+2GQS4m!%n<Uw!~C$!+U<4>!+U<6!+UE-2!,JL+!s$AS4nO2S4o!#3;%S4p!%nxAoQ3xQ!+Me$48Q19!%n8+!#3x;Q1n!vo'!t;$qQ2jQ4n!v}$O2f0!#3m$i2~!+gm%9!s7$~!#3~@!sJ%i30!s[%7!sl$30!t:,3c!y$&c!t7&e!#7G<0Q4nQ2dO2Q4qQ3>!sh'5!s='S4rO2S4s!%nc-g02H5S4t!sJ'g02HVS4u!~b$CQ2dQ33O3S4vO1!s9&4nQ1Rg02HoS4wQ2dg02ILS4x!t4,yO2Q4r!+kr%!t2%IiS4z!sH%Q3HQ3Ig02JPO2S4{Q3;!&ZG&s!vq$r!+q7&4Fg02KRS4|!t&,}eQ4}Q4tQ!+r<%Q!ty+31!ty&~O1S5!&L9$!&=I$RQ4wQ31Q4x!s\'O2Q3E!to,Q4z!s@%Q4{!}5&31O2eS5!&XE%3F!s=$E!sc'4FQ4|!ss'S52eQ52Q4t!+v^&Q!tM+2q!tM0!+v~&5!~T$6!tP1!sC$Q!tA+7!tA$6!tA1!sg+4eQ54f0!~c$>f=f0f!#>$&}!~[$B!~J$}f>!~>'p-0Q!#@[5!s%%!+d<$2M1S55!%|r$g02M]!s-%NF!u@$r!+]t%!%}M%4]!#=U$pO3Q!s['!sA'_!sL,^!sL%iQ3qQ3!&Uq%!%}gB!%}m&8!%}I,2!%}g/6O2!sD/!%~54!sR-7!%~;18!s21!sV48!t&1!%~k0O!%~mD!s=8g02NgS56!#6<U!+ef$!xc$7Q3YQ3w!#4Y&6!%|`I!&#7$5O2S58!sh$!+yN$2OKS59Q1CQ57!+cI+3y!&,-$Q3z!%|},!&%9Cm!ul:On!s?7f:O6!+^4EQ48!#7=+!&$8B!s=9!w9W48!w-X4o!v{+Q!vv%48!vv&4g!vq%W!vqN!w0;p!&+9`wQ3~!vv,!yXJw!#Xx/O8!u4F!svCx!+jg,!&=~$!&-gf}!tw$!t#$2eO2S5:!s}hz!y#0!sr`5:!&-~+58Q41!&1Yh!&0Z%1!xFQW!{O18!s$3!&0LR!s+$qi314__x6pB0131i324__x7!s4$2i334__x8!s4$3i344__p1!s4$4!#:A>4~g02PRS5;!#;w%1BQ1Cf4!#<M'f8O2f5!#<@,1nf9!+iH%!#?5%vQ!sd1!#@Y$Q4wQ2df9O2f3!#=#-!#Ay+f5O!&1a/!&2e%9O!+o?&7O!,x-$Cf:Q33O3Q1{f9Q2{f:!&cU$Q!&2h$9!sM+9!sM$!sz/!s+P!&2u=pB1131!s+$2!s+$3!s+$4f0Q4sQ53Q4yQ1[Q36!&2x+!&3I0Q4rf6f;f<f=!&3;14HspE!+pB2B!#Fu$!#FL,Wi352zhpB2135!w/'r!ug$ei362H7!sA$6i372H6!s2$7i382H5!s2$8i392H4!s2$9i3:2H3!s2$:i3;2!#O2$3;i3<2H1!s2$<i3=2H!#G^$=!tO${p!#H;?!#D]&5Q3c!#GT$!ti$O3!,Ad1!#li&O!#li?!#zj+!%]`%2ef}fy!$3O$!$3G$p+04!&{6S!$3{%OOfMQ4RfIQ2wf!,A-/e!#Qs$i3>3Hk2!|O$>!#QL<!#Q{%3?4Hfr!sT%?!#RV'1!sT;@5He!#RQ%3@!t'+!sU<A4Hfc!sT%A!t'Cf|f0O!+k4${!t$C!s+$!sx812F!tN-B3!tM'B!sSEC2F!sR%C!sRED2v!#4{$D!sREE2v5!sR$E!sREF2v4!sR$F!sREG2v3!sR$G!sREH2c!#6m$H!sREI2c!uR%I!sREJ2c!uR%J!sREK2c!uR%K!sREL2c!uR%L!sREM2!xR&M!sREN2c!#9Q$N!sREO2c!s2$3O!sREP2!{{&P!sREQ2v!tR%Q!sRER2v!tR%R!sR=i3S5Hpost!sO$S!sa$ti3T3s!+sY$3Ti3U1u!s1$UO:i3V2FCpB213Vi3W3PM!#65$Wi3X5Hinv!s5%Xf}fEO6i3Y3MI!t~%Yi3Z3WM!s3%Z!t_+!#3a;[3MU!sS%[!sSE\3GH!sS%\!sS'!#4c<]4STK!sT%]!v77!sT1^3FR!sS%^!sSE_3H!&b$$3_!sSCfx!#4`Q!#43E`2u!}3%`!sREa2u!}3%a!sREb2u!}3%b!sREc2u!}3%c!sREd2b!#3_$d!sREe2b!uR%e!sREf2b!uR%f!sREg2b!uR%g!sREh2b!uR%h!sREi2b!|O%i!sREj2b!yy%j!sRC!s+$o!sxEk3x9'!sy$k!sSEl2u!ty%l!sREm2u!ty%m!sREn2u!s2$3n!sRA3<!sX$nO:i3o2MIpB213oi3p3STK!s3$p!#Bh+!s2%3pi3q2FR!se$q!se$!#k?=!t_'r4Henv!sZ$r!sT'!#3-62!sT$s3Lcw!sS$si3t5Lcsep!s5$t!sb+1!t8;u6Labove!sV$u!sVEv5Lmono!sU$v!sUEw6Ltrans!sV$w!sVEx5Lrefl!sU$x!sUEy4Lloc!sT$y!sTEz4Lpo!v8%z!sTE{5Lpush!sU$!#5OCi3|4Lown!sT$|!sTE}5Lperm!sU$}!sUE~4L!xB'~!sTD404LstkpB0140!sTE13Lmi!sS$1!sS=i421LpB2142i433Hf!w;$43i442PM!s2$4i452GH!s2$5i463Hrd!s3$6i474Hi!{6%47i484E!&eP%48!tT$_!s+$`!s+$!,]g$bi493x1!sE$4!,2_$!t@$2!sy$2!#I{$f!s+$!,RV$!wn$2!u>$2[!s+$j!s+$!u}$2!yg$2mi4:2!u0&:i4;1F!s1$;!sC$4i4<2!#?D$4<i4=2p!v3%=o").
Qed.

(** inflateEnd returned: free(out), then [pcr_s1]. *)
Lemma pcr_s0 : forall (pi po : ptr) (st : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 t3 t4 t5 t6 : word),
  inp = addr pi -> outp = addr po ->
  pcr_inv st m ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g))) :: (po, zlen (b_data (g_out g)))
                :: (fst (g_path g), PN) :: msg_allocs g) ->
  rd_eof st (g_fd g) -> rw_cells usegs m A hd0 -> pcr_pm m -> frm0 fc ->
  implM usegs (gbind gops (gfree gops (Some po)) (fun _ => gfree gops (Some pi))) st
    (fun _ st' ms' => implM usegs (gbind gops (gz_error gops g Z_OK None) (pcr_tail g)) st' Q ms')
    (MS (mkR (wz PC_GCR_IEND) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) x9 a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GCR_IEND) fc None m (seg_rom usegs)).
Proof using Hrng Hdisj Her Hmode Hgok HA0 HAlo Hsp63 Hlo0 HspE HlenE HenvE ERR CLOSE FREE rd_frame LAWS client Hsk Hsg Hsf Hs64 close_stack cstack_of stack_of gbind_mbind gret_mret.
  intros pi po st m F fc t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 t3 t4 t5 t6 Einp Eoutp Hinv Hrd GH PM Hfc. laws.
  pose proof Hinv as (Henv & _ & FR).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite pcr_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  eapply implM_evt.
  { eapply gcr_after_iend with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g))
      (mode := g_mode g) (fd := g_fd g) (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g)
      (inp := inp) (outp := outp) (direct := g_direct g) (how := how) (start := start) (eof := eof) (past := past)
      (level := g_level g) (strategy := g_strategy g) (reset := rst) (skip := skip) (seek := g_seek g)
      (err := g_err g) (msg := msg_addr addr g) (pad0 := pad0_14 g pad0) (pad1 := pad1);
      first [exact FR | exact STK | exact GH | exact MI | lia]. }
  intros ms1 H1. unfold gcr_at in H1.
  destruct H1 as (u0 & u1 & u2 & x9' & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                  -> & Hb0 & FR1 & STK1 & GH1 & MU1 & WM1 & MI1).
  subst b0.
  pose proof (pcr_seg st m m1 _ Hinv MU1 WM1 MI1 FR1) as Hinv1.
  assert (PM1 : pcr_pm m1) by (eapply pcr_pm_munch; [exact PM| exact MU1| exact WM1| exact I]).
  apply pcr_implM_gbind'.
  pose proof (FREE [(g_self g, GZ_STATE_SIZE); (pi, zlen (b_data (g_in g)))]
                ((fst (g_path g), PN) :: msg_allocs g) po (zlen (b_data (g_out g)))) as FC.
  unfold call_contract in FC.
  eapply implM_mono.
  { change (wz GI_FREE) with (wz (gzio_callee_pc_u CFree)).
    eapply FC; [exact (proj1 Hinv1)| cbv beta; rewrite Eoutp; reflexivity| rewrite pcr_sp'; lia| exact pcr_sp_mod|
                exact Hfc]. }
  intros u st2 ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & _).
  cbv beta. rewrite ret_pc_even by (unfold PC_GCR_FOUT; lia).
  destruct (pcr_after_call st st2 m1 m2 _ _ Hinv1 Hfr2 Henv2) as (Hinv2 & _ & _).
  assert (GH2 : rw_cells usegs m2 A hd0).
  { eapply pa_keeps_cells; [exact GH1| exact Hk2| left; reflexivity| cbn [fst snd]; lia|].
    cbn [fst snd]. rewrite gz_head_size. unfold GZ_STATE_SIZE. lia. }
  assert (PM2 : pcr_pm m2).
  { eapply pcr_pm_keeps; [exact PM1| exact Hk2|].
    apply (in_fp addr _ (fst (g_path g), PN)). right. right. left. reflexivity. }
  exact (pcr_s1 pi st2 m2 F2 fc2 v0 v1 v2 x9' c0 c1 c2 c3 c4 c5 c6 c7 x18 v3 v4 v5 v6 Einp Hinv2
           (rd_frame c st st2 m1 m2 _ [] (g_fd g) Hfr2 Hrd) GH2 PM2 Hfc2).
Qed.

(** A read handle with buffers: inflateEnd, then [pcr_s0]. *)
Lemma pcr_nz : forall (pi po : ptr) (i : IS) (ni ti no ao to : Z) (p1 p2 : list byte) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> s_z (g_strm g) = ZInf i -> g_size g <> 0 ->
  inp = addr pi -> outp = addr po ->
  rw_cells usegs mE A hd0 ->
  rw_cells usegs mE (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  zri mE (A + GZ_OFF_STRM) i ->
  pcr_pm mE -> rd_eof sE (g_fd g) -> frm0 fc ->
  implM usegs (gzclose_r gops (Some g)) sE Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_CLOSE_R) fc None mE (seg_rom usegs)).
Proof using Hrng Hdisj Her Hmode Hgok HAal HA0 HAlo Hsp63 Hlo0 HspE HlenE HenvE ERR CLOSE IEND FREE rd_frame zri_frame law_below LAWS client Hsk Hsg Hsf Hse Hs64 close_stack end_stack cstack_of stack_of gbind_mbind gret_mret.
  intros pi po i ni ti no ao to p1 p2 F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
         Ein Eout Ez Hsz Einp Eoutp GH ZS ZR PM Hrd Hfc. laws.
  apply (pcr_model_nz g pi po i); [exact Hmode| exact Hsz| exact Ez| exact Ein| exact Eout|].
  pose proof (Lstk _ _ _ _ _ _ _ HenvE) as STK. pose proof (Lmi _ _ _ _ _ _ _ HenvE) as MI.
  pose proof Hgok as (_ & _ & _ & _ & _ & Oksz & _).
  eapply implM_evt.
  { eapply gcr_to_iend with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g))
      (mode := g_mode g) (fd := g_fd g) (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g)
      (inp := inp) (outp := outp) (direct := g_direct g) (how := how) (start := start) (eof := eof) (past := past)
      (level := g_level g) (strategy := g_strategy g) (reset := rst) (skip := skip) (seek := g_seek g)
      (err := g_err g) (msg := msg_addr addr g) (pad0 := pad0_14 g pad0) (pad1 := pad1);
      first [exact STK | exact GH | exact MI | exact Hmode | lia]. }
  intros ms1 H1. unfold gcr_at in H1.
  destruct H1 as (u0 & u1 & u2 & x9 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                  -> & Hb0 & FR1 & STK1 & GH1 & MU1 & WM1 & MI1).
  subst b0.
  (* the frame pushed *)
  assert (MU1' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) mE m1).
  { eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [exact Hx| exact I]. }
  pose proof (Lpush c sE mE m1 _ sp (wz (bv_unsigned sp + -32)) tp lo HenvE ltac:(rewrite pcr_sp'; lia) MU1' WM1 MI1)
    as Henv1.
  pose proof (Lloc c sE mE m1 sp [] lo MU1 WM1 ltac:(do 3 eexists; split; [eassumption| lia])) as Fr1.
  pose proof (law_below _ _ _ _ _ _ _ HenvE) as Hbelow.
  change (Forall (fun iv => snd iv <= lo) ((A, A + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g)))
    in Hbelow.
  pose proof (Forall_inv_tail Hbelow) as Hbo.
  rewrite Forall_forall in Hbo.
  pose proof Hdisj as D.
  change (ivs_disjoint ((A, A + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))) in D.
  destruct D as [Dself Downed]. cbn [fst snd] in Dself. rewrite Forall_forall in Dself.
  (* the stream's allocations among the handle's *)
  assert (Hib : forall iv, In iv (fp_of addr (iblocks i)) -> In iv (fp_of addr (gz_owned dblocks iblocks g))).
  { intros iv Hiv. unfold gz_owned, z_allocs. rewrite Ez. unfold fp_of in Hiv |- *. rewrite map_app.
    apply in_or_app. right. cbn [map]. right. rewrite map_app. apply in_or_app. right. exact Hiv. }
  assert (Hpin : In (PP, PP + PN) (fp_of addr (gz_owned dblocks iblocks g))).
  { exact (in_fp addr _ _ (in_owned_path dblocks iblocks g)). }
  (* the path is disjoint from the stream's allocations *)
  assert (Dpath : Forall (fun jv => PP + PN <= fst jv \/ snd jv <= PP) (fp_of addr (iblocks i))).
  { unfold gz_owned, z_allocs in Downed. rewrite Ez in Downed. unfold fp_of in Downed |- *. rewrite map_app in Downed.
    apply pcr_disj_tail in Downed. cbn [map ivs_disjoint] in Downed. destruct Downed as [Dp _].
    rewrite map_app in Dp. apply Forall_app in Dp. destruct Dp as [_ Dp]. cbn [fst snd] in Dp. exact Dp. }
  assert (HKx : disj_all ((A + GZ_OFF_STRM + ZSTREAM_PUB, A + GZ_OFF_STRM + ZSTREAM_SIZE) :: fp_of addr (iblocks i))
                         [(A, A + GZ_OFF_STRM); (PP, PP + PN)]).
  { pose proof (Dself _ Hpin) as Dp. cbn [fst snd] in Dp.
    unfold disj_all. constructor; [|constructor; [|constructor]]; cbn [fst snd disjoint_from].
    - split; [unfold GZ_OFF_STRM, ZSTREAM_PUB; lia|]. apply pcr_disj_forall. rewrite Forall_forall.
      intros jv Hj. pose proof (Dself _ (Hib _ Hj)) as Dj. unfold GZ_OFF_STRM, GZ_STATE_SIZE in *. lia.
    - split; [unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE in *; lia|].
      apply pcr_disj_forall. rewrite Forall_forall in Dpath |- *. intros jv Hj. pose proof (Dpath _ Hj). lia. }
  assert (EO : own (Some g) = ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g)))
                               :: (po, zlen (b_data (g_out g))) :: (fst (g_path g), PN) :: msg_allocs g) ++ iblocks i).
  { unfold owned, gz_allocs, gz_owned, z_allocs, buf_allocs, msg_allocs. rewrite Ez, Ein, Eout.
    replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hsz).
    destruct (g_msg g) as [[p bs]|]; reflexivity. }
  rewrite EO in Henv1.
  (* what inflateEnd reads, carried over the frame push *)
  assert (ZS1 : rw_cells usegs m1 (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)).
  { eapply rw_cells_transport; [exact ZS| exact MU1| exact WM1|]. cbn [disjoint_from]. split; [|exact I].
    rewrite zs_head_size. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE in *. lia. }
  assert (ZR1 : zri m1 (A + GZ_OFF_STRM) i).
  { eapply zri_frame; [exact ZR| exact MU1| exact WM1| |].
    - cbn [disjoint_from]. split; [|exact I]. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE in *. lia.
    - rewrite Forall_forall. intros jv Hj. pose proof (Hbo _ (Hib _ Hj)) as Hb. cbn [disjoint_from].
      split; [lia| exact I]. }
  assert (PM1 : pcr_pm m1).
  { eapply pcr_pm_munch; [exact PM| exact MU1| exact WM1|]. pose proof (Hbo _ Hpin) as Hb. cbn [fst snd] in Hb.
    cbn [disjoint_from]. split; [lia| exact I]. }
  (* the stream in the handle's block, its allocations apart from it, the kept intervals owned *)
  assert (HOS : owned_in addr ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g))) :: (po, zlen (b_data (g_out g)))
                               :: (fst (g_path g), PN) :: msg_allocs g)
                  [(A + GZ_OFF_STRM, A + GZ_OFF_STRM + ZSTREAM_SIZE)]).
  { apply Forall_cons; [| apply Forall_nil]. exists A, (A + GZ_STATE_SIZE).
    split; [cbn [fp_of map fst snd]; left; reflexivity|].
    cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_SIZE, GZ_STATE_SIZE. lia. }
  assert (HSEP : Forall (fun iv => A + GZ_OFF_STRM + ZSTREAM_SIZE <= fst iv \/ snd iv <= A + GZ_OFF_STRM)
                   (fp_of addr (iblocks i))).
  { rewrite Forall_forall. intros jv Hj. pose proof (Dself _ (Hib _ Hj)) as Dj.
    unfold GZ_OFF_STRM, ZSTREAM_SIZE, GZ_STATE_SIZE in *. lia. }
  assert (HKO : forall sp', kx_off addr (((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g)))
                                         :: (po, zlen (b_data (g_out g))) :: (fst (g_path g), PN) :: msg_allocs g)
                                        ++ iblocks i) sp' [(A, A + GZ_OFF_STRM); (PP, PP + PN)]).
  { intros sp'. unfold kx_off. apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]; left;
      (apply Forall_cons; [| apply Forall_nil]).
    - exists A, (A + GZ_STATE_SIZE). split; [cbn [fp_of map app fst snd]; left; reflexivity|].
      cbn [fst snd]. unfold GZ_OFF_STRM, GZ_STATE_SIZE. lia.
    - exists PP, (PP + PN). split; [cbn [fp_of map app fst snd]; right; right; right; left; reflexivity|].
      cbn [fst snd]. lia. }
  (* the stream's allocations are not NULL *)
  assert (HIP : Forall (fun iv => 0 < fst iv) (fp_of addr (iblocks i))).
  { pose proof Hrng as R. rewrite Forall_forall in R |- *. intros jv Hj.
    assert (Hj' : In jv (gz_fp addr dblocks iblocks g)).
    { change (In jv ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))).
      right. exact (Hib _ Hj). }
    exact (proj1 (R _ Hj')). }
  (* inflateEnd *)
  pose proof (IEND ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g))) :: (po, zlen (b_data (g_out g)))
                    :: (fst (g_path g), PN) :: msg_allocs g)
                (A + GZ_OFF_STRM) ni (s_ain (g_strm g)) ti no ao to i p1 p2 _ HKx HOS HSEP
                ltac:(unfold GZ_OFF_STRM; lia) ltac:(pose proof HAal; unfold GZ_OFF_STRM; lia) HIP) as IC.
  unfold call_contract in IC.
  eapply implM_mono.
  { change (wz GI_INFLATEEND) with (wz GZC_INFLATEEND).
    eapply IC; [exact Henv1| cbv beta; split; [exact ZS1| split; [exact ZR1| split; [reflexivity| exact (HKO _)]]]
               | rewrite pcr_sp'; lia| exact pcr_sp_mod| exact Hfc]. }
  intros rc st2 ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & _).
  cbv beta. rewrite ret_pc_even by (unfold PC_GCR_IEND; lia).
  destruct (pcr_after_call sE st2 m1 m2 _ _ (conj Henv1 (conj Fr1 FR1)) Hfr2 Henv2) as (Hinv2 & _ & _).
  assert (GH2 : rw_cells usegs m2 A hd0).
  { eapply pa_keeps_cells; [exact GH1| exact Hk2| left; reflexivity| lia|].
    rewrite gz_head_size. unfold GZ_OFF_STRM. lia. }
  assert (PM2 : pcr_pm m2).
  { eapply pcr_pm_keeps; [exact PM1| exact Hk2|]. right. left. reflexivity. }
  exact (pcr_s0 pi po st2 m2 F2 fc2 v0 v1 v2 x9 c0 c1 c2 c3 c4 c5 c6 c7 s2 v3 v4 v5 v6 Einp Eoutp Hinv2
           (rd_frame c sE st2 m1 m2 _ [] (g_fd g) Hfr2 Hrd) GH2 PM2 Hfc2).
Qed.

(** A read handle without buffers: gz_error at once ([pcr_s3]). *)
Lemma pcr_z : forall (F : bvmap 5 word) (fc : bv 32) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  g_size g = 0 -> rw_cells usegs mE A hd0 -> pcr_pm mE -> rd_eof sE (g_fd g) -> frm0 fc ->
  implM usegs (gzclose_r gops (Some g)) sE Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_CLOSE_R) fc None mE (seg_rom usegs)).
Proof using Hrng Hdisj Her Hmode Hgok HAal HA0 HAlo Hsp63 Hlo0 HspE HlenE HenvE ERR CLOSE FREE rd_frame law_below LAWS client Hsk Hsg Hsf Hs64 close_stack cstack_of stack_of gbind_mbind gret_mret.
  intros F fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Hsz0 GH PM Hrd Hfc. laws.
  apply (pcr_model_z g); [exact Hmode| exact Hsz0|].
  pose proof (Lstk _ _ _ _ _ _ _ HenvE) as STK. pose proof (Lmi _ _ _ _ _ _ _ HenvE) as MI.
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Okerr & _).
  unfold in_int in Okerr.
  destruct (Her g eq_refl Hmode) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hz0 & _).
  pose proof (Hz0 Hsz0) as Ezn.
  eapply implM_evt.
  { eapply gcr_size0_to_error with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g))
      (mode := g_mode g) (fd := g_fd g) (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g)
      (inp := inp) (outp := outp) (direct := g_direct g) (how := how) (start := start) (eof := eof) (past := past)
      (level := g_level g) (strategy := g_strategy g) (reset := rst) (skip := skip) (seek := g_seek g)
      (err := g_err g) (msg := msg_addr addr g) (pad0 := pad0_14 g pad0) (pad1 := pad1);
      first [exact STK | exact GH | exact MI | exact Hmode | exact Hsz0 | lia]. }
  intros ms1 H1. unfold gcr_at in H1.
  destruct H1 as (u0 & u1 & u2 & x9 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 &
                  -> & (Hb0 & Hb1 & Hb2) & FR1 & STK1 & GH1 & MU1 & WM1 & MI1).
  subst b0 b1 b2.
  assert (MU1' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) mE m1).
  { eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [exact Hx| exact I]. }
  pose proof (Lpush c sE mE m1 _ sp (wz (bv_unsigned sp + -32)) tp lo HenvE ltac:(rewrite pcr_sp'; lia) MU1' WM1 MI1)
    as Henv1.
  pose proof (Lloc c sE mE m1 sp [] lo MU1 WM1 ltac:(do 3 eexists; split; [eassumption| lia])) as Fr1.
  assert (EO : own (Some g) = (g_self g, GZ_STATE_SIZE) :: (fst (g_path g), PN) :: msg_allocs g).
  { unfold owned, gz_allocs, gz_owned, z_allocs, msg_allocs. rewrite Hsz0, Ezn.
    replace (0 =? 0) with true by reflexivity. cbn [app]. rewrite app_nil_r. reflexivity. }
  rewrite EO in Henv1.
  assert (PM1 : pcr_pm m1).
  { eapply pcr_pm_munch; [exact PM| exact MU1| exact WM1|].
    pose proof (law_below _ _ _ _ _ _ _ HenvE) as Hb. rewrite EO in Hb.
    cbn [fp_of map] in Hb. pose proof (Forall_inv (Forall_inv_tail Hb)) as Hp. cbn [fst snd] in Hp.
    cbn [disjoint_from]. split; [lia| exact I]. }
  exact (pcr_s3 sE m1 F fc u0 u1 u2 x9 b3 b4 b5 b6 b7 u3 u4 u5 u6 (conj Henv1 (conj Fr1 FR1)) Hrd GH1 PM1 Hfc).
Qed.

End Head.
End Paths.

Theorem gzclose_r_ok :
  gzclose_r_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame rd_eof.
Proof using ERR CLOSE IEND FREE rd_frame zri_frame law_below law_img LAWS client Halign Hsk Hsg Hsf Hse Hs64 close_stack end_stack cstack_of gbind_mbind gret_mret.
  unfold gzclose_r_stmt, gz_contract, call_contract. intros f file Hapi. pose proof (api_er f Hapi) as Her.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as ([Hf Ha0] & Hrok). laws.
  change (wz (gzio_pc_u FGzclose_r)) with (wz GZ_CLOSE_R).
  destruct f as [g|].
  2: { (* NULL: Z_STREAM_ERROR *)
    destruct Hf as [Hfile _]. cbn in Hfile. subst file a0.
    unfold gzclose_r. apply pcr_implM_gret. eapply evt_mono; [apply gcr_null|]. intros ms' (a1' & ->).
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [exact Henv|]. split; [apply Lrefl|]. split; [apply keeps_nil|].
    cbn [fst snd]. split; [rewrite pa_gzw_wz; reflexivity|]. split; [unfold Z_STREAM_ERROR; lia|].
    split; [unfold rd_after; split; [exact I|]; split; intros g' E; discriminate E|].
    intros g' E. discriminate E. }
  pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  subst file. subst a0.
  pose proof (handle_align addr dblocks iblocks env Halign c s m g sp tp lo Henv) as Hal.
  destruct (law_img _ _ _ _ _ _ _ Henv) as [Hlo0 Hsp63].
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hbelow.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hbelow.
  assert (HAlo : addr (g_self g) + GZ_STATE_SIZE <= lo).
  { rewrite Forall_forall in Hbelow. exact (Hbelow _ (in_gzfp_self addr dblocks iblocks g)). }
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & _).
  unfold in_int in Ok4, Ok5.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (Z.eq_dec (g_mode g) GZ_READ) as [Hmode|Hmode].
  2: { (* not a read handle: Z_STREAM_ERROR *)
    unfold gzclose_r.
    replace (negb (g_mode g =? GZ_READ)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hmode); reflexivity).
    cbv iota. apply pcr_implM_gret. eapply evt_mono.
    { eapply gcr_notread with (A := addr (g_self g)) (md := g_mode g); first [exact Hhead | exact Hmode | lia]. }
    intros ms' (b1 & b2 & b3 & ->).
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [exact Henv|]. split; [apply Lrefl|]. split; [apply keeps_nil|].
    cbn [fst snd]. split; [rewrite pa_gzw_wz; reflexivity|]. split; [unfold Z_STREAM_ERROR; lia|].
    split; [unfold rd_after; exact (conj Hf0 (conj Her Hrok))|].
    intros g' E Hm'. injection E as <-. contradiction. }
  pose proof Hmem as (_ & _ & _ & Hpm & _).
  pose proof (Hrok g eq_refl Hmode) as Hrd.
  destruct (Z.eq_dec (g_size g) 0) as [Hsz0|Hsz].
  - eapply (pcr_z ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g);
      first [exact Henv | exact Hlo | exact Hsp | exact Hlo0 | exact Hsp63 | exact HAlo | exact Hnz | exact Hgok |
             exact Hmode | exact Her | exact Hdisj | exact Hrng | exact Hsz0 | exact Hhead | exact Hpm | exact Hrd |
             exact Hfc | lia].
  - destruct (Her g eq_refl Hmode) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hz1 & _).
    destruct (Hz1 Hsz) as [i Ez].
    pose proof Hfields as (Fin & Fout & _).
    destruct (Fin Hsz) as (pi & Ein & Einp).
    destruct (Fout (conj Hsz (or_introl Hmode))) as (po & Eout & Eoutp).
    unfold gz_zstate in Hz. rewrite Ez in Hz. destruct Hz as (ZR & _ & _).
    eapply (pcr_nz ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g);
      first [exact Henv | exact Hlo | exact Hsp | exact Hlo0 | exact Hsp63 | exact HAlo | exact Hnz | exact Hgok |
             exact Hmode | exact Her | exact Hdisj | exact Hrng | exact Ein | exact Eout | exact Ez | exact Hsz |
             exact Einp | exact Eoutp | exact Hhead | exact Hzs | exact ZR | exact Hpm | exact Hrd | exact Hfc | lia].
Qed.

End CloseR.
