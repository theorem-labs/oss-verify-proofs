(* SPDX-License-Identifier: MIT *)
(** * GzR.PCloseR — gzclose_r's contract (step c4)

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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_PCloseR () := KReplay.lz_vm "#$U3C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init5Logic2eq!s@/!u@4Z00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only2Gz6GzDefs6g_size!v^>Z01!tDj3Lib4Step8rw_cells!t#n5Image5psegs!vDxelf!s~m5GzRel7gz_head!t~ux_have!s~t3g_x!s{t5x_po!wzxmod!uzu4g_fdC!}v19Datatypes3fstI!sC;4list!}{ypath!s~wwant!s~t8g_direc!t$u7g_level!t#t:g_strategy!#3dxek!|gug_err!#4cr8msg_add!t#t7pad0_14C<!s~h7PlainE03GzR7PCloseR6!s,%5Paths6pcr_pm!u=j3Lib2FP4frm!~?n9GzEnvLaws8env_laws!#>y73and!#?<3!#4#+6option!sH>4prod!#4Ik3Lib3Mem7mem_inv!s}n5Frame3stkC!#BE?;bv_unsigned!ul,5Lists7ListDef6Forall!#Bm:or00C56Stdlib6ZArith6BinInt1Z2le!#8S<snd!|+s5fp_ofI4!t]&7Sorting;Permutation!s2/!x9p!w:%5munchK!#:{@2K!yxA1!teuwmono!teB1!#H?9x!vFv3ivl!s{t7outside!zN<3ad!z2k4Spec5Monad5implMI!#:8r4gz!#A?sRead9gzclose_r!v%u1MK!#6]B1!uGm;GzContracts7gz_post!t+y5owned!t&y3gzw!zp=opp!sC=pow!#QK?2!#7@=!vHk3GzR?!yp%!uI+8rd_afterC!{{s7GZ_READ!y}D2!#3dm6MState2MS!#5^tmkR!#=:@7Z_to_bv!wun7R!#Ci$:GZ_CLOSE_R!t+j6Common8PropExec7seg_romC;!t,h!#F,=;pcr_model_z!~bzgz_o!#KGt6x_next!~C=mul!#61yPOS_MAX!t+y6in_i!#Rvu5g_how!#3_tg_star!t~xeof!yMug_pas!#Uswreset!u#wskip!#Ms<bool!#Jj=3eqb!wcus_ain!ubxtrm!s~us_nou!wbvs_aoutC!#S<7no!t?u4zle!w=vb_data!t|ug_!y;o!#[i%out_li!#hOu5g_!y;w7g_aga!v#rOps5gbi!#UaqOps8gz_erro!#EYt4Z_OK!#@_~!#@_$8pcr_tailK!#TD8q!#M`n!uQ'LOOK!s|uGZIP!#Kn?3!tBt;Z_MEM_ERROR!t't<Z_DATA!t+z;Z_BUF!t'%!#VSv_z!#plu3s_zK!t{y1!s~z!z3n!#Fv/msg!#JFwg_jun!s~k!#ZR,9implM_ev!#Uhn!#Pq&6gcr_a!t$w:PC_GCR_ERR!t+n5RLook;GZ!}6%_FN!u1v<gcr_err_p!#K7l!t-/Bgcr_size0_to!#;L%!#j2&9micromega9SatDivModCZ_mod_nonneg!s,&!#HV;6modulo!sF<>pow_pos!sn&!#gz74True!#Ib=:pow!sf9!#JN+:comparison!sp>7!sL%eI!uv5:ZM!s1';!s\%!wD$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#Mc<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op205!spE!#pR=!ur$1!vY<8B!u#&C!y&@CZ!sT$Checker_soundK!#Qs@1!sxA=!sx0C!y^<4find!zC@3!v>E3!w0I!#BXt=GZ_STATE_SIZE!yxF!x[F6!sIE7K!wB@!~@02!v:D5Psatz!tF8!sO8!zL=3nat!sEC1!u2N!|sF4!#Y:<subK!#A+w5gz_fn0TI!$D~9?!s<2>Riscv!sE+=machine_state!#yfl!#;[,9gcr_frame!#X578eq_ind!#ukk!#lQ+<munch_weaken!#O373a!#73$!#;p;!#~Ot6sub_fp!$2e~!$2e-7pcr_sp'!#R&9x01!$+V<app!#4Sl!#Yr$:buf!sE%!$AIt5g_msg!yz86!yz%!#8H'!$07$4List9app_nil_!$8@s:msg!ub'!x\~!x\/<!$8C$_!{_$!ud7:!$2r$_inv!vG,!$3=03map!sa7?!sa,!#Xl%!#9WC6!sJF3!|pt=disjoint_fromC=!wA~!wA-4Head6!||$3".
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
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable rd_eof : St -> Z -> Prop.
Hypothesis LAWS : env_laws psegs addr env frame client.
Hypothesis law_img : forall c s m O sp tp lo, env c s m O sp tp lo -> 0x60000 <= lo /\ bv_unsigned sp < 2 ^ 63.
Hypothesis law_below : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => snd iv <= lo) (fp_of addr O).
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis rd_frame : forall c s s' m m' sp X fd, frame c s s' m m' sp X -> rd_eof s fd -> rd_eof s' fd.
Hypothesis FREE : free_spec psegs gops gzio_callee_pc cstack_of addr env frame.
Hypothesis IEND : iend_spec psegs gops end_stack addr zri iblocks env frame.
Hypothesis CLOSE : close_rd_spec psegs gops close_stack addr env frame rd_eof.

(** gz_error with the "no message when msg = NULL" conjunct ([GzContracts.gz_error_stmt2]). *)
Hypothesis ERR : gz_error_stmt2 psegs gops gzio_pc stack_of addr env frame.

Local Notation gzh := (gzf psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation own := (owned dblocks iblocks).

Lemma pcr_implM_gbind' : forall {A B} (x : @M St A) (f : A -> @M St B) s Q ms,
  implM psegs x s (fun a s' ms' => implM psegs (f a) s' Q ms') ms -> implM psegs (gbind gops x f) s Q ms.
Proof. intros A B x f s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'. Qed.

Lemma pcr_implM_gret : forall {A} (a : A) s Q ms, evt psegs (Q a s) ms -> implM psegs (gret gops a) s Q ms.
Proof. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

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
  implM psegs (gi_end gops i) s (fun _ st1 ms1 =>
    implM psegs (gbind gops (gfree gops (Some po)) (fun _ => gfree gops (Some pi))) st1
      (fun _ st2 ms2 => implM psegs (gbind gops (gz_error gops g Z_OK None) (pcr_tail g)) st2 Q ms2) ms1) ms ->
  implM psegs (gzclose_r gops (Some g)) s Q ms.
Proof.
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
  implM psegs (gbind gops (gz_error gops g Z_OK None) (pcr_tail g)) s Q ms ->
  implM psegs (gzclose_r gops (Some g)) s Q ms.
Proof.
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
Hypothesis Hlo0 : 0x60000 <= lo.
Hypothesis Hsp63 : bv_unsigned sp < 2 ^ 63.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis HA0 : 0 < A.
Hypothesis Hgok : gz_ok g.
Hypothesis Hmode : g_mode g = GZ_READ.
Hypothesis Her : gz_er (Some g).
Hypothesis Hdisj : ivs_disjoint (gz_fp addr dblocks iblocks g).
Hypothesis Hrng : Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g).

Local Notation Q := (gz_post psegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c sE mE lo [] []
                       (fun r : option G * Z => own (fst r))
                       (fun r s' m' a0' => a0' = gzw (snd r) /\ - 2 ^ 63 <= snd r < 2 ^ 63
                          /\ rd_after psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof A (fst r) s' m'
                          /\ (forall g0, Some g = Some g0 -> g_mode g0 = GZ_READ -> fst r = None))).

Local Notation PP := (addr (fst (g_path g))).
Local Notation PN := (zlen (snd (g_path g)) + 1).

Lemma pcr_sp' : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp - 32.
Proof. rewrite unsigned_lit; lia. Qed.

Lemma pcr_sp_mod : bv_unsigned (wz (bv_unsigned sp + -32)) mod 16 = 0.
Proof.
  rewrite pcr_sp'. rewrite <- (Z.mod_add (bv_unsigned sp - 32) 2 16) by lia.
  replace (bv_unsigned sp - 32 + 2 * 16) with (bv_unsigned sp) by lia. exact HspE.
Qed.

(** Between gzclose_r's calls: what the gz layer owns, the client framed since the entry, the frame. *)
Definition pcr_inv (st : St) (m : mem) (O : list (ptr * Z)) : Prop :=
  env c st m O (wz (bv_unsigned sp + -32)) tp lo /\ frame c sE st mE m sp [] /\ gcr_frame m sp ra s0 s1 s2.

Lemma pcr_after_call : forall st st' m m' O O',
  pcr_inv st m O -> frame c st st' m m' (wz (bv_unsigned sp + -32)) [] ->
  env c st' m' O' (wz (bv_unsigned sp + -32)) tp lo ->
  pcr_inv st' m' O' /\ stk psegs m' lo (bv_unsigned sp + -32) /\ mem_inv psegs m'.
Proof.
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

Lemma pcr_seg : forall st m m' O, pcr_inv st m O -> munch [] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  gcr_frame m' sp ra s0 s1 s2 -> pcr_inv st m' O.
Proof.
  intros st m m' O (Henv & Hfr & _) MU WM MI FR. laws.
  assert (MU' : munch ((lo, bv_unsigned (wz (bv_unsigned sp + -32))) :: fp_of addr O) m m').
  { eapply munch_weaken; [|exact MU]. intros x _. exact I. }
  destruct (Lown c st m m' O _ tp lo Henv MU' WM MI) as [Henv1 Hfr1].
  split; [exact Henv1|]. split; [|exact FR].
  exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp (wz (bv_unsigned sp + -32)) [] [] Hfr1
                                          ltac:(rewrite pcr_sp'; lia) (fun x H => H))).
Qed.

(** The path's bytes, which gz_error reads. *)
Definition pcr_pm (m : mem) : Prop := u8arr psegs m PP (gz_bytes (snd (g_path g) ++ [0])).

Lemma pcr_pm_keeps : forall m m' K, pcr_pm m -> keeps psegs K m m' -> In (PP, PP + PN) K -> pcr_pm m'.
Proof.
  intros m m' K Hp HK Hin. unfold pcr_pm in *. eapply GzCall.u8arr_agree; [exact Hp|].
  eapply keeps_agree_iv; [exact HK| exact Hin| lia|].
  unfold gz_bytes. rewrite length_map, length_app. cbn [length]. unfold zlen. lia.
Qed.

Lemma pcr_pm_munch : forall m m' W, pcr_pm m -> munch W m m' -> wmono psegs m m' -> disjoint_from W PP PN -> pcr_pm m'.
Proof.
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
           inp outp (g_direct g) how start eof past (g_level g) (g_strategy g) rst skip (g_seek g) e 0
           (pad0_14 g pad0) pad1).

(** close returned: free(state), and gzclose_r's return. *)
Lemma pcr_s6 : forall (rr : Z + Z) (st : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 x9 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  pcr_inv st m [(g_self g, GZ_STATE_SIZE)] -> frm0 fc ->
  implM psegs (gbind gops (gfree gops (Some (g_self g))) (fun _ => gret gops (None, pcr_val g rr))) st Q
    (MS (mkR (wz PC_GCR_CLOSE) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) x9 (wz (pcr_rc rr))
             a1 a2 a3 a4 a5 a6 a7 (wz (gcr_err_part (g_err g))) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GCR_CLOSE) fc None m (seg_rom psegs)).
Proof.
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
  { change (wz GI_FREE) with (wz (gzio_callee_pc CFree)).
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
  pcr_inv st m [(g_self g, GZ_STATE_SIZE)] -> rd_eof st (g_fd g) -> rw_cells psegs m A (hde h e) -> frm0 fc ->
  implM psegs (gbind gops (c_close gops (g_fd g)) (fun rr =>
                 gbind gops (gfree gops (Some (g_self g))) (fun _ => gret gops (None, pcr_val g rr)))) st Q
    (MS (mkR (wz PC_GCR_FPATH) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) x9 a0 a1 a2 a3 a4 a5 a6 a7
             (wz (gcr_err_part (g_err g))) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GCR_FPATH) fc None m (seg_rom psegs)).
Proof.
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
  rw_cells psegs m A (hde h e) -> frm0 fc ->
  implM psegs (pcr_tail g g) st Q
    (MS (mkR (wz PC_GCR_ERR) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) x9 a0 a1 a2 a3 a4 a5 a6 a7
             (wz (gcr_err_part (g_err g))) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GCR_ERR) fc None m (seg_rom psegs)).
Proof.
  intros h e st m F fc t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Hinv Hrd GH Hfc. laws.
  pose proof Hinv as (Henv & _ & FR).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite pcr_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  eapply implM_evt.
  { eapply gcr_after_error with (A := A) (lo := lo) (have := h) (nxt := nxt) (pos := x_pos (g_x g))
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
  unfold pcr_tail. apply pcr_implM_gbind'.
  pose proof (FREE [(g_self g, GZ_STATE_SIZE)] [] (fst (g_path g)) PN) as FC. unfold call_contract in FC.
  eapply implM_mono.
  { change (wz GI_FREE) with (wz (gzio_callee_pc CFree)).
    eapply FC; [exact (proj1 Hinv1)| cbv beta; reflexivity| rewrite pcr_sp'; lia| exact pcr_sp_mod| exact Hfc]. }
  intros u st2 ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & _).
  cbv beta. rewrite ret_pc_even by (unfold PC_GCR_FPATH; lia).
  destruct (pcr_after_call st st2 m1 m2 _ _ Hinv1 Hfr2 Henv2) as (Hinv2 & _ & _).
  assert (GH2 : rw_cells psegs m2 A (hde h e)).
  { eapply pa_keeps_cells; [exact GH1| exact Hk2| left; reflexivity| cbn [fst snd]; lia|].
    cbn [fst snd]. rewrite gz_head_size. unfold GZ_STATE_SIZE. lia. }
  exact (pcr_s5 h e st2 m2 F2 fc2 v0 v1 v2 x9' c0 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 Hinv2
           (rd_frame c st st2 m1 m2 _ [] (g_fd g) Hfr2 Hrd) GH2 Hfc2).
Qed.

(** At gz_error(state, Z_OK, NULL): the call, then [pcr_s4]. *)
Lemma pcr_s3 : forall (st : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 x9 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  pcr_inv st m ((g_self g, GZ_STATE_SIZE) :: (fst (g_path g), PN) :: msg_allocs g) ->
  rd_eof st (g_fd g) -> rw_cells psegs m A hd0 -> pcr_pm m -> frm0 fc ->
  implM psegs (gbind gops (gz_error gops g Z_OK None) (pcr_tail g)) st Q
    (MS (mkR (wz PC_GCR_ERR) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) x9 (wz A) (wz 0) (wz 0)
             a3 a4 a5 a6 a7 (wz (gcr_err_part (g_err g))) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_ERROR_FN) fc None m (seg_rom psegs)).
Proof.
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
  { change (wz GZ_ERROR_FN) with (wz (gzio_pc FGz_error)).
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
  rd_eof st (g_fd g) -> rw_cells psegs m A hd0 -> pcr_pm m -> frm0 fc ->
  implM psegs (gbind gops (gz_error gops g Z_OK None) (pcr_tail g)) st Q
    (MS (mkR (wz PC_GCR_FIN) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) x9 a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GCR_FIN) fc None m (seg_rom psegs)).
Proof.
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
  rd_eof st (g_fd g) -> rw_cells psegs m A hd0 -> pcr_pm m -> frm0 fc ->
  implM psegs (gfree gops (Some pi)) st
    (fun _ st' ms' => implM psegs (gbind gops (gz_error gops g Z_OK None) (pcr_tail g)) st' Q ms')
    (MS (mkR (wz PC_GCR_FOUT) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) x9 a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GCR_FOUT) fc None m (seg_rom psegs)).
Proof.
  intros pi st m F fc t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 t3 t4 t5 t6 Einp Hinv Hrd GH PM Hfc. laws.
  pose proof Hinv as (Henv & _ & FR).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. rewrite pcr_sp' in STK.
  replace (bv_unsigned sp - 32) with (bv_unsigned sp + -32) in STK by lia.
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  eapply implM_evt.
  { eapply gcr_after_free_out with (A := A) (lo := lo) (have := x_have (g_x g)) (nxt := nxt) (pos := x_pos (g_x g))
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
  pose proof (FREE [(g_self g, GZ_STATE_SIZE)] ((fst (g_path g), PN) :: msg_allocs g) pi (zlen (b_data (g_in g))))
    as FC.
  unfold call_contract in FC.
  eapply implM_mono.
  { change (wz GI_FREE) with (wz (gzio_callee_pc CFree)).
    eapply FC; [exact (proj1 Hinv1)| cbv beta; rewrite Einp; reflexivity| rewrite pcr_sp'; lia| exact pcr_sp_mod|
                exact Hfc]. }
  intros u st2 ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & _).
  cbv beta. rewrite ret_pc_even by (unfold PC_GCR_FIN; lia).
  destruct (pcr_after_call st st2 m1 m2 _ _ Hinv1 Hfr2 Henv2) as (Hinv2 & _ & _).
  assert (GH2 : rw_cells psegs m2 A hd0).
  { eapply pa_keeps_cells; [exact GH1| exact Hk2| left; reflexivity| cbn [fst snd]; lia|].
    cbn [fst snd]. rewrite gz_head_size. unfold GZ_STATE_SIZE. lia. }
  assert (PM2 : pcr_pm m2).
  { eapply pcr_pm_keeps; [exact PM1| exact Hk2|].
    apply (in_fp addr _ (fst (g_path g), PN)). right. left. reflexivity. }
  exact (pcr_s2 st2 m2 F2 fc2 v0 v1 v2 x9' c0 c1 c2 c3 c4 c5 c6 c7 x18 v3 v4 v5 v6 Hinv2
           (rd_frame c st st2 m1 m2 _ [] (g_fd g) Hfr2 Hrd) GH2 PM2 Hfc2).
Qed.

(** inflateEnd returned: free(out), then [pcr_s1]. *)
Lemma pcr_s0 : forall (pi po : ptr) (st : St) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 t3 t4 t5 t6 : word),
  inp = addr pi -> outp = addr po ->
  pcr_inv st m ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g))) :: (po, zlen (b_data (g_out g)))
                :: (fst (g_path g), PN) :: msg_allocs g) ->
  rd_eof st (g_fd g) -> rw_cells psegs m A hd0 -> pcr_pm m -> frm0 fc ->
  implM psegs (gbind gops (gfree gops (Some po)) (fun _ => gfree gops (Some pi))) st
    (fun _ st' ms' => implM psegs (gbind gops (gz_error gops g Z_OK None) (pcr_tail g)) st' Q ms')
    (MS (mkR (wz PC_GCR_IEND) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) x9 a0 a1 a2 a3 a4 a5 a6 a7
             x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GCR_IEND) fc None m (seg_rom psegs)).
Proof.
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
  { change (wz GI_FREE) with (wz (gzio_callee_pc CFree)).
    eapply FC; [exact (proj1 Hinv1)| cbv beta; rewrite Eoutp; reflexivity| rewrite pcr_sp'; lia| exact pcr_sp_mod|
                exact Hfc]. }
  intros u st2 ms2 Hpost. unfold gz_post in Hpost.
  destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hk2 & _).
  cbv beta. rewrite ret_pc_even by (unfold PC_GCR_FOUT; lia).
  destruct (pcr_after_call st st2 m1 m2 _ _ Hinv1 Hfr2 Henv2) as (Hinv2 & _ & _).
  assert (GH2 : rw_cells psegs m2 A hd0).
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
  rw_cells psegs mE A hd0 ->
  rw_cells psegs mE (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  zri mE (A + GZ_OFF_STRM) i ->
  pcr_pm mE -> rd_eof sE (g_fd g) -> frm0 fc ->
  implM psegs (gzclose_r gops (Some g)) sE Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_CLOSE_R) fc None mE (seg_rom psegs)).
Proof.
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
  assert (ZS1 : rw_cells psegs m1 (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)).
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
                ltac:(unfold GZ_OFF_STRM; lia) HIP) as IC.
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
  assert (GH2 : rw_cells psegs m2 A hd0).
  { eapply pa_keeps_cells; [exact GH1| exact Hk2| left; reflexivity| lia|].
    rewrite gz_head_size. unfold GZ_OFF_STRM. lia. }
  assert (PM2 : pcr_pm m2).
  { eapply pcr_pm_keeps; [exact PM1| exact Hk2|]. right. left. reflexivity. }
  exact (pcr_s0 pi po st2 m2 F2 fc2 v0 v1 v2 x9 c0 c1 c2 c3 c4 c5 c6 c7 s2 v3 v4 v5 v6 Einp Eoutp Hinv2
           (rd_frame c sE st2 m1 m2 _ [] (g_fd g) Hfr2 Hrd) GH2 PM2 Hfc2).
Qed.

(** A read handle without buffers: gz_error at once ([pcr_s3]). *)
Lemma pcr_z : forall (F : bvmap 5 word) (fc : bv 32) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  g_size g = 0 -> rw_cells psegs mE A hd0 -> pcr_pm mE -> rd_eof sE (g_fd g) -> frm0 fc ->
  implM psegs (gzclose_r gops (Some g)) sE Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_CLOSE_R) fc None mE (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_PCloseR ()) [] "#+j0p%1p%2p%3p%4p%5p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1O1g002iS14Q10Q12!s%4!sL&S15O1S16O1S17O1S18O1S19O1S1:O2Q!se&7O1O1Q1:!s%Jg003LS1;g003fS1<g004Dp,3ptrp,2DSp,2ISp,1gO4S1=g005\S1>O3S1?g006:S1@g007SS1Ap,2mEp,4addrg008j!sm;BO1S1Cg00:Bg00;Zg00=2!sS;DO1S1Ep,3nxtg00>GQ!s9%Fg00?^S1G!s_;Hg00A6!sD;I!tw,BLS1J!sN%g00BiS1KQ1<!w\$CI!sf;LO3S1MO1S1NQ!v6$Da!sQ;Op,3inpp,4outpg00F9!sQ;Pp,3howp,5startp,3eofp,4pastg00GS!s_;Qg00Hl!sD;Rp,3rstp,4skipg00JH!sQ;Sg00K`!sD;Tg00M7!sD5!vi$!sK$5S1Ug00NP!si7!u@$d0O5S1V!s2%1OHS1WO4g00OhS1X!yZ$O1p,6rd_!ur$2sEQ1IO2g00QWfBO1p,4LAWSg00RjQ!z4$St!t;+Cl!t[+3envp,5framep,6clientO8g00TGS1Y!sS&2St!{l%TbS1Z!|S'5!}$'[pB1000S1\Q1Kg00UDS1]!t<%Q1<O2S1^O1S1_!|^'<!tF%f6f5f4f3f2f1f0O7S1`g00UdS1aQ1Af5O2S1b!t%%i202lopB1120i212tp!s2$1i222s!s2%2i231O!s1$3i241m!s1$4i251s!s1$5i261c!s1$6S1cQ!uT1\Q!tn-Q!tX$W;S1d!tX$f1g00XPS1eQ19f3O2S1fO4!ti%!tc%!t]%!tW%!tR%!tM%!tH%!tC'g!tCEY:S1hQ1]!s7$!vZ$iQ1ig00Y[S1jg00Z5S1kg00ZQS1l!sL%f0O3S1mf2O2Q1kQ!tt%4O2S1nQ1J!sJ/oO2O2i272ivpB0127g00ZnS1p!y2'!y,$f4O3S1qO3!uXUr!uX8!u[,g00\DQ1^f4f3O3!xv&8f7!xz$!xx$O7!s<&9!s>$!y8&O7S!x5$!t]%!tc8i282O'!s2$8!to=t!to5!wL0!tK&!t_-f0O7g00\oS1ug00^FS1v!wY%^fS1w!v}&1Q1fO4Q1qO3f6f5O3g00_FS1xQ1Af7f6O3Q!{=%7O2!tQ$!t5$;f:!ut+4O7!}@'!s>$:!ux$6g00`]S1yQ1iO1S1zO7O2!v#2!v3>!v#%i292m!v9%9!v37{!v3A!v6-!t{%4f3!v6%Q1YQ1k!us%!z:%fQ1nO2S1|O2Q1uQ!vI$Q!vD+2!z[&5O2O4Q!z536O3O3f8f7O3Q!vW%9f8!vW+9O2S1}!tV&=f<!v?$!vY$O7!v/>!v52i2:3sp!v&%:!vB/!v<=~!}l>!v9%!s=+!tl&:!z{/!{7+;!yf&!s>$O7!}a,!y%$!s0$8O2S20O2Q!#4#$;Q20!s@&9O2O4!so&>!uu$!yR&!us=i2;2O!um%;i2<2m!s2%<i2=2s!s2%=!v9/!v2:!v+121!yB8:Q1K!z`%22!xZ$!xi4!u?'2O2S23O4Q1zO3!~e%!x[&5f4!|E$a=S24!#3>%24!w,&24!sn%!|J19f2f7!zI'kf0!yo$2pB0120!s-&1!s-&3O2!|m+9f8!},0!vY6>3lo!y<%>i2?1X!s1$?!v;-!yA725!v;5:Q2!tG,4f3!xs$!#3]%!s{4!su26!su0!s',!w<'!t,3!}T2!uf-!s>'!#6_%!s>&:!s@/!u~4!ti+i2@2m!x{%@i2A2m!t{%Ai2B2m!yM%Bi2C2s!sJ%Ci2D2s!sJ%Di2E2s!sJ%E!uM'7!uM5!y^-:Q22!#?-$aWO1!uR25f4!u:%Q1|!#9E$blS28f3f0O2Q28f5f1!#5v&i2F1x!tB$F!#6W/!}R%6!}P$!xh6G2X!xg%G!uz-!{}/!xh&i2H2s!sP%H!s+$!w}+9!uV?22Q1:!t^+7!#A;-!~r&f!|8&1O2!uJ%3Q23O2Q1;Q1[!u-$1f7f3O1!#=7,!w~1F!u0-!zl5!t|2:!#?{@<!#8K2!#=$'!#D^'!vp$5!u8$5Q1h!~U$iQ1jQ1kg00dES2;!~G$2Q1o!#8u%mf4!}`+7!#8W37O3!uR1i2I1n!u#$Ii2J1!y`%J!s+$!#4k-!#4e=<!#>3>!s%'s!uI,:f9!uI,!#4{33Q2;!u{$2!#4w&!#:H%xQ1Af:f9!#:T':!#>,->f=!z@,!}>->f=!#7y%9!t836Q2;f6!#;w&zO3!#>>A!xq'I!vAF!#4q7=O2S2>O2S2?O2S2@O2S2AO2S2BO2S2CO2S2DO2S2EO2S2FO2S2GO2S2HO2S2Ig00dbS2J!w-&AQ1]Q1Zg00f:!#LY2O3S2KO1S2L!#Ff$2Mg00gRg00hmS2N!sh$O1!#M\5gopsg00jAS2OQ2Kp,1gO2S2PO6S2Qp,2sEg00jc!#Ld7!#L]-Q2Mp,2rap,2spp,2gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1p,1c!tR$!#U>%2loQ1zQ1zQ!uV$lAS2R!uJ57dblocksp,7i!s0%Q1JQ!v8$f0O3O6i2K1r!|;$K!u,%!#9S'1Y!~v$:f0g00m]Q1l!s^&3O3S2SO1O3!sJ$Y!}C%o7S2Tg00oTS2Ug0101S2V!#Y6+S2WQ2VQ11!s%1!#YR&2XO1S2YO1S2ZO1S2[O2S2\O1Q2SO2g010OS2]Q2SQ2\O2!{_$g010k!wQ4!#Rq23zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&!vL5!#Rh'Q1C!vX,3O!#6T$CQ2KQ1;Q2LQ2PQ!yK$f0O2O3!vX$<Q!#Xl4f1O4g012OS2^!sM%2L!s~,6O3g013hS2_Q2K!#7,2i2L2g!}$%LO2!#N-$M3a0'!x,$M!s+$9!s+$H!x?%OOS2`g014JS2ag015_S2b!zX7fDfCfB!z^,g0174S2cQ19Q1!}O$dfAf@f?!#DO&!{#W!#4L'OfFQ!t&$g017ZO2S2efEQ2_Q1:O1S2f!{G$g0198S2gQ1AO1O7O7f0Q1cQ2I!z/$gQ2HQ!~k-2MQ!}X&Q2`Q2aQ!u^:HfGfF!u^,Q2dfE!us%!uV%!uNX!v2&OOfJQ2efIQ!u9&Q!u42!u'$1YQ1rQ2G!u4WLfKfJ!u41I!uI%!u<%!u4X!up&OOfNQ2efM!u4;!u'$1YQ1tQ2F!u4WPfOfN!u41M!uI%!u<%!u4X!up&OOfRQ2efQ!u4;!u'$1YQ1{Q2E!u4WTfSfR!u41Q!uI%!u<%!u4X!up&OOfVQ2efU!u4;!u'$1YQ1~Q2D!u4WXfWfV!u41U!uI%!u<%!u4X!up&OOfZQ2efY!u4;!u'$1YQ21Q2C!u4W\f[fZ!u41Y!uI%!u<%!u4X!up&OOf^Q2ef]!u4:!u'%1YQ25Q2B!u4W`f_f^!u41]!uI%!u<%!u4X!up&OOfbQ2efa!u4;!u'$1YQ26Q2A!u4Wdfcfb!u41a!uI%!u<%!u4X!up&OOffQ2efe!u4;!u'$1YQ27Q2@!u4Whfgff!u41e!uI%!u<%!u4X!up&OOfjQ2efi!u4;!u'$1YQ29Q2?!u4Wlfkfj!u41i!uI%!u<%!u4X!up&OOfnQ2efm!u4;!u'$1YQ2:Q2>!u4Wpfofn!u41m!uI%!u<%!u4X!up&OOfrQ2efq!u4;!u'$1YQ2<Q2=!u4Wtfsfr!u41q!uI%!u<%!u4X!up&OOfvQ2efu!u4;<Q2=g01:W!#ql$!t{Dwfvfu!t{1!u6$!u%'!t{X!ws&OOfyQ2efx!t{5p,5Hmodefif]!#Ke0Q!#KRI!#Mr$h!uF'tpp,2lop,5HenvEO8!#c4$!#L`-eQ19!sU$O2S2iO4fb!tH3!st?a!st'O2p,4Hgokg01<E!#vn8!#LL'Q1>Q1EO2Q2]Q1EQ2UQ!#L;$!#Kv$jO2S2kO2O2S2l!sZ/g01=a!#{u$2m!#WD$2mg01?9S2nQ2WQ1=O2S2o!sa%p!sa,2Tg01?VS2qO1Q1F!#X#%FQ2q!sQ%r!#Lm$A4S2sQ1HO1S2t!{S$sQ1IO1S2u!u11=!u1&=Q!tv'v!t;-VQ15O1Q1O!t6&OQ!#Nv%!s%:2Z!#Nr$!s$2!s~$w!tU'PO1S2x!s4%g01BQ!#zq92yO1S2z!vU2Ch!sU;{!uA%2{!#Oo%S2|!t3+EA!s\;}O1S2~!sO+FX!sO9O1S30!u8'QO1S31!s4'RO1S32!sh+H0!sh=3!uC2I!$$S:34!uC%34!uC'35!s_$!#PJ$Sg01JaS36Q1<g01KAS37Q34Q1>O2Q1>!wl$3O1n010!s#$20000O3S38!u''TO1S39!t]2K^!tW,g01M5!tl;:O3S3;!tq&;!{\,17O1S3<O2S3=!#T:%!t-/NM!sq,Q!sk%!u#$kQ3>Q!{S%!sX'!s[,Oe!s[4?!tH&?Q!t5%g01Q=S3@!v='HQ2^O3O1!t$$?!t$$!#S,$!t-%3@Q1?O1S3A!sW%g01QVS3B!s1%RlS3C!uo%g01T!$0@:3D!#dW$nQ!wL$Q37!tF&2S3E!wG'Q2W!wJ1!}#$!#Ti&!}a%UZ!#3i:!uC$!te$Q!t`-W3!t`;FO2S3G!tc0E!w_'!x|4!tX3Q1h!#oR'!~p$>f0O2S3HQ2]f0!~V-8!~3'S3I!#dz%6Q1!$-_%Q!$0o%Q1LO3S3J!#[N$2]!u='JO2S3KQ3<O2!|<%XJ!uD;L!#3?$!s$,S3MO2S3NO2S3OO2S3PO2S3QO2S3RO2S3SO2S3TO2S3UO2S3VO2S3WO2S3XO2S3YO2S3ZO2S3[O2S3\O2S3]O2S3^!#>A0g01YcQ!#aABQ2K!sR%[9!sRDp,1gg01\RS3_Q2_!vA'O1O8g01]h!ug$1O9S3`p!#=fD{fzfyp!#=f/x!#={$!#?~+!#=fS!#>J%OOf}Q2ef|!#?c:lQ3^!x?$pQ3]!#Aq1!u4Gp+01@f~f}!u71|!uL%!u?%!u7X!us&OOp+01BQ2ep+01A!u=;!u4$1YQ2rQ3\!u=ZDp+01C!t=$!uC0!tG$!u^+!uQ%!uIX!v,&!uI%F!uI&E!uI;!u@$1YQ2tQ3[!uIZHp+01G!t=$!uI4E!uj3!u]-!uUX!v9&!uU%J!uU&!#^^:!uL%1YQ2uQ3Z!uUZLp+01K!t=$!uU4I!uv3!ui2!uXV!vE4!ua%N!ua&!#_3:!uX%1YQ2vQ3Y!uaZPp+01!t=%!ua4Mp!v&2!uu2!uaZ!vQ3!ud%R!ud&!#_c:!u[%1YQ2wQ3X!udZTp+01S!t=$!ud4Qp!v,2!ux2!udZ!vT3!ud%V!ud&!#`;:!u[%1YQ2xQ3W!udZXp+01W!t=$!ud4Up!v,2!ux2!udZ!vT3!ud%Z!ud&!#`k:!u[%1YQ2zQ3V!udZ\p+01[!t=$!ud4Yp!v,2!ux2!udZ!vT3!ud%^!ud&!#aC;!u[$1YQ2|Q3U!udZ`p+01_!t=$!ud4]p!v,2!ux2!udZ!vT3!ud%b!ud&!#as;!u[$1YQ2~Q3T!udZ!uM$c!t=$!ud4ap!v,2!ux2!udZ!vT3!ud%f!ud&!#bK;!u[$1YQ30Q3S!udZhp+01g!t=$!ud4!tL$!v,/!ux2!udZ!vT3!ud%j!ud&!#b{:!u[%1YQ31Q3R!udZlp+01k!t=$!ud4ip!v,2!ux2!udZ!vT3!ud%n!ud&!#cS:!u[%1YQ32Q3Q!udY20p+01o!t=$!ud4mp!v,2!ux2!udZ!vT3!ud$22!ud%21!ud;!u[$1YQ33Q3P!udZ4p+023!t=$!ud321!v,3!ux2!udZ!vT3!ud%6!ud&5!ud;!u[$1YQ35Q3O!udZ8p+027!t=$!ud45!v,3!ux2!udZ!vT3!ud%:!ud&9!ud;!u[$1YQ38Q3N!udZ<p+02;!t=$!ud49!v,3!ux2!udY!vT4!ud%>!ud&=!ud;!u[$1YQ39Q3M!udZ@p+02?!t=$!ud4=p!v,2!ux2!udZ!vT3!ud%!#Qi%2!#Qi:!u[$p,3Her!#VM%_SS3a!$2|$O2!#k4&!$65%j!#\&%2yg01_m!s<&!s9,aCO3S3b!s<,1PQ1>O3S3cQ3A!#Yd&d!sr01Pg01bYS3e!$6X$3Q1jQ3c!sg,!#\T%O3!sd%f!t+,3;!t+&g!tl1}!s=$!s4,!sh+S3hO2S3iQ!#`;%!t1%E!sU$O1!sW';Q2m!#kB%o!#]_&S3j!t2'?!s^'=Q1OO3O2S3k!sB$!#]u%!#iL$2]Q1O!#cG,2Q2X!#i&&O2S3!#k|$!#jJ$IO2S3m!v41TQ3_!v&%!s7'g01c7!s94dT!$7`+Tg01f2O3S3n!t5'o!s|$?Q1;g01gOS3p!#\5+O2S3qg01hg!#d73rg01j<!sQ1sO3S3t!v,'u!vb$AQ24!#]%%2ISQ1;Q3qQ!sd$kT!sd,f0O3O3i2N1ipB012N!#de&!#c/$l!$hS9Q!#as1!vL$f0O2Q!#aW,3G!zZ1g01n!#is;vQ!y|-!yY%v!xk%!#f>$n!s+$hQ3b!tp,!sM%L!sM&!#aj+wO2S3xO2S3yO2S3zO2S3{O2S3|O2S3}O2S3~O2S40O2S41!t/&dQ41!#3YYEp+02Dp+02C!#3Y3B!~A$p!#4#1!#3r+!#3YY!#4N2!#3Y$G!#3Y%F!#3Y:!u[$1YQ3fQ40!udZIp+02H!t=$!ud4Fp!v,2!ux2!udZ!vT3!ud%K!ud&J!ud;!u[$1YQ3gQ3~!udZMp+02L!t=$!ud4Jp!v,2!ux2!udZ!vT3!ud%O!ud&N!ud;!u[$1YQ3iQ3}!udZQp+02P!t=$!ud4Np!v,2!ux2!udZ!vT3!ud%S!ud&R!ud;!u[$1YQ3jQ3|!udZUp+02T!t=$!ud4Rp!v,2!ux2!udZ!vT3!ud%W!ud&V!ud;!u[$1YQ3kQ3{!udZYp+02X!t=$!ud4Vp!v,2!ux2!udZ!vT3!ud%[!ud&Z!ud;!u[$1YQ3lQ3z!udZ]p+02\!t=$!ud4Zp!v,2!ux2!udZ!vT3!ud%_!ud&^!ud;!u[$1YQ3mQ3y!udZap+02`!t=$!ud4^p!v,2!ux2!udZ!vT3!ud%c!ud&b!ud;!u[$1YQ3oQ3x!udZ!t0$!uR$c!ud4bp!v,2!ux2!udZ!vT3!ud%g!ud&f!ud;!u[$1YQ3uQ3w!udZip+02h!t=$!ud4fp!v,2!ux2!udZ!vT3!ud%k!ud&j!ud;uQ3wf!sg$^O1Q3tg01oa!ui9g021=S42Q1C!$70%!$b+/!s:%2iO4S43Q1zO3S44g022WS45g0245S46!$UL&25RQ1TO1O2S47!$uF,!$\_&2Q2d!#L~+:f1!s_%Q1>O2S48!#EG%:f0Q48!#Dw$i2O2a!#FE$Oi2P2a1!s2$Pi2Q2a0!s2$QS49Q1\Q1@Q1Af0Q1CQ1WO4S4:!$Y/$S4;!x?8!x0+!wb[op+02n!wF$OK!yPAmp+02l!x%$p!yP3jp!yq2!yd2!tlZ!z@3!yP%o!yP&n!yP5g027!xt-!%8%%Q1FQ1HQ1IQ1N!#O4$!%64/Q!%5q?Q1QQ!%5;1Q1SQ1TQ1UQ!%3q'g028XQ2iQ2VQ16O1S4<O2S4=!#O`%2i!$:^%>Q4<!s1'g029IQ2i!s9$!$iT0S4!sD$iS4?Q2WQ2[O2S4@!#Q,%2WO2S4A!t%'[!#Q;%>Q2\!sl'S4B!s/'C!sN'!s\$Dg02:QS4Eg02:mS4F!t,%f1O3pB0000i2R2Ha!z4$RS4GQ4DQ4E!si'\!tt-!sF$HQ!to&jO2S4IQ!td,j!td,k!td,J!s/'K!t#&!tO&j!tO,!tI'L!tI1k!tI3Mf1Q3ag02;Qg02<7!uZ'O2Q4AeS4NO1S4OQ4Jf4Q!s3%PQ4B!~o$yg02<XS4QO1Q1KQ4QO1g02=DS4RQ1<f!~Y$Sg02=bS4T!%=E%2>@S4Ug02>dS4V!s;'?OS4Wg02?nS4XQ4Xg02@NS4Yg02@nS4ZQ!sQ&Q4WQ!sG$Q!sB$ARS4[Q1<g02B=S4\!td$>O2g02B`S4]g02CGS4^!s>$3O2S4_O4g02CjS4`O7S4aQ2_Q4XO1Q4aO8g02DJ!t9,YO2S4bg02Dlf0f2Q3aQ36g02E^S4cO2Q1;!s6%F>f0f!vN$cO3dg02Fj!tW%f1O3O4S4di2S4__ffpB212Si2T8__varmap!s8$Ti2U5__wit!s5$Ui2V4__x!#55$VQ1<Q3H!$7p%1!x,0Vf0!}[$3HA0O2i2W7__arith!sn$Wi2X7__sat68!s7$Xi2Y!s7&6!s7$Yi2Z!s7&5!s7$Z!s='[!s=&7!s7$[!se'\!s=&9!s7$\Q4=Q4>Q4@Q4CQ4GQ4HQ4IQ4KQ4LQ4MQ!yM$Q!yF,!s%%yQ!yG2GIQ1<Q!yJ%2O2f1!s2&3O2O4S4eQ!yS&Q4U!xv7Q!y59Q!y0'GgS4f!t0$_Q!xy&!$nn%2S4gO3g02HJS4h!sC'1!sC+iO4Q!y>%j!y>,jO8Q4bQ4d!x;%!x/%!w~%!wv%i2]4__x!#:G$]i2^4__x3!s4$^!u}-kQ2;f0f1O2!%<#&2;f1!uw$3!xS1!s+$]!s+$^f0p,2log02I1S4k!xl$4HAloO4!xb%!wp%!x5%!xA/!x6/!x'%!#c1&!x3R!x,1Q4S!weBg02JPS4l!x%WK4!s-&WS4m!x1$!~A$!#7%$nQ10Q2YO1O3S4oO2Q4hQ4_!wy&!t$@!xx$]Q4o!sS&O7S4p!xP,p!xPCQ!#_E'2TQ2kO1S4q!%+o$]f0!$N=%!sG&4qf1!s?%1!s?&!}u3TfcO2!x&U!#?BM!#??~!#??1p!#AA0p+01e!#3'WvQ4Qg02L:g02LfS4r!xw%MOS4s!s1%N8S4tQ4tg02NWS4u!#gR$Q!sP$Q!sK$Q4tQ!s>$2!s6'uO2O3!~P$O6O2!{2'O3S4v!{7,!#3v_!z`'!$Sc?!s%<!${r+!s$CS4w!{X2S4x!{%,!u/W_Q4hg02ObS4y!s7$gQ4iO3!t,+z!t,a!v6+8O1S4{O2S4|!u7$!#6d+}!t0,!txDQ!ts,|!ts+O8O8!}sC!#7=$!#7554wf0O2S4~Q1kf1g02PES50f2f!#pV$51!sK${f4O2S52Q1kf3Q50f4Q4{!#EM2!#7d>8stack_ofg02PbO1Q2i!$]X%4Hlo0p,5HlenEp,4Hs64O6S53!~|S!#7x~!y^H]Q!#7U%!#7J$ZO1!y^,54!xT+54!#6hF!#6S$\!#6D'\!#6B32ip,5Hsp63!#6HU!#SZ&_p+01dOug02R@S55Q!#Re,44Q45Q46Q47Q49Q!#PSy30!#6=$,2mEf0OL!%ET0!s/~!s/O!%:Z$YQ1;Q55fB!#RI$!#Ti%45O2S5!#UX%Q2;Q2iQ3e!%cu$2S57O2S58!vO,!%,B$Q2d!%Jn'!%AQ&5Q47!v^R!%@S'OS59p+03B!tc'6O2S5:p+03AQ2ff0!#Xn,!$`T';Q1:f<!#W81;Q48O3S5;!s6&:!s6&<O2S5=O!%3f$2SGS5>f!xg$p!y,+!xv-O6!sx$dQ1A!#CC%Q57!#wR$4!#X]$uQ44!xc'!tM%x!$i8&!s8%a!sb$O!$Y8-5?O2S5@!#w|%9O2i2_2t6!s4$_O2i2`2t5!s4$`O2i2a2t4!s4$aO2i2b2t!#Ef$bO2i2c2a7!s4$cO2i2d2a!sl%dO2i2e2a!sl%eO2i2f2a!sl%fO2i2g2a!sl%g!tT&O!s-&P!s-&QO2i2h2x!%3u$hO2i2i2t!sB%iO2i2j2t!#LR$jO2i2k2t!#Qk$k!#_y;f2O7f0Q!{x~!{xdDQ2aQ!z@%DQ!z5%C!z55!x$/!s-$_!s-&`!s-&a!s-&b!s-&c!s-&d!s-&e!s-&f!s-&!wJ>!s-$hO!w>+!s-$jO2!vb~!vbbE!#3\%56Q!#36/A!#36wp+03E!wq&D!wq~!wq\!{u=6!{u~!{uR!x01G!x0:C!x0|G!x0&F!x0~!x0V!w`~!w`YH!w`:Df@!w`zH!w`&G!w`~!w`T!|b=:!|b~!|bI!ww1J!ww:FfB!wwzJ!ww&I!ww~!wwN!wO~!wOPK!wO:GfCf?!wOxK!wO&J!wO~!wOL!|@=>!|@~!|@@!wf1M!wf:IfEfA!wfxM!wf&L!wf~!wfF!w>~!w>GN!w>:JfFfBQ2df>!w>sN!w>&M!w>~!w>D!{v=B!{v~!{v7!wU1P!wU:LfHfDQ2df@!wUsP!wU&O!wU~!wU>!w,~!w,>Q!w,:MfIfEQ2dfA!%k3-!w,gQ!w,&P!#Wl@=!#Wl$5=O2Q5?O2!wG~!wG$!{n=F!{n~!{n-!w^1S!w^:OfKfGQ2dfCf?!w^qS!w^&R!w^A?!w^~!w^1!w6~!w65T!w6:PfLfHQ2dfDf@!&/S%!w6jT!w6&S!w6A@!#`\1<Q48O3Q5<O2!wH~012!$hm<fJ!{x~!w_3V!w_:RfNfJQ2d!#J_$!w_oV!w_&U!w_AB!w_2>!#e,%A!wb~g!{|{!w:1W!w::SfOfKQ2d!#JJ$f;!w:mW!w:&V!w:AC!w:2?!{s&;!w7|!{k=N!{kw!wN1Y!wN:UfQfMQ2d!#J2$f=!wNmY!wN&X!wNAE!wN2A!{b&B!#=S'!$F'&!w[r!w3~Z!w3:VfRfNQ2d!#J#$f>!&DZ+!w3cZ!w3&Y!w3AF!w32B!{[&A!v~t!{S=R!{Sn!w=1\!w=:XfTfPQ2d!#Ig$f@f<!w=k\!w=&[!w=AH!w=2D!{J&C!s6&@!{Js!vzu]!vz:YfUfQQ2d!#I\$!#3H%!vzh]!vz&\!vzAI!vz2E!{9&B!vml!{1=V!{1e!w+1_!w+:[fWfSQ2d!#I&$!#;x%!w+h_!w+&^!w+AK!w+2G!{$&D!s6&C!{$k!vil`!vi:\fXfTQ2d!#H]$!~m+!vif`!vi&_!viAL!vi2H!zo&C!v\d!zg=Z!zg\!vs1b!vs:^fZfVQ2d!#Gq$!#:{'!vsfb!vs&a!vsAN!vs2J!z^&E!s6&F!z^c!vXcc!vX:_f[fWQ2d!#G7$!~:-!vXdc!vX&b!vXAO!vX2K!zM&D!vK\!zE=^!zES!vb1e!vb:af]fYQ2d!#FK$!#9~,!vbde!vb&d!vbAQ!vb2M!z<&F!s6&I!z<[!vGZf!vG:bf^fZQ2d!#E_$!}_/!vGcf!vG&e!vGAR!vG2N!z'&E!v:T!y{=b!y{J!vQ1h!vQ:df`f\Q2d!#Ds$!#9%-!vQch!vQ&g!vQAT!vQ2P!yr&G!s6&L!yrS!v6Qi!v6:efaf]Q2d!#D/$!}+/!v6V5!v6/i!v6&h!v6AU!v62Q!ya&F!v%L!yY=f!yYA!v@1k!v@:gfcf_Q2d!#CC$!#8+-!v@V7!v@/k!v@&j!v@AW!v@2S!yP&H!s6&O!yPK!u}Hl!u}:hfdf`Q2d!#BW$!|Q/!u}V8!&ac%!u}$l!u}&k!u}AX!u}2T!y?&G!upD!y7=j!y78!v/1n!v/:jfffbQ2d!#Ak$!#7/-!v/V:f6!v/,n!v/&m!v/AZ!v/2V!y-&I!s6&R!y-C!ul?o!ul:kfgfcQ2d!#A#$!{v/!ulV;!{v$!ul&o!ul&n!ulA[!ul2W!xu&H!u_<!xm=n!xm/!uv1q!uv:mfifeQ2d!#@;$!#62-!uvV=f9f5!uv&41!uv%40!uvA]!uv2Y!xd&J!s6&U!xd;!u[6r!u[:nfjffQ2d!#?O$!{C/!u[V!#J_$2!u[%2!u[&1!u[A^!u[2Z!xS&I!uN4!xK=r!xK%!ue-t!ue:pflfhQ2d!#>c$!#55-!ueV!#Q=$4!ue%4!ue&3!ueA`!ue2\!xB&K!s6&X!xB3!uJ,u!uJ:qfmfiQ2d!#=w$!zh/!uJV!#HT%!uJ%5!uJ&4Q2ff1!uJ<a!uJ2]!uJ&LQ5J!u9'5>f1p!$UtF1!$Ut0!%-B$1!%-B&!s9$!$V%+!&e/&!$V%+!s8$a!sZ$O!&0=/!yT=v!yT%!w&$w!w&:sfofkQ2d!#>a$!#5f-!w&V!#P>%!w&%7!w&&6Q2ff3!w&/g02TdS5MQ55!td:tfpflQ2d!#=H$!{6/!tdV!#GJ%!td%8!td&7Q2ff4!td,Q55!xi0e!xi2a!}t&LO2O2S5N!xi&!tL$!xiD5!xi75!xi:5!xi4!s8$b!x`,S5O!xe?1!&yp&i2l3ms!$Yz$l!uT0d!uT2`!{?&PQ5K!{?-4!uTH4!uT74!uT:4!uT44!{?+4!{?21YQ5NQ5!%g7B!yT4vfrfnQ2d!#@m$!#8M-!yTV!#QM%!yT%:!yT&9Q2ff6!{:-!|w$!vl'g!v|2c!v|&Q!s6&_!#5a+!sJ+h!sZ2d!sZ&RQ5P!wV+9!wVH9!wV79!wV:9!wV4!s8$}O!#3fD!wD:zfvfrQ2d!#<p$!wF/!wDV!#Ed%!wD%>!wD&=Q2ff:!wD/!{V%!#5C$1:fj!vk2g!vk&SQ5Q!w;1!~3%R!v~&=!v~H=!v~7=!v~:=!v~4=!{V+=O2!w,]~fzfvQ2dfr!w/3!w,V!#AP%!w,%B!w,&AQ2ff>!w,@!v]%S!v]&@!v]H@!v]7@!v]:@!v]4@!v]+@!#333>fA!tQHA!tQ7A!tQ:A!tQ4A!tQ+A!x-\p+01Cf~fzQ2d!#4_$!x3/!x1V!#F]%!x1%F!x1&EQ2ffB!#4V15>!&s,$!vEDD!vE7D!vE:D!vE4D!vE+D!wn1!t+%E!t+7E!t+:E!t+4E!t++E!wI^G!wN&Q2d!#4g$!wN/!wLV!#9^%!wL%!$Y`%4IQ2ffF!#8|2!u{$G!u{7H!u{:H!u{4H!u{+H!w#0!sm$I!sm:I!sm4I!sm+I!vh\K!vm,Q2d!#4M$!vm/!vkV!#9,%!vk%!$O|%4MQ2ffJ!vk3!ug$K!ug:L!ug4L!ug+L!vT-!sX,M!sX4M!sX+M!v?ZO!vD,!&,H%C!vD3!vBV!#8B%!vB%R!vB&QQ2ffN!vB3!uU,O!uU4P!uU+P!v,+!sD,Q!sD+Q!uqXS!uv,!uq&G!uv6!utV!#6,%!ut%!$@/%4UQ2ffR!ut3!uD,S!uD+TO2Q5MQ1:Q2d!s+$!uPTW!uU,!uP&Kf0!uR4!uPV!#41%!uP%!$5h%4YQ2ffV!uP/i2m2b!$|F$m!uA&48!uAlQ2df0!u?~!u?0n2b!#Kq$n!u?xQ48f0!u@~!u@-o2b!#Zx$og02UBQ44!%^h%43!'D{2Q2hO3S5TO3S5U!z]%UQ1<Q28Q5Uf!&cN,YQ1kp,2lo!%D_,iO2O2O1!sS$Tf1!sS72!sS%2!sS,4EO2f0!sM23!sM%3!sz34O2g02V`S5V!sX25!sX%5!t#/f1g02W;S5WO4i2p2_!'9:$pi2q2Hx!s2$qf1f0O2n20!&c'&12!s/&Q28Q44f1O2e!sQ%!s+$Fg02WWQ44Q5UO2ef5O6Q1uQ!vK+O3p+03n!&r_0fV!&ra&!y3%!&rd1!yv$<Q50Q2i!&c%$!%I$&!uR%!w=$kf0!uR&i2r1z!t[$r!%F'V!%DkP!%C+D!%BGD!%A_,l!%CpY!%Av,\Q1<!vD$O3S5X!%MWG5X!si$g!%MW'!%BX\4~Q51Q5!%MG%!%B2&3<O2S5Y!wn$Q5Y!'Nm&!%BADQ!%AeU1eQ19Q58!{r$XoO6f0f2f1O>!'I$&!z9&!z4$!z/0O7p+03g!z[2W!zX%1z!z+%7f3g02Z_S5Z!'\EC!sp22!sp$!'\P,!tD%2S5[!#h&%!'\V3!tq$Z!t-I!|S'!t/&!s{5!u`$!su$!slF!#Qm$!so1!#F|%V!s^D!vm&!}Y'!u^&!~/+!%FPk!|#F!%VB+!%U[Ckf0f!vK$!%E`$!u+%1!z?SO4!s$&!'Z7'!vG/!yl4O7!#56%1>!s+$;!yl$vQ1^Q1w!&qt&<Q1BQ4kO4S5\g02[9S5]Q1^Q36Q1_Q37f0!&yZ%yQ1^O1S5^Q!sG$g02[VS5_!sn&3DO2Q!s4,F!#3'$`!&t02!tK5MQ2;Q3K!&>I'2S5aO4S5b!t5%Q1ZQ!'wK+!&pV%2Q1_g02]1!&:=:!sW2Q1_f!tK6f1!tJ$B!'Qu$2!tQ,O4Q5^O3i2s2p0i2t1pi2u2bsn200112s00012012t12uQ5^n10112F000210!sE$S5cQ!&=g-!vi$rQ5^!'-v+f0O1!'-z+f0O1i2v1d!t1&F0003001012v1012NO3!s$%!u<&5\!s/'bQ5cO3O3S5dO!%BE$rQ5MQ3qQ3sQ3q!xd05\Q!xK1!y0$>O2S5eQ5^Q!wv:!wR+!uL5f0!uKB!uFD5dO3i2w1g!u2$w!%j[$Q5eO!%jV%Q4cQ5eO3g02^HS5f!s9&36!uP>!td$!uDG5^O3S5gO3S5h!t\-x1b!t\$x!|N$_Q5c!t8$!t>1!st'!&Az$!s`&y1l!s`$yQ3a!s`$dO2Q5gg02^d!tB%O2O!u1:5^Q!tT-eQ5ef0O6i2z1H!~]$zQ3rp+01^O6Q1=p+04L!sq+2h!tg5g02_B!&BO95i!yJ%jO3S5keQ5kQ5f!so'_!#:m2Zf0!#:l2!u[$f2Q5jf0O6!sW3YQ5j!sX2g02`]!#4O$ZQ44!u5$f:f6p,9law_below!'6{N!'f='kQ1m!#8T&B0127S5lQ5TO3!uH/!sV&5l!'fB3!x+$!uE&0Q5jf!wf$!sT:Q5j!%aN%bR!sH'!&%&'!sH%!+3D&Q1<Q5bO3O1S5mQ2;Q5m!'%j,!sB&2O4S5ng02c1Q1^!uE$^!sx?!t|$1S5o!sw$o!sw/!sA$2O4i2{2pn!uG${Q5iO4S5pg02cM!t~G\!t,%q!t,$q!t~1\!t-%!#L/%5nQ5pO3f0O5O5Q5lQ5nO1Q5V!'jm$Q2;Q1NQ5aO2!wa&!s;$iQ1NO2S5rO2Q4!#=BMp-0!#??&!#=K5!%e^a!%rQ'!s/%g!%b`,!#8[$3O3!%b^05s!#G}&g02d1!t'85sg02d!t^8f5O6O7!#G'Ni2|4__p!#Rs$|!v+1!%r}$Q2;f1!u&-!%s2%!wR&f1Q2;f!#;#-2f3O2f4O!%sF;!s+$|f0Q5r!#By$3KQ1Nf8O5!#@CRQ5WO4g02e9Q44!y+&3ei2}2H!%zt$}i2~2Hb!s2$~!s+%O7Q1XfZ!w#$fX!#3Z$[p+04_p+04^p!&iV&Xp!&o+&Pp+01@f{fw!$$W$!$@7%!#E#3f[!#4I4Q1Y!#B->[!#B-+S5tQ5>!s8&!#jS8S5uO2f!{q$5tQ5uf3fGO4O!#5G%?f0p+04KOFi303PM1pB2130i315Henv!s5%1i322EO!s2$2i333Fr!s?%3!sE'44MU1'!s4$4f}fEO6p+01BfF!s/%FfJO6i353MI!yJ$35i363WM!s3%6!#T$11!#T$+!yw$zi373MU!sS%7!sSE83GH!sS%8!sS'1!sS<94STK!sT%9!t%+1!sT;:3FR!sS%:!sSE;3H!#Yd$3;i3<3H!#\3$3<!u8E=3H!#^y$3=!t5C!uX+!sF;xf0O6!sRI!s+$B!t@7!#Ag$!tm'>2u!sx$3>!sRE?2u5!sR$?!sRE@2u4!sR$@!sREA2u3!sR$A!sREB2b7!sR$!uRFC2b!uR%C!sRED2b!uR%D!sREE2b!uR%E!sREF2b!uR%F!sRC!s+$o!sLHn!sLHm!sLHh!u:EG2u!{b%G!sREH2u!|%%H!sREI2u!s2$3I!sR=i3J2!~`&J!s^$lO:i3K3EznpB213Ki3L3_H8!sH$Li3M3Hz!s{%M!s{70!s#$!tO'N3_H!yd%N!sSEO3_H!ye%O!sSEP3_H!yf%P!sSEQ3_H!yg%Q!sSER3_H!yh%R!sSES3_H!x%%S!sSET3_!w0&T!sSEU3_H!w-%U!sSC!s+$p!sL=i3V1a!x;$Vi3W4_H1!w,%Wi3X5Okerr!s5$X!tcEY4_H1!w=%Y!sTEZ4_H1!w>%Z!sTE[4_H1!w?%[!sTE\4_H1!w@%\!sTE]4_H1!wA%]!sTE^4_H1!wB%^!sTE_3_H9!sS$_!woG3L!sLHN!sLHO!sLHP!sLHQ!sLHR!sLHS!sLHT!sLH!{edpB2!wo$`2MI!{l$`i3a3STK!s3$aO7i3b3Lcw!t<$bi3c5Lcsep!s5$c!s}'!#>E:i3d6Labove!sV$d!sVEe5Lmono!sU$e!sUEf6Ltrans!sV$f!sVEg5Lrefl!sU$g!sUEh4Lloc!sT$h!sTEi4Lpo!v8%i!sTEj5Lpush!sU$j!sUEk4Lown!sT$k!sTEl5Lperm!sU$l!sUEm4L!xB'm!sTEn4Lstk!sT$n!sTEo3Lmi!sS$o!sS=i3p1L!z0$pi3q3Hf!w;%qi3r3Hrd!s3$ri3s2PM!s2$si3t2GH!s2$ti3u4Hs!#<f%u!tF$_!s+$`!s+$!&PP$!#^5$!s}$2!sv$!#w$%f!s+$!#`1$O!s+$P!s+$!&y+$j!s+$ki3v2!ta&vi3w1F!s1$wo").
Qed.

End Head.
End Paths.

Theorem gzclose_r_ok :
  gzclose_r_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame rd_eof.
Proof.
  unfold gzclose_r_stmt, gz_contract, call_contract. intros f file Hapi. pose proof (api_er f Hapi) as Her.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as ([Hf Ha0] & Hrok). laws.
  change (wz (gzio_pc FGzclose_r)) with (wz GZ_CLOSE_R).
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
