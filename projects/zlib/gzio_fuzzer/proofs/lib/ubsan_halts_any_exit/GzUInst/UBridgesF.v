(* SPDX-License-Identifier: MIT *)

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.ImgOS Require ReproOSegs.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling SysStep Nodes ITree Exec Decode Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.MallocU Require Import RMallocRep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.U Require Import Layout Z_drep Z_dview F_fwritex.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRel GzContracts GzCallees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall GzLibP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzUInst Require Import UMuslSys UMuslSeal.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzUInst Require Import UEnv UBrLib UReadEofM.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_gzio_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UImage GzPcU UGzLibP UReadCalls.
Import ListNotations.
Import ITree.Exc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_UBridgesF () := KReplay.lz_vm "#$J&I47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes4bool!sF45Logic2or!s@;eq00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit2Gz6GzDefs7GZ_READ!suj8GZ_WRITE!svj9GZ_APPENDC46Stdlib5Lists4List2In!t6c5GzLib8gz_oflag!su`7GzUInst8UMuslSys:open_wordsC!x778eq_ind_rK!y7A1K!y7;2K!z7?!sD>8positive!sKI3!tp=list!skI1!skB!u]=!s@:eq!sz?!vY$2I!tBA!}R>prod!|vb6GzInst4GzSt4gptrI45stdpp9bitvector;definitions2bv00!x@>N02C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!uQ<6option00I!{Ug4UEnv3gcl!svb!vK/3GSt!wBb!tm04genv!#6K73and00C!w^@7Z_to_bv!t^`3Lib3Mem8bytes_at!staGzU6UImage5usegs!#5_eRel8gz_!tn$C!yR;3app!u0cH;GzioHarness9GZIO_NAME!#4z?1C5!#8O%6ZArith6BinInt1Z2le!sB<3sub!xJA;bv_unsigned!sm<6modulo!xnd2FP4frm!{?a4Spec5Monad5implM!wUp;remove_path!tuk1M!#6Dk5gzops!sumh!sud2Gz;GzContracts7gz_post!#4jl6gframe!#4l74True!#6#a3Lib6MState2MS!sqd5Frame3mkR!uyh!#B''<!zW&entryK!#:yB2!y9aCommon8PropExec7seg_rom!uHaMallocU=R!s/%_iface5RHEAP!{7l4gs_!#7F`6!tl%<!s,%Blocks5block!{9m7o!sw$s!sxm5cl_LB!sv`1U6Z_drep;relro_clean!x`h;!x`&Tree8rauxv_o!vln4cl_B!#;e=t!#;e<pow!~Okstk!sqe!#@_j3Lib7Ceiling=!||%c!s4%!y9cLayout;GLOBALS_TOP!#TR9x!#7=e4Step8rw_cells!x5=add!#As?3I!w`dCells4cell00K!sto2!|qh:!|q&Rep4RATP!wAd3Mem7mem_inv!#7Dk6gfd!~Yk6UBrLib:genv_errno!vgs6RERRNO!#Wa76!#Wa$!w,aGzH9GzioNodes!#M-%of!v<o<!#L>&_nul!y&h>!#N}&_boun!#JQ=of_nat!#M^;6length!#TR;3nat00!se23Nat3add!#^K6:!sw%_!#N^b!v`3no_nul!vd%!#3k+!tG%7ListDef6Fora!~&$!tg'9micromega;ZifyClasses7rew_iffK!ul@2!sEA1!t3B9and_morph!sOB!{&$ff!sLB5mkrel!#`N8iff_refl!t7Cmkapp!v;C3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!zV+5!zU$8PeanoNa!yX,!zv24Znat5Nat2Z7inj_!sIA9is_nonneg!t[69SatDivModCZ_mod!sP&!sW'!|?;>pow_pos!sNC:pow!sJ&!|K<:comparison00!sp<7!sL%eI!u:5:ZM!vz,!s\$!|U$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'0C!su;5eKind!#c_<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op205K!uOA1!v6<8B!t\&C!x_@CZ!sT$Checker_sound!sXA=!sX0C!xs<4find!#6BB1I!sGB0!#4:73no!#Vrh!#Sw'!#[P&spec!#<%c!#V_%<!#_Q&_litK!}-M2!y2D5Psatz06!sOK2!tLN1!~T@3!sD@2!|VF8!{`I3!|RE2!sIE!slF7!sIE4!#OReTree4impl!#KddNodes4nod!#^Kf!st%7at_nodeI:!u_h3Exc3exc!#o<i!}\4tree!wZj5e!#cGk!tu+9sys1_postI!#tp9?!s<2>Riscv!sE+=machine_stat!xTc!#hj,:implM_b!#L;b!#OM-:g_unlinka!#Yq=eqb!sC=o!#psq8EISDIR_N!s|p<AT_REMOVEDIR!wWk4mretI!ssd4Prog6PS!yDf!xI1host_keepI!||jitree00C!{~J5!uI$6!x?%!~PlnodeK!#7,n@!z$d!#Uq+6dec_rz!sxn7zero_okK!x2p1K!#8zq2C:!#7'e9UBridgesF;With!#dE&!#4Q&_step!y_d4Exec8evt_done!$0~73and01!t8nmono!#?njresp!x,s1!tkknret!srk!#;0c!#3=-!ssh!x?$3ev!#?Yh!#]N&sys1_!#|{f!$/C'5fp!#b}b!$$Y0addr!sul@!#:8+_trans!}:8!#~o$1!#=Cj9!#At$!z]c!w%%Ops5gb!#g|f!#@3-:h!#Bk+!trh4g!uef!$+a-=call_c!s5&".
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(* ------------------------------------------------------------------------- *)
(* Reading a wrapper's machine spec                                          *)
(* ------------------------------------------------------------------------- *)

(** The C value [dec_rz] reads, as [dec_plain]'s answer. *)
Definition sret_z (a : sret) : Z := match a with SErr e => - e | SVal v => v end.

(** The answers a [dec_plain zero_ok] decoder gives: an errno, or 0. *)
Definition sret_ok (a : sret) : Prop := match a with SErr e => 1 <= e <= 4095 | SVal v => v = 0 end.

Lemma sret_ok_of : forall rsp a, dec_plain zero_ok rsp = Some a -> sret_ok a.
Proof.
  intros rsp a H. pose proof (dec_plain_Some _ _ _ H) as K. destruct a as [e|v]; cbn [sret_ok] in K |- *.
  - exact (proj2 K).
  - destruct K as (_ & K & _). unfold zero_ok in K. apply Z.eqb_eq in K. exact K.
Qed.

Lemma dec_rz_plain : forall ok rsp v, dec_rz ok rsp = Some v -> exists a, dec_plain ok rsp = Some a /\ v = sret_z a.
Proof.
  intros ok [r ws zs us cs ci] v H. unfold dec_rz in H. unfold dec_plain.
  destruct ws; [|discriminate]. destruct zs; [|discriminate]. destruct us; [|discriminate].
  destruct cs; [|discriminate]. destruct ci; [|discriminate].
  destruct (errno_of r) as [e|]; [injection H as <-; eexists; split; reflexivity|].
  destruct (ok (bv_unsigned r)); [injection H as <-; eexists; split; reflexivity| discriminate].
Qed.

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(* ------------------------------------------------------------------------- *)
(* close                                                                     *)
(* ------------------------------------------------------------------------- *)

Context {DS IS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> M GSt Z.
Variable i_init2 : M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> M GSt Z.
Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
                                i_end).

(** The ghost after a close that answered [v]. *)
Definition close_after (fd v : Z) (s : GSt) : GSt :=
  if v =? 0 then close_ghost (if fd =? -1 then 2 ^ 32 - 1 else fd) s else s.

Lemma close_after_p : forall fd v s, gs_p (close_after fd v s) = gs_p s.
Proof. intros fd v s. unfold close_after. destruct (v =? 0); reflexivity. Qed.

Lemma close_after_keep : forall fd v s, ghost_keep s (close_after fd v s).
Proof. intros fd v s. unfold close_after. destruct (v =? 0); [apply ghost_keep_close| apply ghost_keep_refl]. Qed.

(** musl's close at fd -1 or a real fd: the machine's answer, decoded the model's way, and the ghost after it. *)
Lemma close_core : forall (fd : Z) (k : Z -> M GSt (Z + Z)%type) s Q
    ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m errv lo,
  (fd = -1 \/ 3 <= fd < 2 ^ 32) ->
  stk usegs m lo (bv_unsigned sp) -> rw_cells usegs m (errno_addr tp) [C4 errv] -> mem_inv usegs m ->
  lo <= bv_unsigned sp - 32 ->
  errno_addr tp + 4 <= bv_unsigned sp - 32 -> 164 <= bv_unsigned tp ->
  (forall a ms1, sret_ok a -> close_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m a ms1 ->
     implM usegs (k (sret_z a)) (close_after fd (sret_z a) s) Q ms1) ->
  implM usegs (mbind (g_sys_close fd) k) s Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz fd) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz close_entry) fc None m (seg_rom usegs)).
Proof.
  intros fd k s Q ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    errv lo Hfd ST ERR MI LO SEP TP K.
  assert (MSPEC : impl usegs (at_node usegs)
                    (enode (if fd =? -1 then NCloseNeg else NClose fd) dec_close)
                    (epost (close_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m))
                    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz fd) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6) F (wz close_entry) fc None m (seg_rom usegs))).
  { destruct Hfd as [-> | Hfd].
    - exact (close_neg_spec ra sp gp tp t0 t1 t2 s0 s1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6 F fc m errv lo ST ERR MI eq_refl LO (or_introl SEP) TP).
    - replace (fd =? -1) with false by (symmetry; apply Z.eqb_neq; lia).
      exact (close_spec ra sp gp tp t0 t1 t2 s0 s1 (wz fd) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6 F fc m fd errv lo ST ERR MI eq_refl Hfd LO (or_introl SEP) TP). }
  unfold g_sys_close. cbv zeta.
  assert (G : (fd =? -1) || fd_rangeb fd = true).
  { unfold fd_rangeb. destruct Hfd as [-> | H]; [reflexivity|].
    apply orb_true_iff. right. apply andb_true_iff. split; [apply Z.leb_le| apply Z.ltb_lt]; lia. }
  rewrite G. cbv iota.
  apply implM_bind with
    (Q1 := fun v st ms2 => exists a, v = sret_z a /\ st = close_after fd (sret_z a) s /\ sret_ok a
             /\ close_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m a ms2).
  2:{ intros v st ms2 (a & -> & -> & OK & POST). exact (K a ms2 OK POST). }
  apply implM_bind with
    (Q1 := fun v st ms1 => st = s /\ exists a, v = sret_z a /\ sret_ok a
             /\ close_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m a ms1).
  - apply implM_sys. eapply evt_mono; [exact (impl_enode_inv _ _ _ _ MSPEC)|]. intros ms1 [Hat Hk].
    split; [exact Hat|]. intros rsp v Hd. destruct (dec_rz_plain _ _ _ Hd) as (a & Ea & ->).
    eapply evt_mono; [exact (Hk rsp a Ea)|]. intros ms' Hp. split; [reflexivity|]. exists a.
    split; [reflexivity|]. split; [exact (sret_ok_of rsp a Ea)| exact Hp].
  - intros v st ms1 (-> & a & -> & OK & POST). unfold close_after. destruct (sret_z a =? 0) eqn:E0.
    + apply implM_bind with
        (Q1 := fun _ st2 ms2 => st2 = close_ghost (if fd =? -1 then 2 ^ 32 - 1 else fd) s /\ ms2 = ms1).
      * apply implM_upd. apply evt_done. split; reflexivity.
      * intros [] st2 ms2 [-> ->]. apply implM_ret. apply evt_done. exists a.
        split; [reflexivity|]. split; [rewrite E0; reflexivity|]. split; [exact OK| exact POST].
    + apply implM_ret. apply evt_done. exists a. split; [reflexivity|]. split; [rewrite E0; reflexivity|].
      split; [exact OK| exact POST].
Qed.

(** What c_close returns for close's answer [a], with errno's EINTR read as success. *)
Lemma close_res : forall a, sret_ok a ->
  (if sys_failed (if sret_z a =? - EINTR then 0 else sret_z a)
   then inr (- (if sret_z a =? - EINTR then 0 else sret_z a)) else inl (if sret_z a =? - EINTR then 0 else sret_z a))
  = (match a with SErr e => if e =? EINTR then inl 0 else inr e | SVal _ => inl 0 end : (Z + Z)%type)
  /\ close_ret a = (match a with SErr e => if e =? EINTR then wz 0 else wz (-1) | SVal _ => wz 0 end).
Proof.
  intros [e|v] Hok; cbn [sret_z sret_ok close_ret] in *; [| subst v; split; reflexivity].
  split; [| reflexivity].
  destruct (Z.eqb_spec e EINTR) as [-> | Hne].
  - rewrite !Z.eqb_refl. reflexivity.
  - replace (- e =? - EINTR) with false by (symmetry; apply Z.eqb_neq; lia).
    replace (e =? EINTR) with false by (symmetry; apply Z.eqb_neq; exact Hne).
    replace (sys_failed (- e)) with true
      by (unfold sys_failed; symmetry; apply andb_true_iff; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
    rewrite Z.opp_involutive. reflexivity.
Qed.

(** The close's post as a gz call's: [genv] and [gframe] again, the gz layer's allocations kept. *)
Lemma close_gz_post : forall {A} (r : A) (O : list (gptr * Z)) (X K : list (Z * Z)) (O' : A -> list (gptr * Z))
    (R : A -> GSt -> mem -> word -> Prop) c s s' m lo fd v a
    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv ms1,
  genv c s m O sp tp lo -> lo <= bv_unsigned sp - 32 -> frm0 fc -> X = [] -> O' r = O ->
  (K = [] \/ K = fp_of gaddr O) ->
  s' = close_after fd v s ->
  close_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m a ms1 ->
  (forall m', R r s' m' (close_ret a)) ->
  gz_post usegs genv gframe ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R r s' ms1.
Proof.
  intros A r O X K O' R c s s' m lo fd v a ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv ms1
    Henv Hlo Hfc -> HO HK -> POST HR.
  destruct POST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' &
                    -> & MU & WM & MI' & ST' & ERR').
  destruct (genv_sys c s (close_after fd v s) m m' O sp tp lo 32 Henv Hlo ltac:(lia) MU WM MI' ST'
              ltac:(eexists; exact ERR') (close_after_p fd v s) (close_after_keep fd v s)) as [Henv' Hfr].
  do 18 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [rewrite HO; exact Henv'|].
  split; [exact Hfr|]. split; [| apply HR].
  destruct HK as [-> | ->]; [apply keeps_nil| exact (keeps_sys c s m m' O sp tp lo 32 Henv Hlo MU WM)].
Qed.

(** The stack budget of close's callers: musl's close and its __syscall_ret take 32 bytes. *)
Variable cstk : gz_callee -> Z.
Hypothesis CSTK_CLOSE : 32 <= cstk CClose.

(** [projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzH/HarnessTop.v]'s [CLOSE]: close(fd) of what mkstemp returned. *)
Lemma br_CLOSE : forall (O : list (gptr * Z)) (fd : Z), (fd = -1 \/ 3 <= fd <= 4096) ->
  call_contract usegs genv gframe close_entry 32 O (c_close gops fd) [] [] (fun _ => O)
    (fun _ _ _ _ a0 _ _ _ _ _ _ _ => a0 = gzw fd) (fun _ _ _ _ => True).
Proof.
  intros O fd Hfd ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m c s lo Henv Hpre Hlo Hsp Hfc. subst a0. rewrite gzw_wz.
  pose proof Henv as (HP & RC & AUX & SPB & B62 & ST & LOSP & LOC & LOG & (errv & ERR) & TP & MI & _).
  destruct (genv_errno c s m O sp tp lo Henv) as [TPv TP164].
  unfold c_close. cbn [gsys_close gbind gret gzops].
  apply (close_core fd _ s _ ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m errv lo); [lia | exact ST | exact ERR | exact MI | lia | rewrite TPv; unfold RERRNO, GLOBALS_TOP in *; lia
                            | exact TP164 |].
  intros a ms1 OK POST. cbv beta zeta. apply implM_ret. apply evt_done.
  apply (close_gz_post _ O [] [] (fun _ => O) _ c s _ m lo fd (sret_z a) a ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
           s10 s11 F fc errv ms1 Henv Hlo Hfc eq_refl eq_refl (or_introl eq_refl) eq_refl POST).
  intros m'. exact I.
Qed.

(** [GzR.GzReadCalls.close_rd_spec]: the read handle's close, 0 or -1 (an fd below 3 is munr in the model). *)
Lemma br_close_rd : close_rd_spec usegs gops (cstk CClose) gaddr genv gframe rd_eof.
Proof.
  intros O fd Hfd0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m c s lo Henv [_ Ha0] Hlo Hsp Hfc. subst a0.
  destruct (Z_lt_le_dec fd 3) as [Hlt | Hfd].
  { unfold c_close. cbn [gsys_close gbind gret gzops]. unfold g_sys_close. cbv zeta.
    replace ((fd =? -1) || fd_rangeb fd) with false
      by (unfold fd_rangeb; symmetry; apply orb_false_iff; split; [apply Z.eqb_neq; lia|];
          apply andb_false_iff; left; apply Z.leb_gt; lia).
    apply implM_bind with (Q1 := fun _ _ _ => False); [apply implM_unr| intros _ _ _ []]. }
  pose proof Henv as (HP & RC & AUX & SPB & B62 & ST & LOSP & LOC & LOG & (errv & ERR) & TP & MI & _).
  destruct (genv_errno c s m O sp tp lo Henv) as [TPv TP164].
  assert (Hlo32 : lo <= bv_unsigned sp - 32) by lia.
  change GZC_CLOSE with close_entry.
  unfold c_close. cbn [gsys_close gbind gret gzops].
  apply (close_core fd _ s _ ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m errv lo); [lia | exact ST | exact ERR | exact MI | exact Hlo32
                            | rewrite TPv; unfold RERRNO, GLOBALS_TOP in *; lia | exact TP164 |].
  intros a ms1 OK POST. cbv beta zeta. apply implM_ret. apply evt_done.
  apply (close_gz_post _ O [] (fp_of gaddr O) (fun _ => O) _ c s _ m lo fd (sret_z a) a ra sp gp tp s0 s1 s2 s3 s4
           s5 s6 s7 s8 s9 s10 s11 F fc errv ms1 Henv Hlo32 Hfc eq_refl eq_refl (or_intror eq_refl) eq_refl POST).
  intros m'. destruct (close_res a OK) as [E1 E2]. rewrite E1, E2.
  destruct a as [e|v]; [destruct (e =? EINTR)|]; first [split; reflexivity | rewrite gzw_wz; reflexivity].
Qed.

(* ------------------------------------------------------------------------- *)
(* The sealed mkstemp                                                        *)
(* ------------------------------------------------------------------------- *)

(** A node and a continuation: the node at the call's syscall, the continuation's [impl] on each decoded answer. *)
Lemma impl_ebind_enode_inv : forall {A B} n (pl : resp -> option A) (f : A -> itree node (exc B))
    (Q : B -> machine_state -> Prop) ms,
  impl usegs (at_node usegs) (ebind (enode n pl) f) (epost Q) ms ->
  evt usegs (fun ms1 => at_node usegs n ms1 /\
               forall rsp a, pl rsp = Some a -> impl usegs (at_node usegs) (f a) (epost Q) (nret ms1 rsp)) ms.
Proof.
  intros A B n pl f Q ms H. cbn [impl ebind bind enode] in H. eapply evt_mono; [exact H|]. intros ms1 [Hat Hk].
  split; [exact Hat|]. intros rsp a E. specialize (Hk rsp). rewrite E in Hk. exact Hk.
Qed.

Lemma dec_open_g_Some : forall fds ok rsp v, dec_open_g fds ok rsp = Some v ->
  dec_rz fd_ok rsp = Some v
  /\ (v < 0 \/ (v = bv_unsigned (alloc_fd fds) /\ ok = true /\ fd_lookup fds (alloc_fd fds) = None)).
Proof.
  intros fds ok rsp v H. unfold dec_open_g in H. destruct (dec_rz fd_ok rsp) as [v'|]; [|discriminate].
  destruct (v' <? 0) eqn:Hn; cbv iota in H.
  - injection H as <-. split; [reflexivity| left; apply Z.ltb_lt; exact Hn].
  - destruct ok; cbn [andb] in H; [|discriminate].
    destruct (Z.eqb_spec v' (bv_unsigned (alloc_fd fds))) as [Ev|_]; cbn [andb] in H; [|discriminate].
    destruct (fd_lookup fds (alloc_fd fds)); [discriminate|]. injection H as <-.
    split; [reflexivity| right; split; [exact Ev| split; reflexivity]].
Qed.

(** errno, the stack guard and its GOT slot, from mallocng's globals. *)
Lemma genv_ssp : forall c s m O sp tp lo, genv c s m O sp tp lo ->
  rw_cells usegs m got_ssp [C8 (wz ssp_guard)] /\ exists canary, rw_cells usegs m ssp_guard [C8 canary].
Proof.
  intros c s m O sp tp lo ((st & LB0 & _ & _ & REP & _) & _).
  destruct REP as (_ & _ & GLOB & _). destruct GLOB as (_ & _ & _ & GOT & SSP).
  split; [exact GOT| eexists; exact SSP].
Qed.

(** [GzEnv.genv_sys] for a callee that also writes [A, A + n) of the caller's frame, which the caller hands it
    inside [XB, XE). *)
Lemma genv_sys_client : forall c s s' m m' O sp tp lo k A n XB XE,
  genv c s m O sp tp lo -> lo <= bv_unsigned sp - k -> 0 <= k ->
  bv_unsigned sp <= A -> 0 <= n -> A + n <= cl_B c -> XB <= A -> A + n <= XE ->
  munch [(bv_unsigned sp - k, bv_unsigned sp); (A, A + n); (errno_addr tp, errno_addr tp + 4)] m m' ->
  wmono usegs m m' -> mem_inv usegs m' -> stk usegs m' lo (bv_unsigned sp) ->
  (exists e : word, rw_cells usegs m' (errno_addr tp) [C4 e]) ->
  gs_p s' = gs_p s -> ghost_keep s s' ->
  genv c s' m' O sp tp lo /\ gframe c s s' m m' sp [(XB, XE)].
Proof.
  intros c s s' m m' O sp tp lo k A n XB XE E Hk Hk0 HA Hn HB HX1 HX2 MU WM MI' ST' ERR' Ep G.
  pose proof E as (_ & _ & _ & SPB & _ & _ & LOSP & LOC & LOG & _ & TP & _).
  destruct (genv_errno c s m O sp tp lo E) as [TPv _].
  split.
  - eapply genv_munch_e; [exact E| exact MU| exact WM| exact MI'| | | exact ST'| lia| lia| exact ERR'| exact Ep| exact G].
    + constructor; [left; cbn [fst]; lia|]. constructor; [left; cbn [fst]; lia|]. constructor; [| constructor].
      right; left. cbn [fst snd]. rewrite TPv. unfold RERRNO, RMallocRep.RLIBC, RCTX, RSSP_GUARD, RMallocRep.RGOT_SSP.
      lia.
    + intros a Ha. cbn [outside]. rewrite TPv.
      unfold RAUXV_CELL, RELRO_LO, RELRO_HI, RERRNO, GLOBALS_TOP in *. repeat split; lia.
  - split; [| split; [rewrite Ep; reflexivity| split; [rewrite Ep; reflexivity| exact G]]].
    intros a Ha Hk' Hout. split; [| apply WM]. apply MU. rewrite wa_unsigned by lia. cbn [outside] in Hout |- *.
    rewrite TPv. split; [| split; [| split; [| exact I]]].
    + intros [H1 H2]. pose proof (gkept_below c s m O sp tp lo a E Hk' H2). lia.
    + intros [H1 H2]. apply (proj1 Hout). lia.
    + intros [H1 H2]. destruct Hk' as [Hk'|[(b & Hb & Hab)|Hs]].
      * unfold RERRNO, GLOBALS_TOP in *. lia.
      * destruct (genv_block c s m O sp tp lo b E ltac:(apply in_or_app; right; exact Hb)) as (_ & _ & K & K2).
        unfold RERRNO, GLOBALS_TOP in *. lia.
      * unfold gstatic in Hs. lia.
Qed.

(** The template's pieces: "gzio.", the six X's mkstemp seals, the NUL. *)
(** HarnessPro's [TPL0], the harness's mkstemp template "gzio.XXXXXX" (the U harness's is the same list). *)
Definition TPL0 : list Z := [103; 122; 105; 111; 46; 88; 88; 88; 88; 88; 88; 0]%Z.

Definition TPL_PRE : list Z := [103; 122; 105; 111; 46].

Lemma tpl0_bytes : gz_bytes TPL0 = gz_bytes TPL_PRE ++ XS ++ [Z_to_bv 8 0].
Proof. reflexivity. Qed.

Lemma gzio_name_bytes : bytes_of GZIO_NAME = gz_bytes TPL_PRE ++ SEAL.
Proof. reflexivity. Qed.

Lemma gzio_name0_bytes : gz_bytes (GZIO_NAME ++ [0]) = gz_bytes TPL_PRE ++ SEAL ++ [Z_to_bv 8 0].
Proof. reflexivity. Qed.

(** mkstemp's post as the harness's: genv and gframe (the caller's template is the one client interval it
    writes), the C result, and the sealed name in the template cell. *)
Lemma mkstemp_gz_post : forall c s s' m lo T v ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv ms1,
  genv c s m [] sp tp lo -> lo <= bv_unsigned sp - 112 -> frm0 fc -> bv_unsigned sp <= T -> T + 12 <= cl_B c ->
  rw_cells usegs m T [CB 5 (gz_bytes TPL_PRE)] -> rw_cells usegs m (T + 11) [CB 1 [Z_to_bv 8 0]] ->
  gs_p s' = gs_p s -> ghost_keep s s' ->
  mkstemp_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo (T + 5) m v ms1 ->
  gz_post usegs genv gframe ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [(T, T + 12)] []
    (fun _ : Z + Z => [])
    (fun r _ m' a0' =>
       a0' = gzw (match r with inl fd => fd | inr _ => -1 end)
       /\ match r with inl fd => 3 <= fd <= 4096 | inr _ => True end
       /\ rw_cells usegs m' T [CB 12 (gz_bytes (GZIO_NAME ++ [0]))])
    (if sys_failed v then inr (- v) else inl v) s' ms1.
Proof.
  intros c s s' m lo T v ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv ms1
    Henv Hlo Hfc SPT TB PRE NUL Hp Hg POST.
  destruct POST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' &
                    -> & MU & WM & MI' & ST' & ERR' & SEALC & RANGE).
  destruct (genv_errno c s m [] sp tp lo Henv) as [TPv _].
  pose proof Henv as (_ & _ & _ & _ & _ & _ & LOSP & LOC & LOG & _).
  destruct (genv_sys_client c s s' m m' [] sp tp lo 112 (T + 5) 6 T (T + 12) Henv Hlo ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(lia) ltac:(lia) ltac:(lia) MU WM MI' ST' ltac:(eexists; exact ERR') Hp Hg) as [Henv' Hfr].
  assert (OUTF : forall a, (a < T + 5 \/ T + 11 <= a) -> bv_unsigned sp <= a ->
            outside [(bv_unsigned sp - 112, bv_unsigned sp); (T + 5, T + 5 + 6); (errno_addr tp, errno_addr tp + 4)] a).
  { intros a Ha Hs. cbn [outside]. rewrite TPv. unfold RERRNO, GLOBALS_TOP in *. repeat split; lia. }
  assert (PRE' : rw_cells usegs m' T [CB 5 (gz_bytes TPL_PRE)]).
  { apply (rw_cells_agree_munch m m' T _ _ PRE MU WM). intros a Ha. cbn in Ha. apply OUTF; lia. }
  assert (NUL' : rw_cells usegs m' (T + 11) [CB 1 [Z_to_bv 8 0]]).
  { apply (rw_cells_agree_munch m m' (T + 11) _ _ NUL MU WM). intros a Ha. cbn in Ha. apply OUTF; lia. }
  do 18 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
  split; [apply keeps_nil|].
  split; [| split].
  - destruct RANGE as [R | R].
    + replace (sys_failed v) with false
        by (unfold sys_failed; symmetry; apply andb_false_iff; right; apply Z.ltb_ge; lia).
      unfold cret. replace (v <? 0) with false by (symmetry; apply Z.ltb_ge; lia). symmetry. apply gzw_wz.
    + replace (sys_failed v) with true
        by (unfold sys_failed; symmetry; apply andb_true_iff; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
      unfold cret. replace (v <? 0) with true by (symmetry; apply Z.ltb_lt; lia). symmetry. apply gzw_wz.
  - destruct RANGE as [R | R].
    + replace (sys_failed v) with false
        by (unfold sys_failed; symmetry; apply andb_false_iff; right; apply Z.ltb_ge; lia). exact R.
    + replace (sys_failed v) with true
        by (unfold sys_failed; symmetry; apply andb_true_iff; split; [apply Z.leb_le| apply Z.ltb_lt]; lia). exact I.
  - rewrite gzio_name0_bytes.
    assert (ALL : rw_cells usegs m' T ([CB 5 (gz_bytes TPL_PRE)] ++ [CB 6 SEAL] ++ [CB 1 [Z_to_bv 8 0]])).
    { apply rw_cells_app. split; [exact PRE'|]. apply rw_cells_app. cbn [cells_size csize].
      replace (T + Z.of_nat (5 + 0)) with (T + 5) by lia.
      split; [exact SEALC|]. replace (T + 5 + Z.of_nat (6 + 0)) with (T + 11) by lia. exact NUL'. }
    apply (rw_cells_merge usegs m' T [] ([CB 5 (gz_bytes TPL_PRE)] ++ [CB 6 SEAL] ++ [CB 1 [Z_to_bv 8 0]]) [])
      in ALL.
    exact ALL.
Qed.

Hypothesis CSTK_OPEN : 112 <= cstk COpen.

(** [projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzH/HarnessTop.v]'s [MKSTEMP]: the sealed mkstemp on the template "gzio.XXXXXX" in the caller's frame: the fd
    (3..4096) or -1, and "gzio.aef000" in the template. *)
Lemma br_MKSTEMP : forall (T : Z) (slack : list byte),
  call_contract usegs genv gframe mkstemp_entry 112 [] (c_open gops GZIO_NAME MKSTEMP_FLAGS MKSTEMP_MODE)
    [(T, T + 12)] [] (fun _ => [])
    (fun c s m sp a0 _ _ _ _ _ _ _ =>
       a0 = wz T /\ gclient c s sp T 12 /\ bv_unsigned sp <= T
       /\ rw_cells usegs m T [CB 12 (gz_bytes TPL0)]
       /\ bytes_at usegs m (T + 12) slack /\ ((- (T + 12)) mod 8 <= Z.of_nat (length slack))%Z)
    (fun r _ m' a0' =>
       a0' = gzw (match r with inl fd => fd | inr _ => -1 end)
       /\ match r with inl fd => 3 <= fd <= 4096 | inr _ => True end
       /\ rw_cells usegs m' T [CB 12 (gz_bytes (GZIO_NAME ++ [0]))]).
Proof.
  intros T slack ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m c s lo Henv (Ha0 & CL & SPT & TPL & SLK & PAD) Hlo Hsp Hfc. subst a0.
  pose proof Henv as (HP & RC & AUX & SPB & B62 & ST & LOSP & LOC & LOG & (errv & ERR) & TP & MI & _).
  destruct (genv_errno c s m [] sp tp lo Henv) as [TPv TP164].
  destruct (genv_ssp c s m [] sp tp lo Henv) as [GOT (canary & SSP)].
  pose proof TPL as [TPLc _]. pose proof (cells_at_bound _ _ _ _ TPLc) as TB0. cbn [cells_size csize] in TB0.
  assert (TB : T + 12 <= cl_B c).
  { destruct CL as [[_ H] | [(b & Hb & H1 & H2) | Hs]]; [exact H| |].
    - destruct (genv_block c s m [] sp tp lo b Henv ltac:(apply in_or_app; right; exact Hb)) as (_ & K0 & K & _).
      lia.
    - unfold gstatic, GLOBALS_TOP in *. lia. }
  (* the template's three pieces *)
  rewrite tpl0_bytes in TPL.
  apply (rw_cells_split_CB usegs m T [] 12 _ [] [5; 6; 1]%nat) in TPL; [| reflexivity].
  change (mk_CB_cells [5; 6; 1]%nat (gz_bytes TPL_PRE ++ XS ++ [Z_to_bv 8 0]))
    with [CB 5 (gz_bytes TPL_PRE); CB 6 XS; CB 1 [Z_to_bv 8 0]] in TPL.
  cbn [app] in TPL.
  apply (rw_cells_app usegs m T [CB 5 (gz_bytes TPL_PRE)] [CB 6 XS; CB 1 [Z_to_bv 8 0]]) in TPL as [PRE5 REST].
  apply (rw_cells_app usegs m _ [CB 6 XS] [CB 1 [Z_to_bv 8 0]]) in REST as [XS6 NUL1].
  cbn [cells_size csize] in XS6, NUL1.
  replace (T + Z.of_nat (5 + 0)) with (T + 5) in XS6, NUL1 by lia.
  replace (T + 5 + Z.of_nat (6 + 0)) with (T + 11) in NUL1 by lia.
  assert (PREB : bytes_at usegs m (bv_unsigned (wz T)) (gz_bytes TPL_PRE)).
  { rewrite unsigned_lit by lia. destruct PRE5 as [[_ B] _]. cbn [cells_bytes cbytes] in B.
    rewrite app_nil_r in B. exact B. }
  assert (NULB : bytes_at usegs m (T + 5 + 6) [Z_to_bv 8 0]).
  { replace (T + 5 + 6) with (T + 11) by lia. destruct NUL1 as [[_ B] _]. cbn [cells_bytes cbytes] in B. exact B. }
  assert (SLKB : bytes_at usegs m (T + 5 + 7) slack) by (replace (T + 5 + 7) with (T + 12) by lia; exact SLK).
  assert (MSPEC := mkstemp_spec ra sp gp tp t0 t1 t2 s0 s1 (wz T) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                     t3 t4 t5 t6 F fc m (gz_bytes TPL_PRE) slack (T + 5) errv canary lo ST PREB
                     ltac:(rewrite unsigned_lit by lia; reflexivity) XS6 NULB SLKB
                     ltac:(vm_compute; intros [H|[H|[H|[H|[H|[]]]]]]; inversion H)
                     ltac:(vm_compute; intros [H|[H|[H|[H|[H|[]]]]]]; inversion H)
                     ltac:(replace (T + 5 + 7) with (T + 12) by lia; exact PAD)
                     ltac:(reflexivity) ERR GOT SSP MI Hlo ltac:(rewrite unsigned_lit by lia; exact SPT)
                     ltac:(rewrite TPv; unfold RERRNO, GLOBALS_TOP in *; lia)
                     ltac:(unfold ssp_guard, GLOBALS_TOP in *; lia)
                     ltac:(rewrite TPv; unfold RERRNO, ssp_guard; lia)
                     ltac:(rewrite TPv; unfold RERRNO, got_ssp; lia) TP164).
  unfold open_tree in MSPEC. rewrite <- gzio_name_bytes in MSPEC.
  replace (Z.lor 577 32768) with (Z.lor MKSTEMP_FLAGS O_LARGEFILE) in MSPEC by reflexivity.
  change (wz 0x271cc) with (wz mkstemp_entry) in MSPEC.
  (* the model *)
  unfold c_open. cbn [gsys_open gsys_fcntl gbind gret gzops].
  apply implM_bind with
    (Q1 := fun v st ms1 => gs_p st = gs_p s /\ ghost_keep s st
             /\ mkstemp_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo (T + 5) m v ms1).
  2:{ intros v st ms1 (Hp & Hg & POST).
      replace (negb (Z.land MKSTEMP_FLAGS O_CLOEXEC =? 0)) with false by reflexivity. rewrite andb_false_r.
      apply implM_bind with (Q1 := fun _ st2 ms2 => st2 = st /\ ms2 = ms1);
        [apply implM_ret; apply evt_done; split; reflexivity|].
      intros [] st2 ms2 [-> ->]. apply implM_ret. apply evt_done.
      exact (mkstemp_gz_post c s st m lo T v ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv ms1
               Henv Hlo Hfc SPT TB PRE5 NUL1 Hp Hg POST). }
  unfold g_sys_open. apply implM_get_bind. cbv beta zeta.
  destruct (open_guard s (bytes_of GZIO_NAME) (Z.lor MKSTEMP_FLAGS O_LARGEFILE)) eqn:G; [apply implM_unr|].
  apply implM_bind with
    (Q1 := fun v st ms1 => st = s
             /\ (v < 0 \/ (v = bv_unsigned (alloc_fd (gs_fds s))
                          /\ open_okb s (bytes_of GZIO_NAME) (Z.lor MKSTEMP_FLAGS O_LARGEFILE) = true
                          /\ fd_lookup (gs_fds s) (alloc_fd (gs_fds s)) = None))
             /\ mkstemp_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo (T + 5) m v ms1).
  - apply implM_sys. eapply evt_mono; [exact (impl_ebind_enode_inv _ _ _ _ _ MSPEC)|]. intros ms1 [Hat Hk].
    split; [exact Hat|]. intros rsp v Hd. destruct (dec_open_g_Some _ _ _ _ Hd) as [Hd' Hv].
    pose proof (Hk rsp v Hd') as Hk'. change (cloexec 577) with false in Hk'. rewrite andb_false_r in Hk'.
    assert (Hk'' : evt usegs (mkstemp_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo (T + 5) m v)
                     (nret ms1 rsp)) by exact Hk'.
    eapply evt_mono; [exact Hk''|]. intros ms' Hp. split; [reflexivity|]. split; [exact Hv| exact Hp].
  - intros v st ms1 (-> & Hv & POST). destruct (0 <=? v) eqn:E0.
    + apply Z.leb_le in E0. destruct Hv as [Hv | (-> & OK & Free)]; [lia|].
      apply implM_bind with
        (Q1 := fun _ st2 ms2 => st2 = open_ghost (bytes_of GZIO_NAME) (Z.lor MKSTEMP_FLAGS O_LARGEFILE)
                                   (bv_unsigned (alloc_fd (gs_fds s))) s /\ ms2 = ms1);
        [apply implM_upd; apply evt_done; split; reflexivity|].
      intros [] st2 ms2 [-> ->]. apply implM_ret. apply evt_done.
      split; [reflexivity|]. split; [exact (ghost_keep_open _ _ s G OK Free)| exact POST].
    + apply implM_ret. apply evt_done. split; [reflexivity|]. split; [apply ghost_keep_refl| exact POST].
Qed.

(* ------------------------------------------------------------------------- *)
(* open                                                                      *)
(* ------------------------------------------------------------------------- *)

Lemma gz_oflag_open_words : forall md cl ex nb, (md = GZ_READ \/ md = GZ_WRITE \/ md = GZ_APPEND) ->
  In (gz_oflag md cl ex nb) open_words.
Proof.
  ltac2:(KReplay.run1z (kr_t_UBridgesF ()) [] "#$Z~p%1p%2p'2g0000S10g000NS11Q!s%$g000nS12g001HS13Q10f3g001bS14O3Q12Q!s;,31S15O3!s8-4AS16O3O2O2!sQ,4Q!sa14Q!s\-4Q!sW%g005RS17Q!t`$5iS18f5f4f3f2O4g0078S19O3f0!s^&5!s{$g008QS1:Q10Q14!s+$7!s+$8f0f6f5f4O4Q19O3i202mdpB0120!u`$!sM&Q14f0!sN-f5!sD2g008oS1;f0!sJ,4!sJ2Q1;Q1;f0!sF'3g009OS1<!tz%g009iS1=g00:GS1>Q!s%Lg00:lO1O1S1?O1S1@O1S1AO1S1BO1!s$7S1C!ta/Q1;O4S1DO3!t}'Dg00;QS1E!s4$=Q!t\R<1S1FQ!tV%GO1S1H!tD%IO1S1JO1S1K!t]1L!s3/MQ!tF,F!t-4F!s/-!uU$S1NO!uX6O!slCFQ!s_9P!tML!u;$S1Q!sl7R!tMF!s_8S!tMI!s2%A!s\'T!sq7U!tRF!s_8V!tROJ!s\'W!sq7X!tRF!s_8Y!s_C?!sZ5Z!sZ-LO1S1[Q!{%NFQ!z_%\O1S1]!tb5!t2%^!y5L!{[&_!sl7`!v5F!s_8a!tML!u8$S1b!sl7c!tMF!s_8d!y0OG!s\'e!sq7f!tRF!s_8g!tRO\!s\'h!sq7i!tRF!s_8jg00<VS1kQ10O1O3S1lO3S1mO3S1nO3S1oO3S1pO3S1qO3S1rO3S1sO3S1tO3S1uO3S1vO3S1wO3S1xO3S1yO3S1zO3S1{O3S1|O3S1}O3S1~O3S20O3Q!#8x&Q1MQ!#7T/Q1~!sE0O!sE3}!sE0P!sE3|!sE0R!sE3{!sE0S!sE3z!sE0U!sE3y!sE0V!sE3x!sE0X!sE3w!sE0Y!sE3v!sE0Z!sE3u!sE0[!sE3tO3g00=6S21!sJ'^!sJ3s!sJ%PS22!s9%O2O3!s$;!s^-9O3e!tJ-!#<_/g00=jS23O4S24!s\+24Q!xU$!t[,MQ!sE1!xU$!tV%24!tV%!sC-9O3ei211bn0112100020101!#?l523!#?l,!ts923!#>T$25!t2,5Q!zE4!sE1!zE4!sE2!zE3!sE2!zE3!sE2!zE3!sE2!zE3!sE2!zE3!sE2!zE3!sE2!zE3!sE2!zE3!sE2!zE3!sE2t!xc0^!sE3s!xc,5!z;F25!z;?23Q!z6%6!sW,6!z66!sE0!z6/6!z616!t;%!z11!z?A23!#GL?!z8$!z^A!sI$!z^&7!tZ,7!z^6!sE0!z^5!sE1!z^4!sE1!z^4!sE1!z^4!sE1!z^4!sE1!z^4!sE1!z^4!sE1!z^4!sE1!z^4!sE1u!xl0[!sE3t!xl,7!z?=!sW-!z=$!sw,!w}1!z=%8!sW,8!z=&!t0%8O2!sA/!yt6!yG6!#5#B!sI$!yG&9!t,,9!yG6!sE0!yG5!sE1!yG4!sE1!yG4!sE1!yG4!sE1!yG4!sE1!yG4!sE1!yG4!sE1!yG4!sE1!yG4!sE1!yG4!sE1!yG-9!yGE9!yG?!#4^':!sW,:!yG0:!yG/:!#4=D!s41f6f0O6i221HpB0122f0O1!#W'+5!#W'-5!#W'%!sE,6!sE/6!sE$!zY+f7!#VY/!#W9'7!sZ&!#W4$5!s+$!sY'0f!s]$!sY&!#W-$S2;!{X15f0!sK-f7!sD2Q1;f0!sE,6!sE5!#6^/5!|=45!#Ul-2<!v{,<!|=6!sE0!|=5!sE1!|=4!sE1!|=4!sE1!|=4!sE1!|=4!sE1!|=4!sE1!|=4!sE1!|=4!sE1!|=4!sE1!#>>3!sE1t!sE0^!sE3s!sE0`!sE3r!sE0a!sE3q!sE0c!sE3p!~$0d!sE3o!|v,<!#?b>!~23<!#?j9!yr'!~2%=!sW,=!yr6!sE0!yr5!sE1!yr4!sE1!yr4!sE1{!u}0S!sE3z!u},=!u}1!sK-!#:HB5!#HI2!}1:!#:H'>!t,,>!v=6!sE0!v=5!sE1!v=4!sE1!v=4!sE1!}14!sE1!}14!sE1!}14!sE1!}14!sE1!}14!sE1!}14!sE1!}14!sE1!}14!sE1!}14!sE1!}14!sE1q!yk0c!sE3p!yk,>!|jE!s_-!|h=!#;t'?!sW,?!yQ6!sE0!yQ5!sE1!yQ4!sE1|!u\0R!sE3{!u\,?!u\/!sI-!#J_P5!#J_$!#;#<!#J_1!|t7!#J_-@!tZ,@!vI6!sE0!vI5!sE1!vI4!sE1!|t4!sE1!|t4!sE1!|t4!sE1!|t4!sE1!|t4!sE1!|t4!sE1!|t4!sE1!|t4!sE1!|t4!sE1!|t4!sE1r!yw0a!sE3q!yw,@!|UC!s]-!|S:!#Kj-A!sW,A!y06!sE0!y05!sE1}!u;0P!sE3|!u;,A!u;,!sG-!#9SD!#Lu1!{]:!#9S'B!t,,B!uS6!sE0!uS5!sE1!{]4!sE1!{]4!sE1!{]4!sE1!{]4!sE1!{]4!sE1!{]4!sE1!{]4!sE1!{]4!sE1!{]4!sE1!{]4!sE1s!y%0`!sE3r!y%,B!{>A!s[-!{<=!#8i'C!sW,C!xg6!sE0!#[?$1!xg-!sE1}!tr,C!tr'!sE-!#NIQ8f0O6!#ND-3!#MF%6O!#MF'6Q!#L}26!#L}?6!#L}@6!#L}D6!#L}/!#gC+2D!v\6!sE0!|E5!sE1!|E4!sE1!|E4!sE1!|E4!sE1!|E4!sE1!|E4!sE1!|E4!sE1!|E4!sE1!|E4!sE1!|E4!sE1!|E4!sE1!#8|3!sE1!#Br3!sE1!#L}3!sE1p!sE0d!sE3o!sE0f!sE3n!sE0g!sE3m!sE0i!sE3l!|z0j!sE3!#sq&!}#'D!#NNF!s$'!sn-!#3%76!#NV/E!sW,E!{K6!sE0!{K5!sE1!{K4!sE1!{K4!sE1!{K4!sE1!{K4!sE1!{K4!sE1!{K4!sE1w!wV0Y!sE3v!wQ,E!wQ9!sS-!#=UB6!#P&D6!#P&/F!t,,F!wi6!sE0!wi5!sE1!wi4!sE1!wi4!sE1!wi4!sE1!wi4!sE1!wi4!sE1!wi4!sE1!#463!sE1!#463!sE1!#463!sE1!#463!sE1!#463!sE1!#463!sE1!#463!sE1!#463!sE1!#463!sE1!#463!sE1m!{?0i!sE3l!{?,F!#3jL!sg-!#3h<!#?k'G!sW,G!z}6!sE0!z}5!sE1!z}4!sE1!z}4!sE1!z}4!sE1!z}4!sE1!z}4!sE1x!w00X!sE3w!w0,G!w07!sQ-!#S&P6!#S&@6!#S&D6!#S&/H!tZ,H!wu6!sE0!wu5!sE1!wu4!sE1!wu4!sE1!wu4!sE1!wu4!sE1!wu4!sE1!#3t3!sE1!#3t3!sE1!#3t3!sE1!#3t3!sE1!#3t3!sE1!#3t3!sE1!#3t3!sE1!#3t3!sE1!#3t3!sE1!#3t3!sE1n!{K0g!sE3m!{K,H!#3UJ!se-!#3S9!#TV-I!sW,I!z\6!sE0!z\5!sE1!z\4!sE1!z\4!sE1!z\4!sE1!z\4!sE1y!vg0V!sE3x!vg,I!vg5!sO-!#?SD!#V&C6!#V&/J!t,,J!w#6!sE0!w#5!sE1!w#4!sE1!w#4!sE1!w#4!sE1!w#4!sE1!~]4!sE1!~]4!sE1!~]4!sE1!~]4!sE1!~]4!sE1!~]4!sE1!~]4!sE1!~]4!sE1!~]4!sE1!~]4!sE1o!zU0f!sE3n!zU,J!~>I!sc-!~<=!#>i'K!sW,K!z;6!sE0!z;5!sE1!z;4!sE1!z;4!sE1!z;4!sE1z!vF0U!sE3y!vF,K!vF3!sM-!#Y&`n20010!s#$211000!s'$!sFIi232nb!s2$3i242ex!s2$4i252cl!s2$5!$#y$o").
Qed.

(** [MuslSys.open_post] as a gz call's post. *)
Lemma open_gz_post : forall {A} (r : A) (O : list (gptr * Z)) (O' : A -> list (gptr * Z))
    (R : A -> GSt -> mem -> word -> Prop) c s s' m lo v ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv ms1,
  genv c s m O sp tp lo -> lo <= bv_unsigned sp - 112 -> frm0 fc -> O' r = O ->
  gs_p s' = gs_p s -> ghost_keep s s' ->
  open_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m v ms1 ->
  ((3 <= v <= 4096 \/ -4095 <= v <= -1) -> forall m', R r s' m' (cret v)) ->
  gz_post usegs genv gframe ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] (fp_of gaddr O) O' R r s' ms1.
Proof.
  intros A r O O' R c s s' m lo v ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv ms1
    Henv Hlo Hfc HO Hp Hg POST HR.
  destruct POST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' &
                    -> & MU & WM & MI' & ST' & ERR' & RANGE).
  destruct (genv_sys c s s' m m' O sp tp lo 112 Henv Hlo ltac:(lia) MU WM MI' ST' ltac:(eexists; exact ERR') Hp Hg)
    as [Henv' Hfr'].
  do 18 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [rewrite HO; exact Henv'|].
  split; [exact Hfr'|]. split; [exact (keeps_sys c s m m' O sp tp lo 112 Henv Hlo MU WM)| apply HR; exact RANGE].
Qed.

(** What c_open returns for open's raw answer [v]. *)
Lemma open_res_ok : forall v, (3 <= v <= 4096 \/ -4095 <= v <= -1) ->
  match (if sys_failed v then inr (- v) else inl v : (Z + Z)%type) with
  | inl fd => cret v = wz fd /\ 0 <= fd < 2 ^ 31
  | inr _ => cret v = wz (-1)
  end.
Proof.
  intros v [R | R].
  - replace (sys_failed v) with false by (unfold sys_failed; symmetry; apply andb_false_iff; right; apply Z.ltb_ge; lia).
    unfold cret. replace (v <? 0) with false by (symmetry; apply Z.ltb_ge; lia). split; [reflexivity| lia].
  - replace (sys_failed v) with true
      by (unfold sys_failed; symmetry; apply andb_true_iff; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
    unfold cret. replace (v <? 0) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.

(** [GzP.GzOpenP.open_cspec] with the path's place added: an allocation the gz layer owns (gz_open's state->path).
    The place is what musl's open needs to keep its frame and errno off the path; [br_open] follows once open_cspec states it. *)
(** open(path, flags, 0666) for any place of the path that keeps it off musl's 112-byte frame below sp and off errno
    (the two separations [MuslSys.open_spec] asks); [br_open] of projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzInst/GzBridgesO.v and [br_open_owned] supply them. *)
Lemma open_core : forall (O : list (gptr * Z)) (P : Z) (path : list Z) (md : Z) (cl ex nb : bool),
  (md = GZ_READ \/ md = GZ_WRITE \/ md = GZ_APPEND) ->
  call_contract usegs genv gframe (gzio_callee_pc_u COpen) (cstk COpen) O
    (c_open gops path (gz_oflag md cl ex nb) 438) [] (fp_of gaddr O) (fun _ => O)
    (fun _ _ m sp a0 a1 a2 _ _ _ _ _ =>
       cstr usegs m P path
       /\ (P + zlen path + 1 <= bv_unsigned sp - 112 \/ bv_unsigned sp <= P)
       /\ (P + zlen path + 1 <= RERRNO \/ RERRNO + 4 <= P)
       /\ a0 = wz P /\ a1 = wz (gz_oflag md cl ex nb) /\ a2 = wz 438)
    (fun r _ _ a0' => match r with inl fd => a0' = wz fd /\ 0 <= fd < 2 ^ 31 | inr _ => a0' = wz (-1) end).
Proof.
  intros O P path md cl ex nb Hmd ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 F fc m c s lo Henv ((CB & CF) & SEPF & SEPE & Ha0 & Ha1 & Ha2) Hlo Hsp Hfc.
  subst a0 a1 a2.
  pose proof Henv as (HP & RC & AUX & SPB & B62 & ST & LOSP & LOC & LOG & (errv & ERR) & TP & MI & _).
  destruct (genv_errno c s m O sp tp lo Henv) as [TPv TP164].
  destruct (genv_ssp c s m O sp tp lo Henv) as [GOT (canary & SSP)].
  assert (Hlo112 : lo <= bv_unsigned sp - 112) by lia.
  unfold zlen in SEPF, SEPE. rewrite gz_bytes_nul in CB.
  pose proof (bytes_at_bound _ _ _ _ CB) as CBB. rewrite length_app in CBB. cbn [length] in CBB.
  assert (LEN : length (bytes_of path) = length path) by (unfold bytes_of; apply length_map).
  set (fl := gz_oflag md cl ex nb) in *.
  assert (MSPEC := open_spec ra sp gp tp t0 t1 t2 s0 s1 (wz P) (wz fl) (wz 438) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                     s10 s11 t3 t4 t5 t6 F fc m (bytes_of path) fl errv canary lo
                     (gz_oflag_open_words md cl ex nb Hmd) ST ltac:(rewrite unsigned_lit by lia; exact CB)
                     (no_nul_bytes path CF) ERR GOT SSP MI eq_refl Hlo112
                     ltac:(left; rewrite TPv; unfold RERRNO, GLOBALS_TOP in *; lia)
                     ltac:(rewrite unsigned_lit by lia; rewrite LEN; exact SEPF)
                     ltac:(rewrite unsigned_lit by lia; rewrite LEN, TPv; exact SEPE)
                     ltac:(unfold ssp_guard, GLOBALS_TOP in *; lia)
                     ltac:(rewrite TPv; unfold RERRNO, ssp_guard; lia)
                     ltac:(rewrite TPv; unfold RERRNO, got_ssp; lia) TP164).
  unfold open_tree in MSPEC.
  replace (Z.lor fl 32768) with (Z.lor fl O_LARGEFILE) in MSPEC by reflexivity.
  change (Z_to_bv 64 0x27d94) with (wz (gzio_callee_pc_u COpen)) in MSPEC.
  pose proof (impl_ebind_enode_inv _ _ _ _ _ MSPEC) as MS1. clear MSPEC.
  set (POST := open_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m) in *.
  set (cont := fun v : Z => if (0 <=? v) && cloexec fl
                            then ebind (enode (NFcntl v) (dec_rz zero_ok)) (fun _ : Z => Ret (Ok v))
                            else Ret (Ok v)) in MS1.
  (* the model *)
  unfold c_open. cbn [gsys_open gsys_fcntl gbind gret gzops].
  apply implM_bind with
    (Q1 := fun v st ms1 => gs_p st = gs_p s /\ ghost_keep s st /\ (0 <= v -> 3 <= v <= 4096)
             /\ impl usegs (at_node usegs) (cont v) (epost POST) ms1).
  2:{ intros v st ms1 (Hp' & Hg & Hfd & Hc). unfold cont in Hc.
      change (negb (Z.land fl O_CLOEXEC =? 0)) with (cloexec fl).
      destruct ((0 <=? v) && cloexec fl) eqn:Ecl.
      - apply andb_true_iff in Ecl as [E0 _]. apply Z.leb_le in E0. specialize (Hfd E0).
        pose proof (impl_ebind_enode_inv _ _ _ _ _ Hc) as Hc2.
        apply implM_bind with (Q1 := fun _ st2 ms2 => st2 = st /\ evt usegs (POST v) ms2).
        + unfold g_sys_fcntl. replace ((F_SETFD =? F_SETFD) && fd_rangeb v) with true
            by (unfold fd_rangeb; rewrite Z.eqb_refl; cbn [andb]; symmetry; apply andb_true_iff;
                split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
          apply implM_bind with (Q1 := fun _ st2 ms2 => st2 = st /\ evt usegs (POST v) ms2);
            [| intros _ st2 ms2 [-> HE]; apply implM_ret; apply evt_done; split; [reflexivity| exact HE]].
          apply implM_sys. eapply evt_mono; [exact Hc2|]. intros ms2 [Hat Hk]. split; [exact Hat|].
          intros rsp a Ha. apply evt_done. split; [reflexivity| exact (Hk rsp a Ha)].
        + intros _ st2 ms2 [-> HE]. apply implM_ret. eapply evt_mono; [exact HE|]. intros ms3 Hp3.
          apply (open_gz_post _ O (fun _ => O) _ c s st m lo v ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
                   errv ms3 Henv Hlo112 Hfc eq_refl Hp' Hg Hp3).
          intros RANGE m'. exact (open_res_ok v RANGE).
      - apply implM_bind with (Q1 := fun _ st2 ms2 => st2 = st /\ ms2 = ms1);
          [apply implM_ret; apply evt_done; split; reflexivity|].
        intros _ st2 ms2 [-> ->]. apply implM_ret.
        assert (HE : evt usegs (POST v) ms1) by exact Hc.
        eapply evt_mono; [exact HE|]. intros ms3 Hp3.
        apply (open_gz_post _ O (fun _ => O) _ c s st m lo v ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
                 errv ms3 Henv Hlo112 Hfc eq_refl Hp' Hg Hp3).
        intros RANGE m'. exact (open_res_ok v RANGE). }
  unfold g_sys_open. apply implM_get_bind. cbv beta zeta.
  destruct (open_guard s (bytes_of path) (Z.lor fl O_LARGEFILE)) eqn:G; [apply implM_unr|].
  apply implM_bind with
    (Q1 := fun v st ms1 => st = s
             /\ (v < 0 \/ (v = bv_unsigned (alloc_fd (gs_fds s))
                          /\ open_okb s (bytes_of path) (Z.lor fl O_LARGEFILE) = true
                          /\ fd_lookup (gs_fds s) (alloc_fd (gs_fds s)) = None))
             /\ (0 <= v -> 3 <= v <= 4096)
             /\ impl usegs (at_node usegs) (cont v) (epost POST) ms1).
  - apply implM_sys. eapply evt_mono; [exact MS1|]. intros ms1 [Hat Hk].
    split; [exact Hat|]. intros rsp v Hd. destruct (dec_open_g_Some _ _ _ _ Hd) as [Hd' Hv].
    apply evt_done. split; [reflexivity|]. split; [exact Hv|]. split; [| exact (Hk rsp v Hd')].
    intros H0. destruct (dec_rz_Some _ _ _ Hd') as [(e & _ & -> & He) | (_ & Hok & _)]; [lia|].
    unfold fd_ok in Hok. apply andb_true_iff in Hok as [K1 K2]. apply Z.leb_le in K1. apply Z.leb_le in K2. lia.
  - intros v st ms1 (-> & Hv & Hfd & Hc). destruct (0 <=? v) eqn:E0.
    + apply Z.leb_le in E0. destruct Hv as [Hv | (Ev & OK & Free)]; [lia|].
      apply implM_bind with
        (Q1 := fun _ st2 ms2 => st2 = open_ghost (bytes_of path) (Z.lor fl O_LARGEFILE) v s /\ ms2 = ms1);
        [apply implM_upd; apply evt_done; split; reflexivity|].
      intros [] st2 ms2 [-> ->]. apply implM_ret. apply evt_done.
      split; [reflexivity|]. split; [rewrite Ev; exact (ghost_keep_open _ _ s G OK Free)|].
      split; [exact Hfd| exact Hc].
    + apply implM_ret. apply evt_done. split; [reflexivity|]. split; [apply ghost_keep_refl|].
      split; [exact Hfd| exact Hc].
Qed.

(** The path's places [GzP.GzLibP.str_home] names keep it off open's frame and errno: an allocation the gz layer
    owns lies below lo, read-only bytes lie below the image's writable window (0x2f6a4), and the caller's frame
    lies at or above sp. *)
Lemma find_segment_spec : forall segs addr n seg, find_segment segs addr n = Some seg ->
  In seg segs /\ Z.of_N (seg_base seg) <= addr /\ addr + n <= Z.of_N (seg_base seg) + Z.of_N (seg_size seg).
Proof.
  induction segs as [|s0 segs IH]; intros addr n seg H; cbn [find_segment] in H; [discriminate|].
  destruct ((Z.of_N (seg_base s0) <=? addr) && (addr + n <=? Z.of_N (seg_base s0) + Z.of_N (seg_size s0))) eqn:E.
  - injection H as <-. apply andb_true_iff in E as [E1 E2]. apply Z.leb_le in E1, E2.
    split; [left; reflexivity| split; assumption].
  - destruct (IH addr n seg H) as (Hin & H1 & H2). split; [right; exact Hin| split; assumption].
Qed.

Lemma ro_addr_low : forall a, 0 <= a < 2 ^ 64 -> ro_addr usegs (wa a) = true -> a < 0x30000.
Proof.
  intros a Ha H. unfold ro_addr in H. rewrite wa_unsigned in H by lia.
  destruct (find_segment usegs a 1) as [seg|] eqn:F; [| discriminate H].
  destruct (find_segment_spec _ _ _ _ F) as (Hin & H1 & H2).
  unfold usegs, Tgt_gzio_fuzzer_ubsan.M.loaded_segments, Tgt_gzio_fuzzer_ubsan_loaded_segments in Hin.
  cbn [In] in Hin.
  destruct Hin as [<- | [<- | [<- | [<- | []]]]];
    first [ vm_compute in H; discriminate H
          | cbv [Tgt_gzio_fuzzer_ubsan_segment_000 Tgt_gzio_fuzzer_ubsan_segment_001 seg_base seg_size
                 Z.of_N] in H1, H2; lia ].
Qed.

Lemma open_place_sep : forall c s m O sp tp lo P path,
  genv c s m O sp tp lo -> lo <= bv_unsigned sp - 112 -> bytes_at usegs m P (gz_bytes (path ++ [0])) ->
  ((exists p n, In (p, n) O /\ gaddr p = P /\ zlen path + 1 <= n) \/ ro_bytes usegs P (gz_bytes (path ++ [0]))
   \/ bv_unsigned sp <= P) ->
  (P + zlen path + 1 <= bv_unsigned sp - 112 \/ bv_unsigned sp <= P) /\ (P + zlen path + 1 <= RERRNO \/ RERRNO + 4 <= P).
Proof.
  intros c s m O sp tp lo P path Henv Hlo CB HOME.
  pose proof Henv as E. unfold genv in E.
  repeat match type of E with ?A /\ ?B => let H := fresh "GE" in destruct E as [H E] end.
  pose proof (bytes_at_bound _ _ _ _ CB) as CBB. unfold gz_bytes in CBB. rewrite length_map, length_app in CBB.
  cbn [length] in CBB. unfold zlen.
  destruct HOME as [(p & n & Hpn & Hp & Hn) | [RO | Hab]].
  - destruct (genv_block c s m O sp tp lo (oblock (p, n)) Henv
                ltac:(apply in_or_app; left; apply in_map; exact Hpn)) as (B0 & B1 & B2 & B3).
    cbn [oblock blk_addr blk_size fst snd] in B0, B1, B2, B3. unfold gaddr in Hp. rewrite Hp in B0, B2, B3.
    unfold zlen in Hn. unfold RERRNO, GLOBALS_TOP in *. lia.
  - assert (LAST : nth_error (gz_bytes (path ++ [0])) (length path) = Some (Z_to_bv 8 0))
      by (unfold gz_bytes; rewrite map_app, nth_error_app2 by (rewrite length_map; lia);
          rewrite length_map, Nat.sub_diag; reflexivity).
    destruct (ro_bytes_nth _ _ _ _ _ RO LAST) as [_ HR].
    pose proof (ro_addr_low (P + Z.of_nat (length path)) ltac:(lia) HR) as HL.
    unfold RERRNO, GLOBALS_TOP in *. lia.
  - unfold RERRNO, GLOBALS_TOP in *. lia.
Qed.

(** [br_open] with the place an allocation the gz layer owns. *)
Lemma br_open_owned : forall (O : list (gptr * Z)) (P : Z) (path : list Z) (md : Z) (cl ex nb : bool),
  (md = GZ_READ \/ md = GZ_WRITE \/ md = GZ_APPEND) ->
  call_contract usegs genv gframe (gzio_callee_pc_u COpen) (cstk COpen) O
    (c_open gops path (gz_oflag md cl ex nb) 438) [] (fp_of gaddr O) (fun _ => O)
    (fun _ _ m _ a0 a1 a2 _ _ _ _ _ =>
       cstr usegs m P path /\ (exists p n, In (p, n) O /\ gaddr p = P /\ zlen path + 1 <= n)
       /\ a0 = wz P /\ a1 = wz (gz_oflag md cl ex nb) /\ a2 = wz 438)
    (fun r _ _ a0' => match r with inl fd => a0' = wz fd /\ 0 <= fd < 2 ^ 31 | inr _ => a0' = wz (-1) end).
Proof.
  intros O P path md cl ex nb Hmd ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 F fc m c s lo Henv (CS & HOME & Ha0 & Ha1 & Ha2) Hlo Hsp Hfc.
  destruct (open_place_sep c s m O sp tp lo P path Henv ltac:(lia) (proj1 CS) (or_introl HOME)) as [SEPF SEPE].
  exact (open_core O P path md cl ex nb Hmd ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
           s10 s11 t3 t4 t5 t6 F fc m c s lo Henv (conj CS (conj SEPF (conj SEPE (conj Ha0 (conj Ha1 Ha2)))))
           Hlo Hsp Hfc).
Qed.

(** [GzP.GzOpenP.open_cspec]'s form: the path in any place [GzP.GzLibP.str_home] names.  projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzInst/GzBridgesO's
    [br_open] is this at open_cspec. *)
Lemma br_open_home : forall (O : list (gptr * Z)) (P : Z) (path : list Z) (md : Z) (cl ex nb : bool),
  (md = GZ_READ \/ md = GZ_WRITE \/ md = GZ_APPEND) ->
  call_contract usegs genv gframe (gzio_callee_pc_u COpen) (cstk COpen) O
    (c_open gops path (gz_oflag md cl ex nb) 438) [] (fp_of gaddr O) (fun _ => O)
    (fun _ _ m sp a0 a1 a2 _ _ _ _ _ =>
       cstr usegs m P path /\ str_home gaddr sp O P path /\ a0 = wz P /\ a1 = wz (gz_oflag md cl ex nb) /\ a2 = wz 438)
    (fun r _ _ a0' => match r with inl fd => a0' = wz fd /\ 0 <= fd < 2 ^ 31 | inr _ => a0' = wz (-1) end).
Proof.
  intros O P path md cl ex nb Hmd ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 F fc m c s lo Henv (CS & HOME & Ha0 & Ha1 & Ha2) Hlo Hsp Hfc.
  destruct (open_place_sep c s m O sp tp lo P path Henv ltac:(lia) (proj1 CS) HOME) as [SEPF SEPE].
  exact (open_core O P path md cl ex nb Hmd ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
           s10 s11 t3 t4 t5 t6 F fc m c s lo Henv (conj CS (conj SEPF (conj SEPE (conj Ha0 (conj Ha1 Ha2)))))
           Hlo Hsp Hfc).
Qed.

(* ------------------------------------------------------------------------- *)
(* remove                                                                    *)
(* ------------------------------------------------------------------------- *)

Variable out : list Z -> M GSt unit.
Local Notation hops := (hzops out).

(** One unlinkat of the harness's name on the model's g_unlinkat: the machine's answer [v] and what follows it on
    the machine ([k v]), the ghost after it. *)
Lemma unlinkat_step : forall (rmdir : bool) (fl : Z) (k : Z -> itree node (exc Z)) (Q : Z -> machine_state -> Prop)
    (s : GSt) ms (Qm : Z -> GSt -> machine_state -> Prop),
  (fl =? AT_REMOVEDIR) = rmdir ->
  impl usegs (at_node usegs) (ebind (enode (NUnlinkat (bytes_of GZIO_NAME) rmdir) (dec_rz zero_ok)) k) (epost Q) ms ->
  (forall v st ms1, gs_p st = gs_p s -> ghost_keep s st -> impl usegs (at_node usegs) (k v) (epost Q) ms1 ->
     evt usegs (Qm v st) ms1) ->
  implM usegs (g_unlinkat GZIO_NAME fl) s Qm ms.
Proof.
  intros rmdir fl k Q s ms Qm Hfl H K. unfold g_unlinkat. apply implM_get_bind. cbv beta zeta. rewrite Hfl.
  destruct (unlink_guard s (bytes_of GZIO_NAME) rmdir) eqn:G; [apply implM_unr|].
  apply implM_bind with (Q1 := fun v st ms1 => st = s /\ impl usegs (at_node usegs) (k v) (epost Q) ms1).
  - apply implM_sys. eapply evt_mono; [exact (impl_ebind_enode_inv _ _ _ _ _ H)|]. intros ms1 [Hat Hk].
    split; [exact Hat|]. intros rsp v Hd. apply evt_done. split; [reflexivity| exact (Hk rsp v Hd)].
  - intros v st ms1 (-> & Hc). destruct (v =? 0).
    + apply implM_bind with
        (Q1 := fun _ st2 ms2 => st2 = set_ghost (gs_fds s) (unlink_fs (gs_fs s) (bytes_of GZIO_NAME) rmdir) s
                                /\ ms2 = ms1);
        [apply implM_upd; apply evt_done; split; reflexivity|].
      intros [] st2 ms2 [-> ->]. apply implM_ret.
      apply K; [reflexivity| exact (ghost_keep_unlinkat _ _ s G)| exact Hc].
    + apply implM_ret. exact (K v s ms1 eq_refl (ghost_keep_refl s) Hc).
Qed.

(** [projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzH/HarnessTop.v]'s [REMOVE]: musl's remove of the harness's file, unlinkat then the AT_REMOVEDIR retry on
    -EISDIR. *)
Lemma br_REMOVE : forall (O : list (gptr * Z)) (P : Z),
  call_contract usegs genv gframe remove_entry 32 O (remove_path gops hops GZIO_NAME) [] [] (fun _ => O)
    (fun _ _ m _ a0 _ _ _ _ _ _ _ => a0 = wz P /\ bytes_at usegs m P (gz_bytes (GZIO_NAME ++ [0])))
    (fun _ _ _ _ => True).
Proof.
  ltac2:(KReplay.run1z (kr_t_UBridgesF ()) [] "#&B2p%1p%2p%3p%4p%5p'2p'3g00>JS10g00>jS11g00?JS12g0000S13O2O1S14Q13g00@XS15g00A;S16g00:GS17Q!s%1g00:lS18O1O1S19O1S1:O1S1;O1S1<O1S1=O1S1>O1S1?Q!s%|g00AYQ!tt$<1S1@!tk$!tc&AO1Q1?O2Q15Q16Q1<O1!s8$g00BES1B!s>'!u-$CO1S1DO1pB1!v0$Eg00BgS1Fg00D7S1G!v9%EFS1Hp,4CE__p,4RN__f2f1f3fVfSfQf0O9g00FUS1Ig001HS1JQ1?fLg00G0S1KQ1>fVO2O3g00GVS1Lg00HdS1Mf4fVg00J2g00KAS1N!t>%K^S1Og00;QS1P!s9%M5S1Qg00<VS1RQ13O1O3O3O1S1SO4O2Q1IQ!tC%MQ!t>%WO2O3Q1LQ1Mf5fWQ1SO4g00MSS1Tf!sx$oS1Ug00NLS1V!tp&g009iS1W!vU$S1XO2O2!s~$3g00O6S1YQ!sR%WO2Q1WQ!xg%ZO2Q1Q!uT$OVS1[f9O1g00P_S1\Q1GQ1M!sg%Qmg00SFS1]Q1GO1Q12p,2DSp,2ISg00TP!w%+!s<'p,8strerrorp,9vsnprintfp,7d_init2p,9d_deflate!s<$resetp,8d_paramsp,5d_endp,7i!sY+i_in!sY'i!sY'5i_endO>S1^g00U_S1_p,3outO1Q1OO7S1`f7g00VnS1a!uJ$GQ12Q1FQ!y23O2S1bg00XBS1cQ13fZfYfXfWfSfRfIfHfGfFfEfDfCfBfAf@f8f7f9f6Q1RQ11Q13Q13O2S1dO1S1eQ1eQ13f]pB0000!sD$GQ1E!{9%YSS1f!s@%!s+5S1gOOg00YoS1hg00[:S1i!t[+VfUfT!ta$QfPfOfNfMfLfKfJ!tq8?f>f=f<OOf;!yw%g00\ES1jO2S1kf:g00]`S1lQ1?O1S1mf9g00^BS1nQ1MO1O7O7!|s%!s+/f0!zs&O!zs&Y!zs-8fZ!zs$Q1Tf6Q1U!z8&YO2Q!zW/Q!zR+!zE$!zJ'Q1[f<!zE$8QS1oQ1?!t1&^O2!s3$!zX,Q1`f;Q!xB3bQ!x&%^f]f\f[!vO$!v?7<f;f=f:Q!wo+a!wo'gOOQ1hQ1i!sj+!wA,0!wAMOOf?Q1kf>Q1mf=Q!vo-i202a0pB0120f8!zE4f;f:f<f_f\fZf9O9Q1Ig00_WS1p!sO1g00a0S1qf;O1Q1Ng00b>S1rg00cUS1sf`!vf$dgS1tf<O1O3f=O5!st%f7S1uf=O1!s5%gIS1v!tT2=g00hcS1w!sb$4Q1IQ1T!wy&]O2S1xQ!sB&2!sk%j2S1y!s:&g00jNS1zQ1W!#83-{!s6'@!s%-!sB$O1S1|!s/'}O2S1~!s~+kS20g00l6S21!wz%x!t^'!s3%!#6E$Tg00mCS22!u?&O1f:!sA-nZS23!s8&g00olS24!#:5&10FS25Q21f>g011US26!u`&\O2g0122!#<9&@!s/'AO1S27!u$%O1S28O1S29O2Q1Pg012PS2:g013^f0O1Q1RQ2:O1O3S2;O4i214errv!xp$1!#8S-[!}Z'14lO2S2<O3!t|$16AS2=Q21f=!u6&17NS2>!xh%TQ1xQ1zQ!v}&!vw+A!th%?!tq$2S2@O2!s$;!|f3<!|f<_!{|&XfW!{f8=f<f>f;!|f,b!|f5_!|h3!~B&`O2!#53LOOf@Q1kf?Q1mf>!|n/f0Q!|93Q1q!{T%NQ1rQ1sfbO1Q1tf>!{}$?!{}$Q1uf@!{x$Q!{s4@Q1wf?!{n4`O2S2A!sB'!x7%y!s5&Q!{$&Q20Q21f@f=Q2A!zv+!s3$!z[&Q!zq/=!s<,3!s3'!zg'Q!zb%AQ!z]+_O2Q!z4$2;O4!yf5^Q!yY&Q!yT%@!sv&>f>!yO%2AQ!y,A!v4$A!v4:!up$@!v44aO2S2B!sB'!v4-@!v44Af>Q2B!v4+!s3$!v47>!v4/>!v48BQ26!uF$!v,=_!v,2A!v,+?!v,&B!v,>!|23@!|2<cfbfaf`!{H$!{07Af@fBf?!|2,f!|25!sj'!|:+!|2&dO2!#>GLOOfDQ1kfCQ1mfB!|23ufC!xG:DQ1wfC!xG4dO2S2C!sB'!xG-C!xG4DfAQ2C!xG+!s3$!xG7!{k-3!wV+!xG1E!{U,c!{UAb!xN2D!xN+B!xN&C!xN@!v$6EQ1wfD!v$4eO2S2D!sB'!v$-D!v$4EfBQ2D!v$+!s3$!v$7!{_-3!s3'!v$2F!{I$C!uy?c!uy2E!uy+C!uy&D!uy<!{G3D!{G<gfffefd!z]$!zE7EfDfFfC!{G,j!{G5!sj'!{O+!{G&hO2!#BU3!{O<OOfHQ1kfGQ1mfF!{G3!x;3GQ1wfF!x;4hO2S2!xW$G!x;1G!x;4HfEQ2E!x;+!s3$!x;7!s<-3!wJ+!x;1I!{=,g!{=Af!xB2H!xB+F!xB&E!xB>!u_-iO2S2FQ1wfH!u_1H!u_4IfFQ2F!u_+!s3$!u_7!s<-3!s3'!u_2J!zt$E!uX?g!uX2I!uX+G!uX&F!uX:!zr3H!zr<kfjfifh!z0$!yp7IfHfJfG!zr,n!zr5!sj'!zz+!zr&lO2!#7S0!zz?OOfLQ1kfKQ1mfJ!zr3!wr'kO2S2!zo$J!wr1K!wr4LfI!s[&lO2S2H!w|+IQ2H!w|8I!w|/I!w|8M!w|$G!w|?j!w|2L!w|+J!w|&H!w|<!uD'L!uD4MfJ!uD&mO2S2I!uD+JQ2I!uD8J!uD/J!uD8N!uD$H!uD?k!uD2M!uD+K!uD&I!uD8!z@3L!z@<ofnfmfl!yV$!y>7MfLfNfK!z@,r!z@5!sj'!zH+!z@&pO2!#6L0!zH?OOfPQ1kfOQ1mfN!z@3!w^$N!w^4PfM!w^&pO2S2J!w^+MQ2J!w^8M!w^/M!w^8Q!#5[+o!#5[@n!we2P!we+N!we&J!we:!u7'QfN!t9&qO2S2K!u7+NQ2K!u78N!u7/N!u78R!yo$J!u0?o!u02Q!u0+O!u0&K!u06!ym3P!ym<sfrfqfp!y'$!xk7QfPfRfO!ym,v!ym5!sj'!yu+!ym&tO2!#5G0!yu?OOfTQ1kfSQ1mfR!ym2!wJ%SfP!wJ&sO2S2L!wJ+Q!s=&tO2S2M!wT8Q!wT/Q!wT8U!wT$L!wT?r!wT2T!wT+R!wT&M!wT8!tt$R!tt&uO2S2N!tt8R!tt/R!tt8V!tt$M!tt?s!tt2U!tt+S!tt&N!tt4!yH3T!yH<wfvfuft!x^$!xF7UfTfVfS!yH,z!yH5!sj'!yP+!yH&xO2!#4O0!yP?OOfXQ1kfWQ1mfV!#;Q3f!#;S&wO2S2O!w68U!w6/U!w68Y!w6$O!w6?v!w62X!w6+V!w6%!tV%xO2S2P!w@6!te4V!te/V!te8Z!te$P!te?w!te2Y!te+W!te/yO2!tb2!xz3X!xz<{fzfyfx!x8$!wx7YfXfZfW!xz,~!xz5!sj'!y&+!xz&|O2!#3\0!y&?OOf\Q1kf[Q1mfZ!#AM4!v|/X!v|/Y!v|8]!#9P+{!#9P@z!w'2\!w'+Z!w'/|O2S2Q!w-4!tT'Z!tT8^!xR$Q!tM?{!tM2]!tM+[!tM/}!xR2!xP3\!xP;p+01@f~f}f|!wi$!wQ7]f\f^f[!xS+p+01C!xV4!sp/!xa+!xY%p+01AO2!~p1!xd?OOf`Q1kf_Q1mf^!x\63!wN+!vp1a!xF+!t]$!xIA~!vz2`!vz+^!vz-!u3&S2R!w$2!tK4b!x=$R!tA>!tc$!tD2a!tD+_!tD2B!xC0!xA3`!xA?D!wj%+01B!u6$!wZ$!w?7af`fbf_!xJ0G!xJ8!sy3!x^0!xV,EO2!~L1!x^?OOfdQ1kfcQ1mfb!#>R2!v|1d!xI0C!xI8!sY2e!sY0D!sY5!w_0D!w_2e!w_+c!w_2FO2S2S!wb>d!wb?H!w&%+01F!vO$!vl-!vQ7efdfffc!wh0K!wh8!t#7!w|8!wt,IO2!}g1!w|?OOfhQ1kfgQ1mffQ!#xS3f0!wA,g!{r$S!w7,!w10G!w12h!w1+f!w12I!{j2!sk-H!sk2i!sk+g!sk2J!sk-!wq3h!wq?L!w3%+01J!t[$!vu,!vN8ifhfjfg!wq0O!wq8!t#7!x,8!wq,MO2p!}39!x&?OOflQ1kfkQ1mfj!#6H2!vi'J!vi2l!vi+j!vi2M!vi0!sV'm!sV+k!sV2N!sV+!w?3l!w??Pp!vY$+01N!tD$p!vC+!uk8mflfnfk!w?0S!w?8!t#7!wS8!w?,Q!w?%!|bB!wS?OOfpQ1kfoQ1mfn!#5=2!v`$o!v`+n!v`2QO2S2T!vc&g018^!#c>1pfofqp+01Up+01Rp+01P!xi$:!|='3!#5^/PO2S2U!}P$g01:5S2VO3!tA$WQ!#zG$WQ2U!|}/!sf$2T!~'&!sT&2WQ2T!xE5q!xE?!tp$Tp!wd$!tz'!wN,!vvCrfqfsfp!xT0X!xT8!t67Qp!xm6!xT,V!xT%!}JGp!xmHOOfuQ1kftQ1mfs!}06!w\1S!#:<'!v~,!sC+T!xj&;LS2XQ10Q1DO1S2YQ1SQ2Y!$0%%wp+01Zf0O4i221lpB0122fmQ1NQ1Dg01;hS2ZQ1OO1Q1PQ!#3a%CQ!yw%[Q1R!s|$O3S2\O3S2]g01=<!sV$O6!t1&vp+01YQ2]O4g01>U!tE,Q2]f0!#{o%TQ!w3%ZO2!u?$6!s3$g01?iS2^g01@IS2_Q1DQ2]O2S2`!#cI$!$$1'=O1S2aO2S2b!zD$2Xg01@iS2cQ2`Q2c!t30\O2S2d!t6,\Q2^f0!sx$!se%i231n!v'$3f0g01AHS2eQ!tN&!v-%O2S2f!s9'\O2O2S2gg01A!sK/Q2\O3O6!tK0[!uX/[Q2^Q2g!tI-g01B>Q1Og01CWS2h!|1$3!sh$yQ1Qf0O2Q1yf0!$-v&7!ur$!$&v$i!u2%41c!u2$4S2j!$'F0!$,H'!$/d$2kO1S2l!$,I+m!xT$3!$/z,7Q!$/k&O1S2n!sF-!su-!sn%o!sN,p!sN1!s%$!sF/q!t60!$+~$S2r!tL17Q2lO1S2s!sD%t!sD&!s/K!$@j&S2uO3S2vO3S2wO3S2xO3S2yO3S2zO3S2{O3S2|O3S2}O3g01D8S2~Q1IQ!y83Q2eQ2fg01D_S30g01E>S3!$//$32O1S33O2S34!x6$S35!#7C%!sk16!sn$fO1S36!u^$8!sf%7!xn+S38g01E]S39Q2dQ35!si213f0i251x!xQ$5Q37O1S3:O2S3;!si$g01FFS3<Q2dQ2dg00=PS3=p-0Q2dO2Q1J!s1%Q2dO3e!uh$FlS3>!y~'T!t0$!t'&!s4$Q13g01GQQ1Tf1f0O2O1i261y!sJ$6!sP%S3?Q34Q3;g01GoS3@!su'!s%-26!t%0!s18!sJ$Q13Q3=!tE%HU!tP+I8Q26!tP&4O2i271m!s]$7!}`%S3A!vA$!vF%!sg$!~K&Q33Q3:g01I\!~i$!t`+^Q2^!tX;c!si%!~y+!w6'2Q37Q3@Q2c!s%&!su'g01JA!sz&2^Q26g01JaQ2fQ36!sr&36O2Q30Q31O1!xm'!sA&!x{+OBO<S3BOBQ2bQ2b!tT'!yk$C!#8S&bQ2bO3eS3DO<O6f0O4S3EQ!yQ$KD!yw&F!#3z$!tC$S3Gg01KiS3H!#8p+\O2S3IQ1ZO2S3J!sT'I!#4N$1Q!s?&K!s4'Y!s`,^O!$AW$O2!$Bc-S3Lg01LZS3MQ1{Q1}O2S3N!#4f$Q1{O2S3O!ss'}O2!s?'~!sl'S3P!s/'Q!sN'!s\$RQ1fg01MBS3S!t$%f1O3!#=\$i282Ha!wc$8S3TQ!sS$!sd'~!to-!sF$UQ!tj%2aO2S3VQ!t_+2a!t_+2b!t_,W!s/'X!t#&!tO%2a!tO,!tI'Y!tI0!sk,!tI'Zf1Q3=g01Mfg01NL!uU'O2S3[Q3OeS3\O1S3]Q3Wf4Q!s3%^Q3PQ1Rg01NmS3_O1Q10Q3_O1g01OYS3`Q13!s3$P7S3a!s3+US3bg01Q9S3c!s;'QdS3dg01RCS3eQ3eg01RcS3fg01SCS3gQ!sQ&Q3dQ!sG$Q!sB%gS3h!{D%TRS3i!zj$QO2S3jg01U5S3kQ!s<%2mO2S3lO4g01U\S3mO7Q!s}9Q!sx$Q3lQ!sc,iO2S3nO4Q3mO7O7g01V<!sb,fO2S3og01V^S3pf0f2!vj$00NS3qg008oS3rO2S3sQ1JQ3qg01WPf0f2O2Q3rO!uo$X<!u2%f1O3S3tO4S3ui294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;!#<u'!uc$Q1yQ2m!u1$O2f0i2<7__arith!sT$<i2=8__sat168!s8$=i2>!s8'6!s8$>i2?!s8'5!s8$?!s>'@!s>'7!s8$@!sh'A!s>'9!s8$Ai2B4cstr!s4$Bi2C3SB0!s3$CQ!#>}$2jQ2nQ2}Q3EQ38Q3FQ3GQ3JQ3LQ3NQ3QQ3TQ3UQ3VQ3XQ3YQ3ZQ!zD$Q!z='Q!z8/Q!z3&Q!z-&Q3b!xR9!xi@j!xi-nO2S3v!xi&!s^Bv!s^$!y>,Q3oQ3u!x,%!wy%!wp4n!wp&n!wp+!we%!vo%!w5%!wA/!w5/!w%%!vy%!vr4pQ2|!vr~!vr`pO2S3w!vrIw!vrUp!vr&p!vrsqQ2{!vr~!vr`qO2S3x!vrIx!vrUq!vr&q!vrsrQ2z!vr~!vr`rO2S3y!vrIy!vrUr!vr&r!vrstQ2y!vr~!vr`tO2S3z!vrIz!vrUt!vr&t!vrhS3{!vu1xQ!s83w!s84v!s84u!s83!#Of%Q3{g01X[!s?%O2O6!s$7g01Y<!sb&1OO3eO2g01Y]g005RQ1DQ2[!#UN'!#B+$Z6!#K2'[p+01Zp+01Yp+01Xp+01Wp+01Vp!#\E'!#[z+]O2S3|p!#\P?p!#flNp!#\H?!u,'fCfwfVQ1o!#M+%]Q1!$dM&{f0Q2]O4i2D1zpB012Df3!#Ib$Q3|!v$$[!tp$]Q!#Rw$!#Wq'!uB$}!#QT+]Q!#Rb$~!#Ku$40!#Rb$!sI2!#RJ,41Q39Q3}Q40!sL3:O2S4!sO%Q3<Q3}!s%$=p-0Q3}!#Q~'!s=$O3eO3Q!#Qy<3?Q3~Q42Q!#QM^!#Pk$]!tl&!#Pk&]!#Pk&Q!#Np-!#NS$1O4S43Q41!#3$&!#N9,]O2S44!#Mx$4!#Sn$QQ44O2Q!#N-7_!#N-846!#3wH!ua%PQ3_g01\eS47g01]QS48!#IO$^:S49Q13Q30!s%'!#ZG$4:O1O2Q!sN$Q!sI,1!s<%!s6%1O2O3S4;O!sp$cS4<O2!#5:&O3!#Kv,_OS4=!so$!s+-!#5S%f2g01_mQ13f!y-$>O4f2!sC'O4f!#5|'O4Q!#LV+`KS4?!#6'Vg01`oS4@g01aVS4A!xv$lO2S4B!#65&1lQ3eO1Q!t/;!#7KX4@Q!t<%18O2S4C!t<&S4D!sa@g01b9S4E!vV$CQ!s/&B!#8?%!#V9+3O3Q!uL$b\!t?$!sE%{O2Q1>O3S4F!#86+!uV'!u?:!t_BQ4CQ3kQ!sw-O8O8!#93:i2E4__x1!|\$Ei2F4__x!#YG$FQ!}k,Qf1O2S4GQ1IQ4G!~l%f1Q26f2!uZ-!#3C&!#48'f!s3$yf!s?'!$r|112E!s+$Ff0Q36p+01gf8f9O4!#:T^O2O6f0fBf:fpg00=6S4H!u#%!#kg/Y!#kg%S4I!u8$9O1S4JO2!$t3'p!#g7$S4KQ1XO2S4LO2Q1TQ4KQ4IO2!#7V$Q2V!vA&26f0Q!sg'3I!$tm%!#7Z$Q!#3r-45Q!~{UQ47!~I04:O2Q4;O3Q!~29!~#04>!}gCQ!}bX!{H+7!s%F!#h7$s!#h7&!s$9S4MO2!}@-!wf$N!~VK!{{@N!}4%c?!|1'!u4%!xH$OO3S4P!t53!svAE!uy7!#l91@!u|7;!uyCQO2!t#&4JO2O3!v-$!tl'!~&?!}z%!}r34Mf1!zx$f2Q1Uf1!$|G'!{y$4Q!zs'f!$|a&!}[=p+01B!|+,eO2fTfz!}ea!}Q'V!tV%4LO2eQ4If5O6O3f4O]g01cbS4Rg01dnS4SQ1Mg01f<S4TQ1MO1g01gKS4U!wp$g01h\!#D>'1g01j6S4V!#7N$kCS4WQ!#D4$!#DM6!#y]+!#CcPf|f{fCfwfzOFO2!#zU+!#EYL!#EL~!#EL'OOf|!#Fk$!}k1!#t14!zp1!$zW+!s$:2f{Q1mfz!#{[-Q!w0+]p!v%5!ur,!uLQf}f|fDfxf{OF!xB%l[S4Xp-!zm&i2G1v!zl$Gg01mb!$$Y,3g01o5S4YQ1OQ1QO2!}v$qQ1]!sK$3O2S4Zg020IS4[f0g020fS4\g021CS4]O1O2S4^Q!sf$g022YS4_O2S4`g0243S4a!sm%f0O3n010!s#$2!#i|$H1r!}K$Hfz!tY$GQ4XQ1IQ1Jg025@S4bQ1qf1O1Q1qf}O1O3S4cQ1Ig026PS4df}!}x$4RQ!{d$Q!{_&Q!{Z&Q3qg027dQ4S!s9'O2S4eQ4[f2Q!u9$93S4fO1O2g029h!sm$3g02;5!#{T'3rO2S4gg02<CS4hg02=US4iO1O4S4jg02>hS4k!t1-g02@7S4l!#DF%!ul3Q!}'$f3O2f0O7!#Jp$mi2I3ms!#?R$Ii2J2st!s2$J!s+$GS4n!$,D>^p!yd5!|X,!|2Qf{fzf|fy!$,S/!%1K-S4o!~#,!tH7!~18!#PZ+_!$,V$!$-3Fp!~;cOOf~Q1kf}Q1mf|!}<,S4pg02AHS4qg00=jQ1Q!{[&!y3%0Q4\Q!y-%Q4jQ!xM0Q!xH%0!#J`$r!xK1!wu%f0fzQ4pQ4nQ3=!s|$[Q1QQ4_O2O2f1!{Q,4cQ4df~!#J]$s!{-?!tg&4!tgE4!tg%t!z485O2f2O7g02C1!t7$!|}&Q!|x%5!|x$!vc$!#Aj$IQ4d!s5$f5O2S4u!tqF6!tqE6!{|5S4v!tq&7O2S4w!|&'!{x%f3g02D@S4x!tz,4!tz+A!~w%y!t},Af4O2S4z!t}F5!t}E5!}{<6O2f3O7S4{O2f2Q4xQ4zQ4{f1f0O4O4O4i2K2H!$-W$Ki2L2Hg!s2$Li2M2Hp!s2$M!uY%!~M/O:!y9-m!wh02!#5b$~!we+!yLG3!uZE3!uZ<4O2f1O7O!$:_03qQ4Z!zP,]!t&%`Q!#8<'4!su3f3!#4q>cp+01bp+01ap+01`p!#3Y/!#3%T!~^%p!zy$~!#4z/!%+S-f2O7f0Q!yQ&!{D>4vQ4wf4!u}%!y|'Cf6!#9s@!wE&7!wEE7!wE<8O2f5O7!wC98!wC:8!wC47!wC?g!v6%+01ep+01!uS$!wH$_p!#Bm0p!#7ZH!#77+Fp+01C!wF0!%$R-f6!wF%!t@$Ef8!vmH:!vmE:!vm<;O2f8O7Q4[f;!sn-3q!t-$!tJ@f0!t=;=!t=<>O2S4|f;!x/7f1!wz0>!wz4=!wz?mp+01lp+01k!vt%!x10!#H/Kp!x@'!|N,!|]$I!wz/20!#>>/}f<O7pB112Kf0!|B>j!u{&=O2S4~f:O7g02D[S50!#9q+!s[$Q4gf0O3S51g02EjS5!xu>1BQ13!xx$hQ4if0O2Q4rQ!#B_2G6!s0$O3S53i2N1an10112500021012N00S54!tn&@O2S55g02HGS5!$6k%S57O7i2O3rsp!ua$O!#:&&!u/&51Q!tu>g02ISS58!yB0!s-&54!s91!yq%53Q4r!tt%H!xp%!tv$!#GE$S59O5S5:Q55Q5!$VE$!t`-f;f0Q4X!tgHQ!ul+AO2S5;!su70O1!wa01O3!syC5;Q56f2f0O2!su'!si02!siC:!td&BO2Q56f3!sp/O2f0!sq,3!t\E!sq%DO2S5<Q56f5!tf04x!ss,5!tfKEO2S5=Q56f6!y5%>!sv'f1Q52!yK$1!vAA=Q5>O7!zv&1O2!{1%!{9,!{XCf0Q4rQ53!{15!tr&H!vZ%9f3O2O7!t[>!zU8!t5+1!t5<59O5!t:&IO2S5?Q56f:f4O2S5@O7i2P2Hk!v4$Pf0!uJ@4rQ5?Q5@O7!#nm%P!s+$D!vdB3!tL&G!u`%8f2O2!si,i2Q1o!u,%Q01!u,%D00f1O1pB212Q!s+$!t8%O!$c`%Pi2R3Ha!#N+$R!~Z%n!}3$0!}8%!#78%i2S1H!sK$Si2T3ms!|;%TO6!~b?J_!sA$3!v&$j!s+$ri2U2v'!sd$US5AO5Q!#8o$S5BeQ5BQ4qQ3rQ4_Q5Af?f=f<Q4}!#Je+4_!#Je&0!#S8,!#DL&!#S0%@O1O3Q4dfAf2!#<A>4tQ5<!#A:$g02KlS5CQ1MfEf5O1!|v%0Q1MfFf6O1!#:&=24p+02!s0$2p+021p!#:>/!#Ca6_p!#PK>!#?D+Sp+01P!#:&/7!#:&'f6f5OQf4f0Q4XfGf7f0O2g02M6S5D!$[B0Q13f8p+028!sr09!sr+p!#;S'f7p!$[i'Q1X!s]%6p+025!ub01op+01np!#Al/!ubK!#<u$f]f!vJ$!ua$K!#zG127O2S5E!#yV'27!#zG$5F!#zG$5G!#Eb$!sI2!s\$H!sI&!}\$JQ39Q5EQ5G!s+$IQ3<!s/$E!#z8%5EO2!#z%B5FQ5H!#z%d27!tt&!#z%%27!#z%%7!#z%/CO<O6fKO4Q5J!#y~4!v7%K!%c3%TQ1QQ5K!#y{929O!#y{6!#m{:f1Q3[O1!$Ec%!s0$!$-yE!#v=EO!$-W'oQ!$CQ&sQ3t!#gH%!$-41!u<%X!$,|PS5L!#gj4p+01I!w5$0Q1dO1S5MQ1eO2S5N!s<$!{4$8O2Q4HQ1JQ!sD$Q1eO3S5O!s7+g02NOS5PQ12g02O[S5!z^$8O3O3Q5NO3Q1o!#4/%FO1!s0$JQ4bf0!#TN%TO1O3i2V1!#RO$VfAQ1qf7O1f5O6g02Pjp!}/$Ff7f=f4O5f0Q1Eg02RDi2W2m!#6'$WS5RO_i2X2H3!s7$Xi2Y3ms!s3%YO6i2Z2HE!un$Zi2[3Hc!#7J$[i2\3Hg!s3%\i2]3Hp!s3%]!#7j$i2^3st!s9%^!#7?$O:i2_3Hc'!su$_!s;$K!#6G=!#J35<!#n`$!#Fv&R`!#Iu'f=!%`g<p!#IL4ip!#3i/!#ILORp!#Rt/Kp!$kx$!#NM,o!#NM-;f0Q!#8R$>f=O1f;!#8R'?!%]A$!#KV~!#KVW!tw$Qf<!#8R$@f?f0O2Q!#8M6@p+021!sm02!#8M/!#VJ$f?p!#R&&KQ1X!s]$!#89,!u],hp!#S@&!#d3Kp!u]'!#S;$fV!#8M$!u\$D!#8M20O2S5S!#8&+0!#8M%T!#8&%!%6c%!sI27O2S5V!sI&WO2S5XQ39Q5SQ5U!s+$WQ3<!s/$S!#8M&S!#8METQ5V!#8Me0!tt&!#8M&0!#8M=DO4Q5X!#8M5!v7$Y!#8M/Y!#8M:2!#8M8!#6%:BQ!#5n-1!#5n$!#5`,Q5PQ12Q!#5V$1!#5V'f:f6f0Q5RO!#30$X!#4A&!#4;$O8!#3F$i2`1bn0112`01020101!#Er'`!sI%!s+$L!#E]<!sF$S!s+$M!sLH!#b60<!#W+-g02T2Q!&#46Q1^!xL%g02U>S5Z!sL,!%}k-Q1QO4Q!#\~+^Q!sP<4_O4g02VV!t>>f0O7!#jl5HO9fzQ4oQ4pO7e!$vD2!s@,i2a4POST!vm$ai2b5MSPEC!s5$bi2c5NONU!xf%ci2d2S!xf%d!s+%i2e3SR!sT%ei2f5TP16!#JA$fi2g3TP!%s-$g!w<?212Ni2h2_!#JH$hi2i2M!wH%i!wtCi2j2T!#Kb$j!sREk3ERR!s3$k!s+$1!sY+1!sY,!#N|$!sY%!sF'11!sy;l3LOG!s3$l!ss7!sS1m3LOC!s3$m!sSEn4LOS!uQ%n!sTEo2ST!s2$o!sREp3B6!#=N$p!sSEq3SPB!s3$q!sSEr3AU!}}%r!sSEs2R!v'%s!sREt2H!v%%t!sR?212SfTf4O6i2u3Hf!#mY$ui2v3Hs!#A}$vi2w3Hlo!s3$w!s+$ei2x3H!&$b%x!y\Ey4Hen!{>%yi2z2!ss&zi2{1s!s1${!s+$!{n%7i2|2!tX&|i2}1F!s1$}i2~2t!$oy$~i302t5pB0130i312t!sa$31i322t3!s2$2i333s11!s3$3i343s1!t`$34i352s9!s2$5i362s8!s2$6i372s7!s2$7i382s!t<$38i392s!t<%9i3:2s!t<%:i3;2!#DF$3;i3<2!#T[$3<i3=2a!sn%=i3>2a!sn%>i3?2a!sn%?i3@2a!sn%@i3A2a!sn%Ai3B2a!sn%Bi3C2a!u7%!xf%0i3D2!#}U$3Di3E2s!uH%Ei3F2!#E0$3Fi3G2t!sJ%Gi3H2t!sJ%Hi3I2t!xB$3Ii3J2g!s2%Ji3K2!xZ%3Ki3L2ra!s2$Lg02W!#Bf8Q1jQ1Xf1Q1`!#@v'f!#@s'F!sW$E!%=O%!s%9!%C8&7!%JY%<!&2p,9f<Q!&;5$!$lr'!s+G12!s2/7!sD/Q1gO@ei3M1!{y$3Mi3N1O!s1$No").
Qed.

(* ------------------------------------------------------------------------- *)
(* read at end of file                                                       *)
(* ------------------------------------------------------------------------- *)

Lemma read_ghost_p : forall fd s, gs_p (read_ghost fd s) = gs_p s.
Proof. intros fd s. unfold read_ghost. destruct (fd_lookup _ _) as [[]|]; reflexivity. Qed.

(** [GzR.GzReadCalls.read_eof_spec]: read on the empty file returns 0 and writes nothing the gz layer owns
    ([read_eof_m] (projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzInst/GzReadEofM.v)); a call the model does not take (fd below 3, n = 0, a fd not on an empty file) is
    munr.  The read wrapper's frame is 16 bytes. *)
Lemma br_read_eof : forall rs, 16 <= rs -> read_eof_spec usegs gops rs gaddr genv gframe rd_eof.
Proof.
  intros rs Hrs O fd Bf n Hfd Hn ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 t3 t4 t5 t6 F fc m c s lo Henv (Hrd & WR & Ha0 & Ha1 & Ha2) Hlo Hsp Hfc. subst a0 a1 a2.
  pose proof Henv as (HP & RC & AUX & SPB & B62 & ST & LOSP & LOC & LOG & (errv & ERR) & TP & MI & _).
  destruct (genv_errno c s m O sp tp lo Henv) as [TPv TP164].
  assert (Hlo16 : lo <= bv_unsigned sp - 16) by lia.
  assert (SEP : errno_addr tp + 4 <= bv_unsigned sp - 16) by (rewrite TPv; unfold RERRNO, GLOBALS_TOP in *; lia).
  pose proof WR as (WR0 & WR1 & _).
  cbn [gsys_read gzops]. unfold g_sys_read. apply implM_get_bind. cbv beta zeta.
  destruct (fd_rangeb fd && (0 <? n) && (n <=? 0x7ffff000) && rd_emptyb s fd) eqn:G; [| apply implM_unr].
  apply andb_true_iff in G as [G Gr]. apply andb_true_iff in G as [G Gn2]. apply andb_true_iff in G as [Gfd Gn1].
  assert (FD : 3 <= fd < 2 ^ 32) by (unfold fd_rangeb in Gfd; apply andb_true_iff in Gfd as [R1 R2];
                                      apply Z.leb_le in R1; apply Z.ltb_lt in R2; lia).
  apply Z.ltb_lt in Gn1. apply Z.leb_le in Gn2.
  apply (implM_pick_z _ _ _ _ _ Bf).
  assert (MSPEC := read_eof_m ra sp gp tp t0 t1 t2 s0 s1 (wz fd) (wz Bf) (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                     s9 s10 s11 t3 t4 t5 t6 F fc m fd n errv lo ST
                     ltac:(rewrite unsigned_lit by lia; exact WR) ERR MI eq_refl eq_refl FD ltac:(lia) Hlo16
                     (or_introl SEP) TP164).
  rewrite unsigned_lit in MSPEC by lia. unfold GZC_READ.
  apply implM_bind with
    (Q1 := fun _ st ms1 => st = s /\ sys1_post 16 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m 0 ms1).
  - apply implM_sys. eapply evt_mono; [exact (impl_enode_inv _ _ _ _ MSPEC)|]. intros ms1 [Hat Hk].
    split; [exact Hat|]. intros rsp u Hd.
    eapply evt_mono; [exact (Hk rsp u Hd)|]. intros ms' Hp. split; [reflexivity| exact Hp].
  - intros _ st ms1 (-> & POST).
    apply implM_bind with (Q1 := fun _ st2 ms2 => st2 = read_ghost fd s /\ ms2 = ms1);
      [apply implM_upd; apply evt_done; split; reflexivity|].
    intros [] st2 ms2 [-> ->]. apply implM_ret. apply evt_done.
    apply (sys1_gz_post (0, []) O [] (fp_of gaddr O) (fun _ => O) _ c s (read_ghost fd s) m lo 16 0 ra sp gp tp
             s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv ms1 Henv Hlo16 ltac:(lia) Hfc eq_refl eq_refl
             (or_intror eq_refl) (read_ghost_p fd s) (ghost_keep_read fd s Gr) POST).
    intros m'. split; [reflexivity|]. split; [reflexivity|].
    exact (proj1 (ghost_keep_read fd s Gr) fd Hrd).
Qed.

(* ------------------------------------------------------------------------- *)
(* write                                                                     *)
(* ------------------------------------------------------------------------- *)

Hypothesis CSTK_WRITE : 16 <= cstk CWrite.

Lemma write_ghost_p : forall fd bs s, gs_p (write_ghost fd bs s) = gs_p s.
Proof.
  intros fd bs s. unfold write_ghost.
  repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; reflexivity.
Qed.

(** [Gz.GzCallees.write_ok_spec] (commit B's B6: the buffer owned or at or above sp, which keeps musl's 16-byte
    write frame off the bytes it hands the kernel): all [zlen bs] bytes, lps's answer on a proper write fd with
    room; a call the model does not take (fd below 3, 0 bytes, no room) is munr. *)
Lemma br_write_ok : write_ok_spec usegs gops gzio_callee_pc_u cstk gaddr genv gframe wr_ok.
Proof.
  intros O fd B bs Hfd Hn ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m c s lo Henv (_ & SRC & Ha0 & Ha1 & Ha2 & PLACE) Hlo Hsp Hfc. subst a0 a1 a2. rewrite gzw_wz.
  pose proof Henv as E. unfold genv in E.
  repeat match type of E with ?A /\ ?B => let H := fresh "GE" in destruct E as [H E] end.
  destruct (genv_parts c s m O sp tp lo Henv) as (MI & LOSP & ST & errv & ERR).
  destruct (genv_errno c s m O sp tp lo Henv) as [TPv TP164].
  assert (Hlo16 : lo <= bv_unsigned sp - 16) by lia.
  assert (SEP : errno_addr tp + 4 <= bv_unsigned sp - 16) by (rewrite TPv; unfold RERRNO, GLOBALS_TOP in *; lia).
  change (gz_bytes bs) with (bytes_of bs) in SRC.
  pose proof (bytes_at_bound _ _ _ _ SRC) as SB.
  assert (LEN : length (bytes_of bs) = length bs) by (unfold bytes_of; apply length_map).
  assert (SEP2 : B + zlen bs <= bv_unsigned sp - 16 \/ bv_unsigned sp <= B).
  { destruct PLACE as [(p & k & Hpk & Hp1 & Hp2) | Hab]; [left| right; exact Hab].
    destruct (genv_block c s m O sp tp lo (oblock (p, k)) Henv
                ltac:(apply in_or_app; left; apply in_map; exact Hpk)) as (B0 & B1 & B2 & B3).
    cbn [oblock blk_addr blk_size fst snd] in B0, B1, B2, B3. unfold gaddr in Hp1, Hp2. lia. }
  change (gzio_callee_pc_u CWrite) with 0x2fbc8.
  unfold c_write. cbn [gsys_write gbind gret gzops].
  apply implM_bind with
    (Q1 := fun v st ms1 => v = zlen bs /\ 1 <= zlen bs /\ gs_p st = gs_p s /\ ghost_keep s st
             /\ sys1_post 16 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m (zlen bs) ms1).
  2:{ intros v st ms1 (-> & N1 & Hp & Hg & POST). apply implM_ret. apply evt_done.
      replace (sys_failed (zlen bs)) with false
        by (unfold sys_failed; symmetry; apply andb_false_iff; right; apply Z.ltb_ge; lia).
      apply (sys1_gz_post (inl (zlen bs)) O [] (fp_of gaddr O) (fun _ => O) _ c s st m lo 16 (zlen bs) ra sp gp tp
               s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv ms1 Henv Hlo16 ltac:(lia) Hfc eq_refl eq_refl
               (or_intror eq_refl) Hp Hg POST).
      intros m'. split; [reflexivity|]. unfold cret. replace (zlen bs <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
      reflexivity. }
  unfold g_sys_write. apply implM_get_bind. cbv beta zeta.
  destruct (fd_rangeb fd && (1 <=? zlen bs) && wr_roomb s fd (zlen bs)) eqn:G; [| apply implM_unr].
  apply andb_true_iff in G as [G Groom]. apply andb_true_iff in G as [Gfd Gn]. apply Z.leb_le in Gn.
  assert (FD : 3 <= fd < 2 ^ 32) by (unfold fd_rangeb in Gfd; apply andb_true_iff in Gfd as [R1 R2];
                                      apply Z.leb_le in R1; apply Z.ltb_lt in R2; lia).
  assert (NE : bytes_of bs <> []) by (intros E0; rewrite E0 in LEN; cbn in LEN; unfold zlen in Gn; rewrite <- LEN in Gn;
                                      cbn in Gn; lia).
  pose proof (bytes_at_below _ _ _ _ MI SRC NE) as TOP. unfold UTOP in TOP.
  assert (MSPEC := write_spec ra sp gp tp t0 t1 t2 s0 s1 (wz fd) (wz B) (wz (zlen bs)) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                     s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m fd (bytes_of bs) errv lo ST
                     ltac:(rewrite unsigned_lit by lia; exact SRC) ERR MI eq_refl
                     ltac:(unfold zlen; rewrite LEN; reflexivity) FD
                     ltac:(unfold zlen in Gn; lia) ltac:(rewrite LEN; unfold MAX_RW_COUNT, GZ_MAXPUT, zlen in *; lia)
                     ltac:(rewrite unsigned_lit by lia; exact TOP) Hlo16 (or_introl SEP)
                     ltac:(rewrite unsigned_lit by lia; rewrite LEN; unfold zlen in SEP2; exact SEP2) TP164).
  apply implM_bind with
    (Q1 := fun v st ms1 => v = zlen bs /\ st = s
             /\ sys1_post 16 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m (zlen bs) ms1).
  - apply implM_sys. eapply evt_mono; [exact (impl_enode_inv _ _ _ _ MSPEC)|]. intros ms1 [Hat Hk].
    split; [exact Hat|]. intros rsp v Hd. destruct (dec_exact_Some _ _ _ Hd) as [Hd' ->].
    eapply evt_mono; [exact (Hk rsp (zlen bs) Hd')|]. intros ms' Hp. split; [reflexivity|]. split; [reflexivity| exact Hp].
  - intros v st ms1 (-> & -> & POST).
    apply implM_bind with (Q1 := fun _ st2 ms2 => st2 = write_ghost fd (bytes_of bs) s /\ ms2 = ms1);
      [apply implM_upd; apply evt_done; split; reflexivity|].
    intros [] st2 ms2 [-> ->]. apply implM_ret. apply evt_done.
    split; [reflexivity|]. split; [exact Gn|]. split; [apply write_ghost_p|].
    split; [apply ghost_keep_write; rewrite LEN; exact Groom| exact POST].
Qed.

End WithCeiling.
