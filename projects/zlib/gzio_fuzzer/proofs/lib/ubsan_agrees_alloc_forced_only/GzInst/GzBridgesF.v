(* SPDX-License-Identifier: MIT *)

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.ImgOS Require ReproOSegs.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling
  SysStep Nodes ITree Exec Decode Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Rnd Layout Z_drep Z_dview F_fwritex.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRel GzContracts GzCallees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall GzLibP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzR Require Import GzReadCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzioNodes GzioHarness MuslSys MuslSeal HarnessPro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzEnv GzGhost GzBrLib GzReadEofM.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import Src_zlib_gzio_fuzzer_repro.
Import ListNotations.
Import ITree.Exc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_GzBridgesF () := KReplay.lz_vm "#%UxI47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!t/=N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!ur<6option00I99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only6GzInst5GzEnv3gcl!t$s4GzSt3GSt00C!u%v4genvK!y@A!vl=4prod!tgs!uh$4gptr!tF25Logic3and!{C4!sA%2eq00C!{=@7Z_to_bv!vjw7gclient!|D>Z02C56Stdlib6ZArith6BinInt1Z2le!u2A;bv_unsigned!u6j3Lib4Step8rw_cells!t#n5Image5psegs!yyB2I!tEnCells4cell00K!s~y5!uF<3nat!#5L-!sE71!w'j2Gz5GzRel8gz_byte!x+lGzH:HarnessPro4TPL0!y/n3Mem8!t~$_at!{v<3add!sC<6modulo!sc=opp!sc=of_natC!#8s;length!t'=sub!~C@1!vKn2FP4frm!wFk4Spec5Monad5implM!#8';3sum!#8&k!zi%Ops6c_open!uDu1M!#9}u5gzop!|do;Gzio!|h&9GZIO_NAME!t/z=MKSTEMP_FLAGS!t3z<!t3'MODE!yDm;GzContracts7gz_post!#=Kv6gframeK!#@q@1!uOy3gzw!#3O?3!#@v74True00!#4n;3app!#40m6MState2MS!#>[nFrame3mkR!zVn8MuslSeal=mkstemp_entryK!#J+B2!ypkCommon8PropExec7seg_romC!x478eq_ind_r!tKj7M!s9$P=R!s/%_iface5RHEAP!#5qu4gs_!y|k6!u$%<!s,%Blocks5block!~Qw7o!t%$s!t&w5cl_LB!t$j1P6Z_drep;relro_clean!yDr;!yD&Tree8rauxv_o!w<x4cl_B!#Lk=!#D7=pow!#4$tstk!s{n7Ceiling=!sD%c!s4%!xvmLayout;GLOBALS_TOP!#R`9x!#Lb{2!z8r:!z8&Rep4RATP!wTn3Mem7mem_inv!#5Qu6gfd!|4t7GzBrLib:genv_errno!w7}6RERRNOC:!u8o:GzBridgesF;With!{y&8!uG$ss!#?ykGzH7MuslSys7got_ssp!{Yz1!u%v9ssp_guar!#Zbn!u'%8cells_at!|Yr5wr!s{q!t}%:!t}%size!t&t>!v%'_bound!#6'8or00C4!#9l%5Lists4List2I!#<Tj!#@g68blk_addr!t2~!t2$!vwn!#cn1static!t&w!#5T$!#D%$!w`69in_or_appK!x@;2!s^+9micromega;ZifyClasses7rew_iff!#Hb13Nat3add!sdB9and_morph!sOB6eq_iff!tu9eq01!sfB5mkrel!#JW8iff_refl!tQCmkapp!v-C3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#c~?0!#Ci'5Arith8PeanoNa!wC,!#D114Znat5Nat2Z7inj_!sIA9is_nonneg!tz69SatDivModCZ_mod!sP&!sW'!#ER:>pow_pos!sNC:pow!sJ&!uz<:comparison!v%-!sp37!sL%eI!u:5:ZM!wA,!s\$!}+$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!sR66VarMap1t03!sD@!sbA2I!sD?!v@75Tauto8GFormula08I!ugC7!sQ'0C!su;5eKi!#9e3!#\<,uni!t\?4kind!u`8!t|35!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp2!#p,<!v>%!uvG!t5F!sIF4!x7<8B!t8&!sH6!{D-CZ!sT$Checker_s!#?S5!uT-bool!$&4-!sF81!t@A=!t@0!sR6!{\&4fin!#pN<7div_mod!#9W73no!#T<=mul!sC=div!sC<=mod_pos!#Bq$K!#5}F2!#<-7!#d-$!#psn9LiaTuning9zify_done!zCF7!{yI!|kF5!#Ex75False!#q;k!#\>'8RELRO_LO!t#zHI!#Qq|5RLIBC!t-}4RCTX!t,}:RSSP_GUARD!}286!#g<$!#TH~!#TH'7TPL_PR!#t,n!#kH'2XS!u:~!u:,:tpl0!$%3pLib3TacA!$/9&_split_CB!t/r;mk_CB!$0Eo1P9F_fwritex<!u6+app!#I4A;!#M'%_rev!#T:s!#W=%wf!t$t;!t$%!xl%!uX'!#P=-app_nil!#prk!#ue,<!$6I&_lit!#8/D!#8yI5!}Bw<!#ud&specK!$C=C1!$9=@D!$;I%_obligation_1!#4z79False_!#G7/!$BS<0!uqw5SLASH!#=aE6!z[oITree4impl!$:6nNodes4nod!vJn!s~+7at_nodeI:!u}r3Exc3exc!xNp!#d{'open_tree!ySw4SEAL!y-t5e!$-Jm!~F9!t/o!u--bind!s}vnod!x,o9Gzio!{:$!y4%!t,$!#Kw;lor!tJx6dec_rz!t&x5fd_okI!wPtitre!$2v>4andb!vi>eb!~Av7cloexecK!#6Hx?!whx7zero_okK!wjz1K!#7M{2!v/x!$H}%of!#J3~!#J3'?!ss$name!#J8o2Gz6GzDefs;O_LARGEFIL!#MTj!$Ea,:implM_!#6mm!$$L-:g_sys!$Gl$!~&<eq!~G=4la!tgl!vq,7O_CREAT!vmu5m!vh$!#5+;negb!uEt9O_CLOEXEC!x1v;!x1%fcntl!wOuF_SETFD!t#t:FD!v2r!xS-4mret!u%m!$P{$:!w+$aile!#c5<3sum!$ZO>sum01I!$ho9?!s<2>Riscv!sE+=machine_state!$gAk!vU$4Prog6PS!t$%!#3nwhost_keep!t+q!$5@&>!#5}$get!#6%{open!$0{o!zp0unr!s}wsys!v&wde!$Yq$_g!t+v6gs_fd!u-w8!u&$okb!x0xp!z5~h!#O+l!u'-9!|D%unr!#t6A2C!#4cI5State8!tC&dI!s]P7FdEntry00!t=Q9fd_lookup!vA|!|Vm3Lib4Exec8evt_mo!$Byk!#\\,resp!$WOC1!tFun!#<fl!vE+3evt!#JG~!#JG'Dimpl_ebind_enode_i!$zm3!$y,,1!#L+~!#L++!#6h+_Some!#iP'4Bool!s'$<andb_false_r!#Hw;6leb_le!#3J|pd!|/xdon!u'}!zmm!#?u+Ghost?!#@~+!$nan!#8g-!t1/refl!zM~!zM-!#b4&!$jdp!#H3'5g!#CDm!s|+9g!#RC'!t$r:g!#N:u!t%%4g!#L3o!$mA-=call_c!s5&!t2m!#PC&GZ_REA!#PCt8GZ_WRITE!t$t9GZ_APPEND!x5pLib8gz_ofla!#GOj!#d=-!#DJ$words!$L1;!$Vun!$wQ-;remove_path!#54u5h!${sq!vR'<!u-&entry!#8KsBrLib<!%/h&_nu!~uk3!$Y5%>!%-i&!$;?$!$$w6:!%,H$_!$w_l!uV3no_nul!uZ%!z7,!tQ%7ListDef6Forall!#X\-!sG9!%=h,!sG9!#xzv!z|'spec!t,~!#z'q!$a,+ys1!%$Tu!#g9&unlinkat!#3Ay8EISDIR_N!t-z<AT_REMOVEDIR!#PXP6!ti%!#sfy@!#C&~!#C&'=!x,'_step!#r{|!#PNu!#`It!#4b'!|A$!#F4vRel5fp_of!#;Lvg!$fZn!t#-@!#J[,tran!%9Mz:h!#3S'".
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
  stk psegs m lo (bv_unsigned sp) -> rw_cells psegs m (errno_addr tp) [C4 errv] -> mem_inv psegs m ->
  lo <= bv_unsigned sp - 32 ->
  errno_addr tp + 4 <= bv_unsigned sp - 32 -> 164 <= bv_unsigned tp ->
  (forall a ms1, sret_ok a -> close_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m a ms1 ->
     implM psegs (k (sret_z a)) (close_after fd (sret_z a) s) Q ms1) ->
  implM psegs (mbind (g_sys_close fd) k) s Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz fd) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz close_entry) fc None m (seg_rom psegs)).
Proof.
  intros fd k s Q ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    errv lo Hfd ST ERR MI LO SEP TP K.
  assert (MSPEC : impl psegs (at_node psegs)
                    (enode (if fd =? -1 then NCloseNeg else NClose fd) dec_close)
                    (epost (close_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m))
                    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz fd) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6) F (wz close_entry) fc None m (seg_rom psegs))).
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
  gz_post psegs genv gframe ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R r s' ms1.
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

(** [GzH.HarnessTop]'s [CLOSE]: close(fd) of what mkstemp returned. *)
Lemma br_CLOSE : forall (O : list (gptr * Z)) (fd : Z), (fd = -1 \/ 3 <= fd <= 4096) ->
  call_contract psegs genv gframe close_entry 32 O (c_close gops fd) [] [] (fun _ => O)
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
Lemma br_close_rd : close_rd_spec psegs gops (cstk CClose) gaddr genv gframe rd_eof.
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
  impl psegs (at_node psegs) (ebind (enode n pl) f) (epost Q) ms ->
  evt psegs (fun ms1 => at_node psegs n ms1 /\
               forall rsp a, pl rsp = Some a -> impl psegs (at_node psegs) (f a) (epost Q) (nret ms1 rsp)) ms.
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
  rw_cells psegs m got_ssp [C8 (wz ssp_guard)] /\ exists canary, rw_cells psegs m ssp_guard [C8 canary].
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
  wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo (bv_unsigned sp) ->
  (exists e : word, rw_cells psegs m' (errno_addr tp) [C4 e]) ->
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
  rw_cells psegs m T [CB 5 (gz_bytes TPL_PRE)] -> rw_cells psegs m (T + 11) [CB 1 [Z_to_bv 8 0]] ->
  gs_p s' = gs_p s -> ghost_keep s s' ->
  mkstemp_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo (T + 5) m v ms1 ->
  gz_post psegs genv gframe ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [(T, T + 12)] []
    (fun _ : Z + Z => [])
    (fun r _ m' a0' =>
       a0' = gzw (match r with inl fd => fd | inr _ => -1 end)
       /\ match r with inl fd => 3 <= fd <= 4096 | inr _ => True end
       /\ rw_cells psegs m' T [CB 12 (gz_bytes (GZIO_NAME ++ [0]))])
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
  assert (PRE' : rw_cells psegs m' T [CB 5 (gz_bytes TPL_PRE)]).
  { apply (rw_cells_agree_munch m m' T _ _ PRE MU WM). intros a Ha. cbn in Ha. apply OUTF; lia. }
  assert (NUL' : rw_cells psegs m' (T + 11) [CB 1 [Z_to_bv 8 0]]).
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
    assert (ALL : rw_cells psegs m' T ([CB 5 (gz_bytes TPL_PRE)] ++ [CB 6 SEAL] ++ [CB 1 [Z_to_bv 8 0]])).
    { apply rw_cells_app. split; [exact PRE'|]. apply rw_cells_app. cbn [cells_size csize].
      replace (T + Z.of_nat (5 + 0)) with (T + 5) by lia.
      split; [exact SEALC|]. replace (T + 5 + Z.of_nat (6 + 0)) with (T + 11) by lia. exact NUL'. }
    apply (rw_cells_merge psegs m' T [] ([CB 5 (gz_bytes TPL_PRE)] ++ [CB 6 SEAL] ++ [CB 1 [Z_to_bv 8 0]]) [])
      in ALL.
    exact ALL.
Qed.

Hypothesis CSTK_OPEN : 112 <= cstk COpen.

(** [GzH.HarnessTop]'s [MKSTEMP]: the sealed mkstemp on the template "gzio.XXXXXX" in the caller's frame: the fd
    (3..4096) or -1, and "gzio.aef000" in the template. *)
Lemma br_MKSTEMP : forall (T : Z) (slack : list byte),
  call_contract psegs genv gframe mkstemp_entry 112 [] (c_open gops GZIO_NAME MKSTEMP_FLAGS MKSTEMP_MODE)
    [(T, T + 12)] [] (fun _ => [])
    (fun c s m sp a0 _ _ _ _ _ _ _ =>
       a0 = wz T /\ gclient c s sp T 12 /\ bv_unsigned sp <= T
       /\ rw_cells psegs m T [CB 12 (gz_bytes TPL0)]
       /\ bytes_at psegs m (T + 12) slack /\ ((- (T + 12)) mod 8 <= Z.of_nat (length slack))%Z)
    (fun r _ m' a0' =>
       a0' = gzw (match r with inl fd => fd | inr _ => -1 end)
       /\ match r with inl fd => 3 <= fd <= 4096 | inr _ => True end
       /\ rw_cells psegs m' T [CB 12 (gz_bytes (GZIO_NAME ++ [0]))]).
Proof.
  ltac2:(KReplay.run1z (kr_t_GzBridgesF ()) [] "#/WAp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000S10g000NS11g000nS12g001QS13g001oS14Q!s%$g002TS15O1O1S16O1S17O1S18O1S19O1S1:Q12Q13Q!sX'Q!sG%;O1S1<O1S1=O1S1>O1S1?Q!s%|g0039Q!u4$3eS1@!tW$!u+&AO1Q1?O2!tw'<O1!s8$g004JS1BQ19O1pB1!v6$Cg004lS1Dg006FS1EQ!vI$7_S1Fp,4CE__p,4RN__f2f1f3g0098S1Gg009XS1Hg00:8S1IQ10O2O1S1JfSfQf0O9g00;PS1Kg00;kS1LQ1?fLg00<ES1MQ1>fWO2O3Q!sG$<kS1Nf3f2fTfWg00>GS1O!v~'@!uP+PO1S1QO1S1RO5!s`%>eS1Sg00?AS1TQ1>fTO2fWO2!sD%?kS1Ug00ADS1Vf4!t&$B[S1Wg00C;S1Xg00DSS1Yg00EkS1ZQ!s%Cg00FJS1[!t_%\O1S1]O1S1^O1S1_O1S1`O1!s$,S1ag00FiS1bg00HBS1cO1O2Q1GQ1XO1O3S1dO4!t{%I]S1eQ1Vf4g00K5S1ffWQ1RO2S1gfVO4Q!u_$KRS1hg00L2S1iQ1gO1Q1O!zC&jO2g00LOS1kg00LoS1lQ19fVO2O1O2!s$,Q1KQ!wW%MQ!wR%X!wR&Q1Nf4f3fUfXQ!w'&Q1SQ!vy%UO2fX!sd&UQ1Vf5fXQ!u6&Q!u1%5Q1f!sa%2S1mfW!u+$Q1hQ1iQ1mO1Q1jO2Q1kQ!th%W!th1Q1S!yx$MOS1n!tC&VO2Q!xz,!y$+!y',oO1S1p!w7,q!sp%LQ10!tG$T!z&&!sl$!}]$r!vE$MlS1sO3g00NJS1tf9O1g00O]S1uQ1EQ1Vg00Q5S1v!so$0O2S1wg00QTg00RkS1xQ1EO1Q1Ip,2DSp,2ISg00T?!|D+!s<'p,8strerrorp,9vsnprintfp,7d_init2p,9d_deflate!s<$resetp,8d_paramsp,5d_endp,7i!sY+i_in!sY'i!sY'5i_endO>S1yg00UXS1zg00W9S1{g00X^S1|O8S1}f7g00ZBS1~Q1V!ue$IQ1DQ!~R3O2S20g00[`S21Q1wfZfYfXfWfSfRfIfHfGfFfEfDfCfBfAf@f8f7f9f6Q1WQ1H!vW+22g00];S23!s9%f\Q1ff\!y=%24O4Q1GQ22O1S25O3Q25Q1wQ1JpB0000S26!s5$EQ1CQ1?!zz,0g00][Q!wg'Q10f3!s;$_5S27!y6$i201ri212fdi221zn200112000021012110122!}>$28!t$$!ss&p-0f3!{c'O!z,,f0!zd%0!zR4!s%%=!~[029!{D%g00_SS2:!tM9S2;!|^&1f`!vX$XQ1YQ1aQ1bg00_oS2<!td$z!sC$0Q1sQ1GQ10O1O3O3!#3V12=O4O2O2i233a0'pB0123i242m!s2%4!vt%!s2$0OOg00`LS2>g00aaS2?!xP+VfUfT!xV$QfPfOfNfMfLfKfJ!xf8?f>f=f<OOf;!#3X$g00c6S2@O2S2Af:g00dXS2BQ1?O1S2Cf9g00e:S2DQ1VO1O7O7!#:0$!s+/f0!xX&O!#4T%Z!#4T,7f6fXf[!#4T4XO2f[!#4T-8f[!#4T18Q1f!sa%2S2EfZ!#4T-2E!#4T3Z!#4T2!tO$8f7fY!{'%!tO1YO2f\!tO/9f\!tO29Q24f[!tE04!tE4[!tE/Q1Sf7Q!#5l'ZO2Q!#5@8!uq$rO2Q1sO3Q1tf=O1Q!#5%&!|W$}f;Q!~V220Q!~>%^f]f\f[!xn$!x^7<f;f=f:Q1WQ22Q!~-+`Q1ff`!vo&FO4Q!}~'!}r5!|v%!{Y-dQ!zq'!zj%!zd7Q2>Q2?!tl+!zbXOOf?Q2Af>Q2Cf=Q!z8DNf:f9f[f^!xP5\O2f_!xP/<f_!xP2<Q1ff_!v0&Gf^!xZ0G!xZ4^!xZ1!t:-]O2f`!t:/=f`!t:2=Q2Ff_!t00F!t04_!t0,Q1Sf;!yb,^!yb<_O2S2H!ye1A!ye5?!ye<bfaf`f_!wy$!wi7@f?fAf>!ye3dQ1ffd!v[&I!yeQh!yeM!tl'!ymXOOfCQ2AfBQ2CfA!yeESQ2Hfb!x7/@fc!x72@Q1ffc!un&Jfb!xA0J!xA4b!xA/!s|'Afd!s|2AQ2Ifc!sr0I!sr4c!sr'Q1Sf?!y3,b!y3<cO!#3o1E!y05C!y0<ffefdfc!wD$!w47DfCfEfB!y03hQ1ffh!v@&K!y0Ql!y0M!tl'!y8XOOfGQ2AfFQ2CfE!y0E!tm$Cff!w}2DQ1ffg!ua&Lff!x/0L!x/4f!x/,!sh'EQ2Kfg!s^0K!s^4g!s^%Q1SfC!xe,f!xe<g!xe3I!xe5G!xe<jfifhfg!vy$!vi7HfGfIfF!xe3lQ1ffl!v&$!xbQp!xbM!ti'!xjXOOfKQ2AfJQ2CfI!xbE!wf$GQ1ffj!uL$fi!wm/1ffk!uc%!wt3j!wt,F!wt,i!wt<j!wt3LO1g00fYS2M!vR$MQ1>foO2!s3$!x41K!x4<nfmflfk!vK$!v;7LfKfMfJ!x43pQ1ffp!x4Vt!x4M!ti'!x<,0!x<MOOfOQ2AfNQ2CfM!x4/i252a!t:%5fH!#M>3!~Y$LQ1JflfjfIO9!#U$$g7S2N!sP1g00hZS2OfKO1Q2<g00j2S2Pg00kSQ1JO1S2Qg00loS2RfLO1O3fM!#X:&nIS2SfMO1!s5%oeS2T!tV2Mg011IS2U!sb$!#3T$!#?0&mO2S2VQ!sB&!#Xp$12bS2W!s:&g013>S2X!#LJ&!#Sg$2Y!s6'!#S}$oO1S2Z!sA%[O1S2\O2S2]!sw'3[S2^Q1V!xo$2V!tR'!s3%!#@i%g0150S2_!u3&O1fJ!sA-6QS2`!s8&g017mS2a!#^7&!y#$NQ1f!uJ&lO2Q27!#Un,!s/%AO1S2b!#NF+cO1S2dO2!#Mt$g018Gf0O1!#MM-eO4i264errv!xU$6O!#Xu,k!#LC&19_O2S2f!#]O%1;>S2g!ud$!t}'<US2h!xL$1SQ2VQ2XQ!v`&@!s%'!tl$iO1S2jO1S2kO1S2lO2S2mO2!s$;!}S3L!}S<o!{j&hfg!{T8MfLfNfK!}S3qQ1ffq!}SVu!}SMo!}U3!#4-%qO2!#6sLOOfPQ2AfOQ2CfN!}[/f0Q!|}3Q2O!|?$2<Q2PQ2QQ2RfN!|d$O!#IJ$2SfP!|_$Q!|Z4PQ2UfO!|U4pO2S2n!sB'!y;$!|P%OO1Q!{n&Q!{i%PfMQ2n!{i+!s3$!#IT&!{d/M!s<,`!s3'!{Z2Q!{Z,oO2Q!{3$2eO4!zj5nQ!z]&Q!zX%P!sv&hfN!zS&nQ!z$A!v4$Q!v4:QQ2UfP!v44qO2S2o!sB'!v4-P!v44QfNQ2o!v4+!s3$!v47N!v4/N!v48RQ1f!uF$!v,=o!v,2Q!v,+O!v,&o!v,>!},3P!},<sfrfqfp!{D$!{+7QfPfRfO!},3uQ1ffu!},Vy!},M!ti'!}5+!},&uO2!#A&LOOfTQ2AfSQ2CfR!},3SfS!yF:TQ2UfS!yF4tO2S2p!sB'!yF-S!yF4TfQQ2p!yF+!s3$!yF7Q!yF/Q!yF8U!|T,s!|TAr!yM2T!yM+R!yM&p!yM@!v$6UQ2UfT!v$4uO2S2q!sB'!v$-T!v$4UfRQ2q!v$+!s3$!v$7R!v$/R!v$8V!|H$p!uy?s!uy2U!uy+S!uy&q!uy<!|F3T!|F<wfvfuft!z]$!zE7UfTfVfS!|F3yQ1ffy!|FV}!|FM!ti'!|N+!|F&yO2!#E<3!|N<OOfXQ2AfWQ2CfV!|F3!y:3!xg$V!y:4xO2S2rQ2UfW!y:1W!y:4XfUQ2r!y:+!s3$!y:7U!y:/U!y:8Y!|<,w!|<Av!yA2X!yA+V!yA&r!yA>!u_-yO2S2sQ2UfX!u_1X!u_4YfVQ2s!u_+!s3$!u_7V!u_/V!u_8Z!{s$r!uX?w!uX2Y!uX+W!uX&s!uX:!{q3X!{q<{fzfyfx!z0$!yp7YfXfZfW!{q3}Q1ff}!{qUp+01B!{tM!tl'!{|+!{t&}O2!#9T0!{|?OOf\Q2Af[Q2CfZ!{t2!xt+{O2S2tQ2UfZ!xt1[!xt4\fY!s[&|O2S2u!x~+YQ2u!x~8Y!x~/Y!x~8]!x~$t!x~?z!x~2\!x~+Z!x~&u!x~<!uD'\!uD4]fZ!uD&}O2S2v!uD+ZQ2v!uD8Z!uD/Z!uD8^!uD$u!uD?{!uD2!tc'h!w8$1SQ2v!uD8!{B3\!{B;p+01@f~f}f|!yY$!yA7]f\f^f[!{E2!zd%1f!s-&!{KWF!{KL!tu/!{V+!{N%!tN$O2!#8_0!{Y?OOf`Q2Af_Q2Cf^!#8G2!xo$^!xo4`f]!xo%p+01AO2S2w!xr+]Q2w!xr8]!xr/]!xr8a!#7q'!uY$!#7t@~!x|2`!x|+^!x|&w!x|:!u='af^!t<,BO2S2x!u=+^Q2x!u=8^!u=/^!u=8b!{1$w!u3>!uU$!u62a!u6+_!u6&x!u66!{23`!{2?Dp+01C!uT$!wp$!yF$!y'7af`fbf_!{;6F!{;&F!{;YJ!{;P!t~3p!{O/!{G,FO2!#820!{O?OOfdQ2AfcQ2Cfb!{G3!xv$cf`!xv,DO2S2y!xv+a!s@,EO2S2z!y'8a!y'/a!y'8e!y'$y!y'BC!y'2d!y'+b!y'&z!y'8!tz$b!tz,FO2S2{!tz8b!tz/b!tz8f!tz$z!tzBD!tz2e!tz+c!tz&{!tz4!z}3d!z}?Hp+01G!uE$!wF$!y&-!xg7efdfffc!{'6J!{'&J!{'YN!{'P!u+7!{?8!{7,JO2!#7s0!{??OOfhQ2AfgQ2Cff!#@'3fd!xt,HO2S2|!xt8e!xt/e!xt8i!xt$|!xtBG!xt2h!xt+f!xt%!t\+IO2S2}!y%6!tk4f!tk/f!tk8j!tk$}!tkBH!tk2i!tk+g!tk2JO2!th2!zi3h!zi?Lp+01K!so$!ua$!xh,!xA8ifhfjfg!zi6N!zi&N!ziYR!ziP!u+7!z}8!zi,NO2p!#7F8!zz?OOflQ2AfkQ2Cfj!#Gw4!xk/h!xk/i!xk8m!#>f/L!#>f?!uY$!xu2l!xu+j!xu2MO2S2~!xx4!t]'j!t]8n!zJ$~!tSBL!tS2m!tS+k!tS2N!zJ2!zH3l!zH?Pp+01O!sm$!uG$p!xG+!wo8mflfnfk!zH6R!zH&R!zHYV!zHP!u+7!z\8!zH,R!zH%!#6cA!z\?OOfpQ2AfoQ2Cfn!zT6`!y@+!x_1q!z>0P!z>DO!xi2p!xi+n!xi2QO2S30!xl2!tN4rQ1fQ30!tDBP!tD2q!tD+o!tD2R!z/0!z,3p!z,?Tp+01S!sk$!u6$p!x+0!wT@qfpfrfo!z96V!z9&V!z9YZ!z9P!u87!zM8!z9,V!z9%!#63Ap!zMJOOftQ2AfsQ2Cfr!#Ex2!xh1t!z80S!z88!sY2u!sY0T!sY5!yK0T!yK2u!yK+s!yK2VO2S31!yN>t!yN?Xp+01W!sn$p+01Up!wA0!viLuftfvfs!yZ6Z!yZ&Z!yZY^!yZP!uD7!yn8!yZ,Z!yZ%!#5EAp!ynVOOfxQ2AfwQ2Cfv!$1\4f0!y3,wQ1fQ31!y%,!x{0W!x{2x!x{+v!x{2Y!#3H1!sk-X!sk2y!sk+w!sk2Z!sk-!yc3x!yc?\p+01[!si$!t[$p!wJ0!vrQ!}N$zfw!yi6^!yi&^!yiYb!yiP!uJ7!y}8!yi,^!yi%!#4uAp!y}bOOf|Q2Af{Q2Cfz!#;|2!xd'Z!xd2|!xd+z!xd2]!xd0!sV'}!sV+{!sV2^!sV+!y:3|!y:?`p+01_!sg$!tD$p!vs0!vCQ!|z$~f{!y:6b!y:&b!y:Yf!y:P!uJ7!yN8!y:,b!y:%!#4UAp!yNhO!si$AQ2!#RN%2Cf~!#:}2gQ!tZ%@!x^+~!x^2aO2S3!xa'g01=o!#t<0p!z\+!tC$Q!tn%bp+01`!zn$:!#4=&0!#;P/`O2S33Q2d!s|$?PS34O3!tH$OQ2cO1S35Q33!#4}-!sf$3!#<-%!sT'35Q3!zJ5!tY&!zM=ep+01dp+01c!t}+!x3,!w[U!}`,!wG$A!zY6g!zY&g!zYYk!zYP!uV7ap!zr6!zY,g!zY%!#5JFp!zrc!zY%F!zY&EQ2!v^$D!#4|5!yK1cO!xm5!sC+d!z`&A!#l>$p!{y'G!zR&gp!v7'!|3%O!w+$!w%$!sM$g01B_S36!$=V'D:S37!$=''ERS38!$GT$!$=g'39O4!#Cw1!u[$Q38!sl%Q37!$>B13:O4i276canary!x$$7!{L+!sg-6Q!t':IQ38Q3:!#Dm%7!{b8G!{b?jp+01ip+01h!v5+!y<,!xdU!#45+!xP$F!{b6l!{b&l!{bX20!{bP!uV7!tL$!{{3!{b,l!{b%!#7wKp!{{^!{b%K!{b&J!{b&I!{b3!x]'J!xy>L!xy4!sJ5M!sJ1!yC6K!yC?np+01mp+01lp+01kp!vp0!v@U!~r,!v+$J!yC520!yC%20!yCY4!yCP!uV7!yW8!yC+20!yC%!#6\Fp!yWc!yC%O!yC&N!yC&M!yC3!x^-O!x^'f{!s;,Pp+023!$[B&g01FoS3;!sC&Q!vT%1dO4g01HIS3<!s@2kg01I^S3=Q1dO1O1S3>O4!y`6P!y`>23p+022p+02!~2%p!w:0!vbU!|p,!vN$O!y`65!y`&5!y`Y9!y`O!uV8op!yy6!y`,5!y`%!#4ZFp!yyc!y`%T!y`&S!y`&!$BB2!y'+Sp+026!yH%!x~+Tp+027Q3>!y@$K:Q!z},28Q1df1!$o&+s!s;$O2!s3$!wL$8Q3>O2!$Qb,=O1S3?O2S3@!#=Q%LZS3A!sh'!#=n%26!vD$29!sr/9!x@$Q2!|H$UO1O2S3BO2Q3AQ2aQ2PQ2P!{O%M4S3CQ2Pf0Q2!y>$VO1!#M/$1Sg01MKS3Df0O!wy$:!t0/:!t0$S3EQ1fQ!sJ%g01NoS3Ff0!t?%G!#ML$i281b!x~$8!u;$PSS3H!ts,!s{%3E!t{&V!sb%Ip!#5T$!ua17!ua%:O2Q3I!#>R%!sE-8!sE%;!tv/;!tv&J!t-&!$=R%!sE'<!sE&K!sE&X!tM%L!$5`,!t@&p+02=!sa/>!sa&M!sa&Z!sa%Nf0i291H!uh$9i2:2_!s2%:f1f0O2n20010!s#$!%#l$000i2;2H!|B%;f0O1!wn2Q!wi1W!wi,Q!wd,!ul&3JQ!w?'!w:'Q!w5%:!w5'!t'@X!t'8<!t'&K!t';!w,%Q!vW$!t'=Y!t'8!vt0=!vt&O!t85!s~=Z!s~8>!u'&M!sq2Q3Nf0!sn8\!sn8@!tn/@!u_&!sx&!sj,1!sj&]!sj11!sj%A!sj/A!sj%!|G%1O1Q3Ff1O!$xg+!sM&!$6h$S3P!yw&^O1O2f0!t>&3!t>&_!t>14!t>%D!so/D!so&Q!tA&4!tA%4O!$tg-!sd$5!sd%E!sd/E!sd&R!sd&5!sd%5O1!t}1!$0R$S3S!t}&b!t}&!t$%7!t$%G!sX/H!u~/8!s}%8!s}%g01Q!#SP5!#8E+f!#K|$2F!uW$p+01cf9!tE$g01SN!$\X'!s\$O1f9g01Sl!vZ&9Q2QO3!s3,!sL'O3f5O3O5O<Q1KQ2WQ1sQ3Df9!$A7&1S!s8$F!s81f!sJ&!s?+S3Tp!#NL%3A!uv$T!%3q229!$dE%3U!s,%V!v7&!%4@7!s%>Q!%4[-!s$7S3W!u:+O!#d0,!uT+:!uT4:!uT4:!uT%!s?$S3X!wL$!uT,XQ!u5'!t:%:O!%/Y-!x[&K!#:1-g!so%Y!$<t$!tV%<!tV4=!tV4=!tV%!s?$S3Z!sq%!tV+Z!tV2=O!%'U3!s~$>!s~4>!s~%!s?$S3[p+01h!s~,[!s~2>O!}b4O!{c&\!uW&kO!{c+!tB%@!tB4A!tB%A!tB%]!s\%!tB+]!tB2AO!}c1!sj%B!sj%B!sj%^p!#Nj$!sj'^!sj2!sM$!u+/S!u+&_!u+&o!u+-!t-$D!t-%DO1!#Bi$n!t'+!sF%E!sF%E!uS$!t;1!s:$!~#$TFS3`!wG+p+02VO2S3a!tV,V!#Gj$TmS3bQ1aQ1[O2S3cO1S3dO2S3eQ3@O2S3!$0;%!sa2fQ1RQ1sO2S3!x{$@O2O2S3hg01UDS3iQ3aQ3f!s\30f0i2<1xpB012<Q3gO1S3jO2S3k!si$g01UmS3l!sd$ag01VSS3mp-0Q3aO2Q1L!s1%Q3aO3eO3g01VmS3n!#H+$!t8$0f!#=i$<!s4%Q10g01WRS3oQ1S!#>K$S3pO1i2=1!#X8$=!sV%S3qQ3eQ3kg01X0S3r!s{'!s%/f!t/0!s19f!sS&3m!tK%XV!tV+Y9Q1f!tS%O4O2i2>1m!s]$>i2?1n!s1$?S3!wu%!vQ%!sl$!x,&Q3dQ3jg01Y]S3tg01ZBS3u!tm-k!s%$!te83u!sq%Q1k!#DY$!ul'vQ3cQ3gQ3r!sJ$!s%$!sx'g01ZaS3w!t$'kQ1fg01[AS3x!yI$R!s{'RO2Q1[!},$!s7%!y0$yOBO<S3zOBQ3@!s%$!sC$3@O!$}F&!s=$O3eS3{O<O6fMO4Q!y[$[dS3|!$~:$!z{+}!#g,%sQ1kQ3}O1!yG$\IS3~!#Dd+UO2S40!$~:%!sS$40!s1+1rO2S4!sl+h!s],WO!$~n$O2!%$@-g01]:S42Q2YQ2\O2S43!#6:%2YO2S4!%$I$s!sB$!s?']!si'S45!s/'6!sN'!s\$7Q2:g01]bS48!t$%f1O3!#O&$i2@2Ha!wc$@S49Q!sS$!sd']O2S4:!to+!sI$;Q3~!%%q$p+02!%Bz$O1S4<!%%w%!uy%<!uy,jO2S4=!uy-!sb']!#4G$4>O!%&[$!v%1Q!u|%3?O2S4?Q!uq+3?!uq+3@!uq,@!s/'A!u9&!ua%3?!ua,!u['B!u[03@O2S4C!u[1Df1Q3mg01^FS4Eg01^l!vm'O2Q44eS4FO1S4GQ4@f5Q!s3%HQ45p-0p-!}~5Wg01_MS4Ig01`9S4Jg01`eS4K!{[%aNS4!#ff$]O2Q!s<$Q!s7&\!s73ZQ1[O1O2!s6'[O2O3O3S4MO3g01b7S4NO2Q1GQ4I!#Dd$1!s0$g01bcS4O!sq$O!tF%cAS4PQ10O1f5!s;,_S4QQ10f5O2S4Rf3Q!sJ&O4O4f1!sN%Q!sI%2O2S4Sf5!s5&4O2S4TO4O4g01d=S4U!s_$g01d[S4Vg01e?S4W!s;'ejS4Xg01fIS4YQ4Yg01fiS4Zg01gIS4[Q!sQ&Q4XQ!sG$Q!sB%mS4\!sB:hQS4]!u>%i<S4^!~z+4_g01i_S4`g01jFS4a!sA$!uZ$b!t~$jiS4cO7S4dg01kIS4e!t27f7O6S4fO7Q2BQ4YO1Q4V!sN7Q!tq9Q!tl'kmS4g!vg$!tW%AO2!s1'PO2O3S4hQ4`!s9&2bO2S4iO4Q4c!tHaQ4iQ!uy$lPS4j!tN-oO2S4kQ!vP&qO2S4lO3!t@hk!u?$b!srh!vQ%b!tv'RO2S4mO3S4n!t3$h!t34!x398O6S4oO8!s$'g01m3!sP,ZO2S4pg01mUf0f2!~i%nGS4qg01ngS4r!#9G$!s6$oGf!{o$Q4rO3dg020!#_d$sf1O3O4S4si2A4__ffpB212Ai2B8__varmap!s8$Bi2C5__wit!s5$Ci2D4__x1pB012Di2E4__x!#<-$Ei2F4__x!#_m$Fi2G4__x!#iM$Gi2H4__x5!s4$Hi2I4__p!sl%Ii2J4__p!sl%J!#4T9!#CC%f0O2S4tf5!#Dt&f2f3O2!s6&f6Q1nf5!%:e'Sf6f3!sP+4!#OT&f5f6O2O2f;!%<F4!s+212D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!#F1&p+02a!xi&u!#FR$2!#Jc%!sE,!#DS'p!#W^$!#<e&^O2Q3FfQO1Q3DfQ!#Qf$af:f<!#Q''nfHO<i2K7__arith!w[$Ki2L8__sat169!s8$Li2M!s8'6!s8$Mi2N!s8'5!s8$N!s>'O!s>'7!s8$Oi2P!s8'8!s8$P!sz'Q!s>&70!s8$Qi2R4cstr!s4$Ri2S3TB1!s3$Si2T3_!#\@%Ti2U1K!s1$U!#\q'1!#\q'!s/&!sF$9i2V2K!s2%V!sRC!s+$:!sL=i2W1a!t]$Wi2X2H!yw%Xi2Y2H!z9%Y!#^P5!t]2Z2H!#ar$Z!sRC!s+$8!sL712<!sL+!#_D$Hp!#a1'Q!#Ka1=O2S4v!yF,=Q3dO2S4w!#>L%!$8s%!sI2!#K>,4yQ3iQ4vQ4x!sL3jO2S4z!#EJ$3l!sJ$vQ!#Jr$4vO!#Jr&!s=$O3eO3Q!#Jm<3qQ4wQ4zQ!#J;^!#IT$=!tl&!#IT&=!#IT&Q!#GT-!#G:$4O4Q4yQ!#G5-!vO${!#G5-4{!#Ou$!#G0,<O2S4|!#G0/|O2Q!#F}7>!#F}7Q43Q46Q49Q!#E='3PO1S4}!#E3/}O2Q!#E$13Q!#Ds9?Q4AQ4BQ4Dg020RS4!s|%R!sU&g0213S5!$&F'jQ1sO3O1!s6'iQ3SO1S51Q1fg021LS52Q1jg021iS53Q5!tD'Q1h!s3'S54O2O3!tP%g022FS55!sC%Q3mQ4Eg022mO2S56!#FG%1jO2e!#`o'1sQ54!#Fc$54!t,&g023SS57g023oS58!#Gl+G!#HP%!tI&9eQ59Q4!w]-E!w1&Q!u\,r!u\$S5:!u_,!sT'FO2S5;Q1fQ52Q1rQ53Q5;!wq&!uZ$!s3%S5<!uZ,Q55!s>%Q!uH,r!uH3<!uH&<!ss'57Q58!tG,GO2S5=!t'&>eQ5>f0Q2:Q47f8f0f!#PP&WQ47Q4CpB112Wf9Q4FO1Q4@f3!sR&>!sR4:!sR&?!sR&!#Hr%!#Hu7Q4IQ4J!#H?0^O2Q4MO3Q!#G~8Q!#Gy,Q!#Gt1!s6/QQ10f3O2!#Gl0!sV3!s+%Rf2!#HC+f5Q!#Gz$O4Q!#Gw%!#Ar;!s=8g025N!#BJU!#BA$!wV$?g0262S5@Q4_!#BA%O6!#BC+!sm@!#F@$iO2S5AQ5@!#CJ$g026YQ10Q5?!#EX&!%HA$6O1S5!#]Z$3!sb'ZO2S5C!#Ed'O8!#Dr`!uN$3WO2S5D!#H2+1pO2S5E!#E|f5CQ!vH/!sraE!tq$j!s2$AQ!#Hcj5A!#HcP!#NJ7Q4f!s@<!wH@nQ4`Q5D!tK'4oO7!#I&D9O6!#I#+O8Q4pQ4s!#Gy$!#Gm$!#Gd$!~X$D!s+$E!s+$F!s+$G!s+$!#wK$I!s+$Ji2[4__p!#Gr$[!~t<5:g027<S5F!#5D%1LQ10f2!#5z'f5O2f!#8A,Q1SQ3W!#G;$!sQ$5!%Zs%Sf5Q1nf4!#Gb,5f4O2Q1Kf:!#fq'f!$'0$!z`$f;O2O2f=!#GjC!#GpO!s+$[!#Gv-!$dO$S5G!#gJ%n!#i?&!#g-$5Gg027Y!u%$g0292!sZ$!u:%!sJ0:K!#HU&g02;k!#oP6@Q!&+2+!s$&!su9Q34!ss'Q34!sq$!~{$HO2S5I!tP;=JS5J!s^+5JQ1j!t-/!t'+!th0@!%W8&@!s5-!s8-2i!#pu%5KO!#q67O1S5L!tD,L!#<{%M!tG+O!#p9-!#r]E!t7=!sy&Q53!#<&+OO2S5N!#BX%hQ!s1&S5Op+01lQ5N!s[$f9fnp!$5{&!xU$_fEO>!#LN$!#KF$!#KR$i2\2z!#Lf$\!#L0$!s+$!#L<$\Q3Yei2]2H4!s6$]i2^2H3!s2$^!s+$X!s+$Y!s+$;!s+$9!sf-!sr%O!t8%!tD-Q!s+$R!s+$S!|Q$O!zK&YO1O2ei2_2Hs!}b$_f0O1!#Iu,21100!#Kb$!#Iw+!sF9Q3Bg02>oS5PQ1:Q1bQ1cO1!s1$!$86&Xp!#PA$!&'e+!&+z$!$ET&O4i2`1l!t8$`p!%%#$<Q19Q1bg02?KS5Q!%Wn$19g02A8S5R!ss$9Q1MQ18!#\}$5S!sw$9O1S5TO3S5UO3O3S5Vg02BOO6!t],Wp!$']$!&,D,5V!t^1g02D?!u42!sD%!sT%!s4,WQ3uQ1_!s/'`!s/'!#b3$Q1GQ3u!sz$!t[$Wf0Q3m!sG$aO2O!vB52<!tc$!t+&!s4$g02E`Q5W!ts33!$_~%!sh'Yp+02<!sh'!uS+_Q1bQ5Q!#4,$!$If'5!sI/`Q5RO2S5Y!s:-!u6&5U!s]1ZO3S5[O3S5\!tM2Zp+02=Q5XO4!s;-!#O+'1kQ3!sD$!~8$]O2Q5[O4O2S5^!#6k$S5_!uE7!sv1Y!sv&<Q!si-!tR5\O4S5`!#Gq&`!s~0[p+02>!s~$S5a!s>-!t%&>!t%,S5b!#Lk&g02G;S5c!tk3Q5[O5f1n21!#Tw$1!$3d+Q5_f0f1O1Q5^Q1KQ5aQ5b!$@,5Z!$@,>=!t7$!y2$!zt$p+026p+025p!$DKDp!$=H4!$<}+\!u>$!$@,5?!v#&?!#Lu$!$@,RC!$@,O!uV79p+028p+027!ue,!$@,+?!#9t$!$@gKp!$N;Np!$@_0!$@,$^!$@,%]!$@,%\!$M+:]p+02@!zr2!$gG%2A!yo,!zO0_!sF&B!sF$S5d!}y05Y!}5/eQ!}8%f!sj2`!sj&C!sj&gQ5e!tR/`Q1fQ5g!}<'e!}<%hO2Q5Z!}<%i!}<'j!tk25d!sr2_!sr$dQ!se-!t7/5gQ5fO4S5k!}6'k!sx0a!ty&D!ty&l!t,$S5m!sI1Q5l!t0,S5n!}?'Q!}:+!ti&Q5Z!}8=j!}8'i!}8$mQ5n!}86!%@}>!x`$2B!x/$!xL$p!zo0!z?U!yt,b!vl&!}84EQ3R!}-TI!}-P!uL7!s?$!|q$!}L-!}-,E!$Fo%p!}T6p+024p!}Lm!}-%d!}-&c!}-&b!}-;c!yj&F!|q&!zn0dQ1f!#Zx'!sF%!yn'g02H[S5o!$`b'p!$;e$O!%tW$5pO2S5q!s>,kQ3bQ1_!$07$5rO1S5sO2S5tO3S5u!sl&!sW/fQ5p!#@,%vO2S5w!#b|/L!#NQ$!#b<-!s9+Q10Q3!tg&f1f0O3O!#f|$!$-k&5xQ5qQ5q!$&p%5qO2Q5tQ5w!#cbeH!u5%!#cb'HO2S5yQ5sQ5vQ3tQ!$-1KvQ5r!sZ$!$,q5Q!$,l0Q3xQ1_Q5p!uG'pO!$,g'yOBO<OBO<!#hE2!tg$z!#N4+H!#hE$5{!#hE$5!$sg%!sI2!#hE,5}Q3iQ5zQ5|!sL3jO2S5~!#hE'5zQ5z!#hE%5zO!#hE&!s=$!#hEE5{Q5~!wam5y!#h;;?O4Q5}!#h;/HO2S60!#h;-60!#h;&!#aX%!sA&5=!#h-:IO!#h-I!v_%M!$-E&61!#h8-61!#h85\!#h8CQ4GQ4@Q4HQ45!vQ$!#aj$!#ah+Q!|5$O2S62!#`a+!#{>M!~I$63O3S64!#_9'!sE$!s/$63Q4_!#HB%!#YW$!#Xy>!tp$!#3X%f!t&'5!s3&v!#W}%12Df!|k$SO!#t+$!#P?-M!#OERO4Q5uQ2M!tC%!wv$Q5sO2!s6$!#5`&gf0Q5!%1X&2f2!sP,!tp$6f0!#M=-fQ66!#6I$!s}/J!s}5h!uP%!#5t%`!#5t$67O1S68!#6g%!t@2J!t@&9f1!t@/gQ1fQ69Q!s]+Q!#7A1KQ1OQ2iO1S6:O2S6;!#8%+K!sy&<!sd$S6=O3S6>!sd&!sO%6!$=1$OQ1PO1S6?!#7?$6@O2S6A!#7?I5xQ6;Q6;!#4S%6;O2Q6=Q6A!~9bQ6<Q6<!s|'<O2Q68Q6@!#6kQ67!sZ$!#6kI`Q6?!t@'?!#6kEKO2S6B!#5z+K!#6k$6C!#6k$6D!#6k$!sI2!#6k,6EQ3iQ6BQ6D!sL3jO2S6F!#6k'6BQ6B!#6k%6B!#6k'!s=$!#6kE6CQ6F!#6keK!tl&!#;N&K!#x2=BO4Q6E!#6u/!vO$G!#6u/G!#x23JO2S6H!#7&-6H!#7&:LO2S6I!#7,NP!#be$6JO1S6K!#70/K!#7045GO1S6L!#73a!#7%Y6:O2O3S6M!#6~+64!sK'^!zd'S6N!#71]!#3=$O!~l$5Q6@!#722V!#72i6>!#63'!wO&L!#@_$68!#6;1jf0!#5x-1!sU+!ty%P!#7:0iQ6P!#5p$!t,$p!#<W$!&G;%p+01kf0!#[6'!sz&Q1K!$j_+j!sY%5X!$j_-!s;']O4!sp-p+02N!ss,f<!sl,lp+02O!#RF%Kg02IFS6QQ5XO1S6R!sj,m!zA$g02J`S6S!sF&T!tI/np+02Q!tI2op!#j_$!u>,1!%?H$!t&-2!#<&$Q!su0!#K;$T!su%!#bn$2!#b#%!sq$Q5TO3Q1:!sl,3!xd$f0!vK&`f1!sR'g02L=!sb-O2O6!s^,2p+02U!v<-0i2a1!z9%!$I2$T!s+$!s2%:!$0TB!sF=!~[%!#ND+M!#6H$Ug02L[S6!t[$M!#7P2MO2S6W!#6_+M!#7P%X!#7P%!%xI%!sI2!#7P-ZQ3iQ6WQ6Y!sL3jO2S6[!#7P+WQ6W!#7P&W!#7P+WQ6W!#7PFXQ6[!#7PeM!tl&!#7P&M!#7P=DO4Q6Z!#7P/!vO$\!#7P/\!#7P&!#6o%!#65&I!#7C:NO2S6]!#7CE!#6_%!sw'L!#7-4!w3%T!#7b%^O1S6_!#7;m!#z0Pd!#7lJ!s/%m!#7E%Q4`g02N:Q!#7e'2!z5$>O3S6`!$#_&!#zB,!tMZbg02N]S6aQ!s|-!#zkBS6b!vC$KQ4t!{D%f0!{g/!|\+!#Jr$cQ2Wf1!sB&!wH+!sn$d!#9/$Xf:O2!#91e!#3k-1jQ6!#3i,!~C3!z-$e!}R,N!~C&f!~C&g!~C&!sI1!~C/h!~C$eQ6g!sL3!~C$i!~C,eQ6e!~C'e!~C,eQ6e!~CGfQ6i!~CfN!tl&!~C'N!~C>EO4Q6h!~C0!vO$j!~C0j!#Bm3!~h$k!~P0k!~P/5O!$;gD_O1S6l!~C0l!~C;U!#S-'m!#BU~!#BU,!#B?16N!#B%S!#Aw+?!#Aw2Y!#Awf!#OZ/NQ6:O2!#B#+N!#B#%?O2S6nO3Q5P!sS,O!#Am%o!s9$!#?m'f0Q5U!#AF7lQ6o!#B/$!#?y'!s9$!#jG%!&ZJ$6p!#@+-m!#H%'!tg$5UO4f2!sx,n!sE&Q!sE&Z!#kq$6Q!st$S6q!#@v,!sQ&R!sQ%6S!sI&r!#@a-!uQ'S!sK&!tZ/2!#D]&T!tZ,!#Ac+!t8,2!#T#&U!sk&!t003!sC&V!t0,f1!#@R=!#k-+!#@R71!$KY3!x',O!#TT%s!x-$f0O!$Nf$9!#EM,Q6n!u>$!#5E2OO2S6t!#4T+O!#5E%u!#5E%!&82%!sI2!#5E-wQ3iQ6tQ6v!sL3jO2S6x!#5E+tQ6t!#5E&t!#5E+tQ6t!#5EFuQ6x!#5EeO!tl&!#5E&O!#5E=FO4Q6w!#5E/!vO$y!#5E/y!#@b']!#58/]!#@b:PO!#a'F!#@'%!st'_!#5B:V!$G?-!#Pn~!#Pn%n!#PX0!$At$O!&e]$6zO2!#5OIS6{Q1!#PU/!$YH%Q65Q!sn%!#>L&|!#5\$Z!#5\m3\!t8$s!t8$S6}!#5H'6JQ!#5;-n!tI%P!#5=&p+01U!}0,P!}0&~!sn%70!}37lQ6}p+02NO4g02ODp!#<c&Mp+02Lp!#Xa&Jp+02Ip!#h]&Gp!%,^$M!yL,S7!%/6$p!#srNp!#~@?p!#sjI!#Ah&p!#8^$~fefNp+01jfxf2!#S>+P!xB/p!#Q<$pO2S72!#cU'!|Y$!#Of,1S73!x\%0122!$u>&!v}&7!%Zt%TQ1>Q71O2S74Q!#N^$P!#4z2!v?$5!#41+P!#4z$76!#4z$77!#4z$!sI2!#4z,78Q3iQ75Q77!sL3jO2S79!#4z'75Q75!#4z%75!#4z'!s=$!#4zE76Q79!#4zeP!tl&!#4z&P!#4z=GO4S7:Q78!#4}/!vR$;O1S7<!#5$+7;O!w0$=Q3~!$<S'7>!sG&5N!#5-:Q!#5-7S7?!#513!#Bt$S7@!#54&m!#54:W!#54<S7A!#57;6bQ!#Jc&[!#JcjS7BO6f6f1f0Q3A!{L$9g02PeS7CQ18!&pa0!%49'S7Dg02QHS7EQ18Q7DO2O3S7FQ!s[&sQ!s?%1s!s?%GO3S7H!t/+Q!t&,!$C+'Z!t&,I!sd&7I!sd%JQ!sg%K!sg7!&t<'@!#ks$7L!so,M!so'M!so%N!so&O!so:!s%$!sg/P!sg'!$r5$7Q!sg&R!uA92j!s]%S!s]'S!s]%T!s]&UQ5FO2S7VO2S7WO2S7XO2S7YO2Q3AQ7HQ7YQ5Ff0Q7H!t+'F!s/%f1!si$Q!$L6&S7Z!sM%7HQ5P!sP'9Q12Q18p-0f0Q!'GE$1Q5FQ2:Q5Fn011220003!#\%%!s'$i2b;bv_unsignedi2c8bv_is_wfn101128!%FE$12b12ci2d1e!}g$dS7[Q57Q7Gf0O6Q5Fg02R;!u4$O2S7!$EQ$Y!sQ$;f0!$#w%;n2002!sz%!#DF$!u&$!uW$0!uW1!sV$8Q7GO1S7]!$@Z$19Q7G!#6[$!$F'$;!#D}%0O1Q7Y!vb$KQ7X!vb&K!vb'JQ!vL%KQ7K!vL'JQ!u62Q!u&M7]Q!tO7X!tO$OQ7W!tO&O!tO'N!tO&OQ7O!tO'N!tOuW!tO$RQ7V!tO&R!tO'Q!tO&RQ7R!tO'Q!tOuV!tO$UQ5F!tO&U!tO'T!tO&U!sE$P!s:'!tOr!tF$!tI$n!#dL&0!sE,S7_n21!$Jv1!sI+!t=$!#KY,!$K^2!sF~!sF$<Q50Q3CQ19Q5S!#?0'3O1d!#3r,!#6_&2l!#3h%2l!#3h$`O3S7a!sP-JQ!s:%b!s:-N!s:&c!s:-Q!s:&!t4/T!s:&e!#4]%fO2S7gO2S7hO2S7i!#4]%aQ7i!xV&a!#4]5`!#4]/j!sM%7a!#4]Dg02RZS7k!s>%!s-;!#5,&i2e1pn0112e0003!v|$!w%&S7l!x~%!sE/12e!s'$00S7m!sE?!sBB!#6M0!sA'!#625!xL$d!{O$`!{OO1!#5v3`!#5v5`O1S7n!#5v+`!#5v$o!}S5i!w{$bQ7h!w{&b!yB-!we$bQ7b!#5v+!#9D;!vt$!uuRS7p!ux[7nQ!uE7h!uE$cQ7g!uE&c!{M-!uE$cQ7c!#6l+!uE=m!x<~!x<2!uB:g!uB$dQ7f!uB&d!}U-!uB$dQ7d!#7_+!uB=!|CB!|K-!s1'!|S$!{O2!|Q,!|+[!sBw!wj~!wjFf!wj$eQ!#:z'e!#6,,!wj$e!sE$!#:z'!{Ws!#:[~!#:[lg02S?!#:]0!#N_$7<Q7=Q7>Q!#MP17@Q!#La>{Q!#Xx&[!#Xxm6JQ70!#g71Q!#ZJ%!#R<$hQ1i!w>$1!'IP-!#Ow%O!$zC&!#Y1+72Q6z!#c-/56fdfRfMf\p!%n-$!#VM0SQ6]f0!sn/]Q74Q7BO6!$+?%34!t['ff0Q5HO2S7qQ1nQ6]!$nC%!sb%!w#`!#TO%!$|''M!${p1S7r!${s2!${=%!s632Q4SO4O4S7s!#y6C!$u4?!$w~$k!#_W%S7t!%?hf!%@}$bQ4lO3S7u!t'+v!${OI!$2z,1!'{:-!$n9-4!s2-@Q2[O1!s$;S7wO2S7x!$DA&H!#CL$yQ4`Q!tk+!$v#J!x2'SQ3Wf1O2S7zQ1Sf2Q1nf1!y@&S7{!y`%Q7w!ya&|Q1nf!'QH$S7}!#W+0!$t=-!}4%!&3,+2XO2fwp+01^O4S7~!}KgSQ5I!{@$k!t^%80O2eQ1!&4g+2K!&4g%S81fWO6!{Zf!{?-!zpE!zCE!y`a!$tg1!$t|14Q2k!yc=O1S82O2S83!s}'jO2S84O3S85!yh_7zQ!yM+82!s}&6Q!yC?Q!x~k1fQ38!tA&7Q!x~%!#5m-!$xZ$7qQ3!%|Q%87f0!#5jj!$OY2!#58$!y:'g02TYS88!#4:T!~?%8!#mb+!sS?!x&&x!$-~+!x$:!v&'|Q8!$zC%86Q7wO2O2f0!wTf!$|e%I!w1-Q34O2O2eQ!}D&!w`51fQ36!x-&9!$w&$!wu%6!wk~!wk-Q!wfW!}R/5LO2S8:Q84O3!wO0!xQH:!w|K5M!wq$!x/&5L!w|r89!%&h'5I!wC&!w|'fVOmg02U=S8;g02VSS8<Q1Vg02WkS8=Q1V!{R$YDS8>!{_'Z_!$@u0g02\<O3S8?!#ec0!%%A'B!#4X2@O2g02]US8A!%8Y$^lS8Bp!#sE9!#s6$p!#r[V!#rG%fep!$56$~p+01mOFO2!$hj+!#t`L!#tS~!#tS1!$h`$!'FE%!#?T?@!#8u0@Q17O1!s$@2S8C!v5$!$i^%m!$i^-!}}$:Q8?!s+$;Q!x}$Q!xx&Q!xs,`MS8D!sD$0!x1%adS8E!s7%g02c;S8Ff0g02dZS8GQ8@Q1OQ3!&3k$8H!xn$e7S8Ig02fSS8J!'Go$0Q4qg02gnQ8<!t;'O2S8Kg02iGS8Lg02ieS8M!%WL&8Ng02jBQ8@O1S8OO2Q!td-Q!t_-k]S8Pf!~s$Ig02m5S8!$;,$!sD$nRS8R!tB-g02okS8SQ!$`u$O3S8T!$oB$O5Q!sP0Q!sK%0O2O3!#bO'20000i2f1!'c#$fS8UO5Q!{S$Q!{N%Pp!$'8&!z=,!z-,!y`U!yL%fg!#},$!#L;$RQ5p!%ww$o!{X1!tK7!{b8!#}:+!&tW$!}<%Ep!{l~022!{b$21Q!zd$20!zd&o!&g'0012`f0g031FS8VQ1zO1g032dO6!zt<!y18Q8FQ!sf&Q8HO2Q8IQ!zL&!w{4!vQ7!~~,!ujU!$#q$ffp+01kQ7!wq$n!wq1!wlGp!%Ok$M!#zK+p!wl~!wl'p+021!wq%0!wq%1o!wq&!&y}/!$%-%!vz$!#T#$8GQ1{g034YO2S8WQ8HO3!#>|%8H!s+$!x/Zf0!x-ARp+02Qp!{h0!vk,!v;U!v#%fip!$<v,T!}''21!x81!tK7!xG8!x8,T!so%!#9y,p!xG|OOS8Xp+023!}-&2!x;%21!}-42f1Q8Wf0!|y`WO2S8Y!wt?!vJ7!{\,!ucU!w[%fhp!$B3,S!wt+0!wt1!woGp+02I!wt,S!so%!wo~!wo$p+023!}-%2!wq&1!wq&0!wq/g0366S8Z!%,T&0Q1wg037SQ1zQ1{Q4qQ10g0391S8[g039NS8\!}O%9lO2Q1s!s'$Q1|!#:u0S8]O3S8^!sd%;ES8_Q1EQ4YQ1w!s{$x!s5%O2S8`Q8LQ8Ng03<]Q8[Q!t/'=;!t/&O1S8aO2S8bQ!sm%10Q4Yg03>VS8cf0g03@5S8dg03ANS8eO3!tE%BjS8f!tE&4cO3S8g!#=5$S8hO5Q8g!u&1Q4YQ!sV%!tr&wg03DAS8if1O1g03E\S8j!zm&1!s;$O3g03F;S8k!s=%f1!#=v2S8l!&#?&O!%q%$!#7v$!sV$Eg03FZS8mQ1KQ1Lg03GaS8nQ2Of1O1Q!yl%2!&Bs%g03I;S8o!s:$f1O2!{h&Up+02Tp+02Sp!#3H&!zH,!ypU!y\%flp!$IA,W!$9}$8pp+024f2f0OHO2O2S8qi2g3ms!#hq$gi2h2st!s2$h!#@c&r!%47>!#6kr!$<f'21!#6n%!%473TQ6^!%47SX!%47ES8sQ2>Q!#5w&!u4%!#5w5S8tg03JY!xq%!{t,10O2S8ug03L>S8vf0!#5^-3g03M\!sM,w!{q,!{R$O3S8!sl&Q8Yg03PJS8yg03QhS8zf0!{#$SBS8{!s~2O2!#Gy&Q8uQ8NQ!}`,0g03T^S8|!zh%V5S8}!sb-f0O3O2!|D-0!&/k+O5!s;,0!{z3!y0'~O5!s?01i2i1!%Nz$i!|3%8rQ8tQ8v!s4&!u,-S9!u%$3mQ4qf0O2S91Q1L!u<$v!xw$!sT0f0O3!w/$!sH-2!sH5!%<4+!v-&f1Q!w01Q!w'-Q8yQ8z!x[$O1Q8{!xe%!vz4!u]5!sO%!xl%!~Z'Q!~U36!&NJ&!~P%6!~P-Y!zP$p+02Wp!&<A&!|W,!#>GT!|R%f!~;$!&`V&[!~P%!%Zb$8!~P,!~F%!~@/!#;U+!tW$!#4=6!#;n2!#;U+X!#;U$!#SZAp!#;ng!#;U$7!}O&6!}O&5!#;U-i2j1!%^H$jf!yf11!z<23Q4r!}K$WS!yJ+p!$W{$!xFA5!xF15!xF-!xA2!vh$!vY,!v%U!um%f!t6$4!xF&Z!#@Z'7!xC%S94!xF9S95!xI,!xDGp+02M!xI,W!t5%!xD~!xD$p+027!xI%6!xI&5!xI&4!#6r,96O6!uN$j!xE&93g03XoS97O3Q!#A7/!~C:2!~C+!#3@0O2S98!~F$p!xn71E!#98$5!xd%3AQ2Wf!#@f$S99!sK'0f!$Nd%g03YOS9:!tC&!+<a$9;O!+^#&!zQ%!tU$5!zQ2<!zQ$!su$Bg03ZFS9=O1g03[>S9>!sw,Q9;O2Q2BQ9=O1O3O!%bP$!xu%S9?!xx7@Q95Q96g03\6!vH,8YQ9!wF$2Q9@!sE%]RS9AQ1V!uv&8=!s2$Yf0O3S9Bg03^kS9C!vB$LQ1B!#I}%IQ8Jf1O2g03`AS9D!#Xz%S9EO3S9F!#J_=Uf!v>$G!#J2/!#5v~5Q!#5i%OF!t~%cS9Hf3f!vZ$I!+IU,12Wi2k3rsp!s3$k!|q'!v8&9BQ!u~5y!wk/<f1O3Q9EO3g03b9S9J!vv,!yn$p!#In&7!yq+!yg6Q!yb+7!yb%K!yb77!yb2L!yb-!y>$Q!yX+7O1Q9K!yX6!wC%Zp!wH5!#3:+!~bU!~N%fqp!~?$!#4s$\!#:;%Mp!w_$!#:;1Q9I!%pr&!wN%!wG2!zg$cM!~J'!#Pm'Q8U!#Gy~!#Gy'!#Gl%OFQ96f3O8Q8m!y'3!{Z?!{S2!w6~26Q!w%&OFO2S9NQ!{H3!vx1!$/+$!~T-!{#$!uGD4qQ8KQ8LQ!#f/$1O2Q!#ez;Q8Pf1!#39%!#ep&!#eA72!$^R%!#Eb%T!#NT19OQ9NQ9Hf4!sP$!uK6!u?02!u?+!}e7!{x$L!}e+Q!}`89!vg%!}`H9!}`%PO2S9Q!}c59!}c0!}`=9O1Q9P!}`1S9R!}c-\p+02[p!y]0!{c,!#=QT!{^%fsp+028!}c&^!}c&!zS$;!}c5Hf5!wt'!yo5f0!wK,3!ydH9O!|,0]p!u]5!#B<+!#ENT!~=%ftp!wN$!uX%_!uX&!vS$<OFO2Q9Hf7!yp;g03eGS9U!uP,5!yu@:O!#?_&:!#7L1V!z2+S9W!z59<!tb%!z5H<!z5%XO2S9Y!z55<!z5J<O1Q9X!z53Z!#?E$[!w^&_p+02^p!wh0!#4o+!#vlKp!wh'!#7#$fvp+02;!w^&a!#Fj'>!z578!z5;f1!y~'Wg03eb!uN&;!wN+;!wN2\f2f1f0!'&p%!#@g22O2Q!#@b$!&3u$!#D1$1!#D1%]!wW,1!wW3;!wW%^!#=H09\!wB=;O1Q9^!#=34!$l&$!ti43!ti+!v%$Q9[!y\9!{\$>!#F@-4!#a1%!u2'4!u23>!u2%_!#?T6>!y`J>O1Q9_!#?Q;ap+02`p!yd0!#4v+!#tnKp!yd'!#;P$fxp+02=!yZ&c!~:&!t5$@f4!y]5:!&1K$f!#FQ55!v}+4!xh-5!vY25!vY3?!vY%a!vY7?!vYJ?O1Q9a!vY5f8f7f6f1O3!#=#K6!#=#B6O!#=#E7O2O3S9b!#{g?6!#{g4!#7t/cp+02bp!xj0!#8'+!#pKKp!xj'!#7~$f!vP%!x`&e!#3<'B!#7q&=!u4$7Q5P!v:$!v7'7O2S9cQ97O2!s>$!vn@f0!v^<8!v^G9!#@_0!sH68!v[Bep+02dp!ve0!#7$+!#U3Fp!ve0!#6{$f|p+02A!v[&g!|=&!t5$D!v^'?f9O2S9e!#ry%8f0Q97g03gWS9fQ9cO1!#s+>9b!u=0!u82!xw$!#9:+!u8P!xw$!#=w$f!|l$@!u=&f!u=&gp+02C!u='>!w%$7f0!#5{&!vu~!vu'!vh&f8OGQ9eO3Q!#Se%!tI$!zn%p!tN0!#5a+!#ZRKp!tN'!#<B$f}p+02!+BB%2h!{u+Ef9OG!#8h2!|P$D!#8h-:!#551:!#552D!#55$hO2S9i!#584D!#58IDO1Q9h!#?M2j!#8n,!x+$!vB2!#8}+!#c4Kp!vB'!#8x$f~p+02C!v=&i!y@&kp!vY$:!#_9$l!#8q0@f:!#FI$mQ9lQ9U!v],!s'%!v]/;!v]2;!v]3E!v]%mO2S9n!v]5E!v]JEO1Q9m!v]3o!#C+$p!v`&hp!ve5!#6x+!#c11!veF!#<_'1@p!xY$!vc%j!vc&qp!w#$;f1OHS9rO!%-M$!vB&2Q9UQ9pQ9rf5f0O4O4i2l2Hp!w,$li2m3ms!,?y$mO6i2n4Hk''pB212ni2o3Hk!s3%!$^-$oi2p2H!$67$pi2q3Hd!sb%q!%>P>!&b^$r2Hd!sR$r!#^]$!s+$kO4i2s2Hk!s4$si2t3Ha!#u`$t!%?KB!y?%O6O9Q!#as'9?!|u+f!}4$6!y;/3!y;23!y;36!y;%s!#?%66!y8J6O1Q9s!#B\;!#_L~!#_L'f3f1OHO2!#qQ4!#<r%4O2S9t!#tc-Q8|!vb$!#tY/4!#tY35!#tY64O3S9u!#<20f!#qaC:!#lA0:!#lA,!#Q5~9Q!#Q$%!#qT>f2!'ev'Ef4p+028!$5^%!#W<$!uo$!ym'7!ym27!ym3:!ym%v!#KW1V!y[=:O1Q9v!y[5S9w!vA~!vA57f5OHS9x!ya>8O2S9y!yaD8!ya49!ya78!$+839zf1!yaC>!ya1>!ya-!#L\~=Q!#LO&!ya>S9{f6!#Ww+012h!yQ,6!yQ26Q9QO3Q!#\\~!#\\1!#\O&6f4!#38$KQ9wQ9x!x^09!#S+$Q!uA%!%9@$2Wf9!u429Q9YO3Q!#W[$!u4&!wA2!zu$!#5Z+!wAP!uH$!#5U$fwp+02<!#;O%b!#BK'?f:f8OH!zY&;!#K$$!$$r+!s<$<O2S9|!$$j1!s@$>O2!$$_<!{FB?!{F4@!{F7?!$'\3!#Dc$!{FAE!{F1E!{F-!#?R~+02DQ!#?E&!#6+>=O7i2u2E!#[V$uf!w71=O2S9}!#5C%!$7m$!#<I'M!#=|$!sC&Sf2!&m6$1!~X$~Q3p!sO,!$6|$4rO3S:!%P9&:0Q1S!#sN$!s8%g03h7!sz%f!&Vd-!&CO'!u$$>!s+$?!t\&9~!u,$>!s+$?f0Q1sf?f!w8$S!s2$!%/v$2Wf@!{W2@!#882CO1O1S:1!#?#6C!#?#ICO1Q:1!#8J2!zS0!zKCA!zK4B!$;U,!#Dq$!z0AG!z01G!z0-jp+02ip!z:0!#O&+!#@n6!z:A!~N+1!t,$!+`_%2l!~3+I!z:@?O7f6Q2WfA!wc%!%Mv1jO2S:!%W6$!#G[%3dO2S:3!%Mv$:!&f`$Q!sI2!%Mv,:5Q3iQ:2Q:4!sL3!t&$6!%Mv':2Q:2!%Mv%:!wy$L!s1%Q:2!%MvE:3Q:6!%Mvej!tl&!%Mv&j!%Mv=aO4Q:5!%Ms/!uK$7!%[r-:7!%j93iO2S:8!%\#-:8!%Mw:kO!&>+Oo!%i|&:9!%\9-:9!%N'931!%\9T!&m_&!$hq2!&x{5!$|D46!&xt'!&xS&!$|=_4_Q4`Q!&u2iEQ6a!&u26!&qk83!&qk$!$sxEI!vP&4tQ9]f3!w&/pB!$sd'If0!#4UOM!#4U3N!#4U0!%&h$!#4U=S!#4U0S!#4U+36p+035p+034p+033!yr$p+02np!#\m9!#DY6!#H5+!#4}'1Np+02!+V|%38!#4U'U!#4U?KO7fMf=f;O!&k`$!$mS_!sz$p!#~w&!#:&$AQ9iO3Q9j!#:?-BQ9nO3Q9o!w^PC!w^4D!w^1F!w^CI!w^1I!#95,lp+02kp!#9?/!wT,!#Ff1!#9?E!#Dg'1Dp+!&S0$p+02n!#Xk$::p+02K!wa@A!+6J+fD!#=h2G!$k]$!$^D'!sE2H!$k|%:;Q!#eA'!uX~!uX%!uK'0fDOHQ6c!#?P2K!#?P4S:<!#?S7KO1!uC,!&u,$!#?_,S:=!#?`Q3!yQ'9u!yG/L!yGCO!yG1O!~#-2p+031p+030p!}z'!v|,!}kA!w37!vw+!'n=$!+iG%34!~#+Q!#O5?:>fG!$$-/ui2v4POST!s4$!$ml%!xy&!xt2hp!#3|/!xtPQp!#M7-1Cp+02G!{S&m!u2+JQ:;fCOH!#;n&!zl1I!{3&2!yH3J!#ErIJ!yE/J!yE3!#B%%<Q:=!yKO!tt3L!}%'!#430!sM3M!sM'!z#1!wf%!~/%!uV+M!uVJN!uV/N!uV3!$F/+!uBLO!~~'?O3S:@!uHAP!sS'A!uK'!si$!t<$!$FZ1!tDAR!so%!s1%4!ub%8mf0!#<`$S:Bi2w3ms!{E%wi2x3st!s3%x!$`9%:C!}hCR!}h1R!}h-!#<d0!}w$!#<d$mp!#<dR!}w$!{z+1Mp+02Q!}h&7!{\+T!#8-?Jg03hW!x$&:@p!vr$:C!s>$j3S:DQ!$'A0!vz2:Ap!wb$4S:EQ:E!vl-KO3!t?&wfJ!#n_'!se3?!t?$O4S:FQ:F!se+JfJO3!#kp$Q:F!#k{$8mfJ!'?'$O7!#C,%!xgQS!xg,SO4S:G!t|-N!}W%!}N/!zF:T!|h'S:Hf!$SaCW!xw1W!xw-:p+039p+038!ww$!y%1!#PR1!#Wf+!y8<!#7u'1Rp+!'s@$p+03<!#>&%Ip+02Y!#7d@Jf1!#7d/mi2y2s'!s2$yf!u`':B!w9,2Q!ve-1fNO!#[g0:Hf3Q:J!#gX0!wlAU!wl,U!}U$2M!#3OCV!sZ,VO4!tM$!t_$5fR!t_2!xD;X!#3d&KO3S:L!#e+D[!xG1[!xG->p+03=!wB$p+03;!xL+6p!~E'!#A<6!x[<!~Y+!&3M$!''r%3@!~@+]!xDAM!#e91x!v<&4fQ!v}%8mfR!u`$!x$/L!}a3Kp!vF$4S:NQ:Mf0!$&X%wg03kLS:O!sb,!vz2W!vz'P!sy3P!sE%4S:Q!w6CZ!w61Z!w6-!w12:p!#LO-!w1Q!|f$!#6d'!+@%$!'/2%3?!w6+\!#6P?RQ!#631!uA$Q:N!uB+X!uB1XQ:N!uC+!u9,!~y,!#Nb+!u9K!~y,!#8w'!+Br$W!uC&=!uC+ZQ:K!uD1fR!#7U%!u/&Q!#4|;Q:QO2S:R!#5$~!#5$-!#4s%Q:PfROHS:S!#8h%n!tn-2Q9UQ:RQ:Sg03lh!z--!sH$fUf9f8O6f>!'Pg$O8f5!%W^$0129!s20!&V&0!#|Q8w!|`%i2z1un0112z!%]^$!s=$WO<i2{4Fre!%y,${i2|2O!'c2$|!t,Hu!s+$vfEf0f:f5O8!tiIf!'>D-1!%]G02!s|$2!t0+Q!#vo%}Q97O3Q!}~-f>p!$6E$!}PAD!y'1D!#R,,!$/T~CQ!$/G&!}C?<!}C8p+02B!u7+B!u71!u0$B!u:+!$6J~!$6J+?!}92<!}9/!sQ$!t}+A!t}1A!s:%2S:T!u$&!|^7!$:+l!$9w%f>f<OHS:U!}92A!}9+TQ:Ug03nN!s=&f3!}$'!z7%!|=$801020101!%g:$!z[+!sJ%!$/s%!&Fp'!{U;!}l7!$/??!y:/O<!s-$j!t^:j!t^%!#}y590!$w0F1oO!$Nb%!$x}1!$w0<!$y\&O7eO6!#@M0^!sE1!}R,8q!}U02!yE+3!yE13f!#yu+!}77!xy,!$0-E!$b71!%1h$fmp+!&Lx+X!#9_'5!$0G5wQ!%0S1!%0H$9tQ8aO2!%0%-Q8cf4Q8dQ8eO3Q!%/SIQ8if5O1Q!%/I-!$uC$!%/D'5!#yj2!#S9+f3!%+U>!#W76!|[,!$sPT!%5;+6p!$|{$!%+U3!'G|&Y!'CxX]!%+_E!#Hx+!y^%4!y^+!$xs16f5!y^+!$6u~!$6u+!$&c,!tQ%7!$Om$!sh$!$hA~!$hA'!$1h$!z}Fy!z}88!z}W9!z}29!z}19!z}>7!z}?!#a36!~d,!${cT!${@+!x+$7!z}6]Q4>!zsTa!zsG!$0F$!y+%9f8!y++!$7n~!$7n+!$/|$3m!xo$!+F{$Q4qQ97Q8a!%ve$!s4%4q!yQF}!%IB$!yP1=!yP0S:V!ySJ>!yS2>!yS1>!yS;S:WO5f<!yV?!$4%r!#5_+!~a$<!yV6!,0l%2!,0lX2!,0lFS:Xf;!$Ui&Q2M!x$Jf0Q!wZ7!vd&!sz0!#dT/wQ8g!x$9=!x$2=!x$1=!x$;f;!#^V6f>!#^%,=!#cm$!&&j$!#L-%!xe'!'X2?!$j>r!#>w+!xk$;!xa6aQ4u!xWTe!#39F:!#LX+4YQ4cf;Q:Zf:!#JM21Ef<f<!v\-;!#c],:!#c]'f;f;!sK+:f:!#cC&f;!#cB':!#cB%8!#cB9f?!t4->!#bm1w!y96A!y92A!y91A!y95S:[f2!xP?!#JXr!#8m+Cp!$]a$!xP4!&^v&f!~3Yj!~3H\!#c^2!#cX2Y!wO,2!wO-!|G&!wM-:[f3Q:\!#cW0fA!#c,&fB!sQ$!#b[%B!sc2!x25E!x22E!x21E!x27]f1!x2?!$@Br!}f,!}u$D!x26j!$7\'!x2Xn!x2H^!#cL;A!#cL'B!#cL0wQ:]fDQ:^!#c3+!#X-,!wM-D!wM2D!wM1D!$MN3:_!-a-<p!#XGu!#?n+!wU$C!wK6!$81&i!wK/S:`!wNMm!wNDS:aOOfB!#5{%!uv~!uvD!uN+:aQ:_fCOQfBg04!%KO$!#WW%C!sV,p+02if!sg$!#]&zf!#[~$p!'^x&jp+026f_fXfLf>f:f9OU!#bMj!#bH6Q8LQ9|!$rX$9fQ9|!$o$$a!&<C+!sP$vi2}2H!#XO$}!tBHl!sLH!#YI1!}</g041fS:bQ!/+~6Q1y!{&$wg043<!sI=zQ1{Q8]O8Q10Q!sr>!#Gv/bQ!tDA4Yg044V!sI;f0!#HF%8Q10g0461S:c!tH?4cO7S:d!#N@%9Q:d!#3>,1!#Ht$!sh>1wQ8lO7!se'!}&%O9!#[9%s!#[9&!#56,!'j6$!sC,i2~5MSPEC!x`$~!xf'!s2+~i304SLKBpB2130i314NUL!s4%1i324PRE!s4%2i334NUL1!s4$3!sp,33i343XS!yk$34!yq,33!s+$4!#_h<i354REST!s`$5!s`-5i364PRE5!s4$6!sh?73TPL!sg$7!tb-!s2$37i382T!u6%8i393TB0!s3$!+NK%i3:4TPLc!t4$:!{=?2129i3;3SSP!sS$!&Jj$7!sY7!+MU-i3<3GOT!sY$<!t-BWi3=5TP164!sU$=i3>3TPv!s3$>!sbC!uF'?2MI!sX$?!}[Ci3@2T!uC%@!sREA3ERR!sS$A!s9$!wY8!+PG/!#ey&!#eM9i3B3LOG!sy$B!#ezBi3C3LOC!sS$C!sSED4LO!wn&D!sTEE2S!wg%E!sREF3B62!sS$F!sSEG3SPB!sS$G!sSEH3AUX!sS$H!sSEI2R!v'%I!sREJ2H!v%%J!sR?2129fdfDO6i3K3Hf!{y%Ki3L3Hsp!s3$Li3M3Hlo!s3$Mi3N3PAD!s3$Ni3O3SLK!s3$O!ycC!sL$7!z1EP3SP!w_%P!u\EQ2CL!sR$Q!sRER3H!-o=$3R!sSES4Hen!};%Si3T2!uv&!'6_$ii3U1!vI%U!s7$>i3V2!v[&Vi3W1F!s1$Wi3X2t6!s2$Xi3Y2t!#5/$Yi3Z2t!~N%Zi3[2t!#61$[i3\3s11!s3$\i3]3s1!u$%]i3^2s!vb%^i3_2s8!s2$_i3`2s7!s2$`i3a2s!t<%ai3b2s!t<%bi3c2s!t<%ci3d2s!t<%di3e2!$:=$3ei3f2a!sn%fi3g2a!sn%gi3h2a!sn%hi3i2a!sn%ii3j2a!sn%ji3k2a!sn%ki3l2a!u7%!+8-$5i3m2!%pR$3mi3n2s!uH%ni3o2!$;V$3oi3p2t!sJ%pi3q2t!sJ%qi3r2t!zE%ri3s2g!s2%si3t2!z]&ti3u2ra!s2$ug047F!#Ec7Q2@Q1qQ1JQ1}!#G[1f1Q1ff1!#Kz6D!#GR,!s%;!#P>$?f!,ZA%f=!$bu'Nf;f:f8f=Q!/5l38O2f=!$DP%UQ1Vf9f=!/;>31f!sa%2S:ef<O!-{{,:e!&YJ2f<O!/L#1!#H~'!s+G12!xR%!$~T$!$f8$i!s8$U!#JPBf5!#NuD@ei3v5slack!s{$vi3w1!~C%wo").
Qed.

(* ------------------------------------------------------------------------- *)
(* open                                                                      *)
(* ------------------------------------------------------------------------- *)

Lemma gz_oflag_open_words : forall md cl ex nb, (md = GZ_READ \/ md = GZ_WRITE \/ md = GZ_APPEND) ->
  In (gz_oflag md cl ex nb) open_words.
Proof.
  ltac2:(KReplay.run1z (kr_t_GzBridgesF ()) [] "#$Z~p%1p%2p'2g0000S10g01nGS11Q!s%$g01LZS12g00;kS13Q10f3g048jS14O3Q12Q!s;,:CS15O3!s8-;]S16O3O2O2!sQ,4Q!sa14Q!s\-4Q!sW%g01M4S17Q10g04=8S18f5f4f3f2O4g04>QS19O3f0!s^&5!s{$g00fYS1:Q10Q14!s+$7!s+$8f0f6f5f4O4Q19O3i202mdpB0120!u`$!sM&Q14f0!sN-f5!sD2g01ngS1;f0!sJ,4!sJ2Q1;Q1;f0!sF'3g01SlS1<!tz%g00>GS1=g001oS1>Q!s%Lg002TO1O1S1?O1S1@O1S1AO1S1BO1!s$7S1C!ta/Q1;O4S1DO3!t}'Dg00B[S1E!s4$=Q!t\R3eS1FQ!tV%GO1S1H!tD%IO1S1JO1S1K!t]1L!s3/MQ!tF,F!t-4F!s/-!uU$S1NO!uX6O!slCFQ!s_9P!tML!u;$S1Q!sl7R!tMF!s_8S!tMI!s2%A!s\'T!sq7U!tRF!s_8V!tROJ!s\'W!sq7X!tRF!s_8Y!s_C?!sZ5Z!sZ-LO1S1[Q!{%NFQ!z_%\O1S1]!tb5!t2%^!y5L!{[&_!sl7`!v5F!s_8a!tML!u8$S1b!sl7c!tMF!s_8d!y0OG!s\'e!sq7f!tRF!s_8g!tRO\!s\'h!sq7i!tRF!s_8jg0098S1kQ10O1O3S1lO3S1mO3S1nO3S1oO3S1pO3S1qO3S1rO3S1sO3S1tO3S1uO3S1vO3S1wO3S1xO3S1yO3S1zO3S1{O3S1|O3S1}O3S1~O3S20O3Q!#8x&Q1MQ!#7T/Q1~!sE0O!sE3}!sE0P!sE3|!sE0R!sE3{!sE0S!sE3z!sE0U!sE3y!sE0V!sE3x!sE0X!sE3w!sE0Y!sE3v!sE0Z!sE3u!sE0[!sE3tO3g04?oS21!sJ'^!sJ3sO3g01VSS22!s9%O2O3!s$;!s^-9O3e!tJ-!#<_/g03XoS23O4S24!s\+24Q!xU$!t[,MQ!sE1!xU$!tV%24!tV%!sC-9O3ei211bn0112100020101!#?l523!#?l,!ts923!#>T$25!t2,5Q!zE4!sE1!zE4!sE2!zE3!sE2!zE3!sE2!zE3!sE2!zE3!sE2!zE3!sE2!zE3!sE2!zE3!sE2!zE3!sE2!zE3!sE2t!xc0^!sE3s!xc,5!z;F25!z;?23Q!z6%6!sW,6!z66!sE0!z6/6!z616!t;%!z11!z?A23!#GL?!z8$!z^A!sI$!z^&7!tZ,7!z^6!sE0!z^5!sE1!z^4!sE1!z^4!sE1!z^4!sE1!z^4!sE1!z^4!sE1!z^4!sE1!z^4!sE1!z^4!sE1u!xl0[!sE3t!xl,7!z?=!sW-!z=$!sw,!w}1!z=%8!sW,8!z=&!t0%8O2!sA/!yt6!yG6!#5#B!sI$!yG&9!t,,9!yG6!sE0!yG5!sE1!yG4!sE1!yG4!sE1!yG4!sE1!yG4!sE1!yG4!sE1!yG4!sE1!yG4!sE1!yG4!sE1!yG4!sE1!yG-9!yGE9!yG?!#4^':!sW,:!yG0:!yG/:!#4=D!s41f6f0O6i221HpB0122f0O1!#W'+5!#W'-5!#W'%!sE,6!sE/6!sE$!zY+f7!#VY/!#W9'7!sZ&!#W4$5!s+$!sY'0f!s]$!sY&!#W-$S2;!{X15f0!sK-f7!sD2Q1;f0!sE,6!sE5!#6^/5!|=45!#Ul-2<!v{,<!|=6!sE0!|=5!sE1!|=4!sE1!|=4!sE1!|=4!sE1!|=4!sE1!|=4!sE1!|=4!sE1!|=4!sE1!|=4!sE1!#>>3!sE1t!sE0^!sE3s!sE0`!sE3r!sE0a!sE3q!sE0c!sE3p!~$0d!sE3o!|v,<!#?b>!~23<!#?j9!yr'!~2%=!sW,=!yr6!sE0!yr5!sE1!yr4!sE1!yr4!sE1{!u}0S!sE3z!u},=!u}1!sK-!#:HB5!#HI2!}1:!#:H'>!t,,>!v=6!sE0!v=5!sE1!v=4!sE1!v=4!sE1!}14!sE1!}14!sE1!}14!sE1!}14!sE1!}14!sE1!}14!sE1!}14!sE1!}14!sE1!}14!sE1!}14!sE1q!yk0c!sE3p!yk,>!|jE!s_-!|h=!#;t'?!sW,?!yQ6!sE0!yQ5!sE1!yQ4!sE1|!u\0R!sE3{!u\,?!u\/!sI-!#J_P5!#J_$!#;#<!#J_1!|t7!#J_-@!tZ,@!vI6!sE0!vI5!sE1!vI4!sE1!|t4!sE1!|t4!sE1!|t4!sE1!|t4!sE1!|t4!sE1!|t4!sE1!|t4!sE1!|t4!sE1!|t4!sE1!|t4!sE1r!yw0a!sE3q!yw,@!|UC!s]-!|S:!#Kj-A!sW,A!y06!sE0!y05!sE1}!u;0P!sE3|!u;,A!u;,!sG-!#9SD!#Lu1!{]:!#9S'B!t,,B!uS6!sE0!uS5!sE1!{]4!sE1!{]4!sE1!{]4!sE1!{]4!sE1!{]4!sE1!{]4!sE1!{]4!sE1!{]4!sE1!{]4!sE1!{]4!sE1s!y%0`!sE3r!y%,B!{>A!s[-!{<=!#8i'C!sW,C!xg6!sE0!#[?$1!xg-!sE1}!tr,C!tr'!sE-!#NIQ8f0O6!#ND-3!#MF%6O!#MF'6Q!#L}26!#L}?6!#L}@6!#L}D6!#L}/!#gC+2D!v\6!sE0!|E5!sE1!|E4!sE1!|E4!sE1!|E4!sE1!|E4!sE1!|E4!sE1!|E4!sE1!|E4!sE1!|E4!sE1!|E4!sE1!|E4!sE1!#8|3!sE1!#Br3!sE1!#L}3!sE1p!sE0d!sE3o!sE0f!sE3n!sE0g!sE3m!sE0i!sE3l!|z0j!sE3!#sq&!}#'D!#NNF!s$'!sn-!#3%76!#NV/E!sW,E!{K6!sE0!{K5!sE1!{K4!sE1!{K4!sE1!{K4!sE1!{K4!sE1!{K4!sE1!{K4!sE1w!wV0Y!sE3v!wQ,E!wQ9!sS-!#=UB6!#P&D6!#P&/F!t,,F!wi6!sE0!wi5!sE1!wi4!sE1!wi4!sE1!wi4!sE1!wi4!sE1!wi4!sE1!wi4!sE1!#463!sE1!#463!sE1!#463!sE1!#463!sE1!#463!sE1!#463!sE1!#463!sE1!#463!sE1!#463!sE1!#463!sE1m!{?0i!sE3l!{?,F!#3jL!sg-!#3h<!#?k'G!sW,G!z}6!sE0!z}5!sE1!z}4!sE1!z}4!sE1!z}4!sE1!z}4!sE1!z}4!sE1x!w00X!sE3w!w0,G!w07!sQ-!#S&P6!#S&@6!#S&D6!#S&/H!tZ,H!wu6!sE0!wu5!sE1!wu4!sE1!wu4!sE1!wu4!sE1!wu4!sE1!wu4!sE1!#3t3!sE1!#3t3!sE1!#3t3!sE1!#3t3!sE1!#3t3!sE1!#3t3!sE1!#3t3!sE1!#3t3!sE1!#3t3!sE1!#3t3!sE1n!{K0g!sE3m!{K,H!#3UJ!se-!#3S9!#TV-I!sW,I!z\6!sE0!z\5!sE1!z\4!sE1!z\4!sE1!z\4!sE1!z\4!sE1y!vg0V!sE3x!vg,I!vg5!sO-!#?SD!#V&C6!#V&/J!t,,J!w#6!sE0!w#5!sE1!w#4!sE1!w#4!sE1!w#4!sE1!w#4!sE1!~]4!sE1!~]4!sE1!~]4!sE1!~]4!sE1!~]4!sE1!~]4!sE1!~]4!sE1!~]4!sE1!~]4!sE1!~]4!sE1o!zU0f!sE3n!zU,J!~>I!sc-!~<=!#>i'K!sW,K!z;6!sE0!z;5!sE1!z;4!sE1!z;4!sE1!z;4!sE1z!vF0U!sE3y!vF,K!vF3!sM-!#Y&`n20010!s#$211000!s'$!sFIi232nb!s2$3i242ex!s2$4i252cl!s2$5!$#y$o").
Qed.

(** [MuslSys.open_post] as a gz call's post. *)
Lemma open_gz_post : forall {A} (r : A) (O : list (gptr * Z)) (O' : A -> list (gptr * Z))
    (R : A -> GSt -> mem -> word -> Prop) c s s' m lo v ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv ms1,
  genv c s m O sp tp lo -> lo <= bv_unsigned sp - 112 -> frm0 fc -> O' r = O ->
  gs_p s' = gs_p s -> ghost_keep s s' ->
  open_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m v ms1 ->
  ((3 <= v <= 4096 \/ -4095 <= v <= -1) -> forall m', R r s' m' (cret v)) ->
  gz_post psegs genv gframe ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] (fp_of gaddr O) O' R r s' ms1.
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
    (the two separations [MuslSys.open_spec] asks); [br_open_owned] and GzBridgesO's [br_open] supply them. *)
Lemma open_core : forall (O : list (gptr * Z)) (P : Z) (path : list Z) (md : Z) (cl ex nb : bool),
  (md = GZ_READ \/ md = GZ_WRITE \/ md = GZ_APPEND) ->
  call_contract psegs genv gframe (gzio_callee_pc COpen) (cstk COpen) O
    (c_open gops path (gz_oflag md cl ex nb) 438) [] (fp_of gaddr O) (fun _ => O)
    (fun _ _ m sp a0 a1 a2 _ _ _ _ _ =>
       cstr psegs m P path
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
  change (Z_to_bv 64 0x246f4) with (wz (gzio_callee_pc COpen)) in MSPEC.
  pose proof (impl_ebind_enode_inv _ _ _ _ _ MSPEC) as MS1. clear MSPEC.
  set (POST := open_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo m) in *.
  set (cont := fun v : Z => if (0 <=? v) && cloexec fl
                            then ebind (enode (NFcntl v) (dec_rz zero_ok)) (fun _ : Z => Ret (Ok v))
                            else Ret (Ok v)) in MS1.
  (* the model *)
  unfold c_open. cbn [gsys_open gsys_fcntl gbind gret gzops].
  apply implM_bind with
    (Q1 := fun v st ms1 => gs_p st = gs_p s /\ ghost_keep s st /\ (0 <= v -> 3 <= v <= 4096)
             /\ impl psegs (at_node psegs) (cont v) (epost POST) ms1).
  2:{ intros v st ms1 (Hp' & Hg & Hfd & Hc). unfold cont in Hc.
      change (negb (Z.land fl O_CLOEXEC =? 0)) with (cloexec fl).
      destruct ((0 <=? v) && cloexec fl) eqn:Ecl.
      - apply andb_true_iff in Ecl as [E0 _]. apply Z.leb_le in E0. specialize (Hfd E0).
        pose proof (impl_ebind_enode_inv _ _ _ _ _ Hc) as Hc2.
        apply implM_bind with (Q1 := fun _ st2 ms2 => st2 = st /\ evt psegs (POST v) ms2).
        + unfold g_sys_fcntl. replace ((F_SETFD =? F_SETFD) && fd_rangeb v) with true
            by (unfold fd_rangeb; rewrite Z.eqb_refl; cbn [andb]; symmetry; apply andb_true_iff;
                split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
          apply implM_bind with (Q1 := fun _ st2 ms2 => st2 = st /\ evt psegs (POST v) ms2);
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
        assert (HE : evt psegs (POST v) ms1) by exact Hc.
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
             /\ impl psegs (at_node psegs) (cont v) (epost POST) ms1).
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
    owns lies below lo, read-only bytes lie below the image's writable window (0x2c000), and the caller's frame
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

Lemma ro_addr_low : forall a, 0 <= a < 2 ^ 64 -> ro_addr psegs (wa a) = true -> a < 0x2d000.
Proof.
  intros a Ha H. unfold ro_addr in H. rewrite wa_unsigned in H by lia.
  destruct (find_segment psegs a 1) as [seg|] eqn:F; [| discriminate H].
  destruct (find_segment_spec _ _ _ _ F) as (Hin & H1 & H2).
  unfold psegs in Hin. rewrite ReproOSegs.rosegs_rec in Hin.
  cbn [In] in Hin.
  destruct Hin as [<- | [<- | [<- | [<- | []]]]];
    first [ vm_compute in H; discriminate H
          | cbv [seg_base seg_size Z.of_N] in H1, H2; lia ].
Qed.

Lemma open_place_sep : forall c s m O sp tp lo P path,
  genv c s m O sp tp lo -> lo <= bv_unsigned sp - 112 -> bytes_at psegs m P (gz_bytes (path ++ [0])) ->
  ((exists p n, In (p, n) O /\ gaddr p = P /\ zlen path + 1 <= n) \/ ro_bytes psegs P (gz_bytes (path ++ [0]))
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
  call_contract psegs genv gframe (gzio_callee_pc COpen) (cstk COpen) O
    (c_open gops path (gz_oflag md cl ex nb) 438) [] (fp_of gaddr O) (fun _ => O)
    (fun _ _ m _ a0 a1 a2 _ _ _ _ _ =>
       cstr psegs m P path /\ (exists p n, In (p, n) O /\ gaddr p = P /\ zlen path + 1 <= n)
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

(** [GzP.GzOpenP.open_cspec]'s form: the path in any place [GzP.GzLibP.str_home] names.  GzBridgesO's
    [br_open] is this at open_cspec. *)
Lemma br_open_home : forall (O : list (gptr * Z)) (P : Z) (path : list Z) (md : Z) (cl ex nb : bool),
  (md = GZ_READ \/ md = GZ_WRITE \/ md = GZ_APPEND) ->
  call_contract psegs genv gframe (gzio_callee_pc COpen) (cstk COpen) O
    (c_open gops path (gz_oflag md cl ex nb) 438) [] (fp_of gaddr O) (fun _ => O)
    (fun _ _ m sp a0 a1 a2 _ _ _ _ _ =>
       cstr psegs m P path /\ str_home gaddr sp O P path /\ a0 = wz P /\ a1 = wz (gz_oflag md cl ex nb) /\ a2 = wz 438)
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
  impl psegs (at_node psegs) (ebind (enode (NUnlinkat (bytes_of GZIO_NAME) rmdir) (dec_rz zero_ok)) k) (epost Q) ms ->
  (forall v st ms1, gs_p st = gs_p s -> ghost_keep s st -> impl psegs (at_node psegs) (k v) (epost Q) ms1 ->
     evt psegs (Qm v st) ms1) ->
  implM psegs (g_unlinkat GZIO_NAME fl) s Qm ms.
Proof.
  intros rmdir fl k Q s ms Qm Hfl H K. unfold g_unlinkat. apply implM_get_bind. cbv beta zeta. rewrite Hfl.
  destruct (unlink_guard s (bytes_of GZIO_NAME) rmdir) eqn:G; [apply implM_unr|].
  apply implM_bind with (Q1 := fun v st ms1 => st = s /\ impl psegs (at_node psegs) (k v) (epost Q) ms1).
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

(** [GzH.HarnessTop]'s [REMOVE]: musl's remove of the harness's file, unlinkat then the AT_REMOVEDIR retry on
    -EISDIR. *)
Lemma br_REMOVE : forall (O : list (gptr * Z)) (P : Z),
  call_contract psegs genv gframe remove_entry 32 O (remove_path gops hops GZIO_NAME) [] [] (fun _ => O)
    (fun _ _ m _ a0 _ _ _ _ _ _ _ => a0 = wz P /\ bytes_at psegs m P (gz_bytes (GZIO_NAME ++ [0])))
    (fun _ _ _ _ => True).
Proof.
  ltac2:(KReplay.run1z (kr_t_GzBridgesF ()) [] "#&A{p%1p%2p%3p%4p%5p'2p'3g000NS10g009XS11g00:8S12g0000S13O2O1S14Q1!sP$nS15g001QS16g001oS17Q!s%1g002TS18O1O1S19O1S1:O1S1;O1S1<O1S1=O1S1>O1S1?Q!s%|g0039Q!tt$3eS1@!tk$!tc&AO1Q1?O2Q15Q16Q1<O1!s8$g004JS1B!s>'!u-$CO1S1DO1pB1!v0$Eg004lS1Fg006FS1G!v9%7_S1Hp,4CE__p,4RN__f2f1f3fVfSfQf0O9g00;PS1Ig00;kS1JQ1?fLg00<ES1KQ1>fVO2O3g00I]S1Lg00ADS1Mf4fVg00Fig00_oS1N!t>%UXS1Og00B[S1P!s9%MlS1Qg0098S1RQ13O1O3O3O1S1SO4O2Q1IQ!tC%MQ!t>%WO2O3Q1LQ1Mf5fWQ1SO4g00>eS1Tf!sx$OS1Ug00?AS1V!tp&g00>GS1W!vU$S1XO2O2!s~$3g00KRS1YQ!sR%WO2Q1WQ!xg%ZO2Q1Q!uT$NJS1[f9O1g00O]S1\Q1GQ1M!sg$4@Ig00RkS1]Q1GO1Q12p,2DSp,2ISg00T?!w%+!s<'p,8strerrorp,9vsnprintfp,7d_init2p,9d_deflate!s<$resetp,8d_paramsp,5d_endp,7i!sY+i_in!sY'i!sY'5i_endO>S1^g04AlS1_p,3outO1Q1OO7S1`f7g00ZBS1a!uJ$GQ12Q1FQ!y23O2S1bg00[`S1cQ13fZfYfXfWfSfRfIfHfGfFfEfDfCfBfAf@f8f7f9f6Q1RQ11Q13Q13O2S1dO1S1eQ1eQ13f]pB0000!sD$GQ1E!{9%_SS1f!s@%!s+5S1gOOg00`LS1hg00aaS1i!t[+VfUfT!ta$QfPfOfNfMfLfKfJ!tq8?f>f=f<OOf;!yw%g04CES1jO2S1kf:g00dXS1lQ1?O1S1mf9g00e:S1nQ1MO1O7O7!|s%!s+/f0!zs&O!zs&Y!zs-8fZ!zs$Q1Tf6Q1U!z8&YO2Q!zW/Q!zR+!zE$!zJ'Q1[f<!zE$fYS1oQ1?!t1&^O2!s3$!zX,Q1`f;Q!xB3bQ!x&%^f]f\f[!vO$!v?7<f;f=f:Q!wo+a!wo'gOOQ1hQ1i!sj+!wA,0!wAMOOf?Q1kf>Q1mf=Q!vo-i202a0pB0120f8!zE4f;f:f<f_f\fZf9O9Q1Ig00g7S1p!sO1g00hZS1qf;O1Q1Ng00j2S1rg00kSS1sf`!vf$loS1tf<O1O3f=O5!st%nIS1uf=O1!s5%oeS1v!tT2=g011IS1w!sb$4Q1IQ1T!wy&]O2S1xQ!sB&2!sk$12bS1y!s:&g013>S1zQ1W!#83-{!s6'@!s%-!sB$O1S1|!s,%}O1S1~O2S20!t%'3[S21Q1M!wx%x!t\'!s3%!#6C$Tg0150S22!u=&O1f:!sA-6QS23!s8&g017mS24!#:3'?kS25Q1Mf>g00K5S26!u^&\O2g00_5!#<7&@!s/'A!u&%!u#$27O1S28O2Q1Pg00C;S29g018Gf0O1Q1RQ29O1O3S2:O4i214errv!xk$1!#8N-[!}U'19_O2S2;O3!ty%;>S2<!ur$!u3'<US2=!xc%TQ1xQ1zQ!vx&!vr+!tn$S2>!tq$2S2?O2!s$;!|a3<!|a<_!{w&XfW!{a8=f<f>f;!|a,b!|a5_!|c3!~=&`O2!#5-LOOf@Q1kf?Q1mf>!|i/f0Q!|43Q1q!{O%NQ1rQ1sfbO1Q1tf>!{x$?!{x$Q1uf@!{s$Q!{n4@Q1wf?!{i4`O2S2!sB+!x7%y!s5&Q!zx&Q!zs%@f=Q2@!zs+!s3$!zX&Q!zn/=!s<,3!s3'!zd'Q!z_%AQ!zZ+_O2Q!z4$2:O4!yf5^Q!yY&Q!yT%!tA&2=f>!yO%2@Q!y,A!v4$A!v4:AQ1wf@!v44aO2S2!sB+!v4-@!v44Af>Q2A!v4+!s3$!v47>!v4/>!v48BQ26!uF$!v,=_!v,2A!v,+?!v,&A!v,>!|23@!|2<cfbfaf`!{H$!{07Af@fBf?!|2,f!|25!sj'!|:+!|2&dO2!#>BLOOfDQ1kfCQ1mfB!|23ufC!xG:DQ1wfC!xG4dO2S2B!sB'!xG-C!xG4DfAQ2B!xG+!s3$!xG7!x]-3!wV+!xG1E!{U,c!{UAb!xN2D!xN+B!xN&B!xN@!v$6EQ1wfD!v$4eO2S2C!sB'!v$-D!v$4EfBQ2C!v$+!s3$!v$7!v>-3!s3'!v$2F!{I$B!uy?c!uy2E!uy+C!uy&C!uy<!{G3D!{G<gfffefd!z]$!zE7EfDfFfC!{G,j!{G5!sj'!{O+!{G&hO2!#BP3!{O<OOfHQ1kfGQ1mfF!{G3!x;3GQ1wfF!x;4hO2S2!{Y$G!x;1G!x;4HfEQ2D!x;+!s3$!x;7E!x;/E!x;8I!{=,g!{=Af!xB2H!xB+F!xB&D!xB>!u_-iO2S2!{8$H!u_1H!u_4IfFQ2E!u_+!s3$!u_7F!u_/F!u_8J!zt$D!uX?g!uX2I!uX+G!uX&E!uX:!zr3H!zr<kfjfifh!z0$!yp7IfHfJfG!zr,n!zr5!sj'!zz+!zr&lO2!#7S0!zz?OOfLQ1kfKQ1mfJ!zr3!wr'kO2S2FQ1wfJ!wr1K!wr4LfI!s[&lO2S2G!w|+IQ2G!w|8I!w|/I!w|8M!w|$F!w|?j!w|2L!w|+J!w|&G!w|<!uD'L!uD4MfJ!uD&mO2S2H!uD+JQ2H!uD8J!uD/J!uD8N!uD$G!uD?k!uD2M!uD+K!uD&H!uD8!z@3L!z@<ofnfmfl!yV$!y>7MfLfNfK!z@,r!z@5!sj'!zH+!z@&pO2!#6L0!zH?OOfPQ1kfOQ1mfN!z@3!w^$N!w^4PfM!w^&pO2S2I!w^+MQ2I!w^8M!w^/M!w^8Q!#5[+o!#5[@n!we2P!we+N!we&I!we:!u7'QfN!t9&qO2S2J!u7+NQ2J!u78N!u7/N!u78R!yo$I!u0?o!u02Q!u0+O!u0&J!u06!ym3P!ym<sfrfqfp!y'$!xk7QfPfRfO!ym,v!ym5!sj'!yu+!ym&tO2!#5G0!yu?OOfTQ1kfSQ1mfR!ym2!wJ%SfP!wJ&sO2S2K!wJ+Q!s=&tO2S2L!wT8Q!wT/Q!wT8U!wT$K!wT?r!wT2T!wT+R!wT&L!wT8!tt$R!tt&uO2S2M!tt8R!tt/R!tt8V!tt$L!tt?s!tt2U!tt+S!tt&M!tt4!yH3T!yH<wfvfuft!x^$!xF7UfTfVfS!yH,z!yH5!sj'!yP+!yH&xO2!#4O0!yP?OOfXQ1kfWQ1mfV!#;Q3f!#;S&wO2S2N!w68U!w6/U!w68Y!w6$N!w6?v!w62X!w6+V!w6%!tV%xO2S2O!w@6!te4V!te/V!te8Z!te$O!te?w!te2Y!te+W!te/yO2!tb2!xz3X!xz<{fzfyfx!x8$!wx7YfXfZfW!xz,~!xz5!sj'!y&+!xz&|O2!#3\0!y&?OOf\Q1kf[Q1mfZ!#AM4!v|/X!v|/Y!v|8]!#9P+{!#9P@z!w'2\!w'+Z!w'/|O2S2P!w-4!tT'Z!tT8^!xR$P!tM?{!tM2]!tM+[!tM/}!xR2!xP3\!xP;p+01@f~f}f|!wi$!wQ7]f\f^f[!xS+p+01C!xV4!sp/!xa+!xY%p+01AO2!~p1!xd?OOf`Q1kf_Q1mf^!x\63!wN+!vp1a!xF+!t]$!xIA~!vz2`!vz+^!vz-!u3&S2Q!w$2!tK4b!x=$Q!tA>!tc$!tD2a!tD+_!tD2B!xC0!xA3`!xA?D!wj%+01B!u6$!wZ$!w?7af`fbf_!xJ0G!xJ8!sy3!x^0!xV,EO2!~L1!x^?OOfdQ1kfcQ1mfb!#>R2!v|1d!xI0C!xI8!sY2e!sY0D!sY5!w_0D!w_2e!w_+c!w_2FO2S2R!wb>d!wb?H!w&%+01F!vO$!vl-!vQ7efdfffc!wh0K!wh8!t#7!w|8!wt,IO2!}g1!w|?OOfhQ1kfgQ1mffQ!#xN3f0!wA,g!{r$R!w7,!w10G!w12h!w1+f!w12I!{j2!sk-H!sk2i!sk+g!sk2J!sk-!wq3h!wq?L!w3%+01J!t[$!vu,!vN8ifhfjfg!wq0O!wq8!t#7!x,8!wq,MO2p!}39!x&?OOflQ1kfkQ1mfj!#6H2!vi'J!vi2l!vi+j!vi2M!vi0!sV'm!sV+k!sV2N!sV+!w?3l!w??Pp!vY$+01N!tD$p!vC+!uk8mflfnfk!w?0S!w?8!t#7!wS8!w?,Q!w?%!|bB!wS?OOfpQ1kfoQ1mfn!#5=2!v`$o!v`+n!v`2QO2S2S!vc&g01=o!#c>1pfofqp+01Up+01Rp+01P!xi$:!|='3!#5^/PO2S2T!}P$g01?PS2UO3!tA$WQ!#zG$VQ2T!|}/!sf$2S!~'&!sT&2VQ2S!xE5q!xE?!tp$Tp!wd$!tz'!wN,!vvCrfqfsfp!xT0X!xT8!t67Qp!xm6!xT,V!xT%!}JGp!xmHOOfuQ1kftQ1mfs!}06!w\1S!#:<'!v~,!sC+!wT$g02>oS2WQ10Q1DO1S2XQ1SQ2X!$/|%wp+01Zf0O4i221lpB0122fmQ1NQ1Dg031FS2YQ1OO1Q1PQ!#3a%CQ!yw%ZQ1R!s|$O3S2[O3S2\g04De!sV$O6!t1&vp+01YQ2\O4g04FH!tE,Q2\f0!#{o%TQ!w3%ZO2!u?$6!s3$g00LOS2]g00LoS2^Q1DQ2\O2S2_!#cI$!$$1'=O1S2`O2S2a!zD$2Wg01ZBS2bQ2_Q2b!t30!sh$c!t6,\Q2]f0!sx$!se%i231n!v'$3f0g01TmS2dQ!tN&!v-%O2S2e!s9'[O2O2S2fg04Gf!sK-Q2[O3O6!tK0[!uX/[Q2]Q2f!tI-g04HEQ1Og04IhS2g!|1$3!sh$yQ1Qf0O2Q1yf0!$-q&7!ur$!$&v$h!u2%41c!u2$4S2i!$'F0!$,E'!$/_$2jO1S2k!$,I+l!xT$3!$/u,7Q!$/f$!sF%m!sF-!su-!sn%n!sN,o!sN1!s%$!sF/p!t60!$+~$S2q!tL17Q!ti%S2rO1S2s!sD&!s/K!$@e&S2tO3S2uO3S2vO3S2wO3S2xO3S2yO3S2zO3S2{O3S2|O3g01TFS2}Q1IQ!y83Q2dQ2eg00EkS2~g00FJS3!yL$S31O1S32O2S33!x6$S3!$A|%!sk26!sn$eO1S35!u^$8!sf%6!xn+S37g01UDS38Q2cQ34!si213f0i251x!xQ$5Q36O1S39O2S3:!si$g01UmS3;Q2cQ2cg01VSS3<p-0Q2cO2Q1J!s1%Q2cO3e!uh$VmS3=!y~'T!t0$!t'&!s4$Q13g01WRQ1Tf1f0O2O1i261y!sJ$6!sP%S3>Q33Q3:g01X0S3?!su'!s%-26!t%0!s18!sJ$Q13Q3<!tE%XV!tP+Y9Q26!tP&4O2i271m!s]$7!}`%S3@!vA$!vF%!sg$!~K&Q32Q39g01Y]!~i$!t`+]Q2]!tX;b!si%!~y+!w6'1Q36Q3?Q2b!s%&!su'g01Za!sz&2]Q26g01[AQ2eQ35!sr&35O2Q2~Q30O1!xm'!sA&!x{+OBO<S3AOBQ2aQ2a!tT'!yk$B!#8S&aQ2aO3eS3CO<O6f0O4S3DQ!yQ$[d!yw&E!#3z$!tC$S3Fg01\IS3G!#8p+\O2S3HQ1ZO2S3!#4P%Q3H!#4N$1Q!s?&J!s4'Y!s`,^O!$AR$O2!$B^-S3Kg01]:S3LQ1{Q1~O2S3M!#4f$Q1{O2S3N!ss'~O2!s?&20!sl'S3O!s/'P!sN'!s\$QQ1fg01]bS3R!t$%f1O3!#=\$i282Ha!wc$8S3SQ!sS$!sd&!t%,pB1!sF$TQ!tj%2`O2S3UQ!t_+2`!t_,a!t_,V!s/'W!t#&!tO%2`!tO,!tI'X!tI1a!tI3Yf1Q3<g01^Fg01^l!uU'O2S3ZQ3NeS3[O1S3\Q3Vf4Q!s3%]Q3OQ1Rg01_MS3^O1Q10Q3^O1g01cAS3_Q13!s3$d=S3`!s3'gIS3ag01e?S3b!s;'ejS3cg01fIS3dQ3dg01fiS3eg01gmS3fQ!sQ&Q3cQ!sG$Q!sB$hQS3g!{D%i<S3h!zj$QO2S3ig02N]S3jQ!s<%2lO2S3kO4g01jiS3lO7Q!s}9Q!sx$Q3kQ!sc,hO2S3mO4Q3lO7O7g01m3!sb,eO2S3ng01mUS3of0f2!vj%nGS3pg01ngS3qO2S3rQ1JQ!s9$oGf0f2O2Q3qO3dg020!}^%Qf1O3S3sO4S3ti294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;!#<u'!uc$Q1yQ2l!u1$O2f0i2<7__arith!sT$<i2=8__sat168!s8$=i2>!s8'6!s8$>i2?!s8'5!s8$?!s>'@!s>'7!s8$@!sh'A!s>'9!s8$Ai2B4cstr!s4$Bi2C3SB0!s3$CQ!#>}$2iQ2mQ2|Q3DQ37Q3EQ3FQ3IQ3KQ3MQ3PQ3SQ3TQ3UQ3WQ3XQ3YQ!zD$Q!z='Q!z8/Q!z3&Q!z-&Q3a!xR9!xi@i!xi-mO2S3u!xi&!s^Bu!s^$!y>,Q3nQ3!wd%!v-%:!wp4m!wp&m!wp+!we%!vo%!w5%!wA/!w5/!w%%!vy%!vr4oQ2{!vr~!vr`oO2S3v!vrIv!vrUo!vr&o!vrspQ2z!vr~!vr`pO2S3w!vrIw!vrUp!vr&p!vrsqQ2y!vr~!vr`qO2S3x!vrIx!vrUq!vr&q!vrssQ2x!vr~!vr`sO2S3y!vrIy!vrUs!vr&s!vrhS3z!vu1wQ!s83v!s84u!s84t!s83!#Of%Q3zg04JI!s?%O2O6!s$7g04Jj!sb&1OO3eO2g0213g01M4Q1DQ2Z!#UN'3O1g04KK!#K2'[p+01Zp+01Yp+01Xp+01Wp+01Vp!#\E'!#[z+]O2S3{p!#\P?p!#flNp!#\H?!u,'fCfwfVQ1o!#M+%]Q1!$dH&{f0Q2\O4i2D1zpB012Df3!#Ib$Q3{!v$$L!uZ$]Q!#Rw$!#Wq'!uB$|!#QT+]Q!#Rb$}!#Ku%~!#Rb$!sI2!#RJ,40Q38Q3|Q3~!sL39O2S41!sO$Q3;!sJ$|Q!#Q~$3|!#Q~'!s=$O3eO3Q!#Qy<3>Q3}Q41Q!#QM^!#Pk$]!tl&!#Pk&]!#Pk&Q!#Np-!#NS$1O4S42Q40!#3$&!#N9,]O2S43!#Mx$44!#JR%43O2Q!#N-7_!#N-845!#3wH!ua%PQ3^g01`9S46g01`eS47!#IO$aNS48!v&$~!s%&30O1O1S49O1O2Q!sN$Q!sI+!#XC$!s6&30O2O3S4:O3g01b7S4;O2!#5:&O3!#Kv,bcS4<!so$!s+-!#5S%f2g01c_Q13f!y-$=O4f2!sC'O4f!#5|'O4Q!#LV+d[S4>!#6'Vg01i_S4?g01jFS4@!uO$kO2S4A!#65&1lQ3dO1Q!t/;!#7KX4?Q!t<%18O2S4B!t<&S4C!sa@g01kmS4D!vV$BQ!s/&A!#8?%!#V9+3O3Q4?g02N:!t?$!sE%{O2Q1>O3S4E!#86+!uV'!u?:!t_BQ4BQ3jQ!sw-O8O8!#93:i2E4__x1!|\$Ei2F4__x!#YG$FQ!}k,Qf1O2S4FQ1IQ4F!~l%f1Q26f2!uZ-!#3C&!#48'f!s3$yf!s?'!$rw112E!s+$Ff0Q35p+01gf8f9O4!#:T^O2O6f0fBf:fpg04?oS4G!u#%!#kg/Y!#kg%S4H!u8$9O1S4IO2!$t-'p!#g7$S4JQ1XO2S4KO2Q1TQ4JQ4HO2!#7V$Q2U!vA&26f0Q!sg'3H!$th%!#7Z$Q!#3r-44Q!~{UQ46!~I049O2Q4:O3Q!~29!~#04=!}gCQ!}bX!{H+7!s%H2r!#h4&!s$7S4LO2!};-9O2S4M!~QK!{v@M!}/$1lP!|+'!u/%!xC$NO3S4O!t53!svAD!ut7!#l4'@!uk-!s8+}!uo?PO2!su&4IO2O3!u|$!tb'!}s?!}k%!}c34Lf1!zi$f2Q1Uf1!$|3'!{j$4P!zd'f!$|M&!}L=p+01B!{u,eO2fTfz!}Va!}B'U!tV%4KO2eQ4Hf5O6O3f4O]g02U=S4Qg02VSS4RQ1Mg02WkS4SQ1MO1g02YDS4T!wf$g04Lj!#D/'1g02]US4U!%,]$NIS4VQ!#C}$!#D>6!#yN+!#CTPf|f{fCfwfzOFO2!#zF+!#EJL!#E=~!#E='OOf|!#F\$!}\1!#sw1!s+5@Q19!zo=!s$&2f{Q1mfz!#{Q-Q!w5+]p!v-5!uw,!uQQf}f|fDfxf{OF!xG$3FZS4Wp-!zr&i2G1v!zq$Gg0366!$$O,3g04OfS4XQ1OQ1QO2!}q$pQ1]!sK$3O2S4Yg0391S4Zf0g00L2S4[g04QDS4\O1O2S4]Q!sf$g04RdS4^O2S4_g03BjS4`!sm%f0O3n010!s#$2!#ir$H1r!}P$Hfz!tY$GQ4WQ1IQ1Jg03GaS4aQ1qf1O1Q1qf}O1O3S4bQ1Ig03I;S4cf}!}}$4QQ!{i$Q!{d&Q!{_&Q3pg02gnQ4R!s9'O2S4dQ4Zf2Q!u9$THS4eO1O2g02ad!sm$3g04U=!#{J'3qO2S4fg02e7S4gg02m5S4hO1O4S4ig02nRS4j!t1-g02okS4k!#D<%!ul3Q!}0$f3O2f0O7!#Jf$li2I3ms!#?H$Ii2J2st!s2$J!s+$GS4m!$,:>^p!yd5!|],!|7Qf{fzf|fy!$,I/!%1<-S4n!~+,!tH7!~68!#PP+_!$,L$!$-%Fp!~@cOOf~Q1kf}Q1mf|!}<,S4og04VUS4pg03XoQ1Q!{[&!y3%0Q4[Q!y-%Q4iQ!xM0Q!xH%!#JV%q!xK1!wu%f0fzQ4oQ4mQ3<!s|$ZQ1QQ4^O2O2f1!{Q,4bQ4cf~!#JS$r!{-?!tg&4!tgE4!tg%s!z485O2f2O7g03j3!t7$!|}&Q!|x%5!|x$!vc$!#A`$IQ4c!s5$f5O2S4t!tqF6!tqE6!{|5S4u!tq&7O2S4v!|&'!{x%f3g03eGS4w!tz,4!tz+A!~w%x!t},Af4O2S4y!t}F5!t}E5!}{<6O2f3O7S4zO2f2Q4wQ4yQ4zf1f0O4O4O4i2K2H!$-M$Ki2L2Hg!s2$Li2M2Hp!s2$M!uY%!~M/O:!y9-l!wh02!#5b$~!we+!yLG3!uZE3!uZ<4O2f1O7O!$:U03pQ4Y!zP,\!t&%_Q!#8<'4!su3f3!#4q>!w}$bp+01ap+01`p!#3Y/!#3%T!~^%p!zy$~!#4z/!%+I-f2O7f0Q!yQ&!{D>4uQ4vf4!u}%!y|'Cf6!#9s@!wE&7!wEE7!wE<8O2f5O7!wC98!wC:8!wC47!wC?g!v6%+01ep+01dp!wH'_p!#Br0p!#7ZH!#77+Fp+01C!wF0!%$H-f6!wF%!vm$Ef8!vmH:!vmE:!vm<;O2f8O7Q4Zf;!sn-3p!t-$!tJ@f0!t=;=!t=<>O2S4{f;!x/7f1!wz0>!wz4=!wz?mp+01lp+01k!vt%!x10!#H4Kp!x@'!|N,!|]$I!wz/20!#>>/|f<O7pB112Kf0!|B>i!u{&=O2S4}f:O7g03]RS4~!#9q+!s[$Q4ff0O3S50g03^kS51!s|=1BQ13!xx$gQ4hf0O2Q4q!w\1g04XH!s0$O3S52i2N1an10112500021012N00S53!tn&@O2S54g03`cS55!$6a$S56O7i2O3rsp!ua$O!#:&&!u/&50Q!tu>g04YcS57!yB0!s-&53!s91!yq%52Q4q!tt%H!xp%!tv$!#GE$S58O5S59Q54Q56!wC&!t`+f;f0Q4W!tgHQ!ul+AO2S5:!su70O1!wa01O3!syC5:Q55f2f0O2!su'!si02!siC9!td&BO2Q55f3!sp/O2f0!sq,3!t\E!sq%DO2S5;Q55f5!tf04w!ss,5!tfKEO2S5<Q55f6!y5%=!sv'f1Q51!yK$!vAB<Q5=O7!zv&1O2!{1%!{9,!{XCf0Q4qQ52!{15!tr&H!vZ%9f3O2O7!t[>!zU8!t5+1!t5<58O5!t:&IO2S5>Q55f:f4O2S5?O7i2P2Hk!v4$Pf0!uJ@4qQ5>Q5?O7!#nc%P!s+$D!vdB2!tL&G!u`%8f2O2!si,i2Q1o!u,%Q01!u,%D00f1O1pB212Q!s+$!t8%O!$cV%Pi2R3Ha!#N+$R!~Z%n!}3$0!}8%!#78%i2S1H!sK$Si2T3ms!|;%TO6!~b>2`M!sA$3!v&$i!s+$qi2U2v'!sd$US5@O5Q!#8o$S5AeQ5AQ4pQ3qQ4^Q5@f?f=f<Q4|!#Je+4^!#Je&0!#S8,!#DL&!#S0%@O1O3Q4cfAf2!#<A>4sQ5;!#A:$g03b9S5BQ1MfEf5O1!|v$4~Q1MfFf6O1!#:&=24p+02!s0$2p+021p!#:>/!#Ca6_p!#PK>!#?D+Sp+01P!#:&/7!#:&'f6f5OQf4f0Q4WfGf7f0O2g04[9S5C!$[80Q13f8p+028!sr09!sr+p!#;S'f7p!$[_'Q1X!s]%6p+025!ub01op+01np!#Al/!ubK!#<u$f]f!vJ$!ua$K!#z=127O2S5D!#yL'27!#z=$5E!#z=$5!%=s%!sI26O2S5G!sI&HO2S5IQ38Q5DQ5F!s+$HQ3;!s/$D!#z-%5DO2!#ywB5EQ5G!#ywd27!tt&!#yw%27!#yw%6!#yw/BO<O6fKO4Q5I!#yt4!v7%J!%b|%TQ1QQ5J!#yq929O!#yq6!#mq:f1Q3ZO1!$EY%!s0$!$-oE!#v3EN!$-M'nQ!$CG&rQ3s!#gM%!$-&1!u<%X!$,rPS5K!#go4p+01I!w5$0Q1dO1S5LQ1eO2S5M!s<$!{4$8O2Q4GQ1JQ!sD$Q1eO3S5N!s7+g04\\S5OQ12g04^2S5P!s]%3O3Q5MO3Q1o!#4/%FO1!s0$JQ4af0!#TN%TO1O3i2V1!#RO$VfAQ1qf7O1f5O6g04_Kp!}/$Ff7f=f4O5f0Q1Eg023Si2W2m!#6'$WS5QO_i2X2H3!s7$Xi2Y3ms!s3%YO6i2Z2HE!un$Zi2[3Hc!#7J$[i2\3Hg!s3%\i2]3Hp!s3%]!#7j$i2^3st!s9%^!#7?$O:i2_3Hc'!su$_!s;$K!#6G=!#J35<!#ne$!#Fv&kL!#Iu'f=!%`]<p!#IL4ip!#3i/!#ILORp!#Rt/!w/$H!#NM/o!#NM-;f0Q!#8R$>f=O1f;!#8R'?!%]7$!#KV~!#KVW!tw$Qf<!#8R$@f?f0O2Q!#8M6@p+021!sm02!#8M/!#VJ$f?p!#R&&KQ1X!s]$!#89,!u],hp!#S@&!#d3Kp!u]'!#S;$fV!#8M$!u\$D!#8M20O2S5R!#8&+0!#8M%S!#8&%!%;n%!sI26O2S5U!sI&VO2S5WQ38Q5RQ5T!s+$VQ3;!s/$R!#8M&R!#8MESQ5U!#8Me0!tt&!#8M&0!#8M=DO4Q5W!#8M5!v7$X!#8M/X!#8M:2!#8M8!#6%:BQ!#5n-1!#5n$!#5`,Q5OQ12Q!#5V$1!#5V'f:f6f0Q5QO!#30$X!#4A&!#4;$O8!#3F$i2`1bn0112`01020101!#Er'`!sI%!s+$L!#E]<!sF$S!s+$M!sLH!#b60<!#W+-g041fQ!%~}6Q1^!xL%g04`oS5Y!sL,!%}\-Q1QO4Q!#\~+]Q!sP<4^O4g0461!t>>f0O7!#jl5HO9fzQ4nQ4oO7e!$v:2!s@,i2a4POST!vm$ai2b5MSPEC!s5$bi2c5NONUL!s5$ci2d2S!xf%d!s+%i2e3SR!sT%ei2f5TP16!#JA$fi2g3TP!%r|$g!w<?212Ni2h2_!#JH$hi2i2M!wH%i!wtCi2j2T!#Kb$j!sREk3ERR!s3$k!s+$1!sY+1!sY,!#N|$!sY%!sF'11!sy;l3LOG!s3$l!ss7!sS1m3LOC!s3$m!sSEn4LOS!uQ%n!sTEo2ST!s2$o!sREp3B6!#=N$p!sSEq3SPB!s3$q!sSEr3AU!}}%r!sSEs2R!v'%s!sREt2H!v%%t!sR?212SfTf4O6i2u3Hf!#mY$ui2v3Hs!#A}$vi2w3Hlo!s3$w!s+$ei2x3H!&$S%x!y\Ey4Hen!{>%yi2z2!ss&zi2{1s!s1${!s+$!{n%7i2|2!tX&|i2}1F!s1$}i2~2t!$oo$~i302t5pB0130i312t!sa$31i322t3!s2$2i333s11!s3$3i343s1!t`$34i352s9!s2$5i362s8!s2$6i372s7!s2$7i382s!t<$38i392s!t<%9i3:2s!t<%:i3;2!#DF$3;i3<2!#T[$3<i3=2a!sn%=i3>2a!sn%>i3?2a!sn%?i3@2a!sn%@i3A2a!sn%Ai3B2a!sn%Bi3C2a!u7%!xf%0i3D2!#}U$3Di3E2s!uH%Ei3F2!#E0$3Fi3G2t!sJ%Gi3H2t!sJ%Hi3I2t!xB$3Ii3J2g!s2%Ji3K2!xZ%3Ki3L2ra!s2$Lg047F!#Bf7Q1jQ1Xf1Q1`!#@v'f!#@s'F!sW$E!%=E%!s%9!%C-&7!%JO%<!&2a,9f<Q!&:~$!$lh'!s+G12!s2/7!sD/Q1gO@ei3M1!{y$3Mi3N1O!s1$No").
Qed.

(* ------------------------------------------------------------------------- *)
(* read at end of file                                                       *)
(* ------------------------------------------------------------------------- *)

Lemma read_ghost_p : forall fd s, gs_p (read_ghost fd s) = gs_p s.
Proof. intros fd s. unfold read_ghost. destruct (fd_lookup _ _) as [[]|]; reflexivity. Qed.

(** [GzR.GzReadCalls.read_eof_spec]: read on the empty file returns 0 and writes nothing the gz layer owns
    ([GzReadEofM.read_eof_m]); a call the model does not take (fd below 3, n = 0, a fd not on an empty file) is
    munr.  The read wrapper's frame is 16 bytes. *)
Lemma br_read_eof : forall rs, 16 <= rs -> read_eof_spec psegs gops rs gaddr genv gframe rd_eof.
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
Lemma br_write_ok : write_ok_spec psegs gops gzio_callee_pc cstk gaddr genv gframe wr_ok.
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
  change (gzio_callee_pc CWrite) with 0x2c528.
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
