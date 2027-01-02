(* SPDX-License-Identifier: MIT *)
(** * GzRU.PGets: gzgets (zlib 1.4 gzread.c l.613-681) on gzio_fuzzer's +PR image, its contract

    [gzgets_ok] is [GzReadContracts.gzgets_stmt], over GzRU/RGets.v's segments, musl's memchr
    ([GzRU.MemchrZ.memchr_z]) and memcpy ([P.F_memcpy.memcpy_spec]), and gz_fetch's and gz_error's contracts (section
    hypotheses: GzR/PFetch's [gz_fetch_ok], [ERR]).  The model looks for the newline with [=? 10] on out's Z values
    while the machine compares bytes; they agree because out holds bytes (er_api's slot 13: [pg_find_bytes]).

    The paths: NULL handle, len < 1, a write handle, or a serious error with nothing buffered (NULL, [pg_ret_entry]);
    a read handle has no stall (er_api's slot 16, (R)), so read_unstall is the identity; the pending skip with gz_skip
    inlined ([pg_skip]: gz_fetch inside; at the end of the input gz_error(Z_BUF_ERROR, "unexpected end of file") for a
    gzip stream with err Z_OK ([pg_err]), then past = 1, skip = 0); len = 1 (the empty string, [pg_after_skip]); the
    copy loop ([pg_main]: memchr for the newline in min(x.have, left) bytes of out and memcpy of the bytes through it
    ([pg_chr_cpy]), then the exit or the next round ([pg_cpy_exit], [pg_cpy_more]); or gz_fetch: past = 1 at the end
    of the file, and 1.4: a failed fetch that left nothing ends the loop with what was copied); the exit
    ([pg_exit_bytes]: NULL when nothing was copied, else the NUL after the bytes and buf). *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad StrFun.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import F_memcpy.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts GzRFrame RLook RDecomp14 RFetch PAvail PDecomp
  PFetch PRead.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzRU Require Import MemchrZ RGets.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_PGets () := KReplay.lz_vm "#%<$I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only2Gz;GzContracts3gzf!t$j3Lib5Image5psegs!uL,4Init9Datatypes6option01I!uIl6GzDefs4gzst00!vIy6src_ok!vLkGzR?GzRead!t0+5gz_er!t/~5rd!u8~cts6rd_arr!yhn2FP4frm!xBn9GzEnvLaws8env_lawsI!zi15Logic3and00I!{+C!sH=4list!sF?pro!t00!#4@3Z!{2l3Lib3Mem7mem_inv!~RoFrame3stkC!#6}?;bv_unsigned!uj,5Lists7ListDef6Forall!vS4!wX%2or00C56Stdlib6ZArith6BinInt1Z2leC!w1;3snd!sC=fst!yum5GzRel5fp_ofI4!tz&7Sorting;Permutation!s2/!xVp!wW%5munchK!z[A2K!z[A1!teuwmono!teB1!xm9ex!vFv3ivl!s{t7outside!u>:q!{,>3add!t^j4Spec5Monad5implMC!#<_nRead6gzgets!t~u1M!#=[x7gz_po!~No!t+/5ow!#53/!xc-4True!#@%z7gz_step!t+y6api_o!#8+A7Z_to_bv!#:Nq8bytes_a!#7Gs8gz_!t&$!#8e<ap!#Hh=1Z!#5so6MState2MS!#57tmkRC:!s{h7PlainE04GzRU5RGets7GZ_GETS!#IdC2!uOj6Common8PropExec7seg_rom!y7s7gzf_rel!#30ygz_ok!#@Z=t!#7RoDefs=GZ_STATE_SIZE!#9v<pow!{]@2!tht6g_self!x0s6gz_relK!#<r:1!u?ux_have!s~t3g_x!t{wnext!xw=mul!xYxize!tC=op!#:dy7POS_MAX!uIt5x_pos!u'y6in_int!wMwmod!zgu4g_fd!t|wwa!u|v8g_direc!t$u5g_how!s}t7g_star!t~xeof!x#wpast!u~wleve!#4Mt:g_strategy!u'wrese!~'xskip!s~xeek!#]V<bool!#R$>eqb!zhx!#b?k!s}-s_ain!vaxtrm!s~us_nou!yavs_aoutC!#Ai63no!~$vGZ_READ!t#t4zle!x>vb_data!t|ug_!z<o!#RA%out_li!#Efu5g_!z<xg_path!#6xvag!~=m3Lib4Step8rw_cells!x$s7gz_head!y$tmsg_addr!u#tpad0_14!s~s;GZ_OFF_STRM!u&tzs!w'x9gz_field!y,t6gz_mem!u#wzstate!t$s<ivs_disjo!#L3o!#pq%gz_f!#A+t4LOOK!s|uGZIP!#YM?3!tBuZ_!u@v;Z_MEM_ERROR!t't<Z_DATA!t+z;Z_BUF!t'%!$,Rv_z!#lOn!s~&3s_zK!t{y1!s~z!{1n!#X[/msg!$-=l!#?]/junk!#a^73and01C!#}^&9micromega9SatDivModCZ_mod_nonneg!s,&!#M&;6modulo!sF<>pow_pos!snC:pow!sJ&!#N^;:comparison!#Nd=7!sL%eI!uZ5:ZM!s1';!s\%!w5$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#Qs<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr02!stD3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_soundK!#U<@1!sxA=!sx0C!xo<4findC<!}wh!#t;0PGets4Gets5Paths7pg_from!z,F8!sJF5!xLE6!sIE7!sIE1!y:I5!#5\i3GzR5RLook9glk_hd_!#a=k!t%,6!t%%!#VT+!$7[1firstn!z@<3na!$3p>!sE$1!t';5skipn!#Ww76eq_i!$7~3!sB%8!sB%_r!#]t<ltb!#FQoOps4gr!#aVqRead;not_reading!u$s5gbind!u%t<read_unstall!t+t?gz_skip_pen!v3$;!#4?~s5pg_ks!zA<sym!#6{A2!#?5<ltb_ge!#4oE3!u[~Gets=pg_implM_!{&$!t;~ets>pg_!{;u3Lib4Exec3ev!#d189False_!{Xm!tA+8evt_mono!$0x}ggt_ret!t0};ggt_blocked!#DQ?3!#;ND!sI7!#Ef:!#B6D5Psatz!#=97!sO82!tLN!#D#E4!#9<<subK!#MDw5gz_fn0Q!wO@1!#J5<div_mod!u0=div!sC<=mod_pos_b!#E2?!#Kh-2!#N>7!$A,$!$;pn9LiaTuning9zify_done!y,K4!xY>3Pol!xz8!#7027!#ChH!ymF5!$DX75False00I!$ax9?!s<2>Riscv!sE+=machine_state!$MGo!$@3%6ret_pc!#8r~ets<pg_ret_entry!#FQm6PFetch;pf_api_rea!#Dp87f_equal!u]~Gets:!u]$a!#@U~!#@U%?!#=x+bind'!#;Iwdon!#hTj!$Ot,9!u-%ev!#;C}6ggt_a!t/~:PC_GGT_SKT!t3}9ggt_good!#ZFF6!tV~ggt_frame!#V+~!#V+'<pg!#3/$_inv!t@~!t@,6pg!t:$!#IP;of_nat!$Pl;6leng!#{rk3Lib3Arr5u8arr!$Fp9x!#<vo3Arr?!t=$_transpor!$Dz34Znat5Nat2Z9i!#dB'!tRm!$R?$=!#tP&_f!$Ono!$%c&b_ptr!#n-s6gz_src!#n0u5s_src!#V$oRel9comp!$,ex8GZ_WRITEK!w'{!#GN<6eq_dec!#Bh16Specif7sum!$;'%!#U8;negb!#X0s7!#X0%!#=:r7evt_cu!#PR~!#;+%MAIN!t4}<ggt_s_no!vC$!#8>~!#8>&;!#8>$_s!#:q~!#:q-=pg_after!$Ccq!$g^2used!#EP~ets8pg!t5$0!#H775proj!#^a<7eqb_neq!#GD~!#GD/of_ev!#fDt<!#c;&loop!|$}8!|$$ki!t1~:!}3%!t3~!#3N,SKIP!#sw~!#sw/!|x}:!|x&_ok!{/~!vW$pg!#k?&0!t9~Gets9!t9$fold".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Lemma pg_byte_unsigned : forall v, 0 <= v < 256 -> bv_unsigned (Z_to_bv 8 v) = v.
Proof.
  intros v Hv. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256. apply Z.mod_small. exact Hv.
Qed.

(** memchr's search and the model's [find] agree on a window of bytes. *)
Lemma pg_find_bytes : forall (w : list Z) (s : nat), Forall (fun v => 0 <= v < 256) w ->
  find (fun p => snd p =? 10) (combine (seq s (length w)) w)
  = match find_byte 10 (gz_bytes w) with Some i => Some ((s + i)%nat, nth i w 0) | None => None end.
Proof.
  induction w as [|v w IH]; intros s Hw; [reflexivity|].
  inversion Hw as [|? ? Hv Hw']; subst. cbn [length seq combine find gz_bytes map find_byte snd].
  rewrite pg_byte_unsigned by lia.
  destruct (Z.eqb_spec v 10) as [E|E].
  - subst v. rewrite Nat.add_0_r. reflexivity.
  - unfold gz_bytes in IH. rewrite (IH (S s) Hw').
    destruct (find_byte 10 (map (Z_to_bv 8) w)) as [i|]; [|reflexivity].
    cbn [nth]. rewrite Nat.add_succ_r. reflexivity.
Qed.

Lemma pg_gz_bytes_app : forall l1 l2, gz_bytes (l1 ++ l2) = gz_bytes l1 ++ gz_bytes l2.
Proof. intros l1 l2. unfold gz_bytes. apply map_app. Qed.

Lemma pg_len_gz_bytes : forall l, Z.of_nat (length (gz_bytes l)) = zlen l.
Proof. intros l. unfold gz_bytes, zlen. rewrite length_map. reflexivity. Qed.

Lemma pg_upd_app : forall {X} (l1 l2 : list X) x, upd (l1 ++ l2) (length l1) x = l1 ++ upd l2 0 x.
Proof. induction l1 as [|y l1 IH]; intros l2 x; cbn; [reflexivity| rewrite IH; reflexivity]. Qed.

(** The NUL after the bytes read: the string, and the caller's whole array. *)
Lemma pg_nul_bytes : forall (m : mem) Bf (acc : list Z) (rest : list byte),
  (1 <= length rest)%nat -> u8arr psegs m Bf (upd (gz_bytes acc ++ rest) (Z.to_nat (zlen acc)) (Z_to_bv 8 0)) ->
  bytes_at psegs m Bf (gz_bytes (acc ++ [0])) /\ rd_arr psegs m Bf (zlen acc + Z.of_nat (length rest)).
Proof.
  intros m Bf acc rest Hr U.
  assert (E : Z.to_nat (zlen acc) = length (gz_bytes acc)) by (unfold zlen, gz_bytes; rewrite length_map; lia).
  rewrite E, pg_upd_app in U.
  destruct rest as [|r0 rest']; [cbn in Hr; lia|]. cbn [upd] in U.
  split.
  - rewrite pg_gz_bytes_app. destruct U as [Ub _]. apply bytes_at_app in Ub. destruct Ub as [Ub1 Ub2].
    apply bytes_at_app. split; [exact Ub1|].
    change (Z_to_bv 8 0 :: rest') with ([Z_to_bv 8 0] ++ rest') in Ub2. apply bytes_at_app in Ub2. exact (proj1 Ub2).
  - exists (gz_bytes acc ++ Z_to_bv 8 0 :: rest'). split; [|exact U].
    rewrite length_app, Nat2Z.inj_add, pg_len_gz_bytes. cbn [length]. lia.
Qed.

Lemma pg_forall_lsub : forall (P : Z -> Prop) l off n, Forall P l -> Forall P (lsub l off n).
Proof.
  intros P l off n H. unfold lsub.
  rewrite <- (firstn_skipn (Z.to_nat off) l) in H. apply Forall_app in H. destruct H as [_ H].
  rewrite <- (firstn_skipn (Z.to_nat n) (skipn (Z.to_nat off) l)) in H. apply Forall_app in H. exact (proj1 H).
Qed.

(** An array where the memory is the same is still an array. *)
Lemma pg_u8arr_agree : forall (m m' : mem) a bs, u8arr psegs m a bs ->
  (forall x : word, a <= bv_unsigned x < a + Z.of_nat (length bs) -> m' x = m x) -> u8arr psegs m' a bs.
Proof.
  intros m m' a bs [[H0 [H1 H2]] [_ [_ H3]]] E.
  split; (split; [exact H0| split; [exact H1|]]).
  - intros i Hi. unfold mrd. rewrite (E (wa (a + Z.of_nat i))) by (rewrite wa_unsigned by lia; lia). exact (H2 i Hi).
  - intros i Hi. unfold wview. rewrite (E (wa (a + i))) by (rewrite wa_unsigned by lia; lia). exact (H3 i Hi).
Qed.

Lemma pg_u8arr_nil : forall (m : mem) a, 0 <= a < 2 ^ 64 -> u8arr psegs m a [].
Proof.
  intros m a Ha. split; (split; [lia| split; [cbn; lia|]]).
  - intros i Hi. cbn in Hi. lia.
  - intros i Hi. cbn in Hi. lia.
Qed.

Lemma pg_zlen_app : forall l1 l2 : list Z, zlen (l1 ++ l2) = zlen l1 + zlen l2.
Proof. intros l1 l2. unfold zlen. rewrite length_app. lia. Qed.

Lemma pg_zlen_firstn : forall (l : list Z) k, 0 <= k <= zlen l -> zlen (firstn (Z.to_nat k) l) = k.
Proof. intros l k Hk. unfold zlen in *. rewrite length_firstn. lia. Qed.

Section Gets.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.
Variable stack_of : gz_fn -> Z.
Hypothesis Hs96 : 96 <= stack_of FGzgets.
Hypothesis Hsf : 96 + stack_of FGz_fetch <= stack_of FGzgets.
Hypothesis Hse : 96 + stack_of FGz_error <= stack_of FGzgets.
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
Hypothesis CLAWS : client_laws env frame client.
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
Hypothesis FETCHC :
  gz_fetch_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame rd_eof.
(** 1.4: gz_error at the end of the input inside the skip. *)
Hypothesis ERR : gz_error_stmt psegs gops gzio_pc stack_of addr env frame.

Local Notation gzh := (gzf psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation own := (owned dblocks iblocks).

Lemma pg_implM_gbind' : forall {A B} (x : @M St A) (f : A -> @M St B) s Q ms,
  implM psegs x s (fun a s' ms' => implM psegs (f a) s' Q ms') ms -> implM psegs (gbind gops x f) s Q ms.
Proof. intros A B x f s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'. Qed.

Lemma pg_implM_gret : forall {A} (a : A) s Q ms, evt psegs (Q a s) ms -> implM psegs (gret gops a) s Q ms.
Proof. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

Lemma pg_implM_gunr : forall {A} s (Q : A -> St -> machine_state -> Prop) ms, implM psegs (gunr gops (A:=A)) s Q ms.
Proof. intros A s Q ms. rewrite gunr_munr. apply implM_unr. Qed.

Ltac laws :=
  let L := fresh "L" in
  pose proof LAWS as L;
  unfold env_laws, law_mem_inv, law_stk, law_stack_sep, law_perm, law_own_write, law_push, law_pop, law_frame_local,
         law_frame_refl, law_frame_trans, law_frame_mono, law_frame_above, law_client_sep, law_client_write in L;
  destruct L as (Lmi & Lstk & Lsep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).

Lemma pg_client_frame : forall c s s' m m' sp X E n, frame c s s' m m' sp X -> client c s sp E n -> client c s' sp E n.
Proof. exact (proj1 CLAWS). Qed.

Lemma pg_client_keep : forall c s s' m m' sp X E n (x : word), frame c s s' m m' sp X -> client c s sp E n ->
  E <= bv_unsigned x < E + n -> outside X (bv_unsigned x) -> m' x = m x.
Proof. exact (proj1 (proj2 CLAWS)). Qed.

Lemma pg_client_stack : forall c s m O sp tp lo E n, env c s m O sp tp lo -> client c s sp E n ->
  E + n <= lo \/ bv_unsigned sp <= E.
Proof. exact (proj2 (proj2 CLAWS)). Qed.

(* ------------------------------------------------------------------------- *)
(* The model                                                                 *)
(* ------------------------------------------------------------------------- *)

(** 1.4: the loop's flag (a failed fetch that left nothing) no longer turns the result into NULL. *)
Definition pg_kl (x : G * list Z * bool) : @M St (option G * option (list Z))%type :=
  match x with
  | (g2, got, _) => gret gops (Some g2, match got with [] => None | _ => Some got end)
  end.

(** 1.4: len = 1 gives the empty string. *)
Definition pg_ks (len : Z) (r : G * Z) : @M St (option G * option (list Z))%type :=
  match r with
  | (g1, r1) =>
      if r1 =? -1 then gret gops (Some g1, None)
      else if len - 1 =? 0 then gret gops (Some g1, Some [])
      else gbind gops (gzgets_loop gops gfuel gfuel g1 (len - 1) []) pg_kl
  end.

Lemma pg_unfold : forall (g : G) len,
  gzgets gops gfuel (Some g) len =
  if len <? 1 then gret gops (Some g, None)
  else if not_reading g then gret gops (Some g, None)
  else gbind gops (read_unstall gops g) (fun g' => gbind gops (gz_skip_pending gops gfuel g') (pg_ks len)).
Proof. reflexivity. Qed.

(** No stall: read_unstall is the identity. *)
Lemma pg_unstall0 : forall g : G, g_again g = 0 -> read_unstall gops g = gret gops g.
Proof. intros g H. unfold read_unstall. rewrite H. reflexivity. Qed.

(** gz_skip's and gzgets' step over [k] bytes of out. *)
Definition pg_upd (g : G) (k : Z) : G :=
  set_pos (x_pos (g_x g) + k) (set_xnext (x_next (g_x g) + k) (set_have (x_have (g_x g) - k) g)).

(** One round of the copy loop with bytes in out. *)
Definition pg_body (n : nat) (g : G) (left : Z) (acc : list Z) : @M St (G * list Z * bool)%type :=
  let k := Z.min (x_have (g_x g)) left in
  let window := lsub (b_data (g_out g)) (x_next (g_x g)) k in
  let '(k', eol) :=
    match find (fun p => snd p =? 10) (combine (seq 0 (length window)) window) with
    | Some (i, _) => (Z.of_nat i + 1, true)
    | None => (k, false)
    end in
  let bs := firstn (Z.to_nat k') window in
  let g2 := set_pos (x_pos (g_x g) + k') (set_xnext (x_next (g_x g) + k') (set_have (x_have (g_x g) - k') g)) in
  if negb (left - k' =? 0) && negb eol then gzgets_loop gops gfuel n g2 (left - k') (acc ++ bs)
  else gret gops (g2, acc ++ bs, false).

Lemma pg_loop_have : forall n (g : G) left acc s Q ms, x_have (g_x g) <> 0 ->
  implM psegs (pg_body n g left acc) s Q ms -> implM psegs (gzgets_loop gops gfuel (S n) g left acc) s Q ms.
Proof.
  intros n g left acc s Q ms Hh H. cbn [gzgets_loop].
  replace (x_have (g_x g) =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hh).
  apply pg_implM_gbind'. apply pg_implM_gret. apply evt_done. cbv beta iota.
  replace (0 =? -1) with false by reflexivity.
  replace (x_have (g_x g) =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hh).
  exact H.
Qed.

Lemma pg_loop_fetch : forall n (g : G) left acc s Q ms, x_have (g_x g) = 0 ->
  implM psegs (gz_fetch gops gfuel g) s
    (fun r s' ms' => if (snd r =? -1) && (x_have (g_x (fst r)) =? 0) then evt psegs (Q (fst r, acc, true) s') ms'
                     else if x_have (g_x (fst r)) =? 0 then evt psegs (Q (set_past 1 (fst r), acc, false) s') ms'
                     else implM psegs (pg_body n (fst r) left acc) s' Q ms') ms ->
  implM psegs (gzgets_loop gops gfuel (S n) g left acc) s Q ms.
Proof.
  intros n g left acc s Q ms Hh H. cbn [gzgets_loop]. rewrite Hh.
  replace (0 =? 0) with true by reflexivity.
  apply pg_implM_gbind'. eapply implM_mono; [exact H|]. intros [g1 r1] s' ms' H'. cbn [fst snd] in H'.
  cbv beta iota. destruct ((r1 =? -1) && (x_have (g_x g1) =? 0)); [apply pg_implM_gret; exact H'|].
  destruct (x_have (g_x g1) =? 0); [apply pg_implM_gret; exact H'| exact H'].
Qed.

Lemma pg_body_found : forall n (g : G) left acc i v,
  find (fun p => snd p =? 10)
    (combine (seq 0 (length (lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min (x_have (g_x g)) left))))
             (lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min (x_have (g_x g)) left))) = Some (i, v) ->
  pg_body n g left acc
  = gret gops (pg_upd g (Z.of_nat i + 1),
               acc ++ firstn (Z.to_nat (Z.of_nat i + 1)) (lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min (x_have (g_x g)) left)),
               false).
Proof.
  intros n g left acc i v H. unfold pg_body. cbv zeta. rewrite H. rewrite andb_false_r. reflexivity.
Qed.

Lemma pg_body_nf : forall n (g : G) left acc,
  find (fun p => snd p =? 10)
    (combine (seq 0 (length (lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min (x_have (g_x g)) left))))
             (lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min (x_have (g_x g)) left))) = None ->
  pg_body n g left acc
  = if negb (left - Z.min (x_have (g_x g)) left =? 0)
    then gzgets_loop gops gfuel n (pg_upd g (Z.min (x_have (g_x g)) left)) (left - Z.min (x_have (g_x g)) left)
           (acc ++ firstn (Z.to_nat (Z.min (x_have (g_x g)) left))
                     (lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min (x_have (g_x g)) left)))
    else gret gops (pg_upd g (Z.min (x_have (g_x g)) left),
                    acc ++ firstn (Z.to_nat (Z.min (x_have (g_x g)) left))
                              (lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min (x_have (g_x g)) left)), false).
Proof.
  intros n g left acc H. unfold pg_body. cbv zeta. rewrite H. cbn [negb]. rewrite andb_true_r. reflexivity.
Qed.

(** 1.4's skip loop arms (GzR/PRead's [pr_skip_have] / [pr_skip_end] / [pr_skip_fetch]). *)
Lemma pg_skip_have : forall n (g : G) s Q ms, x_have (g_x g) <> 0 ->
  (if g_skip (gz_skip_have g) =? 0 then evt psegs (Q (gz_skip_have g, 0) s) ms
   else implM psegs (gz_skip_loop gops gfuel n (gz_skip_have g)) s Q ms) ->
  implM psegs (gz_skip_loop gops gfuel (S n) g) s Q ms.
Proof.
  intros n g s Q ms Hh H. cbn [gz_skip_loop].
  replace (negb (x_have (g_x g) =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hh); reflexivity).
  cbv iota. apply pg_implM_gbind'. apply pg_implM_gret. apply evt_done. cbv beta iota.
  destruct (g_skip (gz_skip_have g) =? 0); [apply pg_implM_gret; exact H| exact H].
Qed.

Lemma pg_skip_end : forall n (g : G) s Q ms, x_have (g_x g) = 0 -> g_eof g <> 0 -> s_ain (g_strm g) = 0 ->
  implM psegs (if (g_how g =? GZIP) && (g_err g =? Z_OK) then gz_error gops g Z_BUF_ERROR (Some msg_unexpected_eof)
               else gret gops g) s
    (fun g' s' ms' => evt psegs (Q (ps_end g', 0) s') ms') ms ->
  implM psegs (gz_skip_loop gops gfuel (S n) g) s Q ms.
Proof.
  intros n g s Q ms Hh He Ha H. cbn [gz_skip_loop].
  rewrite Hh, Ha. replace (negb (g_eof g =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) He); reflexivity).
  cbn [negb andb orb Z.eqb]. cbv beta iota zeta.
  apply pg_implM_gbind'. apply pg_implM_gbind'. eapply implM_mono; [exact H|]. intros g' s' ms' H'.
  apply pg_implM_gret. apply evt_done. cbv beta iota. apply pg_implM_gret. exact H'.
Qed.

Lemma pg_skip_fetch : forall n (g : G) s Q ms, x_have (g_x g) = 0 -> g_eof g = 0 ->
  implM psegs (gz_fetch gops gfuel g) s
    (fun r s' ms' => if (snd r =? -1) && (x_have (g_x (fst r)) =? 0) then evt psegs (Q (fst r, -1) s') ms'
                     else if g_skip (fst r) =? 0 then evt psegs (Q (fst r, 0) s') ms'
                     else implM psegs (gz_skip_loop gops gfuel n (fst r)) s' Q ms') ms ->
  implM psegs (gz_skip_loop gops gfuel (S n) g) s Q ms.
Proof.
  intros n g s Q ms Hh He H. cbn [gz_skip_loop].
  rewrite Hh, He. cbn [negb andb orb Z.eqb]. cbv beta iota zeta.
  apply pg_implM_gbind'. apply pg_implM_gbind'. eapply implM_mono; [exact H|]. intros [g1 r1] s' ms' H'.
  cbn [fst snd] in H'. cbv beta iota.
  destruct ((r1 =? -1) && (x_have (g_x g1) =? 0)).
  - apply pg_implM_gret. apply evt_done. cbv beta iota. apply pg_implM_gret. exact H'.
  - apply pg_implM_gret. apply evt_done. cbv beta iota.
    destruct (g_skip g1 =? 0); [apply pg_implM_gret; exact H'| exact H'].
Qed.

(* ------------------------------------------------------------------------- *)
(* The handle after a step, a cleared seek, past = 1                         *)
(* ------------------------------------------------------------------------- *)

(** 1.4: the handle has junk and again. *)
Ltac pg_rec g :=
  destruct g as [gself [gh gn gp] gmode gfd gpath gsize gwant gin gout gdirect gjunk ghow gagain gstart geof gpast glevel
                 gstrategy greset gskip gseek gerr gmsg [gsrc gain gnout gaout gz]];
  cbn [pg_upd set_pos set_have set_xnext set_x set_seek set_skip set_skip14 set_past g_self g_x g_mode g_fd g_path
       g_size g_want g_in g_out g_direct g_junk g_how g_again g_start g_eof g_past g_level g_strategy g_reset g_skip
       g_seek g_err g_msg g_strm s_src s_ain s_nout s_aout s_z x_have x_next x_pos] in *.

Lemma pg_upd_ok : forall (g : G) k, gz_ok g -> gz_er (Some g) -> g_mode g = GZ_READ ->
  0 < k <= x_have (g_x g) -> x_pos (g_x g) + k <= POS_MAX -> gz_ok (pg_upd g k).
Proof.
  intros g k H Her Hm Hk Hp. destruct (Her g eq_refl Hm) as (_ & _ & _ & _ & Hhv & _).
  specialize (Hhv ltac:(lia)).
  unfold gz_ok, pg_upd in *. pg_rec g.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                 H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26).
  refine (conj _ (conj _ (conj _ (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj H21
         (conj H22 (conj H23 (conj H24 (conj H25 H26))))))))))))))))))))))))); unfold POS_MAX in *; lia.
Qed.

Lemma pg_upd_er : forall (g : G) k, gz_er (Some g) -> g_mode g = GZ_READ -> 0 < k <= x_have (g_x g) ->
  gz_er (Some (pg_upd g k)).
Proof.
  intros g k H Hm Hk g1 E _. injection E as <-.
  destruct (H g eq_refl Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12). clear H. pg_rec g.
  specialize (H5 ltac:(lia)).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj _ (conj H6 (conj H7 (conj H8 (conj H9
         (conj H10 (conj H11 H12))))))))))). intros _. lia.
Qed.

Lemma pg_upd_fields : forall (g : G) k inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> g_mode g = GZ_READ ->
  0 < k <= x_have (g_x g) ->
  gz_fields addr (pg_upd g k) inp outp (nxt + k) start skip ni no how eof past rst ao.
Proof.
  intros g k inp outp nxt start skip ni no how eof past rst ao H Hm Hk.
  unfold gz_fields, out_live, comp_live in *. pg_rec g.
  destruct H as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  refine (conj F1 (conj F2 (conj _ (conj F4 (conj F5 (conj F6 (conj F7 F8))))))).
  intros Hol _. rewrite (F3 Hol (fun _ => ltac:(lia))). lia.
Qed.

(** past = 1: GzR/PRead's lemmas (1.4). *)
Lemma pg_past_ok : forall g : G, gz_ok g -> gz_ok (set_past 1 g).
Proof. exact pr_past_ok. Qed.

Lemma pg_past_er : forall g : G, gz_er (Some g) -> gz_er (Some (set_past 1 g)).
Proof. exact pr_past_er. Qed.

Lemma pg_past_fields : forall (g : G) inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> g_mode g = GZ_READ ->
  gz_fields addr (set_past 1 g) inp outp nxt start skip ni no how eof 1 rst ao.
Proof. exact (pr_past_fields addr). Qed.

(** The head cells change (inside [(A, A + 136)]) to those of [g']: the handle is [g']. *)
Lemma pg_rel_hd : forall (st : St) (m m' : mem) (g g' : G) A nxt nxt' inp outp start skip skip' ni no ti to how eof
    past past' rst ao pad0 pad1 p1 p2,
  A = addr (g_self g) -> gz_ok g' -> 0 < A -> A + GZ_STATE_SIZE < 2 ^ 63 -> s_ain (g_strm g) = 0 ->
  rw_cells psegs m (A + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem psegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate psegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  munch [(A, A + 136)] m m' -> wmono psegs m m' ->
  rw_cells psegs m' A
    (gz_head (x_have (g_x g')) nxt' (x_pos (g_x g')) (g_mode g') (g_fd g') (addr (fst (g_path g')))
             (g_size g') (g_want g') inp outp (g_direct g') how start eof past'
             (g_level g') (g_strategy g') rst skip' (g_seek g') (g_err g') (msg_addr addr g') (pad0_14 g' pad0) pad1) ->
  gz_fields addr g' inp outp nxt' start skip' ni no how eof past' rst ao ->
  s_ain (g_strm g') = 0 ->
  g_self g' = g_self g -> g_in g' = g_in g -> g_out g' = g_out g -> g_path g' = g_path g ->
  g_msg g' = g_msg g -> s_z (g_strm g') = s_z (g_strm g) ->
  g_size g' = g_size g -> g_mode g' = g_mode g -> g_direct g' = g_direct g ->
  gzh st m' A (Some g').
Proof.
  intros st m m' g g' A nxt nxt' inp outp start skip skip' ni no ti to how eof past past' rst ao pad0 pad1 p1 p2
         Hfile Hok' HA HA63 Eain Hzs Hf Hmem Hz Hdisj Hrng MU WM GH Hf' Eain' Eself Ein Eout Epath Emsg Ez Esize Emode
         Edir.
  split; [split; [rewrite Eself; exact Hfile|]|].
  2: { intros g1 E. injection E as <-. exact (conj Hok' (conj HA HA63)). }
  rewrite Hfile in GH, Hzs, Hz, MU |- *.
  refine (gz_rel_hz psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
            m m' g g' nxt' inp outp start skip' ni ni no ti to how eof past' rst ao pad0 pad1 p1 p2
            nxt start skip no how eof past rst ao Hf Hmem Hz Hdisj Hrng _ WM GH _ Hf' Eain' Eself Ein Eout Epath Emsg Ez
            Esize Emode Edir ltac:(eapply gz_live_fields; [exact Hf| exact Hf'| exact Emode])).
  - eapply munch_weaken; [|exact MU]. intros x Hx. unfold hz_iv in Hx. cbn [outside] in Hx |- *.
    destruct Hx as [Hx _]. split; [unfold GZ_OFF_STRM, ZSTREAM_PUB in Hx; lia| exact I].
  - rewrite Eain'. rewrite Eain in Hzs. eapply rw_cells_transport; [exact Hzs| exact MU| exact WM|].
    cbn [disjoint_from]. split; [|exact I]. right. unfold GZ_OFF_STRM. lia.
Qed.

Lemma pg_rd_same : forall (g g' : G) st, rd_ok rd_eof (Some g) st -> g_fd g' = g_fd g -> g_mode g' = g_mode g ->
  rd_ok rd_eof (Some g') st.
Proof.
  intros g g' st H Efd Em g1 E Hm1. injection E as <-. rewrite Efd. rewrite Em in Hm1. exact (H g eq_refl Hm1).
Qed.

Lemma pg_used0 : forall g : G, g_seek g = 0 -> gz_used g = x_pos (g_x g).
Proof. intros g H. unfold gz_used. rewrite H. cbn [Z.eqb]. lia. Qed.


Lemma pg_gzf_away : forall (s : St) (m m' : mem) file (g : G) W,
  gzh s m file (Some g) -> src_ok g -> munch W m m' -> wmono psegs m m' ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (gz_fp addr dblocks iblocks g) ->
  gzh s m' file (Some g).
Proof.
  intros s m m' file g W [[Hfile Hrel] Hok] Hs Hmu Hwm HW. split; [split; [exact Hfile|]| exact Hok].
  eapply (gz_rel_away_src psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame);
    [exact Hrel| exact Hfile| exact Hs| exact Hmu| exact Hwm| exact HW].
Qed.

(** 1.4's entry test ([GzRead.not_reading]): not reading, or a serious error with no stall and nothing buffered. *)
Lemma pg_not_reading : forall g : G, not_reading g = true ->
  g_mode g <> GZ_READ \/ (g_err g <> 0 /\ g_err g <> -5 /\ g_again g = 0 /\ x_have (g_x g) = 0).
Proof.
  intros g H. unfold not_reading, read_blocked in H. apply orb_true_iff in H. destruct H as [H|H].
  - left. intros E. rewrite E, Z.eqb_refl in H. discriminate H.
  - right. apply andb_true_iff in H. destruct H as [H H3]. apply andb_true_iff in H. destruct H as [H H2].
    apply negb_true_iff in H. apply orb_false_iff in H. destruct H as [H0 H1].
    apply Z.eqb_neq in H0, H1. apply Z.eqb_eq in H2, H3. unfold Z_OK, Z_BUF_ERROR in H0, H1.
    split; [exact H0|]. split; [exact H1|]. split; [exact H2| exact H3].
Qed.

Lemma pg_reading : forall g : G, not_reading g = false ->
  g_mode g = GZ_READ /\ (g_err g = 0 \/ g_err g = -5 \/ g_again g <> 0 \/ x_have (g_x g) <> 0).
Proof.
  intros g H. unfold not_reading, read_blocked in H. apply orb_false_iff in H. destruct H as [H1 H2].
  apply negb_false_iff in H1. apply Z.eqb_eq in H1. split; [exact H1|].
  destruct (Z.eq_dec (g_err g) 0) as [E0|N0]; [left; exact E0|].
  destruct (Z.eq_dec (g_err g) (-5)) as [E5|N5]; [right; left; exact E5|].
  destruct (Z.eq_dec (g_again g) 0) as [EA|NA]; [| right; right; left; exact NA].
  destruct (Z.eq_dec (x_have (g_x g)) 0) as [EH|NH]; [| right; right; right; exact NH].
  exfalso. rewrite EA, EH in H2. unfold Z_OK, Z_BUF_ERROR in H2.
  rewrite (proj2 (Z.eqb_neq _ _) N0), (proj2 (Z.eqb_neq _ _) N5) in H2. cbn in H2. discriminate H2.
Qed.

(** The window memchr searches, the bytes copied, memchr's result. *)
Definition pg_w (g : G) (left : Z) : list Z := lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min (x_have (g_x g)) left).
Definition pg_n' (g : G) (left : Z) : Z :=
  match find_byte 10 (gz_bytes (pg_w g left)) with Some i => Z.of_nat i + 1 | None => Z.min (x_have (g_x g)) left end.
Definition pg_r (g : G) (left nxt : Z) : Z :=
  match find_byte 10 (gz_bytes (pg_w g left)) with Some i => nxt + Z.of_nat i | None => 0 end.

Lemma pg_n'_eq : forall (g : G) left nxt, 0 < nxt ->
  ggt_n' (pg_r g left nxt) nxt (Z.min (x_have (g_x g)) left) = pg_n' g left.
Proof.
  intros g left nxt Hn. unfold ggt_n', pg_r, pg_n'. destruct (find_byte 10 (gz_bytes (pg_w g left))) as [i|].
  - replace (nxt + Z.of_nat i =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv iota. lia.
  - reflexivity.
Qed.

(** The search's facts: the index found is inside the window, the bytes copied are the window's first [n']. *)
Lemma pg_find_cases : forall (g : G) left,
  Forall (fun v => 0 <= v < 256) (pg_w g left) ->
  (exists i, find_byte 10 (gz_bytes (pg_w g left)) = Some i /\ (i < length (pg_w g left))%nat
             /\ find (fun p => snd p =? 10) (combine (seq 0 (length (pg_w g left))) (pg_w g left))
                = Some (i, nth i (pg_w g left) 0)
             /\ pg_n' g left = Z.of_nat i + 1)
  \/ (find_byte 10 (gz_bytes (pg_w g left)) = None
      /\ find (fun p => snd p =? 10) (combine (seq 0 (length (pg_w g left))) (pg_w g left)) = None
      /\ pg_n' g left = Z.min (x_have (g_x g)) left).
Proof.
  intros g left Hw. pose proof (pg_find_bytes (pg_w g left) 0 Hw) as Ef. cbn [Nat.add] in Ef.
  unfold pg_n'. destruct (find_byte 10 (gz_bytes (pg_w g left))) as [i|] eqn:Eb.
  - left. exists i. split; [reflexivity|]. split.
    + destruct (find_byte_Some _ _ _ Eb) as (Hl & _). unfold gz_bytes in Hl. rewrite length_map in Hl. exact Hl.
    + split; [exact Ef| reflexivity].
  - right. split; [reflexivity|]. split; [exact Ef| reflexivity].
Qed.

Lemma pg_implM_of_evt : forall {X} (x : @M St X) s Q ms, evt psegs (fun ms' => implM psegs x s Q ms') ms ->
  implM psegs x s Q ms.
Proof. intros X x s Q ms H. eapply implM_evt; [exact H|]. intros ms' H'. exact H'. Qed.

(** gzgets' return of NULL from its entry, the handle as it was: nothing written outside the free stack. *)
Lemma pg_ret_entry : forall (f : option G) file Bf n (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) c lo s m
    m' (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  env c s m (own f) sp tp lo -> match f with Some _ => gzh s m file f | None => True end -> api_ok f ->
  rd_ok rd_eof f s -> (forall g, f = Some g -> src_ok g) -> 0 <= n -> rd_arr psegs m Bf n ->
  (Bf + n <= lo \/ bv_unsigned sp <= Bf) -> munch [(lo, bv_unsigned sp)] m m' -> wmono psegs m m' ->
  mem_inv psegs m' -> frm0 fc ->
  gz_post psegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [(Bf, Bf + n)] []
    (fun r : option G * option (list Z) => own (fst r))
    (fun r s' m' a0' => match fst r with Some _ => gzh s' m' file (fst r) | None => True end
       /\ gz_step f (fst r) n /\ api_ok (fst r) /\ rd_ok rd_eof (fst r) s'
       /\ match snd r with
          | None => a0' = wz 0
          | Some bs => a0' = wz Bf /\ bytes_at psegs m' Bf (gz_bytes (bs ++ [0]))
          end
       /\ rd_arr psegs m' Bf n)
    (f, None) s (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                         t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom psegs)).
Proof.
  intros f file Bf n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m m' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7
         t3 t4 t5 t6 F fc Henv Hgf Hapi Hrok Hsrc Hn [bs [Hbl Hbs]] HBfs MU WM MI Hfc. laws.
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hbelow.
  assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (own f)) m m').
  { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [exact Hx| exact I]. }
  destruct (Lown c s m m' _ sp tp lo Henv MU' WM MI) as [Henv' Hfr'].
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
  split; [exact Henv'|]. split; [exact (Lmono c s s m m' sp sp [] _ Hfr' ltac:(lia) (fun x _ => I))|].
  split; [apply keeps_nil|].
  cbn [fst snd]. split.
  { destruct f as [g|]; [|exact I].
    change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hbelow.
    eapply pg_gzf_away; [exact Hgf| exact (Hsrc g eq_refl)| exact MU| exact WM|].
    eapply Forall_impl; [|exact Hbelow]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
    split; [lia| exact I]. }
  split; [exact (gz_step_same f n Hn)|]. split; [exact Hapi|]. split; [exact Hrok|]. split; [reflexivity|].
  exists bs. split; [exact Hbl|]. eapply u8arr_transport; [exact Hbs| exact MU| exact WM|].
  cbn [disjoint_from]. split; [rewrite Hbl; lia| exact I].
Qed.

(* ------------------------------------------------------------------------- *)
(* The paths                                                                 *)
(* ------------------------------------------------------------------------- *)

Section Paths.
Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (lo : Z) (sE : St) (mE : mem) (g0 : G).
Variables (A Bf len0 : Z).
Hypothesis HenvE : env c sE mE (own (Some g0)) sp tp lo.
Hypothesis HlenE : lo <= bv_unsigned sp - stack_of FGzgets.
Hypothesis HspE : bv_unsigned sp mod 16 = 0.
Hypothesis Hlo0 : 0x60000 <= lo.
Hypothesis Hsp63 : bv_unsigned sp < 2 ^ 63.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis HA0 : 0 < A.
Hypothesis HBf : 0 < Bf.
Hypothesis HBf63 : Bf + len0 < 2 ^ 63.
Hypothesis Hlen0 : 1 <= len0 < 2 ^ 31.
Hypothesis HBfs : Bf + len0 <= lo \/ bv_unsigned sp <= Bf.
Hypothesis HU : gz_used g0 + len0 <= POS_MAX.
Hypothesis Hm0 : g_mode g0 = GZ_READ.

Local Notation Q := (gz_post psegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c sE mE lo
                       [(Bf, Bf + len0)] [] (fun r : option G * option (list Z) => own (fst r))
                       (fun r s' m' a0' => match fst r with Some _ => gzh s' m' A (fst r) | None => True end
                          /\ gz_step (Some g0) (fst r) len0 /\ api_ok (fst r) /\ rd_ok rd_eof (fst r) s'
                          /\ match snd r with
                             | None => a0' = wz 0
                             | Some bs => a0' = wz Bf /\ bytes_at psegs m' Bf (gz_bytes (bs ++ [0]))
                             end
                          /\ rd_arr psegs m' Bf len0)).

Lemma pg_sp' : bv_unsigned (wz (bv_unsigned sp + -96)) = bv_unsigned sp - 96.
Proof. rewrite unsigned_lit; lia. Qed.

Lemma pg_sp_mod : bv_unsigned (wz (bv_unsigned sp + -96)) mod 16 = 0.
Proof.
  rewrite pg_sp'. rewrite <- (Z.mod_add (bv_unsigned sp - 96) 6 16) by lia.
  replace (bv_unsigned sp - 96 + 6 * 16) with (bv_unsigned sp) by lia. exact HspE.
Qed.

(** In gzgets' body: what the gz layer owns at the frame's sp, the client framed since the entry, the frame, the
    handle, the caller's buffer its own. *)
Definition pg_inv (st : St) (m : mem) (g : G) : Prop :=
  env c st m (own (Some g)) (wz (bv_unsigned sp + -96)) tp lo /\ frame c sE st mE m sp [(Bf, Bf + len0)]
  /\ ggt_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 /\ gzh st m A (Some g) /\ gz_er (Some g)
  /\ g_mode g = GZ_READ /\ rd_ok rd_eof (Some g) st /\ client c st sp Bf len0.

Lemma pg_stk : forall st m g, pg_inv st m g -> stk psegs m lo (bv_unsigned sp + -96) /\ mem_inv psegs m.
Proof.
  intros st m g (Henv & _). laws. split.
  - pose proof (Lstk _ _ _ _ _ _ _ Henv) as S. rewrite pg_sp' in S.
    replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) in S by lia. exact S.
  - exact (Lmi _ _ _ _ _ _ _ Henv).
Qed.

Lemma pg_env_sp : forall st m g, pg_inv st m g -> env c st m (own (Some g)) sp tp lo.
Proof.
  intros st m g Hinv. destruct (pg_stk st m g Hinv) as [STK _]. destruct Hinv as (Henv & _ & FR & _). laws.
  unfold ggt_frame in FR.
  pose proof (pf_frame_stk m lo (bv_unsigned sp) 96 _ STK FR eq_refl ltac:(lia)) as STKt.
  exact (Lpop c st m _ sp (wz (bv_unsigned sp + -96)) tp lo sE mE _ Henv HenvE ltac:(rewrite pg_sp'; lia)
           ltac:(rewrite pg_sp'; exact STKt)).
Qed.

Lemma pg_sep : forall st m g, pg_inv st m g ->
  Forall (fun iv => Bf + len0 <= fst iv \/ snd iv <= Bf) (gz_fp addr dblocks iblocks g).
Proof.
  intros st m g Hinv. pose proof (pg_env_sp st m g Hinv) as Hsp. destruct Hinv as (_ & _ & _ & _ & _ & _ & _ & Hcl).
  laws. exact (Lcsep _ _ _ _ _ _ _ _ _ Hsp Hcl).
Qed.

Lemma pg_sepA : forall st m g, pg_inv st m g -> Bf + len0 <= A \/ A + GZ_STATE_SIZE <= Bf.
Proof.
  intros st m g Hinv. pose proof (pg_sep st m g Hinv) as Hsep. destruct Hinv as (_ & _ & _ & [[Hfile _] _] & _).
  rewrite Forall_forall in Hsep. pose proof (Hsep _ (in_gzfp_self addr dblocks iblocks g)) as D. cbn [fst snd] in D.
  rewrite <- Hfile in D. exact D.
Qed.

(** gz_fetch returned: the invariant for its handle, the caller's buffer untouched. *)
Lemma pg_fetch_ret : forall st st' m m' g g',
  pg_inv st m g -> frame c st st' m m' (wz (bv_unsigned sp + -96)) [] ->
  env c st' m' (own (Some g')) (wz (bv_unsigned sp + -96)) tp lo ->
  gzh st' m' A (Some g') -> gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st' ->
  pg_inv st' m' g' /\ (forall x : word, Bf <= bv_unsigned x < Bf + len0 -> m' x = m x).
Proof.
  intros st st' m m' g g' (Henv & Hfr & FR & _ & _ & _ & _ & Hcl) Hfr' Henv' Hgf' Her' Hm' Hrok'. laws.
  unfold ggt_frame in FR.
  pose proof (Lmono c st st' m m' sp (wz (bv_unsigned sp + -96)) [] [] Hfr' ltac:(rewrite pg_sp'; lia) (fun x H => H))
    as Fr0.
  split; [|intros x Hx; exact (pg_client_keep c st st' m m' sp [] Bf len0 x Fr0 Hcl Hx I)].
  refine (conj Henv' (conj _ (conj _ (conj Hgf' (conj Her' (conj Hm' (conj Hrok' _))))))).
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st' m m' sp (wz (bv_unsigned sp + -96)) [] [(Bf, Bf + len0)] Hfr'
                                            ltac:(rewrite pg_sp'; lia) (fun x _ => I))).
  - unfold ggt_frame. eapply pa_rw_cells_eq; [exact FR|]. intros x Hx.
    eapply Labove; [exact Hfr'| rewrite pg_sp'; lia| exact I].
  - exact (pg_client_frame c st st' m m' sp [] Bf len0 Fr0 Hcl).
Qed.

(** A write inside the caller's buffer: [env] and the client framed. *)
Lemma pg_cpy_env : forall st m m' g E n, pg_inv st m g -> munch [(E, E + n)] m m' -> wmono psegs m m' ->
  mem_inv psegs m' -> Bf <= E -> E + n <= Bf + len0 ->
  env c st m' (own (Some g)) (wz (bv_unsigned sp + -96)) tp lo /\ frame c sE st mE m' sp [(Bf, Bf + len0)].
Proof.
  intros st m m' g E n Hinv MU WM MI H1 H2. pose proof (pg_env_sp st m g Hinv) as Hsp.
  destruct Hinv as (_ & Hfr & _ & _ & _ & _ & _ & Hcl). laws.
  assert (MU' : munch [(Bf, Bf + len0)] m m').
  { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [lia| exact I]. }
  destruct (Lcw c st m m' _ sp tp lo Bf len0 Hsp Hcl MU' WM MI) as [Henv1 Hfr1].
  split.
  - eapply Lpush; [exact Henv1| rewrite pg_sp'; lia| apply munch_refl| apply wmono_refl| exact MI].
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr1).
Qed.

Lemma pg_munch_head : forall m m' g, A = addr (g_self g) -> munch [(A, A + 136)] m m' ->
  forall o, munch ((lo, o) :: fp_of addr (own (Some g))) m m'.
Proof.
  intros m m' g Hfile MU o. eapply munch_weaken; [|exact MU]. intros x Hx.
  cbn [outside fp_of map owned gz_allocs fst snd] in Hx |- *. destruct Hx as [_ [Hx _]]. rewrite <- Hfile in Hx.
  split; [unfold GZ_STATE_SIZE in Hx; lia| exact I].
Qed.

(** A head write (or none) between calls: the invariant for the new handle. *)
Lemma pg_inv_head : forall st m m' g g', pg_inv st m g -> munch [(A, A + 136)] m m' -> wmono psegs m m' ->
  mem_inv psegs m' -> ggt_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ->
  gzh st m' A (Some g') -> gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st ->
  own (Some g') = own (Some g) -> pg_inv st m' g'.
Proof.
  intros st m m' g g' (Henv & Hfr & _ & Hgf & _ & _ & _ & Hcl) MU WM MI FR Hgf' Her' Hm' Hrok' Eo. laws.
  destruct Hgf as [[Hfile _] _].
  destruct (Lown c st m m' _ _ tp lo Henv (pg_munch_head m m' g Hfile MU _) WM MI) as [Henv1 Hfr1].
  refine (conj _ (conj _ (conj FR (conj Hgf' (conj Her' (conj Hm' (conj Hrok' Hcl))))))).
  - rewrite Eo. exact Henv1.
  - exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp (wz (bv_unsigned sp + -96)) [] [(Bf, Bf + len0)] Hfr1
                                            ltac:(rewrite pg_sp'; lia) (fun x _ => I))).
Qed.

Lemma pg_inv_same : forall st m m' g, pg_inv st m g -> munch [] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  ggt_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> pg_inv st m' g.
Proof.
  intros st m m' g Hinv MU WM MI FR. pose proof Hinv as (_ & _ & _ & Hgf & Her & Hm & Hrok & _).
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
  eapply pg_inv_head; [exact Hinv| | exact WM| exact MI| exact FR| | exact Her| exact Hm| exact Hrok| reflexivity].
  - eapply munch_weaken; [|exact MU]. intros x _. exact I.
  - eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf| exact Eain| exact MU| exact WM|].
    apply Forall_forall. intros iv _. exact I.
Qed.

(** The handle's fd is the entry's, its position no lower (gz_step's fd and x.pos conjuncts). *)
Definition pg_from (g : G) : Prop := g_fd g = g_fd g0 /\ x_pos (g_x g0) <= x_pos (g_x g).

(** gzgets' return of NULL after writes inside the state block (or none). *)
Lemma pg_exit_none : forall st m m' g g' W (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  pg_inv st m g -> munch W m m' -> sub_fp W [(A, A + GZ_STATE_SIZE)] -> wmono psegs m m' -> mem_inv psegs m' ->
  gzh st m' A (Some g') -> gz_er (Some g') -> g_mode g' = GZ_READ -> rd_ok rd_eof (Some g') st ->
  own (Some g') = own (Some g) -> gz_used g' <= gz_used g0 + len0 -> pg_from g' -> rd_arr psegs m' Bf len0 ->
  frm0 fc ->
  Q (Some g', None) st (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom psegs)).
Proof.
  intros st m m' g g' W t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hinv MU Hsub WM MI Hgf' Her' Hm' Hrok' Eo Hused
         [Hfd' Hxp'] Harr Hfc.
  pose proof (pg_env_sp st m g Hinv) as Hsp. destruct Hinv as (_ & Hfr & _ & Hgf & _). laws.
  destruct Hgf as [[Hfile _] _].
  assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g))) m m').
  { eapply munch_weaken; [|exact MU]. intros x Hx. apply Hsub. cbn [outside] in Hx |- *. destruct Hx as [_ Hx].
    split; [|exact I]. rewrite Hfile. exact (outside_mem _ _ _ _ (in_gzfp_self addr dblocks iblocks g) Hx). }
  destruct (Lown c st m m' _ sp tp lo Hsp MU' WM MI) as [Henv1 Hfr1].
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
  split; [cbn [fst]; rewrite Eo; exact Henv1|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr (Lmono c st st m m' sp sp [] [(Bf, Bf + len0)] Hfr1 ltac:(lia)
                                                  (fun x _ => I)))|].
  split; [apply keeps_nil|].
  cbn [fst snd]. split; [exact Hgf'|]. split.
  { split; [intros E; discriminate E|]. intros ga gb E1 E2. injection E1 as <-. injection E2 as <-.
    split; [rewrite Hm', Hm0; reflexivity|]. split; [exact Hfd'|]. split; [lia| lia]. }
  split; [exact (pf_api_read g' Her' Hm')|]. split; [exact Hrok'|]. split; [reflexivity| exact Harr].
Qed.

(** gzgets' return of buf after the NUL write in the caller's buffer. *)
Lemma pg_exit_str : forall st m m' g bs (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  pg_inv st m g -> munch [(Bf, Bf + len0)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  bytes_at psegs m' Bf (gz_bytes (bs ++ [0])) -> rd_arr psegs m' Bf len0 -> gz_used g <= gz_used g0 + len0 ->
  pg_from g -> frm0 fc ->
  Q (Some g, Some bs) st (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz Bf) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom psegs)).
Proof.
  intros st m m' g bs t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hinv MU WM MI Hb Harr Hused [Hfd' Hxp'] Hfc.
  pose proof (pg_env_sp st m g Hinv) as Hsp. pose proof (pg_sep st m g Hinv) as Hsep.
  destruct Hinv as (_ & Hfr & _ & Hgf & Her & Hm & Hrok & Hcl). laws.
  destruct (Lcw c st m m' _ sp tp lo Bf len0 Hsp Hcl MU WM MI) as [Henv1 Hfr1].
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
  split; [exact Henv1|]. split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Hfr1)|]. split; [apply keeps_nil|].
  cbn [fst snd]. split.
  { eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf| exact Eain| exact MU| exact WM|].
    eapply Forall_impl; [|exact Hsep]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
    split; [lia| exact I]. }
  split.
  { split; [intros E; discriminate E|]. intros ga gb E1 E2. injection E1 as <-. injection E2 as <-.
    split; [rewrite Hm, Hm0; reflexivity|]. split; [exact Hfd'|]. split; [lia| lia]. }
  split; [exact (pf_api_read g Her Hm)|]. split; [exact Hrok|]. split; [split; [reflexivity| exact Hb]| exact Harr].
Qed.

(** At the NUL store (0x20520) with [acc] read (1.4: possibly none, for len = 1): the NUL after the bytes, and buf. *)
Lemma pg_nul_exit : forall (g : G) (st : St) (m : mem) (acc : list Z) (rest : list byte) (bp : Z)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  bp = Bf + zlen acc -> pg_inv st m g -> 0 <= zlen acc <= len0 - 1 ->
  u8arr psegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len0 - zlen acc -> u8arr psegs m (Bf + zlen acc) rest ->
  gz_used g <= gz_used g0 + len0 -> pg_from g -> frm0 fc ->
  evt psegs (Q (Some g, Some acc) st)
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz Bf) (wz len0) a0 a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz bp) x20 x21 x22 x23 x24 x25 x26 s11 t3 t4 t5 t6)
        F (wz PC_GGT_NUL) fc None m (seg_rom psegs)).
Proof.
  intros g st m acc rest bp ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 t3 t4 t5 t6 F fc
         Ebp Hinv Hacc Hb Hrl Hu Hused Hfrom Hfc. subst bp.
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pg_stk st m g Hinv) as [STK MI].
  assert (Hall : Z.of_nat (length (gz_bytes acc ++ rest)) = len0)
    by (rewrite length_app, Nat2Z.inj_add, pg_len_gz_bytes; lia).
  assert (U : u8arr psegs m Bf (gz_bytes acc ++ rest))
    by (apply pr_u8arr_app; [exact Hb| rewrite pg_len_gz_bytes; exact Hu]).
  eapply evt_mono.
  { eapply ggx_nul with (A := A) (lo := lo) (Bf := Bf) (i := zlen acc) (bs := gz_bytes acc ++ rest);
      first [exact FR | exact STK | exact U | exact MI | (rewrite Hall; exact HBfs) | lia]. }
  intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m' & -> & MU & WM & MI' & STK' & U').
  rewrite Hall in MU.
  destruct (pg_nul_bytes m' Bf acc rest ltac:(lia) U') as [Hnb Hna].
  eapply (pg_exit_str st m m' g acc); [exact Hinv| exact MU| exact WM| exact MI'| exact Hnb| | exact Hused|
                                      exact Hfrom| exact Hfc].
  replace len0 with (zlen acc + Z.of_nat (length rest)) by lia. exact Hna.
Qed.

(** The exit test (0x204b8) with [acc] read: NULL when nothing was copied, else the NUL after the bytes and buf. *)
Lemma pg_exit_bytes : forall (g : G) (st : St) (m : mem) (acc : list Z) (rest : list byte) (bp : Z) (fl : bool)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  bp = Bf + zlen acc -> pg_inv st m g -> zlen acc <= len0 - 1 -> 1 < len0 ->
  u8arr psegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len0 - zlen acc -> u8arr psegs m bp rest ->
  gz_used g <= gz_used g0 + len0 -> pg_from g -> frm0 fc ->
  implM psegs (pg_kl (g, acc, fl)) st Q
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz Bf) (wz len0) a0 a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz bp) x20 x21 x22 x23 x24 x25 x26 s11 t3 t4 t5 t6)
        F (wz PC_GGT_EXIT) fc None m (seg_rom psegs)).
Proof.
  intros g st m acc rest bp fl ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 t3 t4 t5 t6 F fc
         Ebp Hinv Hacc Hl2 Hb Hrl Hu Hused Hfrom Hfc. subst bp.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pg_stk st m g Hinv) as [STK MI].
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
  unfold pg_kl. cbv beta iota.
  destruct acc as [|a acc'].
  - (* nothing copied: NULL *)
    apply pg_implM_gret.
    replace (Bf + zlen (@nil Z)) with Bf by (unfold zlen; cbn; lia).
    eapply evt_mono.
    { eapply ggx_null with (A := A) (lo := lo); first [exact FR | exact STK | exact MI | lia]. }
    intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m' & -> & MU & WM & MI' & STK' & _).
    eapply (pg_exit_none st m m' g g []); [exact Hinv| exact MU| intros x _; exact I| exact WM| exact MI'| | exact Her|
                                          exact Hm| exact Hrok| reflexivity| exact Hused| exact Hfrom| | exact Hfc].
    + eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf| exact Eain| exact MU| exact WM|].
      apply Forall_forall. intros iv _. exact I.
    + exists (gz_bytes [] ++ rest). split; [rewrite length_app, Nat2Z.inj_add, pg_len_gz_bytes; lia|].
      apply pr_u8arr_app.
      * eapply u8arr_transport; [exact Hb| exact MU| exact WM| exact I].
      * rewrite pg_len_gz_bytes. eapply u8arr_transport; [exact Hu| exact MU| exact WM| exact I].
  - (* bytes copied: the NUL, buf *)
    apply pg_implM_gret.
    eapply evt_cut.
    { eapply ggx_to_nul with (A := A) (lo := lo)
        (P := fun m1 => u8arr psegs m1 Bf (gz_bytes (a :: acc')) /\ u8arr psegs m1 (Bf + zlen (a :: acc')) rest);
        first [exact FR | exact STK | exact (conj Hb Hu) | exact MI | (unfold zlen; cbn [length]; lia) | lia]. }
    intros ms1 (u0 & u1 & u2 & u3 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y20 & y21 & y22 & y23 & y24 & y25 & y26 &
                u4 & u5 & u6 & u7 & m1 & -> & FR1 & STK1 & [Hb1 Hu1] & MU1 & WM1 & MI1).
    pose proof (pg_inv_same st m m1 g Hinv MU1 WM1 MI1 FR1) as Hinv1.
    eapply (pg_nul_exit g st m1 (a :: acc') rest); [reflexivity| exact Hinv1| unfold zlen in *; cbn [length] in *; lia|
                                                  exact Hb1| exact Hrl| exact Hu1| exact Hused| exact Hfrom| exact Hfc].
Qed.

(** One round with bytes in out: memchr for the newline in [n = min(x.have, left)] bytes, memcpy of the [n'] bytes
    through it to the caller's buffer; on to memcpy's return with what holds there. *)
Lemma pg_chr_cpy : forall (P : machine_state -> Prop) (g : G) (st : St) (m : mem) (acc : list Z) (rest : list byte)
    (left : Z) (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x26 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  left = len0 - 1 - zlen acc -> 0 < left -> pg_inv st m g -> x_have (g_x g) <> 0 ->
  u8arr psegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len0 - zlen acc -> u8arr psegs m (Bf + zlen acc) rest ->
  Forall (fun v => 0 <= v < 256) (b_data (g_out g)) ->
  (forall (m2 : mem) (nxt : Z) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
     pg_inv st m2 g -> (forall p, b_ptr (g_out g) = Some p -> nxt = addr p + x_next (g_x g)) ->
     0 < nxt -> nxt + Z.min (x_have (g_x g)) left < 2 ^ 63 -> 0 < pg_n' g left <= Z.min (x_have (g_x g)) left ->
     zlen (pg_w g left) = Z.min (x_have (g_x g)) left ->
     u8arr psegs m2 Bf (gz_bytes (acc ++ firstn (Z.to_nat (pg_n' g left)) (pg_w g left))) ->
     u8arr psegs m2 (Bf + zlen acc + pg_n' g left) (skipn (Z.to_nat (pg_n' g left)) rest) ->
     P (MS (mkR (wz PC_GGT_CPY) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz Bf) (wz len0) a0 a1 a2 a3 a4 a5 a6 a7
                (wz A) (wz (Bf + zlen acc)) (wz (pg_r g left nxt)) (wz nxt) (wz (pg_n' g left)) (wz left) (wz (-1))
                (wz (Z.min (x_have (g_x g)) left)) (wz (pg_n' g left)) s11 t3 t4 t5 t6)
           F (wz PC_GGT_CPY) fc None m2 (seg_rom psegs))) ->
  evt psegs P
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz Bf) (wz len0) a0 a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz (Bf + zlen acc)) x20 x21 x22 (wz left) (wz (-1)) (wz (x_have (g_x g))) x26 s11 t3 t4 t5 t6)
        F (wz PC_GGT_LOOP) fc None m (seg_rom psegs)).
Proof.
  intros P g st m acc rest left ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x26 t3 t4 t5 t6 F fc
         Elf Hlf Hinv Hh Hb Hrl Hu Hrange K.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok & Hcl). unfold ggt_frame in FR.
  destruct (pg_stk st m g Hinv) as [STK MI].
  pose proof (pg_sep st m g Hinv) as Hsep.
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [HA' HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _ & Hhv & Hsize & Hwant & _).
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25 & ?Hag).
  specialize (Hhv Hh).
  assert (HS : 0 < g_size g < 2 ^ 30) by (destruct Hsize as [E|E]; lia).
  assert (Hol : out_live g) by (split; [lia| left; exact Hm]).
  pose proof Hfields as (_ & Fout & Fnxt & _).
  destruct (Fout Hol) as (po & Eout & Eoutp).
  pose proof (Fnxt Hol (fun _ => Hh)) as Enxt.
  pose proof Hmem as (_ & Hmout & _). pose proof (Hmout Hol) as Hob.
  assert (Elo : zlen (b_data (g_out g)) = 2 * g_size g) by (rewrite (Ok23 Hol), Hm; reflexivity).
  assert (Hpo : In (addr po, addr po + zlen (b_data (g_out g))) (gz_fp addr dblocks iblocks g)).
  { apply in_gzfp_owned. apply (in_fp addr _ (po, zlen (b_data (g_out g)))). apply in_owned_out; [lia| exact Eout]. }
  pose proof Hsep as Hsep'. rewrite Forall_forall in Hsep'. pose proof (Hsep' _ Hpo) as Dpo. cbn [fst snd] in Dpo.
  pose proof Hrng as Hrng'. rewrite Forall_forall in Hrng'. pose proof (Hrng' _ Hpo) as Rpo. cbn [fst snd] in Rpo.
  pose proof (pg_sepA st m g Hinv) as DA.
  set (n0 := Z.min (x_have (g_x g)) left) in *.
  assert (Hn0 : 0 < n0 <= x_have (g_x g) /\ n0 <= left) by (unfold n0; lia).
  assert (Hwl : zlen (pg_w g left) = n0) by (unfold pg_w; fold n0; apply pr_lsub_len; lia).
  assert (Hwlen : length (gz_bytes (pg_w g left)) = Z.to_nat n0) by (unfold gz_bytes; rewrite length_map; unfold zlen in Hwl; lia).
  assert (Hsrc : bytes_at psegs m nxt (gz_bytes (pg_w g left))).
  { rewrite Enxt. unfold pg_w, lsub, gz_bytes. fold n0. rewrite <- firstn_map, <- skipn_map.
    apply pr_bytes_sub; [exact (proj1 Hob)| lia| lia|]. rewrite length_map. unfold zlen in Elo. lia. }
  assert (Hwr : Forall (fun v => 0 <= v < 256) (pg_w g left)) by (apply pg_forall_lsub; exact Hrange).
  (* the result of the search *)
  assert (Hrr : pg_r g left nxt = 0 \/ nxt <= pg_r g left nxt < nxt + n0).
  { unfold pg_r. destruct (find_byte 10 (gz_bytes (pg_w g left))) as [i|] eqn:Eb; [right| left; reflexivity].
    destruct (find_byte_Some _ _ _ Eb) as (Hl & _). rewrite Hwlen in Hl. lia. }
  assert (Hn' : 0 < pg_n' g left <= n0).
  { unfold pg_n'. destruct (find_byte 10 (gz_bytes (pg_w g left))) as [i|] eqn:Eb; [|fold n0; lia].
    destruct (find_byte_Some _ _ _ Eb) as (Hl & _). rewrite Hwlen in Hl. lia. }
  (* memchr(x.next, '\n', n) *)
  eapply evt_cut.
  { eapply ggl_to_memchr with (A := A) (mode := g_mode g) (fd := g_fd g) (path := addr (fst (g_path g)))
      (size := g_size g) (want := g_want g) (inp := inp) (outp := outp) (direct := g_direct g) (how := how)
      (start := start) (eof := eof) (level := g_level g) (strategy := g_strategy g) (reset := rst) (skip := skip)
      (err := g_err g) (msg := msg_addr addr g) (pad0 := pad0_14 g pad0) (pad1 := pad1) (str := Bf) (bp := Bf + zlen acc)
      (left := left) (len := len0) (seek := g_seek g);
      first [exact Hhead | lia]. }
  intros ms1 (u0 & u1 & u2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & ->).
  fold n0.
  unfold GG_MEMCHR.
  eapply evt_cut.
  { eapply memchr_z with (P := nxt) (c := 10) (n := Z.to_nat n0) (buf := gz_bytes (pg_w g left));
      [exact Hsrc| rewrite Hwlen; lia| lia| rewrite unsigned_lit by lia; reflexivity|
       rewrite unsigned_lit by lia; reflexivity| rewrite unsigned_lit by lia; lia| exact MI]. }
  intros ms2 (v0 & v1 & v2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & m1 & -> & MU1 & WM1 & MI1 & Hsrc1).
  rewrite ret_pc_even by (unfold PC_GGT_CHR; lia).
  assert (Er : memchr_res nxt 10 (Z.of_nat (Z.to_nat n0)) (gz_bytes (pg_w g left)) = pg_r g left nxt).
  { unfold memchr_res, pg_r. rewrite Nat2Z.id. rewrite firstn_all2 by lia. reflexivity. }
  rewrite Er.
  (* memcpy(bp, x.next, n') *)
  eapply evt_cut.
  { eapply ggl_to_memcpy with (A := A) (str := Bf) (len := len0) (bp := Bf + zlen acc) (left := left) (n := n0)
      (nxt := nxt) (r := pg_r g left nxt); lia. }
  intros ms3 (y0 & y1 & y2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & ->).
  assert (En' : ggt_n' (pg_r g left nxt) nxt n0 = pg_n' g left) by (apply pg_n'_eq; lia).
  rewrite En'.
  pose proof (pg_inv_same st m m1 g Hinv MU1 WM1 MI1
                ltac:(unfold ggt_frame; eapply rw_cells_transport; [exact FR| exact MU1| exact WM1| exact I])) as Hinv1.
  assert (Hu1 : u8arr psegs m1 (Bf + zlen acc) rest) by (eapply u8arr_transport; [exact Hu| exact MU1| exact WM1| exact I]).
  assert (Hb1 : u8arr psegs m1 Bf (gz_bytes acc)) by (eapply u8arr_transport; [exact Hb| exact MU1| exact WM1| exact I]).
  destruct (pr_u8arr_split m1 (Bf + zlen acc) rest (pg_n' g left) Hu1 ltac:(lia)) as [Hdst Hrest].
  assert (Hsrc2 : bytes_at psegs m1 nxt (gz_bytes (firstn (Z.to_nat (pg_n' g left)) (pg_w g left)))).
  { unfold gz_bytes. rewrite <- firstn_map. pose proof Hsrc1 as H. unfold gz_bytes in H.
    rewrite <- (firstn_skipn (Z.to_nat (pg_n' g left)) (map (Z_to_bv 8) (pg_w g left))) in H.
    apply bytes_at_app in H. exact (proj1 H). }
  assert (Hsl : length (gz_bytes (firstn (Z.to_nat (pg_n' g left)) (pg_w g left))) = Z.to_nat (pg_n' g left)).
  { unfold gz_bytes. rewrite length_map, length_firstn. unfold zlen in Hwl. lia. }
  unfold GG_MEMCPY.
  eapply evt_cut.
  { eapply memcpy_spec with (src := gz_bytes (firstn (Z.to_nat (pg_n' g left)) (pg_w g left)))
      (junk := firstn (Z.to_nat (pg_n' g left)) rest).
    - rewrite unsigned_lit by lia. exact Hsrc2.
    - rewrite unsigned_lit by lia. exact Hsl.
    - rewrite !unsigned_lit by lia. exact Hdst.
    - rewrite !unsigned_lit by lia. lia.
    - exact MI1. }
  intros ms4 (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m2 & -> & MU2 & WM2 & MI2 & Hc2 & _).
  rewrite ret_pc_even by (unfold PC_GGT_CPY; lia).
  rewrite !unsigned_lit in MU2, Hc2 by lia.
  destruct (pg_cpy_env st m1 m2 g (Bf + zlen acc) (pg_n' g left) Hinv1 MU2 WM2 MI2 ltac:(lia) ltac:(lia)) as [Henv2 Hfr2].
  apply evt_done. apply K.
  - refine (conj Henv2 (conj Hfr2 (conj _ (conj _ (conj Her (conj Hm (conj Hrok Hcl))))))).
    + unfold ggt_frame. eapply rw_cells_transport; [eapply rw_cells_transport; [exact FR| exact MU1| exact WM1| exact I]|
                                           exact MU2| exact WM2|].
      cbn [disjoint_from cells_size csize Nat.add]. split; [lia| exact I].
    + eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| eapply pa_gzf_away; [exact zrd_frame| exact zri_frame|
                           exact Hgf0| exact Eain| exact MU1| exact WM1| apply Forall_forall; intros iv _; exact I]|
                           exact Eain| exact MU2| exact WM2|].
      apply Forall_forall. intros [x y] Hxy. pose proof (Hsep' _ Hxy) as D. cbn [fst snd] in D |- *.
      cbn [disjoint_from]. split; [lia| exact I].
  - intros p Ep. rewrite Eout in Ep. injection Ep as <-. rewrite Enxt, Eoutp. reflexivity.
  - rewrite Enxt, Eoutp. lia.
  - rewrite Enxt, Eoutp. lia.
  - exact Hn'.
  - exact Hwl.
  - rewrite pg_gz_bytes_app. apply pr_u8arr_app.
    + eapply u8arr_transport; [exact Hb1| exact MU2| exact WM2|]. cbn [disjoint_from]. split; [|exact I].
      rewrite pg_len_gz_bytes. lia.
    + rewrite pg_len_gz_bytes. exact (u8arr_of_rw_cells psegs m2 _ _ _ Hc2).
  - eapply u8arr_transport; [exact Hrest| exact MU2| exact WM2|]. cbn [disjoint_from]. split; [lia| exact I].
Qed.


(** gz_fetch keeps the caller's buffer: its arrays stay. *)
Lemma pg_rd_arr_keep : forall (m m' : mem), (forall x : word, Bf <= bv_unsigned x < Bf + len0 -> m' x = m x) ->
  rd_arr psegs m Bf len0 -> rd_arr psegs m' Bf len0.
Proof.
  intros m m' E [bs [Hl Hbs]]. exists bs. split; [exact Hl|]. apply (pg_u8arr_agree m m'); [exact Hbs|].
  intros x Hx. apply E. lia.
Qed.

Lemma pg_arr_keep : forall (m m' : mem) acc rest, (forall x : word, Bf <= bv_unsigned x < Bf + len0 -> m' x = m x) ->
  zlen acc <= len0 -> Z.of_nat (length rest) = len0 - zlen acc ->
  u8arr psegs m Bf (gz_bytes acc) -> u8arr psegs m (Bf + zlen acc) rest ->
  u8arr psegs m' Bf (gz_bytes acc) /\ u8arr psegs m' (Bf + zlen acc) rest.
Proof.
  intros m m' acc rest E Hz Hl H1 H2. assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia). split.
  - apply (pg_u8arr_agree m m'); [exact H1|]. intros x Hx. apply E. rewrite pg_len_gz_bytes in Hx. lia.
  - apply (pg_u8arr_agree m m'); [exact H2|]. intros x Hx. apply E. lia.
Qed.

(** A head write keeps the caller's buffer. *)
Lemma pg_arr_head : forall st m m' g a bs, pg_inv st m g -> munch [(A, A + 136)] m m' -> wmono psegs m m' ->
  Bf <= a -> a + Z.of_nat (length bs) <= Bf + len0 -> u8arr psegs m a bs -> u8arr psegs m' a bs.
Proof.
  intros st m m' g a bs Hinv MU WM H1 H2 U. pose proof (pg_sepA st m g Hinv) as D.
  eapply u8arr_transport; [exact U| exact MU| exact WM|]. cbn [disjoint_from]. split; [|exact I].
  unfold GZ_STATE_SIZE in D. lia.
Qed.

(** The head cells of a handle with bytes in out, and the invariant after a step over [k] of them. *)
Lemma pg_head : forall st m g, pg_inv st m g -> x_have (g_x g) <> 0 ->
  exists nxt inp outp start skip how eof past rst pad0 pad1 po,
    b_ptr (g_out g) = Some po /\ nxt = addr po + x_next (g_x g) /\ 0 < addr po /\ addr po + 2 * g_size g < 2 ^ 63
    /\ 0 <= x_next (g_x g) /\ x_next (g_x g) + x_have (g_x g) = 2 * g_size g
    /\ zlen (b_data (g_out g)) = 2 * g_size g
    /\ rw_cells psegs m A (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g)))
                             (g_size g) (g_want g) inp outp (g_direct g) how start eof past (g_level g) (g_strategy g)
                             rst skip (g_seek g) (g_err g) (msg_addr addr g) (pad0_14 g pad0) pad1)
    /\ forall m' k, munch [(A, A + 136)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
         ggt_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ->
         rw_cells psegs m' A (gz_head (x_have (g_x g) - k) (nxt + k) (x_pos (g_x g) + k) (g_mode g) (g_fd g)
                                (addr (fst (g_path g))) (g_size g) (g_want g) inp outp (g_direct g) how start eof past
                                (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g) (pad0_14 g pad0) pad1) ->
         0 < k <= x_have (g_x g) -> x_pos (g_x g) + k <= POS_MAX -> pg_inv st m' (pg_upd g k).
Proof.
  intros st m g Hinv Hh.
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok & Hcl).
  pose proof Hgf as Hgf0. destruct Hgf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [HA' HA63]].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _ & Hhv & Hsize & Hwant & _).
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & Ok5 & Ok6 & Ok7 & Ok8 & Ok9 & Ok10 & Ok11 & Ok12 & Ok13 & Ok14 & Ok15 &
                      Ok16 & Ok17 & Ok18 & Ok19 & Ok20 & Ok21 & Ok22 & Ok23 & Ok24 & Ok25 & ?Hag).
  specialize (Hhv Hh).
  assert (HS : 0 < g_size g < 2 ^ 30) by (destruct Hsize as [E|E]; lia).
  assert (Hol : out_live g) by (split; [lia| left; exact Hm]).
  pose proof Hfields as (_ & Fout & Fnxt & _).
  destruct (Fout Hol) as (po & Eout & Eoutp).
  pose proof (Fnxt Hol (fun _ => Hh)) as Enxt.
  assert (Elo : zlen (b_data (g_out g)) = 2 * g_size g) by (rewrite (Ok23 Hol), Hm; reflexivity).
  assert (Hpo : In (addr po, addr po + zlen (b_data (g_out g))) (gz_fp addr dblocks iblocks g)).
  { apply in_gzfp_owned. apply (in_fp addr _ (po, zlen (b_data (g_out g)))). apply in_owned_out; [lia| exact Eout]. }
  pose proof Hrng as Hrng'. rewrite Forall_forall in Hrng'. pose proof (Hrng' _ Hpo) as Rpo. cbn [fst snd] in Rpo.
  exists nxt, inp, outp, start, skip, how, eof, past, rst, pad0, pad1, po.
  split; [exact Eout|]. split; [rewrite Enxt, Eoutp; reflexivity|]. split; [lia|]. split; [lia|]. split; [lia|].
  split; [exact Hhv|]. split; [exact Elo|]. split; [exact Hhead|].
  intros m' k MU WM MI FR' GH' Hk Hp.
  assert (Hgf' : gzh st m' A (Some (pg_upd g k))).
  { eapply (pg_rel_hd st m m' g (pg_upd g k) A nxt (nxt + k) inp outp start skip skip ni no ti to how eof past past rst
              ao pad0 pad1 p1 p2);
      [exact Hfile| | exact HA'| exact HA63| exact Eain| exact Hzs| exact Hfields| exact Hmem| exact Hz| exact Hdisj|
       exact Hrng| exact MU| exact WM| exact GH'| | exact Eain| reflexivity| reflexivity| reflexivity| reflexivity|
       reflexivity| reflexivity| reflexivity| reflexivity| reflexivity].
    - apply pg_upd_ok; [exact Hgok| exact Her| exact Hm| exact Hk| exact Hp].
    - apply pg_upd_fields; [exact Hfields| exact Hm| exact Hk]. }
  exact (pg_inv_head st m m' g (pg_upd g k) Hinv MU WM MI FR' Hgf' (pg_upd_er g k Her Hm Hk) Hm
           (pg_rd_same g (pg_upd g k) st Hrok eq_refl eq_refl) eq_refl).
Qed.

(** memcpy returned (0x1fd90) with the newline found or [left] bytes copied: the state updated, the exit. *)
Lemma pg_cpy_exit : forall (g : G) (st : St) (m2 : mem) (acc : list Z) (rest : list byte) (left nxt r : Z)
    (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  left = len0 - 1 - zlen acc -> 0 < left -> pg_inv st m2 g -> g_seek g = 0 -> x_have (g_x g) <> 0 ->
  (forall p, b_ptr (g_out g) = Some p -> nxt = addr p + x_next (g_x g)) ->
  0 < nxt -> nxt + Z.min (x_have (g_x g)) left < 2 ^ 63 -> 0 < pg_n' g left <= Z.min (x_have (g_x g)) left ->
  zlen (pg_w g left) = Z.min (x_have (g_x g)) left ->
  (0 < r < 2 ^ 63 \/ (r = 0 /\ pg_n' g left = left)) ->
  u8arr psegs m2 Bf (gz_bytes (acc ++ firstn (Z.to_nat (pg_n' g left)) (pg_w g left))) ->
  Z.of_nat (length rest) = len0 - zlen acc ->
  u8arr psegs m2 (Bf + zlen acc + pg_n' g left) (skipn (Z.to_nat (pg_n' g left)) rest) ->
  x_pos (g_x g) + left <= gz_used g0 + len0 - 1 -> pg_from g -> frm0 fc ->
  implM psegs (pg_kl (pg_upd g (pg_n' g left), acc ++ firstn (Z.to_nat (pg_n' g left)) (pg_w g left), false)) st Q
    (MS (mkR (wz PC_GGT_CPY) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz Bf) (wz len0) a0 a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz (Bf + zlen acc)) (wz r) (wz nxt) (wz (pg_n' g left)) (wz left) (wz (-1))
             (wz (Z.min (x_have (g_x g)) left)) (wz (pg_n' g left)) s11 t3 t4 t5 t6)
        F (wz PC_GGT_CPY) fc None m2 (seg_rom psegs)).
Proof.
  intros g st m2 acc rest left nxt r t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
         Elf Hlf Hinv Es0 Hh Enx Hnx0 Hnx1 Hn' Hwl Hr Hb Hrl Hu Hpos Hfrom Hfc.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pg_stk st m2 g Hinv) as [STK MI].
  destruct (pg_head st m2 g Hinv Hh) as (nxt2 & inp & outp & start & skip & how & eof & past & rst & pad0 & pad1 & po &
                                         Eout & Enxt & Hpo0 & Hpo1 & Hx0 & Hhv & Elo & Hhead & Hupd).
  assert (Enx2 : nxt2 = nxt) by (rewrite (Enx po Eout); exact Enxt). clear Enxt.
  subst nxt2.
  destruct Hgf as [_ Hok]. destruct (Hok g eq_refl) as [Hgok _]. pose proof Hgok as (Ok1 & Ok2 & Ok3 & _).
  unfold POS_MAX in *.
  set (n' := pg_n' g left) in *.
  eapply implM_evt.
  { eapply ggl_out with (A := A) (lo := lo) (mode := g_mode g) (fd := g_fd g) (path := addr (fst (g_path g)))
      (size := g_size g) (want := g_want g) (inp := inp) (outp := outp) (direct := g_direct g) (how := how)
      (start := start) (eof := eof) (level := g_level g) (strategy := g_strategy g) (reset := rst) (skip := skip)
      (err := g_err g) (msg := msg_addr addr g) (pad0 := pad0_14 g pad0) (pad1 := pad1);
      first [exact FR | exact STK | exact Hhead | exact MI | exact Hr | lia]. }
  intros ms3 (r0 & w0 & w1 & w2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y20 & y21 & y22 & y23 & y24 & y25 & y26 &
              w3 & w4 & w5 & w6 & m3 & -> & FR3 & STK3 & GH3 & MU3 & WM3 & MI3).
  pose proof (Hupd m3 n' MU3 WM3 MI3 FR3 GH3 ltac:(lia) ltac:(lia)) as Hinv3.
  assert (Elen : zlen (firstn (Z.to_nat n') (pg_w g left)) = n') by (apply pg_zlen_firstn; lia).
  assert (Eacc : zlen (acc ++ firstn (Z.to_nat n') (pg_w g left)) = zlen acc + n')
    by (rewrite pg_zlen_app, Elen; reflexivity).
  eapply (pg_exit_bytes (pg_upd g n') st m3 (acc ++ firstn (Z.to_nat n') (pg_w g left)) (skipn (Z.to_nat n') rest)).
  - rewrite Eacc. lia.
  - exact Hinv3.
  - rewrite Eacc. lia.
  - lia.
  - eapply (pg_arr_head st m2 m3 g); [exact Hinv| exact MU3| exact WM3| lia| rewrite pg_len_gz_bytes, Eacc; lia|
                                      exact Hb].
  - rewrite length_skipn, Eacc. lia.
  - eapply (pg_arr_head st m2 m3 g); [exact Hinv| exact MU3| exact WM3| lia| rewrite length_skipn; lia| exact Hu].
  - rewrite (pg_used0 (pg_upd g n') Es0). cbn [pg_upd set_pos set_x g_x x_pos]. lia.
  - split; [exact (proj1 Hfrom)| cbn [pg_upd set_pos set_x g_x x_pos]; pose proof (proj2 Hfrom); lia].
  - exact Hfc.
Qed.

(** memcpy returned (0x1fd90) with no newline found and room left: the state updated, the copy loop again. *)
Lemma pg_cpy_more : forall (P : machine_state -> Prop) (g : G) (st : St) (m2 : mem) (acc : list Z) (left nxt : Z)
    (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  left = len0 - 1 - zlen acc -> pg_inv st m2 g -> x_have (g_x g) <> 0 ->
  (forall p, b_ptr (g_out g) = Some p -> nxt = addr p + x_next (g_x g)) ->
  0 < nxt -> nxt + Z.min (x_have (g_x g)) left < 2 ^ 63 -> 0 < pg_n' g left < left ->
  pg_n' g left <= x_have (g_x g) -> x_pos (g_x g) + left <= gz_used g0 + len0 - 1 ->
  (forall (m3 : mem) (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x26 t3 t4 t5 t6 : word),
     pg_inv st m3 (pg_upd g (pg_n' g left)) -> munch [(A, A + 136)] m2 m3 -> wmono psegs m2 m3 ->
     P (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz Bf) (wz len0) a0 a1 a2 a3 a4 a5 a6 a7
               (wz A) (wz (Bf + zlen acc + pg_n' g left)) x20 x21 x22 (wz (left - pg_n' g left)) (wz (-1))
               (wz (x_have (g_x g) - pg_n' g left)) x26 s11 t3 t4 t5 t6)
          F (wz PC_GGT_LOOP) fc None m3 (seg_rom psegs))) ->
  evt psegs P
    (MS (mkR (wz PC_GGT_CPY) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz Bf) (wz len0) a0 a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz (Bf + zlen acc)) (wz 0) (wz nxt) (wz (pg_n' g left)) (wz left) (wz (-1))
             (wz (Z.min (x_have (g_x g)) left)) (wz (pg_n' g left)) s11 t3 t4 t5 t6)
        F (wz PC_GGT_CPY) fc None m2 (seg_rom psegs)).
Proof.
  intros P g st m2 acc left nxt t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Elf Hinv Hh Enx Hnx0 Hnx1 Hn'1 Hn'2
         Hpos K.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pg_stk st m2 g Hinv) as [STK MI].
  destruct (pg_head st m2 g Hinv Hh) as (nxt2 & inp & outp & start & skip & how & eof & past & rst & pad0 & pad1 & po &
                                         Eout & Enxt & Hpo0 & Hpo1 & Hx0 & Hhv & Elo & Hhead & Hupd).
  assert (Enx2 : nxt2 = nxt) by (rewrite (Enx po Eout); exact Enxt). clear Enxt.
  subst nxt2.
  destruct Hgf as [_ Hok]. destruct (Hok g eq_refl) as [Hgok _]. pose proof Hgok as (Ok1 & Ok2 & Ok3 & _).
  unfold POS_MAX in *.
  eapply evt_cut.
  { eapply ggl_more with (A := A) (lo := lo) (mode := g_mode g) (fd := g_fd g) (path := addr (fst (g_path g)))
      (size := g_size g) (want := g_want g) (inp := inp) (outp := outp) (direct := g_direct g) (how := how)
      (start := start) (eof := eof) (level := g_level g) (strategy := g_strategy g) (reset := rst) (skip := skip)
      (err := g_err g) (msg := msg_addr addr g) (pad0 := pad0_14 g pad0) (pad1 := pad1);
      first [exact FR | exact STK | exact Hhead | exact MI | lia]. }
  intros ms3 (r0 & w0 & w1 & w2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y20 & y21 & y22 & y26 & w3 & w4 & w5 & w6 &
              m3 & -> & FR3 & STK3 & GH3 & MU3 & WM3 & MI3).
  apply evt_done. apply K; [exact (Hupd m3 (pg_n' g left) MU3 WM3 MI3 FR3 GH3 ltac:(lia) ltac:(lia))| exact MU3|
                            exact WM3].
Qed.

(** The copy loop (0x1fd2c): [acc] read into the caller's buffer, [left] bytes of room. *)
Lemma pg_main : forall n (g : G) (st : St) (m : mem) (acc : list Z) (rest : list byte) (bp left : Z)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x26 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  bp = Bf + zlen acc -> left = len0 - 1 - zlen acc -> 0 < left -> pg_inv st m g -> g_seek g = 0 ->
  u8arr psegs m Bf (gz_bytes acc) -> Z.of_nat (length rest) = len0 - zlen acc -> u8arr psegs m bp rest ->
  x_pos (g_x g) + left <= gz_used g0 + len0 - 1 -> pg_from g -> frm0 fc ->
  implM psegs (gzgets_loop gops gfuel n g left acc) st (fun r s' ms' => implM psegs (pg_kl r) s' Q ms')
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz Bf) (wz len0) a0 a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz bp) x20 x21 x22 (wz left) (wz (-1)) (wz (x_have (g_x g))) x26 s11 t3 t4 t5 t6)
        F (wz PC_GGT_LOOP) fc None m (seg_rom psegs)).
Proof.
  induction n as [|n IH]; intros g st m acc rest bp left ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x26 t3 t4 t5 t6
    F fc Ebp Elf Hlf Hinv Es0 Hb Hrl Hu Hpos Hfrom Hfc.
  { cbn [gzgets_loop]. apply pg_implM_gunr. }
  subst bp.
  assert (Hz0 : 0 <= zlen acc) by (unfold zlen; lia).
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pg_stk st m g Hinv) as [STK MI].
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hbytes & _).
  destruct (Z.eq_dec (x_have (g_x g)) 0) as [Eh0|Eh0].
  - (* out empty: gz_fetch *)
    apply pg_loop_fetch; [exact Eh0|].
    rewrite Eh0.
    eapply implM_evt; [eapply ggl_to_fetch with (A := A)|].
    intros ms1 (c1 & ->).
    pose proof (FETCHC g A Eh0) as FC. unfold gz_contract, call_contract in FC.
    eapply implM_mono.
    { change (wz GZ_FETCH) with (wz (gzio_pc FGz_fetch)).
      eapply FC; [exact Henv| cbv beta; unfold rd_live; exact (conj (conj Hgf eq_refl) (conj Hm (conj Her Hrok)))|
                  rewrite pg_sp'; lia| exact pg_sp_mod| exact Hfc]. }
    intros [g1 r1] st2 ms2 Hpost. unfold gz_post in Hpost.
    destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FF2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres).
    destruct Hres as [(Ec0 & Hr & Hm1 & Hgf2 & Her1 & Hrok1) [Hpos1 Hlr1]].
    cbn [fst snd] in Ec0, Hr, Hm1, Hgf2, Her1, Hrok1, Hpos1, Hlr1.
    rewrite ret_pc_even by (unfold PC_GGT_MFETCH; lia).
    destruct (pg_fetch_ret st st2 m m2 g g1 Hinv Hfr2 Henv2 Hgf2 Her1 Hm1 Hrok1) as [Hinv2 Hkeep].
    destruct (pg_stk st2 m2 g1 Hinv2) as [STK2 MI2]. pose proof Hinv2 as (_ & _ & FR2 & _).
    destruct (pg_arr_keep m m2 acc rest Hkeep ltac:(lia) Hrl Hb Hu) as [Hb2 Hu2].
    destruct (Her1 g1 eq_refl Hm1) as (_ & _ & Eain1 & _).
    assert (Hfrom1 : pg_from g1)
      by (split; [rewrite (same_pos_fd g g1 Hpos1); exact (proj1 Hfrom)| rewrite (proj1 Hpos1); exact (proj2 Hfrom)]).
    assert (Eused1 : gz_used g1 = x_pos (g_x g)) by (rewrite (same_pos_used g g1 Hpos1); exact (pg_used0 g Es0)).
    assert (Hhv1 : x_have (g_x g1) = 0) by (rewrite (same_pos_have g g1 Hpos1); exact Eh0).
    subst e0. rewrite (pa_gzw_wz r1). cbv beta. cbn [fst snd].
    rewrite Hhv1.
    pose proof Hgf2 as Hgf2'. destruct Hgf2' as [[Hfile1 Hrel1] Hok1].
    destruct (Hok1 g1 eq_refl) as [Hgok1 [HA1 HA1']].
    destruct Hrel1 as (nx1 & ip1 & op1 & sa1 & sk1 & ni1 & no1 & ti1 & to1 & hw1 & eo1 & pa1 & rs1 & ao1 & q0 & q1 &
                       z1 & z2 & Hh1 & Hzs1 & Hf1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
    rewrite Hhv1 in Hh1.
    destruct Hr as [Er|Er]; subst r1.
    + (* 0: the end of the file, past = 1 *)
      replace ((0 =? -1) && (0 =? 0)) with false by reflexivity. replace (0 =? 0) with true by reflexivity.
      cbv iota. cbv beta.
      assert (Hgf3 : forall m3, munch [(A, A + 136)] m2 m3 -> wmono psegs m2 m3 ->
                rw_cells psegs m3 A (gz_head 0 nx1 (x_pos (g_x g1)) (g_mode g1) (g_fd g1)
                                       (addr (fst (g_path g1))) (g_size g1) (g_want g1) ip1 op1 (g_direct g1) hw1 sa1
                                       eo1 1 (g_level g1) (g_strategy g1) rs1 sk1 (g_seek g1) (g_err g1)
                                       (msg_addr addr g1) (pad0_14 g1 q0) q1) ->
                gzh st2 m3 A (Some (set_past 1 g1))).
      { intros m3 MU3 WM3 GH3.
        eapply (pg_rel_hd st2 m2 m3 g1 (set_past 1 g1) A nx1 nx1 ip1 op1 sa1 sk1 sk1 ni1 no1 ti1 to1 hw1 eo1 pa1 1 rs1
                  ao1 q0 q1 z1 z2);
          [exact Hfile1| exact (pg_past_ok g1 Hgok1)| exact HA1| exact HA1'| exact Eain1| exact Hzs1| exact Hf1|
           exact Hmem1| exact Hz1| exact Hdisj1| exact Hrng1| exact MU3| exact WM3| |
           exact (pg_past_fields g1 _ _ _ _ _ _ _ _ _ _ _ _ Hf1 Hm1)| exact Eain1| reflexivity| reflexivity|
           reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity].
        change (x_have (g_x (set_past 1 g1))) with (x_have (g_x g1)). rewrite Hhv1. exact GH3. }
      destruct acc as [|a acc'].
      * (* nothing copied: NULL *)
        unfold pg_kl. cbv beta iota.
        replace (Bf + zlen (@nil Z)) with Bf by (unfold zlen; cbn; lia).
        eapply evt_mono.
        { eapply ggl_past_null with (A := A) (lo := lo) (mode := g_mode g1) (fd := g_fd g1)
            (path := addr (fst (g_path g1))) (size := g_size g1) (want := g_want g1) (inp := ip1) (outp := op1)
            (direct := g_direct g1) (how := hw1) (start := sa1) (eof := eo1) (level := g_level g1)
            (strategy := g_strategy g1) (reset := rs1) (skip := sk1) (seek := g_seek g1) (err := g_err g1)
            (msg := msg_addr addr g1) (pad0 := pad0_14 g1 q0) (pad1 := q1);
            first [exact FR2 | exact STK2 | exact Hh1 | exact MI2 | lia]. }
        intros ms3 (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 & -> & MU3 & WM3 & MI3 &
                    STK3 & GH3).
        apply pg_implM_gret. apply evt_done.
        eapply (pg_exit_none st2 m2 m3 g1 (set_past 1 g1) [(A, A + 136)]);
          [exact Hinv2| exact MU3| | exact WM3| exact MI3| exact (Hgf3 m3 MU3 WM3 GH3)| exact (pg_past_er g1 Her1)|
           exact Hm1| exact (pg_rd_same g1 (set_past 1 g1) st2 Hrok1 eq_refl eq_refl)| reflexivity| | exact Hfrom1| |
           exact Hfc2].
        -- intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
           split; [unfold GZ_STATE_SIZE in Hx; lia| exact I].
        -- change (gz_used (set_past 1 g1)) with (gz_used g1). rewrite Eused1. lia.
        -- exists (gz_bytes [] ++ rest). split; [rewrite length_app, Nat2Z.inj_add, pg_len_gz_bytes; lia|].
           apply pr_u8arr_app.
           ++ eapply (pg_arr_head st2 m2 m3 g1); [exact Hinv2| exact MU3| exact WM3| lia| rewrite pg_len_gz_bytes; lia|
                                                exact Hb2].
           ++ rewrite pg_len_gz_bytes. eapply (pg_arr_head st2 m2 m3 g1); [exact Hinv2| exact MU3| exact WM3| lia| lia|
                                                                         exact Hu2].
      * (* bytes copied: past = 1, the NUL, buf *)
        unfold pg_kl. cbv beta iota.
        assert (Hp0 : 0 < zlen (a :: acc')) by (unfold zlen; cbn [length]; lia).
        eapply evt_cut.
        { eapply ggl_past_mark with (A := A) (lo := lo) (mode := g_mode g1) (fd := g_fd g1)
            (path := addr (fst (g_path g1))) (size := g_size g1) (want := g_want g1) (inp := ip1) (outp := op1)
            (direct := g_direct g1) (how := hw1) (start := sa1) (eof := eo1) (level := g_level g1)
            (strategy := g_strategy g1) (reset := rs1) (skip := sk1) (seek := g_seek g1) (err := g_err g1)
            (msg := msg_addr addr g1) (pad0 := pad0_14 g1 q0) (pad1 := q1);
            first [exact FR2 | exact STK2 | exact Hh1 | exact MI2 | lia]. }
        intros ms3 (r0 & w0 & w1 & w2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y20 & y21 & y22 & y23 & y24 & y25 & y26 &
                    w3 & w4 & w5 & w6 & m3 & -> & FR3 & STK3 & GH3 & MU3 & WM3 & MI3).
        pose proof (pg_inv_head st2 m2 m3 g1 (set_past 1 g1) Hinv2 MU3 WM3 MI3 FR3 (Hgf3 m3 MU3 WM3 GH3)
                      (pg_past_er g1 Her1) Hm1 (pg_rd_same g1 (set_past 1 g1) st2 Hrok1 eq_refl eq_refl) eq_refl)
          as Hinv3.
        apply evt_done. apply pg_implM_gret.
        eapply (pg_nul_exit (set_past 1 g1) st2 m3 (a :: acc') rest);
          [reflexivity| exact Hinv3| lia| | exact Hrl| | | exact Hfrom1| exact Hfc2].
        -- eapply (pg_arr_head st2 m2 m3 g1); [exact Hinv2| exact MU3| exact WM3| lia| rewrite pg_len_gz_bytes; lia|
                                             exact Hb2].
        -- eapply (pg_arr_head st2 m2 m3 g1); [exact Hinv2| exact MU3| exact WM3| lia| lia| exact Hu2].
        -- change (gz_used (set_past 1 g1)) with (gz_used g1). rewrite Eused1. lia.
    + (* -1 with out empty (1.4): the exit with what was copied *)
      replace ((-1 =? -1) && (0 =? 0)) with true by reflexivity. cbv iota. cbv beta.
      eapply evt_cut.
      { eapply ggl_fetch_m1 with (A := A) (mode := g_mode g1) (fd := g_fd g1)
          (path := addr (fst (g_path g1))) (size := g_size g1) (want := g_want g1) (inp := ip1) (outp := op1)
          (direct := g_direct g1) (how := hw1) (start := sa1) (eof := eo1) (level := g_level g1)
          (strategy := g_strategy g1) (reset := rs1) (skip := sk1) (seek := g_seek g1) (err := g_err g1)
          (msg := msg_addr addr g1) (pad0 := pad0_14 g1 q0) (pad1 := q1)
          (P := fun m3 => u8arr psegs m3 Bf (gz_bytes acc) /\ u8arr psegs m3 (Bf + zlen acc) rest);
          first [exact FR2 | exact STK2 | exact Hh1 | exact (conj Hb2 Hu2) | exact MI2]. }
      intros ms3 (r0 & w0 & w1 & w2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & y20 & y21 & y22 & y23 & y24 & y25 & y26 &
                  w3 & w4 & w5 & w6 & m3 & -> & FR3 & STK3 & [Hb3 Hu3] & MU3 & WM3 & MI3).
      pose proof (pg_inv_same st2 m2 m3 g1 Hinv2 MU3 WM3 MI3 FR3) as Hinv3.
      apply evt_done.
      eapply (pg_exit_bytes g1 st2 m3 acc rest); [reflexivity| exact Hinv3| lia| lia| exact Hb3| exact Hrl| exact Hu3|
                                                 rewrite Eused1; lia| exact Hfrom1| exact Hfc2].
  - (* bytes in out *)
    apply pg_loop_have; [exact Eh0|].
    assert (Hwr : Forall (fun v => 0 <= v < 256) (pg_w g left)) by (apply pg_forall_lsub; exact Hbytes).
    destruct (pg_find_cases g left Hwr) as [(i & Eb & Hi & Ef & En')|(Eb & Ef & En')].
    + (* the newline found: the bytes through it, the exit *)
      rewrite (pg_body_found n g left acc i _ Ef).
      change (lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min (x_have (g_x g)) left)) with (pg_w g left).
      rewrite <- En'.
      apply pg_implM_gret. cbv beta.
      eapply pg_chr_cpy; [exact Elf| exact Hlf| exact Hinv| exact Eh0| exact Hb| exact Hrl| exact Hu| exact Hbytes|].
      intros m2 nxt v0 v1 v2 e0 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 Hinv2 Enx Hnx0 Hnx1 Hn' Hwl Hb2 Hu2. cbv beta.
      eapply pg_cpy_exit; [exact Elf| exact Hlf| exact Hinv2| exact Es0| exact Eh0| exact Enx| exact Hnx0| exact Hnx1|
                           exact Hn'| exact Hwl| | exact Hb2| exact Hrl| exact Hu2| exact Hpos| exact Hfrom| exact Hfc].
      left. unfold pg_r. rewrite Eb. cbv beta iota. lia.
    + (* no newline *)
      rewrite (pg_body_nf n g left acc Ef).
      change (lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min (x_have (g_x g)) left)) with (pg_w g left).
      rewrite <- En'.
      assert (Er0 : forall nxt, pg_r g left nxt = 0) by (intros nxt; unfold pg_r; rewrite Eb; reflexivity).
      destruct (Z.eq_dec (left - pg_n' g left) 0) as [El0|El0].
      * (* left bytes copied: the exit *)
        rewrite El0. replace (negb (0 =? 0)) with false by reflexivity. cbv iota.
        apply pg_implM_gret. cbv beta.
        eapply pg_chr_cpy; [exact Elf| exact Hlf| exact Hinv| exact Eh0| exact Hb| exact Hrl| exact Hu| exact Hbytes|].
        intros m2 nxt v0 v1 v2 e0 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 Hinv2 Enx Hnx0 Hnx1 Hn' Hwl Hb2 Hu2. cbv beta.
        eapply pg_cpy_exit; [exact Elf| exact Hlf| exact Hinv2| exact Es0| exact Eh0| exact Enx| exact Hnx0| exact Hnx1|
                             exact Hn'| exact Hwl| | exact Hb2| exact Hrl| exact Hu2| exact Hpos| exact Hfrom| exact Hfc].
        right. split; [apply Er0| lia].
      * (* room left: the copy loop again *)
        replace (negb (left - pg_n' g left =? 0)) with true
          by (rewrite (proj2 (Z.eqb_neq _ _) El0); reflexivity).
        cbv iota.
        apply pg_implM_of_evt.
        eapply pg_chr_cpy; [exact Elf| exact Hlf| exact Hinv| exact Eh0| exact Hb| exact Hrl| exact Hu| exact Hbytes|].
        intros m2 nxt v0 v1 v2 e0 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 Hinv2 Enx Hnx0 Hnx1 Hn' Hwl Hb2 Hu2. cbv beta.
        rewrite (Er0 nxt).
        apply pg_implM_of_evt.
        assert (Elen : zlen (firstn (Z.to_nat (pg_n' g left)) (pg_w g left)) = pg_n' g left)
          by (apply pg_zlen_firstn; lia).
        eapply pg_cpy_more; [exact Elf| exact Hinv2| exact Eh0| exact Enx| exact Hnx0| exact Hnx1| lia| lia| exact Hpos|].
        intros m3 r0 w0 w1 w2 b0 b1 b2 b3 b4 b5 b6 b7 y20 y21 y22 y26 w3 w4 w5 w6 Hinv3 MU3 WM3. cbv beta.
        eapply (IH (pg_upd g (pg_n' g left)) st m3 (acc ++ firstn (Z.to_nat (pg_n' g left)) (pg_w g left))
                   (skipn (Z.to_nat (pg_n' g left)) rest));
          [| | lia| exact Hinv3| exact Es0| | | | | | exact Hfc].
        -- rewrite pg_zlen_app, Elen. lia.
        -- rewrite pg_zlen_app, Elen. lia.
        -- eapply (pg_arr_head st m2 m3 g); [exact Hinv2| exact MU3| exact WM3| lia|
                                            rewrite pg_len_gz_bytes, pg_zlen_app, Elen; lia| exact Hb2].
        -- rewrite length_skipn, pg_zlen_app, Elen. lia.
        -- eapply (pg_arr_head st m2 m3 g); [exact Hinv2| exact MU3| exact WM3| lia| rewrite length_skipn; lia|
                                            exact Hu2].
        -- cbn [pg_upd set_pos set_x g_x x_pos]. lia.
        -- split; [exact (proj1 Hfrom)| cbn [pg_upd set_pos set_x g_x x_pos]; pose proof (proj2 Hfrom); lia].
Qed.

(** After the skip (0x20400): 1.4: the empty string for len = 1, else the copy loop with left = len - 1. *)
Lemma pg_after_skip : forall (g : G) (st : St) (m : mem)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x19 x20 x21 x22 x23 x24 x25 x26 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  pg_inv st m g -> g_seek g = 0 -> x_pos (g_x g) <= gz_used g0 -> rd_arr psegs m Bf len0 -> pg_from g -> frm0 fc ->
  implM psegs (pg_ks len0 (g, 0)) st Q
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz Bf) (wz len0) a0 a1 a2 a3 a4 a5 a6 a7
             (wz A) x19 x20 x21 x22 x23 x24 x25 x26 s11 t3 t4 t5 t6)
        F (wz PC_GGT_MAIN) fc None m (seg_rom psegs)).
Proof.
  intros g st m ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x19 x20 x21 x22 x23 x24 x25 x26 t3 t4 t5 t6 F fc
    Hinv Es0 Hp0 [bs [Hbl Hbs]] Hfrom Hfc.
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pg_stk st m g Hinv) as [STK MI].
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
  unfold pg_ks. replace (0 =? -1) with false by reflexivity. cbv iota.
  destruct (Z.eq_dec len0 1) as [E1|E1].
  - (* len = 1: the empty string *)
    replace (len0 - 1 =? 0) with true by (rewrite E1; reflexivity). cbv iota. apply pg_implM_gret.
    replace (wz len0) with (wz 1) by (rewrite E1; reflexivity).
    eapply evt_cut.
    { eapply ggm_left0 with (A := A) (lo := lo) (P := fun m1 => u8arr psegs m1 Bf bs);
        first [exact FR | exact STK | exact Hbs | exact MI]. }
    intros ms1 (r0 & w0 & w1 & w2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y20 & y21 & y22 & y23 & y24 & y25 & y26 &
                w3 & w4 & w5 & w6 & m1 & -> & FR1 & STK1 & Hbs1 & MU1 & WM1 & MI1).
    pose proof (pg_inv_same st m m1 g Hinv MU1 WM1 MI1 FR1) as Hinv1.
    replace (wz 1) with (wz len0) by (rewrite E1; reflexivity).
    eapply (pg_nul_exit g st m1 [] bs Bf); [unfold zlen; cbn; lia| exact Hinv1| unfold zlen; cbn; lia| |
                                           unfold zlen; cbn; lia| | | exact Hfrom| exact Hfc].
    + change (gz_bytes []) with (@nil byte). apply pg_u8arr_nil. lia.
    + replace (Bf + zlen (@nil Z)) with Bf by (unfold zlen; cbn; lia). exact Hbs1.
    + rewrite (pg_used0 g Es0). lia.
  - (* the copy loop *)
    replace (len0 - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv iota.
    apply pg_implM_gbind'.
    pose proof Hgf as Hgf0. destruct Hgf0 as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok _].
    destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                      p1 & p2 & Hhead & _).
    pose proof Hgok as (Ok1 & _).
    eapply implM_evt.
    { eapply ggm_start with (A := A) (lo := lo) (buf := Bf) (len := len0);
        first [exact FR | exact STK | exact Hhead | exact MI | lia]. }
    intros ms1 (r0 & w0 & w1 & w2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y20 & y21 & y22 & y26 & w3 & w4 & w5 & w6 &
                m1 & -> & FR1 & STK1 & _ & MU1 & WM1 & MI1).
    pose proof (pg_inv_same st m m1 g Hinv MU1 WM1 MI1 FR1) as Hinv1.
    eapply (pg_main gfuel g st m1 [] bs Bf (len0 - 1)); [| | lia| exact Hinv1| exact Es0| | | | | exact Hfrom| exact Hfc].
    + unfold zlen; cbn; lia.
    + unfold zlen; cbn; lia.
    + change (gz_bytes []) with (@nil byte). apply pg_u8arr_nil. lia.
    + unfold zlen; cbn; lia.
    + eapply u8arr_transport; [exact Hbs| exact MU1| exact WM1| exact I].
    + lia.
Qed.

(** The handle's cells and relation inside the invariant (GzR/PRead's [pr_rel]). *)
Lemma pg_rel : forall st m g, pg_inv st m g ->
  exists nxt inp outp skip ni no ti to rst ao pad0 pad1 p1 p2,
    rw_cells psegs m A (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g)))
                          (g_size g) (g_want g) inp outp (g_direct g) (g_how g) (g_start g) (g_eof g) (g_past g)
                          (g_level g) (g_strategy g) rst skip (g_seek g) (g_err g) (msg_addr addr g)
                          (pad0_14 g pad0) pad1)
    /\ rw_cells psegs m (A + GZ_OFF_STRM) (zs_head ni 0 ti no ao to p1 p2)
    /\ gz_fields addr g inp outp nxt (g_start g) skip ni no (g_how g) (g_eof g) (g_past g) rst ao
    /\ gz_mem psegs addr dblocks iblocks m g inp outp ni
    /\ gz_zstate psegs zrd zri d_tin d_tout i_tin i_tout m (A + GZ_OFF_STRM) g ti to
    /\ ivs_disjoint (gz_fp addr dblocks iblocks g)
    /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g)
    /\ A = addr (g_self g) /\ gz_ok g /\ A + GZ_STATE_SIZE < 2 ^ 63 /\ s_ain (g_strm g) = 0 /\ skip = g_skip g.
Proof.
  intros st m g (_ & _ & _ & Hgz & Her & Hm & _).
  destruct Hgz as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as (Hgok & H0 & H1).
  destruct (Her g eq_refl Hm) as (_ & _ & Eain & _).
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hf & Hmem & Hz & Hdisj & Hrng).
  pose proof Hf as (_ & _ & _ & Hfrd & _ & Hsk & _). destruct (Hfrd Hm) as (Est & Ehw & Eef & Eps).
  subst start how eof past.
  rewrite Eain in Hzs.
  exists nxt, inp, outp, skip, ni, no, ti, to, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead|]. split; [exact Hzs|]. split; [exact Hf|]. split; [exact Hmem|]. split; [exact Hz|].
  split; [exact Hdisj|]. split; [exact Hrng|]. split; [exact Hfile|]. split; [exact Hgok|].
  split; [exact H1|]. split; [exact Eain| exact Hsk].
Qed.

(** gz_error(state, Z_BUF_ERROR, "unexpected end of file") at the end of the input inside the skip, returning to [R]
    inside gzgets' frame: the handle [pd_ge g 0 e mg], the caller's buffer untouched (GzR/PRead's [pr_err]). *)
Lemma pg_err : forall (R : Z) (g : G) (st : St) (m : mem)
    (s0v s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (K : G -> St -> machine_state -> Prop),
  pg_inv st m g -> g_how g = GZIP -> g_eof g = 1 -> x_have (g_x g) = 0 -> frm0 fc -> 0 <= R < 2 ^ 64 -> R mod 2 = 0 ->
  (forall (h e : Z) (mg : option (ptr * list Z)) (st1 : St) (m1 : mem)
          (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F1 : bvmap 5 word) (fc1 : bv 32),
     pg_inv st1 m1 (pd_ge g h e mg) -> frm0 fc1 -> h = 0 -> (e = Z_BUF_ERROR \/ e = Z_MEM_ERROR) ->
     (forall x : word, Bf <= bv_unsigned x < Bf + len0 -> m1 x = m x) ->
     K (pd_ge g h e mg) st1
       (MS (mkR (wz R) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7
                s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6) F1 (wz R) fc1 None m1 (seg_rom psegs))) ->
  implM psegs (gz_error gops g Z_BUF_ERROR (Some msg_unexpected_eof)) st K
    (MS (mkR (wz R) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 s0v s1v (wz A) (wz (-5)) (wz GDC_MSG_EOF)
             a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6) F (wz GZ_ERROR_FN) fc None m
        (seg_rom psegs)).
Proof.
  laws. intros R g st m s0v s1v s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc K
    INV Ehow Heof1 Hhv0 Hfc HR64 HR KK.
  pose proof INV as (Henv & Hfr & FR & Hgz & Her & Hm & Hrok & Hcl). unfold ggt_frame in FR.
  destruct (pg_stk st m g INV) as [STK MI].
  pose proof pg_sp' as Hspi. pose proof pg_sp_mod as Hsp96.
  pose proof Hgz as Hgz0. destruct Hgz as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [HA' HA63]].
  destruct (Her g eq_refl Hm) as (EL & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok & Hob &
                                  Hjk & Hbuf & Hag).
  assert (Hsz : g_size g <> 0).
  { destruct EL as [E|(_ & _ & S)]; [|exact S]. rewrite Ehow in E. unfold GZIP, LOOK in E. lia. }
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  assert (Hsrc : s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off) by (intros N; contradiction).
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hinterr & _ & _ & _ & _ & _ &
                      Hpc & Hplen & _).
  pose proof (pd_own_err_perm dblocks iblocks g Hsz) as HOperm.
  assert (Hpin : In (fst (g_path g), zlen (snd (g_path g)) + 1) (pd_own_err dblocks iblocks g)).
  { unfold pd_own_err. apply in_or_app. right. apply in_or_app. right. left. reflexivity. }
  pose proof (pd_own_err_sep addr dblocks iblocks g Hsz Hdisj) as HOdisj.
  assert (Hmsgr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
  { intros p bs Em.
    pose proof (proj1 (Forall_forall _ _) Hrng (addr p, addr p + (zlen bs + 1))
                  (in_gzfp_owned addr dblocks iblocks g _
                     (in_fp addr (gz_owned dblocks iblocks g) (p, zlen bs + 1) (in_owned_msg dblocks iblocks g p bs Em))))
      as H.
    cbn [fst snd] in H. unfold zlen in H. lia. }
  assert (Hpath : cstr psegs m (addr (fst (g_path g))) (snd (g_path g))).
  { pose proof Hmem as (_ & _ & _ & Hp & _). split; [exact (proj1 Hp)| exact Hpc]. }
  pose proof (ERR g Z_BUF_ERROR (Some msg_unexpected_eof) GDC_MSG_EOF (pd_own_err dblocks iblocks g) nxt inp outp start
                skip how eof past rst pad0 pad1 ltac:(unfold in_int, Z_BUF_ERROR; lia) Hinterr
                ltac:(rewrite <- Hfile; exact HA') ltac:(rewrite <- Hfile; exact HA63) Hplen Hpin HOdisj Hmok Hmsgr) as GE.
  cbv zeta in GE. unfold call_contract in GE.
  change (wz GZ_ERROR_FN) with (wz (gzio_pc FGz_error)).
  assert (Henv' : env c st m ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ pd_own_err dblocks iblocks g)
                    (wz (bv_unsigned sp + -96)) tp lo).
  { eapply Lperm; [exact HOperm| exact Henv]. }
  destruct (pd_lit_eof m MI) as (Lc & Lro & Lsl).
  eapply implM_mono.
  { eapply GE; [exact Henv' | | rewrite Hspi; lia | exact Hsp96 | exact Hfc].
    cbv beta. split; [|split; [|split; [|split]]].
    - rewrite <- Hfile. exact Hhead.
    - exact Hpath.
    - rewrite <- Hfile. reflexivity.
    - rewrite pa_gzw_wz. reflexivity.
    - split; [exact Lc|]. split; [exact Lro|]. split; [vm_compute; discriminate|]. split; [reflexivity| intros _; exact Lsl]. }
  intros g' s' ms' Hp. unfold gz_post in Hp.
  destruct Hp as (k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & k8 & k9 & k10 & k11 & k12 & k13 & k14 & F' & fc' & m' & -> &
                  Hfc' & Henv2 & Hfr2 & Hk2 & (Her2 & Hmok2 & Hhead2 & Hmsg2)).
  rewrite (ret_pc_even R HR64 HR).
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  destruct Her2 as (h & e' & mg & Eg' & He' & Hh'). subst g'.
  change (set_msg mg (set_err e' (set_have h g))) with (pd_ge g h e' mg) in *.
  assert (Eh0 : h = 0) by (destruct Hh' as [E|E]; [exact E| rewrite E; exact Hhv0]).
  assert (KA : In (A + GZ_OFF_STRM, A + GZ_STATE_SIZE)
                  ((addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE)
                   :: fp_of addr (pd_own_err dblocks iblocks g)))
    by (left; rewrite Hfile; reflexivity).
  assert (KPe : keeps psegs (pd_kept addr dblocks iblocks g) m m').
  { eapply keeps_sub; [exact Hk2|]. apply not_outside_sub. constructor.
    + exists (addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_STATE_SIZE). split; [left; reflexivity|].
      cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
    + apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
      unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn). right. apply in_fp.
      unfold pd_own_err. apply in_app_or in Hpn. destruct Hpn as [Hpn|Hpn]; [apply in_or_app; left; exact Hpn|].
      apply in_or_app. right. apply in_or_app. right. exact Hpn. }
  pose proof Hfields as (_ & Hfo & _). destruct (Hfo (conj Hsz (or_introl Hm))) as (po' & Epo' & Eoutp).
  assert (Hout_e : In (po', zlen (b_data (g_out g))) (pd_own_err dblocks iblocks g)).
  { unfold pd_own_err, buf_allocs. rewrite Epo'. apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
  pose proof (in_fp addr _ _ Hout_e) as Hoi. cbn [fst snd] in Hoi.
  assert (U2 : u8arr psegs m' outp (gz_bytes (b_data (g_out g)))).
  { pose proof Hmem as (_ & Hou & _). specialize (Hou (conj Hsz (or_introl Hm))).
    apply (GzCall.u8arr_agree psegs m m' _ _ Hou).
    eapply keeps_agree_iv; [exact Hk2| right; exact Hoi| lia|].
    unfold gz_bytes, zlen. rewrite length_map. lia. }
  assert (ZP2 : rw_cells psegs m' (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)).
  { rewrite <- Hfile. eapply pa_keeps_cells; [exact Hzs| exact Hk2| exact KA| lia|].
    rewrite zs_head_size. unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB. cbn. lia. }
  rewrite Hfile in Hz.
  pose proof (Lmono c st s' m m' sp (wz (bv_unsigned sp + -96)) [] [] Hfr2 ltac:(rewrite Hspi; lia) (fun x H => H))
    as Fr0.
  assert (T2 : pg_inv s' m' (pd_ge g h e' mg)).
  { refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj Hm (conj _ _))))))).
    - eapply Lperm; [exact (pd_ge_perm dblocks iblocks g h e' mg Hsz)| exact Henv2].
    - eapply Ltrans; [exact Hfr| eapply Lmono; [exact Hfr2| rewrite Hspi; lia| intros x Hx; exact I]].
    - unfold ggt_frame. apply (pa_rw_cells_eq psegs m m' _ _ FR). intros x Hx.
      eapply Labove; [exact Hfr2| rewrite Hspi; lia| exact I].
    - split.
      + split; [exact Hfile|]. rewrite Hfile.
        refine (pd_ge_rel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_keeps zri_keeps m m' g h e' mg nxt
                  inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 Hh' Hfields Hmem Hz Hdisj Hrng ZP2 Hm
                  Hsz Hsrc KPe U2 Hhead2 _).
        intros p bs Em. exact (Hmsg2 p bs Em).
      + intros g1 E. injection E as <-. split; [| split; assumption].
        apply pd_ge_ok; [exact Hgok| exact Hh'|]. destruct He' as [-> | ->]; unfold in_int, Z_BUF_ERROR, Z_MEM_ERROR; lia.
    - intros g1 E Hm1. injection E as <-.
      exact (pd_ge_er g h e' mg (Her g eq_refl) Hm He' (fun _ => conj Heof1 Ehow) Hh' Hmok2 Hm1).
    - intros g1 E _. injection E as <-. exact (rd_frame _ _ _ _ _ _ _ _ Hfr2 (Hrok g eq_refl Hm)).
    - exact (pg_client_frame c st s' m m' sp [] Bf len0 Fr0 Hcl). }
  eapply KK; [exact T2| exact Hfc'| exact Eh0| exact He'|].
  intros x Hx. exact (pg_client_keep c st s' m m' sp [] Bf len0 x Fr0 Hcl Hx I).
Qed.

(** At [PC_GGT_SPAST] with out empty: past = 1, skip = 0 ([ps_end]), then the empty string (len = 1) or the copy
    loop. *)
Lemma pg_spast : forall (g : G) (st : St) (m : mem)
    (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x19 x20 x21 x22 x23 x24 x25 x26 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  pg_inv st m g -> x_have (g_x g) = 0 -> rd_arr psegs m Bf len0 -> x_pos (g_x g) <= gz_used g0 -> pg_from g ->
  frm0 fc ->
  implM psegs (pg_ks len0 (ps_end g, 0)) st Q
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz Bf) (wz len0) a0 a1 a2 a3 a4 a5 a6 a7
             (wz A) x19 x20 x21 x22 x23 x24 x25 x26 s11 t3 t4 t5 t6)
        F (wz PC_GGT_SPAST) fc None m (seg_rom psegs)).
Proof.
  intros g st m ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x19 x20 x21 x22 x23 x24 x25 x26 t3 t4 t5 t6 F fc
    Hinv Hh0 [bs [Hbl Hbs]] Hp0 Hfrom Hfc.
  pose proof (pg_sepA st m g Hinv) as DA.
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pg_stk st m g Hinv) as [STK MI].
  destruct (pg_rel st m g Hinv) as (nxt & inp & outp & skip & ni & no & ti & to & rst & ao & pad0 & pad1 & p1 & p2 &
    Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA63 & Eain & Esk).
  subst skip.
  assert (Es0 : g_seek (ps_end g) = 0) by reflexivity.
  assert (Hpe : x_pos (g_x (ps_end g)) = x_pos (g_x g)) by reflexivity.
  (* the head after past = 1, skip = 0: the handle [ps_end g] *)
  assert (Hgf2 : forall m2, munch [(A, A + 136)] m m2 -> wmono psegs m m2 ->
            rw_cells psegs m2 A (gz_head (x_have (g_x g)) nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g)))
                                   (g_size g) (g_want g) inp outp (g_direct g) (g_how g) (g_start g) (g_eof g) 1
                                   (g_level g) (g_strategy g) rst 0 (g_seek g) (g_err g) (msg_addr addr g)
                                   (pad0_14 g pad0) pad1) ->
            gzh st m2 A (Some (ps_end g))).
  { intros m2 MU2 WM2 GH2.
    eapply (pg_rel_hd st m m2 g (ps_end g) A nxt nxt inp outp (g_start g) (g_skip g) 0 ni no ti to (g_how g) (g_eof g)
              (g_past g) 1 rst ao pad0 pad1 p1 p2);
      [exact Hfile| exact (ps_end_ok g Hgok)| exact HA0| exact HA63| exact Eain| rewrite Eain; exact Hzs| exact Hfields|
       exact Hmem| exact Hz| exact Hdisj| exact Hrng| exact MU2| exact WM2| |
       exact (ps_end_fields addr g inp outp nxt (g_start g) (g_skip g) ni no (g_how g) (g_eof g) (g_past g) rst ao
                Hfields Hm)|
       exact Eain| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity|
       reflexivity| reflexivity].
    exact GH2. }
  unfold pg_ks. replace (0 =? -1) with false by reflexivity. cbv iota.
  destruct (Z.eq_dec len0 1) as [E1|E1].
  - (* len = 1: the empty string *)
    replace (len0 - 1 =? 0) with true by (rewrite E1; reflexivity). cbv iota. apply pg_implM_gret.
    replace (wz len0) with (wz 1) by (rewrite E1; reflexivity).
    eapply evt_cut.
    { eapply ggs_past_nul with (A := A) (lo := lo); first [exact FR | exact STK | exact Hhead | exact MI | lia]. }
    intros ms1 (r0 & w0 & w1 & w2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y20 & y21 & y22 & y23 & y24 & y25 & y26 &
                w3 & w4 & w5 & w6 & m1 & -> & FR1 & STK1 & GH1 & MU1 & WM1 & MI1).
    pose proof (pg_inv_head st m m1 g (ps_end g) Hinv MU1 WM1 MI1 FR1 (Hgf2 m1 MU1 WM1 GH1) (ps_end_er g Her) Hm
                  (pg_rd_same g (ps_end g) st Hrok eq_refl eq_refl) eq_refl) as Hinv1.
    replace (wz 1) with (wz len0) by (rewrite E1; reflexivity).
    eapply (pg_nul_exit (ps_end g) st m1 [] bs Bf); [unfold zlen; cbn; lia| exact Hinv1| unfold zlen; cbn; lia| |
                                                    unfold zlen; cbn; lia| | | | exact Hfc].
    + change (gz_bytes []) with (@nil byte). apply pg_u8arr_nil. lia.
    + replace (Bf + zlen (@nil Z)) with Bf by (unfold zlen; cbn; lia).
      eapply u8arr_transport; [exact Hbs| exact MU1| exact WM1|]. cbn [disjoint_from]. split; [|exact I].
      unfold GZ_STATE_SIZE in DA. lia.
    + rewrite (pg_used0 (ps_end g) Es0), Hpe. lia.
    + split; [exact (proj1 Hfrom)| rewrite Hpe; exact (proj2 Hfrom)].
  - (* the copy loop *)
    replace (len0 - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv iota.
    apply pg_implM_gbind'.
    eapply implM_evt.
    { eapply ggs_past_loop with (A := A) (lo := lo); first [exact FR | exact STK | exact Hhead | exact MI | lia]. }
    intros ms1 (r0 & w0 & w1 & w2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y20 & y21 & y22 & y26 & w3 & w4 & w5 & w6 &
                m1 & -> & FR1 & STK1 & GH1 & MU1 & WM1 & MI1).
    pose proof (pg_inv_head st m m1 g (ps_end g) Hinv MU1 WM1 MI1 FR1 (Hgf2 m1 MU1 WM1 GH1) (ps_end_er g Her) Hm
                  (pg_rd_same g (ps_end g) st Hrok eq_refl eq_refl) eq_refl) as Hinv1.
    change (x_have (g_x g)) with (x_have (g_x (ps_end g))).
    eapply (pg_main gfuel (ps_end g) st m1 [] bs Bf (len0 - 1)); [| | lia| exact Hinv1| exact Es0| | | | |
                                                                  | exact Hfc].
    + unfold zlen; cbn; lia.
    + unfold zlen; cbn; lia.
    + change (gz_bytes []) with (@nil byte). apply pg_u8arr_nil. lia.
    + unfold zlen; cbn; lia.
    + eapply u8arr_transport; [exact Hbs| exact MU1| exact WM1|]. cbn [disjoint_from]. split; [|exact I].
      unfold GZ_STATE_SIZE in DA. lia.
    + rewrite Hpe. lia.
    + split; [exact (proj1 Hfrom)| rewrite Hpe; exact (proj2 Hfrom)].
Qed.

(** The skip loop (0x203bc) with the handle's skip left (1.4's gz_skip, GzR/PRead's [pr_skip]). *)
Lemma pg_skip : forall n (g : G) (st : St) (m : mem)
    (ra' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  pg_inv st m g -> 0 < g_skip g -> x_pos (g_x g) + g_skip g <= gz_used g0 -> rd_arr psegs m Bf len0 ->
  pg_from g -> frm0 fc ->
  implM psegs (gz_skip_loop gops gfuel n g) st (fun r s' ms' => implM psegs (pg_ks len0 r) s' Q ms')
    (MS (mkR ra' (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz Bf) (wz len0) (wz (g_skip g)) a1 a2 a3 a4 a5 a6 a7
             (wz A) (wz (-1)) x20 x21 x22 x23 x24 x25 x26 s11 t3 t4 t5 t6)
        F (wz PC_GGT_SKIP) fc None m (seg_rom psegs)).
Proof.
  induction n as [|n IH]; intros g st m ra' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 t3 t4 t5 t6
    F fc Hinv Hsk Hused Harr Hfrom Hfc.
  { cbn [gz_skip_loop]. apply pg_implM_gunr. }
  pose proof (pg_sepA st m g Hinv) as DA.
  pose proof Hinv as (Henv & Hfr & FR & Hgf & Her & Hm & Hrok & Hcl).
  destruct (pg_stk st m g Hinv) as [STK MI].
  pose proof Hgf as Hgf0.
  destruct (pg_rel st m g Hinv) as (nxt & inp & outp & skip & ni & no & ti & to & rst & ao & pad0 & pad1 & p1 & p2 &
    Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & Hfile & Hgok & HA63 & Eain & Esk).
  subst skip.
  destruct (Her g eq_refl Hm) as (Ehow & _ & _ & Heof & Hhv & Hsize & Hwant & _ & Herr & _).
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & _ & _ & Ok6 & _ & _ & Ok9 & _ & Ok11 & _ & _ & _ & _ & Ok16 & Ok17 & Ok18 & _ &
                      _ & _ & _ & Ok23 & _).
  unfold in_int in Ok9, Ok11, Ok18. pose proof HU as HU'. unfold POS_MAX in Ok3, HU'.
  assert (Hseek1 : g_seek g = 1) by (rewrite Ok17; destruct (Z.eqb_spec (g_skip g) 0); [lia| reflexivity]).
  destruct (Z.eq_dec (x_have (g_x g)) 0) as [Hh0|Hh].
  - pose proof Hhead as GH0. rewrite Hh0 in GH0.
    destruct (Z.eq_dec (g_eof g) 0) as [He0|He].
    + (* gz_fetch *)
      rewrite He0 in GH0.
      apply pg_skip_fetch; [exact Hh0| exact He0|].
      eapply implM_evt.
      { eapply ggs_to_fetch with (A := A); first [exact HAlo | exact GH0]. }
      intros ms1 (b1 & ->).
      pose proof (FETCHC g A Hh0) as FC. unfold gz_contract, call_contract in FC.
      eapply implM_mono.
      { change (wz GZ_FETCH) with (wz (gzio_pc FGz_fetch)).
        eapply FC; [exact Henv| cbv beta; unfold rd_live; exact (conj (conj Hgf0 eq_refl) (conj Hm (conj Her Hrok)))|
                    rewrite pg_sp'; lia| exact pg_sp_mod| exact Hfc]. }
      intros [g1 r1] st2 ms2 Hpost. unfold gz_post in Hpost.
      destruct Hpost as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                         -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Hres).
      destruct Hres as [(Ec0 & Hr & Hm1 & Hgf1 & Her1 & Hrok1) [Hpos1 _]].
      cbn [fst snd] in Ec0, Hr, Hm1, Hgf1, Her1, Hrok1, Hpos1.
      rewrite ret_pc_even by (unfold PC_GGT_SFETCH; lia).
      destruct (pg_fetch_ret st st2 m m2 g g1 Hinv Hfr2 Henv2 Hgf1 Her1 Hm1 Hrok1) as [Hinv2 Hkeep].
      pose proof (pg_rd_arr_keep m m2 Hkeep Harr) as Harr2.
      pose proof Hpos1 as (P1 & P2 & P3 & P4 & P5). rewrite Hh0 in P4.
      assert (Hfrom1 : pg_from g1) by (split; [rewrite P5; exact (proj1 Hfrom)| rewrite P1; exact (proj2 Hfrom)]).
      subst c0. rewrite pa_gzw_wz. cbv beta. cbn [fst snd].
      destruct (pg_stk st2 m2 g1 Hinv2) as [STK2 MI2]. pose proof Hinv2 as (_ & _ & FR2 & _).
      destruct (pg_rel st2 m2 g1 Hinv2) as (nxt2 & inp2 & outp2 & skip2 & ni2 & no2 & ti2 & to2 & rst2 & ao2 & q0 & q1 &
        r1' & r2' & Hhead2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Esk2).
      subst skip2.
      pose proof Hhead2 as GH2. rewrite P4 in GH2.
      destruct Hr as [Er|Er]; subst r1.
      * (* 0: the skip loop again *)
        replace ((0 =? -1) && (x_have (g_x g1) =? 0)) with false by reflexivity. cbv iota.
        replace (g_skip g1 =? 0) with false by (symmetry; apply Z.eqb_neq; rewrite P3; lia). cbv iota.
        eapply implM_evt.
        { eapply ggs_fetch_loop with (A := A) (r := 0) (have := x_have (g_x g1));
            first [exact HAlo | exact FR2 | exact STK2 | exact Hhead2 | (left; reflexivity) | exact MI2 | lia]. }
        intros ms3 (ra3 & y0 & y1 & y2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y20 & y21 & y22 & y23 & y24 & y25 & y26 &
                    y3 & y4 & y5 & y6 & m3 & -> & FR3 & STK3 & GH3 & MU3 & WM3 & MI3).
        pose proof (pg_inv_same st2 m2 m3 g1 Hinv2 MU3 WM3 MI3 FR3) as Hinv3.
        eapply IH; [exact Hinv3| rewrite P3; lia| rewrite P1, P3; exact Hused| | exact Hfrom1| exact Hfc2].
        destruct Harr2 as [bs [Hbl Hbs]]. exists bs. split; [exact Hbl|].
        eapply u8arr_transport; [exact Hbs| exact MU3| exact WM3| exact I].
      * (* -1 with out empty: NULL *)
        replace ((-1 =? -1) && (x_have (g_x g1) =? 0)) with true by (rewrite P4; reflexivity). cbv iota.
        unfold pg_ks. replace (-1 =? -1) with true by reflexivity. cbv iota.
        eapply evt_mono; [eapply ggs_fetch_m1 with (A := A); first [exact HAlo | exact FR2 | exact STK2 | exact GH2 |
                                                                     exact MI2 | lia]|].
        intros ms3 (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 & -> & MU3 & WM3 & MI3 &
                    STK3 & _).
        apply pg_implM_gret. apply evt_done.
        destruct (Her1 g1 eq_refl Hm1) as (_ & _ & Eain1 & _).
        eapply (pg_exit_none st2 m2 m3 g1 g1 []);
          [exact Hinv2| exact MU3| intros x _; exact I| exact WM3| exact MI3| | exact Her1| exact Hm1| exact Hrok1|
           reflexivity| | exact Hfrom1| | exact Hfc2].
        -- eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact Hgf1| exact Eain1| exact MU3| exact WM3|].
           apply Forall_forall. intros iv _. exact I.
        -- replace (gz_used g1) with (x_pos (g_x g) + g_skip g)
             by (unfold gz_used; rewrite P1, P2, P3, Hseek1; reflexivity). lia.
        -- destruct Harr2 as [bs [Hbl Hbs]]. exists bs. split; [exact Hbl|].
           eapply u8arr_transport; [exact Hbs| exact MU3| exact WM3| exact I].
    + (* at the end of the input: past = 1, skip = 0 *)
      apply pg_skip_end; [exact Hh0| exact He| exact Eain|].
      destruct ((g_how g =? GZIP) && (g_err g =? Z_OK)) eqn:Ege; cbv iota.
      * apply andb_true_iff in Ege. destruct Ege as [Ege1 Ege2]. apply Z.eqb_eq in Ege1. apply Z.eqb_eq in Ege2.
        assert (Heof1 : g_eof g = 1) by lia.
        pose proof GH0 as GHe. rewrite Ege2 in GHe.
        eapply implM_evt.
        { eapply ggs_eof_err with (A := A); first [exact HAlo | exact GHe | exact Hzs | exact Ege1 | lia]. }
        intros ms1 (u0 & u1 & u2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & ->).
        eapply (pg_err PC_GGT_SPAST g st m); [exact Hinv| exact Ege1| exact Heof1| exact Hh0| exact Hfc|
                                             unfold PC_GGT_SPAST; lia| unfold PC_GGT_SPAST; reflexivity|].
        intros h e mg st1 m1 v0 v1 v2 c0 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 F1 fc1 Hinv1 Hfc1 Eh He' Hagree.
        subst h. cbv beta. apply evt_done.
        eapply (pg_spast (pd_ge g 0 e mg) st1 m1); [exact Hinv1| reflexivity| | | | exact Hfc1].
        -- destruct Harr as [bs [Hbl Hbs]]. exists bs. split; [exact Hbl|].
           apply (pg_u8arr_agree m m1); [exact Hbs|]. intros x Hx. apply Hagree. lia.
        -- unfold pd_ge; cbn. lia.
        -- unfold pd_ge; split; cbn; [exact (proj1 Hfrom)| exact (proj2 Hfrom)].
      * apply pg_implM_gret. apply evt_done.
        assert (Hne : g_how g <> 2 \/ g_err g <> 0).
        { apply andb_false_iff in Ege. destruct Ege as [E|E]; apply Z.eqb_neq in E; [left| right]; exact E. }
        eapply evt_mono.
        { eapply ggs_eof_skip with (A := A); first [exact HAlo | exact GH0 | exact Hzs | exact Hne | lia]. }
        intros ms1 (u0 & u1 & ->).
        eapply (pg_spast g st m); [exact Hinv| exact Hh0| exact Harr| lia| exact Hfrom| exact Hfc].
  - (* bytes in out: skip in them *)
    apply pg_skip_have; [exact Hh|].
    rewrite pr_skip_have_eq.
    specialize (Hhv Hh).
    assert (Hol : out_live g) by (split; [lia| left; exact Hm]).
    pose proof Hfields as (_ & Fout & Fnxt & _).
    destruct (Fout Hol) as (po & Eout & Eoutp).
    pose proof (Fnxt Hol (fun _ => Hh)) as Enxt.
    assert (Hpo : In (addr po, addr po + zlen (b_data (g_out g))) (gz_fp addr dblocks iblocks g)).
    { change (In (addr po, addr po + zlen (b_data (g_out g)))
                 ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))).
      right. apply (in_fp addr _ (po, zlen (b_data (g_out g)))). apply in_owned_out; [exact (proj1 Hol)| exact Eout]. }
    pose proof Hrng as Hrng'. rewrite Forall_forall in Hrng'. pose proof (Hrng' _ Hpo) as Rpo. cbn [fst snd] in Rpo.
    pose proof (Ok23 Hol) as Hlo_out. rewrite Hm, Z.eqb_refl in Hlo_out.
    assert (Harr_away : forall m', munch [(A, A + 136)] m m' -> wmono psegs m m' -> rd_arr psegs m' Bf len0).
    { intros m' MU WM. destruct Harr as [bs [Hbl Hbs]]. exists bs. split; [exact Hbl|].
      eapply u8arr_transport; [exact Hbs| exact MU| exact WM|]. cbn [disjoint_from]. split; [|exact I].
      unfold GZ_STATE_SIZE in DA. lia. }
    destruct (Z_le_gt_dec (g_skip g) (x_have (g_x g))) as [Hle|Hgt].
    + (* the skip ends in out: the main part *)
      replace (Z.min (g_skip g) (x_have (g_x g))) with (g_skip g) by lia.
      replace (g_skip (ps_upd g (g_skip g)) =? 0) with true
        by (unfold ps_upd; cbn [set_skip14 set_seek set_skip g_skip]; rewrite Z.sub_diag; reflexivity).
      cbv beta iota.
      eapply evt_mono.
      { eapply ggs_done with (A := A) (have := x_have (g_x g)) (nxt := nxt) (rem := g_skip g);
          first [exact HAlo | exact FR | exact STK | exact Hhead | exact MI | lia]. }
      intros ms2 (ra2 & y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y19 & y20 & y21 & y22 & y23 & y24 & y25 &
                  y26 & y3 & y4 & y5 & y6 & m2 & -> & FR2 & STK2 & GH2 & MU2 & WM2 & MI2).
      pose proof (ps_upd_fields addr g (g_skip g) inp outp nxt (g_start g) (g_skip g) ni no (g_how g) (g_eof g) (g_past g)
                    rst ao Hfields Hm ltac:(lia)) as Hf2.
      rewrite Z.sub_diag in Hf2.
      assert (Hgf2 : gzh st m2 A (Some (ps_upd g (g_skip g)))).
      { eapply (pg_rel_hd st m m2 g (ps_upd g (g_skip g)) A nxt (nxt + g_skip g) inp outp (g_start g) (g_skip g) 0 ni no
                  ti to (g_how g) (g_eof g) (g_past g) (g_past g) rst ao pad0 pad1 p1 p2);
          [exact Hfile| exact (ps_upd_ok g (g_skip g) Hgok (fun _ => Hhv) ltac:(lia) ltac:(lia) ltac:(unfold POS_MAX; lia))|
           exact HA0| exact HA63| exact Eain| rewrite Eain; exact Hzs| exact Hfields| exact Hmem| exact Hz| exact Hdisj|
           exact Hrng| exact MU2| exact WM2| exact GH2| exact Hf2| exact Eain| reflexivity| reflexivity| reflexivity|
           reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity]. }
      pose proof (pg_inv_head st m m2 g (ps_upd g (g_skip g)) Hinv MU2 WM2 MI2 FR2 Hgf2
                    (ps_upd_er g (g_skip g) Her Hm ltac:(lia)) Hm
                    (pg_rd_same g (ps_upd g (g_skip g)) st Hrok eq_refl eq_refl) eq_refl) as Hinv2.
      eapply (pg_after_skip (ps_upd g (g_skip g)) st m2); [exact Hinv2| | | exact (Harr_away m2 MU2 WM2)| | exact Hfc].
      * unfold ps_upd; cbn [set_skip14 set_seek set_skip set_pos set_xnext set_have set_x g_seek]; rewrite Z.sub_diag;
          reflexivity.
      * unfold ps_upd; cbn [set_skip14 set_seek set_skip set_pos set_xnext set_have set_x g_x x_pos]; lia.
      * split; [exact (proj1 Hfrom)|].
        unfold ps_upd; cbn [set_skip14 set_seek set_skip set_pos set_xnext set_have set_x g_x x_pos].
        pose proof (proj2 Hfrom); lia.
    + (* all of out skipped: the skip loop again *)
      replace (Z.min (g_skip g) (x_have (g_x g))) with (x_have (g_x g)) by lia.
      replace (g_skip (ps_upd g (x_have (g_x g))) =? 0) with false
        by (unfold ps_upd; cbn [set_skip14 set_seek set_skip g_skip]; symmetry; apply Z.eqb_neq; lia).
      cbv iota.
      eapply implM_evt.
      { eapply ggs_more with (A := A) (have := x_have (g_x g)) (nxt := nxt) (rem := g_skip g);
          first [exact HAlo | exact FR | exact STK | exact Hhead | exact MI | lia]. }
      intros ms2 (ra2 & y0 & y1 & y2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y20 & y21 & y22 & y23 & y24 & y25 & y26 &
                  y3 & y4 & y5 & y6 & m2 & -> & FR2 & STK2 & GH2 & MU2 & WM2 & MI2).
      assert (Hgf2 : gzh st m2 A (Some (ps_upd g (x_have (g_x g))))).
      { eapply (pg_rel_hd st m m2 g (ps_upd g (x_have (g_x g))) A nxt (nxt + x_have (g_x g)) inp outp (g_start g)
                  (g_skip g) (g_skip g - x_have (g_x g)) ni no ti to (g_how g) (g_eof g) (g_past g) (g_past g) rst ao
                  pad0 pad1 p1 p2);
          [exact Hfile| exact (ps_upd_ok g (x_have (g_x g)) Hgok (fun _ => Hhv) ltac:(lia) ltac:(lia)
                                ltac:(unfold POS_MAX; lia))|
           exact HA0| exact HA63| exact Eain| rewrite Eain; exact Hzs| exact Hfields| exact Hmem| exact Hz| exact Hdisj|
           exact Hrng| exact MU2| exact WM2| exact GH2|
           exact (ps_upd_fields addr g (x_have (g_x g)) inp outp nxt (g_start g) (g_skip g) ni no (g_how g) (g_eof g)
                    (g_past g) rst ao Hfields Hm ltac:(lia))|
           exact Eain| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity|
           reflexivity| reflexivity]. }
      pose proof (pg_inv_head st m m2 g (ps_upd g (x_have (g_x g))) Hinv MU2 WM2 MI2 FR2 Hgf2
                    (ps_upd_er g (x_have (g_x g)) Her Hm ltac:(lia)) Hm
                    (pg_rd_same g (ps_upd g (x_have (g_x g))) st Hrok eq_refl eq_refl) eq_refl) as Hinv2.
      eapply IH; [exact Hinv2| unfold ps_upd; cbn [set_skip14 set_seek set_skip g_skip]; lia|
                  unfold ps_upd; cbn [set_skip14 set_seek set_skip set_pos set_xnext set_have set_x g_x x_pos g_skip]; lia|
                  exact (Harr_away m2 MU2 WM2)|
                  split; [exact (proj1 Hfrom)|
                          unfold ps_upd; cbn [set_skip14 set_seek set_skip set_pos set_xnext set_have set_x g_x x_pos];
                          pose proof (proj2 Hfrom); lia]|
                  exact Hfc].
Qed.

(** At the entry, the frame pushed: the invariant. *)
Lemma pg_entry_inv : forall m1, munch [(lo, bv_unsigned sp)] mE m1 -> wmono psegs mE m1 -> mem_inv psegs m1 ->
  ggt_frame m1 sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 -> gzh sE mE A (Some g0) -> src_ok g0 -> gz_er (Some g0) ->
  rd_ok rd_eof (Some g0) sE -> client c sE sp Bf len0 -> pg_inv sE m1 g0.
Proof.
  intros m1 MU WM MI1 FR1 Hgf Hsrc Her Hrok Hcl. laws.
  pose proof (law_below _ _ _ _ _ _ _ HenvE) as Hbelow.
  change (fp_of addr (own (Some g0))) with (gz_fp addr dblocks iblocks g0) in Hbelow.
  assert (MU' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g0))) mE m1).
  { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [exact Hx| exact I]. }
  refine (conj _ (conj _ (conj FR1 (conj _ (conj Her (conj Hm0 (conj Hrok Hcl))))))).
  - exact (Lpush c sE mE m1 _ sp (wz (bv_unsigned sp + -96)) tp lo HenvE ltac:(rewrite pg_sp'; lia) MU' WM MI1).
  - eapply Lloc; [exact MU| exact WM| do 3 eexists; split; [exact HenvE| lia]].
  - eapply pg_gzf_away; [exact Hgf| exact Hsrc| exact MU| exact WM|].
    eapply Forall_impl; [|exact Hbelow]. intros [x y] Hxy. cbn [fst snd] in Hxy |- *. cbn [disjoint_from].
    split; [lia| exact I].
Qed.

(** gzgets on a read handle from its entry (1.4): the serious-error test (no stall on a read handle, er_api's slot 16),
    the frame, the pending skip, then the main part. *)
Lemma pg_entry : forall (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  gzh sE mE A (Some g0) -> src_ok g0 -> gz_er (Some g0) -> rd_ok rd_eof (Some g0) sE -> client c sE sp Bf len0 ->
  rd_arr psegs mE Bf len0 -> frm0 fc ->
  implM psegs (gzgets gops gfuel (Some g0) len0) sE Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz Bf) (wz len0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6) F (wz GZ_GETS) fc None mE (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_PGets ()) [] "#Bzop%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3p'4p'5g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%Cg002;Q!t;$2gS1;!t2$!t&&<O1Q1:O2Q10Q11Q17O1O1g003LS1=g004fS1>p,2Stp,3ptrp,2DSp,2ISp,4addrp,3zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&7dblocksp,7i!s0'2sEp,2mEp,1Ag006=S1?g006_!tB3O3S1@p,2g0O2S1AOBS1Bg0087S1C!tn52g0O4g009T!sB3Q1AO4S1Dg00;5S1E!uW:6rd_eofQ1A!tr$O7S1Fp,6clientp,1c!u1'spp,2Bfp,4len0O5S1Gg00<VS1HQ!v]$mE!sG04g00>8f6O1p,4LAWSg00?KQ!w03Cl!w',envp,5frame!tQ+O8g00@hS1I!sS&2St!x^%ACS1J!xB'5!xY%KO1S1LpB1!zA$Mg00AeS1Ng00BES1O!tD%g00BeS1PO2S1QO1S1R!y]'P!tS%f6f5f4f3f2f1f0O7S1Sg00CCS1TQ1>f5O2S1U!t3%i202lopB1120i212tp!s2$1i222s!s2%2i231O!s1$3i241m!s1$4i251s!s1$5i261c!s1$6S1VQ!ua1MQ!tn-Q!tX$DZS1W!tX$f1g00EoS1XQ19f3O2S1YO4!ti%!tc%!t]%!tW%!tR%!tM%!tH%!tC'Z!tCEFYS1[Q1O!s7$!vZ$\Q1\g00G:S1]g00GTS1^g00H0S1_!sL%f0O3S1`f2O2Q1^Q!tt%4O2S1ag00HMS1b!sO/cO2O2i272ivpB0127g00HjS1d!yD'!y?$f4O3S1eO3!u]Uf!u]8!u`,g00J@Q1Qf4f3O3!x{&8f7!y#$!x}$O7!s<&9!s>$!y=&O7S1g!t]+!tc8i282O'!s2$8!to=h!to5!wQ0!tK&!t_-f0O7g00JkS1ig00LBS1j!w^%LbS1k!v}&1Q1YO4Q1eO3f6f5O3g00MBS1lQ1>f7f6O3Q!{B%7O2!tQ$!t5$;f:!ut+4O7!}R'!s>$:!ux$6g00NYS1mQ1\O1S1nO7O2!v#2!v3>!v#%i292m!v9%9!v37o!v3A!v6-!t{%4f3!v6%Q1IQ1^!us%!z?%YQ1aO2S1pO2Q1iQ!vI$Q!vD+2!z`&5O2O4Q!z536O3O3f8f7O3Q!vW%9f8!vW+9O2S1q!tV&=f<!v?$!vY$O7!v/>!v52i2:3sp!v&%:!vB/!v<=r!}q>!v9%!s=+!tl&:!z{/!{7+;!yf&!s>$O7!}f,!y%$!s0$8O2S1sO2Q!#4+$;Q1s!s@&9O2O4!so&>!uu$!yR&!us=i2;2O!um%;i2<2m!s2%<i2=2s!s2%=!v9/!v2:!v+2t!yB8:Q1N!z`&u!xZ$!xi40!u?&2O2S1vO4Q1nO3!~e%!x[&5f4!|E$O9S1w!#3>&w!w,'w!sn%!|J19f2f7!zI'^f0!yo$2pB0120!s-&1!s-&3O2!|m+9f8!},0!vY6>3lo!y<%>i2?1X!s1$?!v;-!yA8x!v;5:Q1u!tG+4f3!xs$!#3]%!s{4!su2y!su0!s',!w<'!t,3!}T2!uf-!s>'!#6_%!s>&:!s@/!u~4!ti+i2@2m!x{%@i2A2m!t{%Ai2B2m!yM%Bi2C2s!sJ%Ci2D2s!sJ%Di2E2s!sJ%E!uM'z!uM5!uE-:Q1uQ1Ng00OSO1!uR25f4!u:%Q1p!#9E$PhS1{f3f0O2Q1{f5f1!#5v&i2F1x!tB$F!#6W/!}R%6!}P$!xh6G2X!xg%G!uz-!{}/!xh&i2H2s!sP%H!s+$!w}+|!uV@uQ1:!t^+7!#A@-!~r&Y!|8&1O2!uJ%3Q1vO2g00RAS1}Q1L!u3$1f7f3O1!#=<,!x'1F!u5-!zq5!u%2~!#@,@P!#8P2!#=,'!#Du'!vu$5!u=$5Q1[!~Z$\Q1]Q1^g00R[S20!~L$2Q1c!#8z%`f4!}e+7!#8\37O3!uR1i2I1n!u#$Ii2J1!ye%J!s+$!#4p-!#4j<21!#>8>!s%'g!uI,:f9!uI,!#5$33Q20!u{$2!#4|&!#:M%lQ1>f:f9!#:Y':!#>2->f=!zE,!}C->f=!#7~%9!t836Q20f6!#;|&nO3!#>CA!xq'I!vAF!#4v622O2S23O2S24O2S25O2S26O2S27O2S28O2S29O2S2:O2S2;O2S2<O2S2=O2S2>g00S8S2?!w-&>Q1OQ1JQ1@O1S2@!s1$NQ1PO1O1S2AO2S2Bg00TPg00UhS2C!s^$O1!#P95gopsp,5gfuelQ1A!#Lw&8S2Dp,2sEg00W<S2E!#Lr7!#Lk-Q2Bp,2ra!#N4&gpp,2tpp,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1!#O2-mEp,2lo!x72p,2BfQ20!#O,/!xB'S2FQ1nQ!v'$XZS2G!uw5!#RU4Q1bQ2@Q2Af0O3O6i2K1r!|^$KS2H!u\%!#9~+I!wM%p-0!s],3O3S2IQ1=Q!#TP~ocksf3f2p,1A!tJ,4O3OBg00Z6S2Ji2L1gn10112F00021012L00Q1Ig00ZR!#T'5Q2I!vb'6!sM%\0!sM42IO4!up$!#TMB2If2!#FO%!z_+!vH$_!vH,!sD$}Q1:f1g00]MS2KQ19!x<$O2S2LO3g00^3Q1>f2!s<$g00_Kg00`d!#A9%j!#:S$aAS2MQ1m!{m%3O3O1O4O2!t'&0Q!s~$Q2MO2S2NO3i2M2bs!v;2M00Q1HQ1>f1!#Um0O2!s$'i2N3a0'!y#$N!s+$9!s+$H!y9'OOOS2!t_$_S2Qg00c4S2R!|%7fFfEfD!|/,!tq%p,1!}w$SQ2L!s8'!{<&S2TfCfBfAf@f?!|]W!#Fe&OOf:!t&%g00dIO2S2Uf9g00ekS2VQ1:O1S2W!}&$g00fMS2XQ1>O1O7O7f0Q1VQ2>!x#$ZQ2=Q!#4E,2BQ!#3>%Q2PQ2QQ!up:JfIfH!up/!ud%TfG!v3%fC!uUX!v9&OOf>Q2Uf=Q!u;&Q!u62!u,$1IQ1fQ2<!u6WNfMfL!u67K!uQ%fG!u6X!ur&OOfBQ2UfA!u6;!u,$1IQ1hQ2;!u6WRfQfP!u67O!uQ%fK!u6X!ur&OOfFQ2UfE!u6;!u,$1IQ1oQ2:!u6WVfUfT!u67S!uQ%fO!u6X!ur&OOfJQ2UfI!u6;!u,$1IQ1rQ29!u6WZfYfX!u67W!uQ%fS!u6X!ur&OOfNQ2UfM!u6;!u,$1IQ1tQ28!u6W^f]f\!u67[!uQ%fW!u6X!ur&OOfRQ2UfQ!u6;!u,$1IQ1xQ27!u6Wbfaf`!u67_!uQ%f[!u6X!ur&OOfVQ2UfU!u6;!u,$1IQ1yQ26!u6Wffefd!u67c!uQ%f_!u6X!ur&OOfZQ2UfY!u6;!u,$1IQ1zQ25!u6Wjfifh!u67g!uQ%fc!u6X!ur&OOf^Q2Uf]!u6;!u,$1IQ1|Q24!u6Wnfmfl!u67k!uQ%fg!u6X!ur&OOfbQ2Ufa!u6;!u,$1IQ1~Q23!u6Wrfqfp!u67o!uQ%fk!u6X!ur&OOffQ2Ufe!u6;!u,$1IQ21Q22!u6Wvfuft!u67s!uQ%fo!u6X!ur&OOfjQ2Ufi!u6:!u,$f]!#Kc0Q!#J|JAO6S2Y!uH'tpp,2lop,5HenvEO8!#c-$!#L^-X!#G7$spO2S2ZO4fb!tH3!st?T!st'O2fmQ1B!#IM$glS2[!s@$!#Kay!u7&1AQ1AO@S2\Q1@Q1}Q2@Q1AQ1?Q1@f0O2O3S2]!ta%iDS2^!t^3f1O4!sE%j`S2_Q2M!#GF&`Q2_Q20!#z9%k<S2aO2S2bg00l[S2cg00m8S2d!#|C,2eQ2dQ1;!s%1!sB&fO1S2gO1S2hO1S2iO1S2jO2S2kO2S2lO2S2m!#Ux,12LS2n!zzW}f|f{p!zz6zfyfxfwfvp!zzWuftfsfrOOfqQ2Ufp!zz8nQ2\!#N0&Pp,1A!x^&g00mV!xz52g0O4O1O3S2og00nnS2p!yK~!yK,!tI%@S2qQ!w'Xp+01Bp+01Ap+01@!w47~!wO%fz!w4X!wp&OOfuQ2Uft!w47!yB%f0Q2oQ!u?$f0!uN$g010ES2r!{r%O2S2sO2Q1IQ!{e5!wI&S2tQ2m!sK&tQ2m!v1ZGp+01Fp+01E!v16p+01Dp+01C!v]6!v@T!v~&OOfzQ2Ufy!#6J:!uE$1IQ2`Q2l!uNZKp+01Jp+01I!uN:H!uu3!ub$!uNV!v>7OOf~Q2Uf}!uZ;`Q2lf5Q2t!}2$IQ1^Q2Mg010_g0127!xd<uO1S2vO2Q2_Q2vQ2cQ!#4q$!#4Q$wO2S2xO2S2yO2S2z!t'23LQ!sg%{!#gB$2{g014dS2|Q2eg015A!tF<}O2S2~O2O2S30!s}+g016YS31g0176S32O1g018T!t4%33!t4%33Q32!s`%!#7_$19kS35g01;H!t>;36O1S37Q1IQ!sP$<`!sP<8O1S39!u`/Q2}!v?&}Q2x!tH%:!sG-dQ15!tx$>6!s|<;!u2&;Q!#8~%!s%:2iO1!s$6!tB$<!u5+?N!t7<=O1S3>!sP+@h!sP<?O1S3@!xA2B?!sV<A!u{%3AQ2k!t_%B!t5+CX!s]<CO1S3D!sP+Do!sP<EO1S3F!sP+FG!sP<GO1S3H!sP+G!x<=IO1S3J!sP+I<!sP<KO1S3L!v,2JU!sV<M!v,&M!v,$S3NO2S3OQ!#;A&g01Km!sc<Pg01MES3Q!sP%MeS3R!sq$MO2S3S!z3$dQ13O1n010!s#$20000S3TO3S3U!uG+NB!t2<VO1S3W!uG2OY!sP,g01Q0!se<XO3S3Y!u[&Y!~x,17O1S3ZO2S3[!xu%\!t22RH!su,Q!sn%]!{e&]Q!~S'^!s['!s^,S`!s^4_!tN&_Q!t;%g01U8S3`!w&%Q36g01UQS3aO3S3bO1S3c!t6$_!t6$!#;e$O2S3d!vO$!s]'2}Q2MO3S3eO1S3f!ww+VjS3g!s1%X@S3!|I&g01Y!{E=i!uE%jQ2|Q!x=$Q3RQ36Q3aO2S3k!x5'Q2e!x81Q2}O2!#v%&S3l!#4x$Zn!t7<m!uj'g!s+$!tk,\!|6=nO2S3oO2!tk-k!x5'!yr4!t`2p!wa$[!$'G'Q2_Q2Mf!vm$qQ2_f0!#4y,8!#4V&S3r!#xj%6Q1!$Bc%!#k_&g01]!#?f;3sO3S3tO3S3u!t<&!u`&tO2Q!z-%v!{Z%_!#6e<wO1S3xO2S3yO2S3zO2S3{O2S3|O2S3}O2S3~O2S40O2S41O2S42O2S43O2S44O2S45O2S46O2S47O2S48O2S49O2S4:O2S4;O2S4<O2S4=O2S4>O2S4?O2S4@O2S4A!#?BYPp+01Op+01N!#?B9Mp+01Lp!#?n4!#?BV!#@72O!tI$DQ2Up+01C!#?H:zQ4A!|T$0Q4@!u`Z!uC$Sp+01R!u`:Qp!v/2!ut$!u`Z!vP3!u`%H!u`&G!u`:!uW%1IQ34Q4?!u`ZXp+01Wp+01V!u`:!tR$!v//!ut$!u`Z!vP3!u`%L!u`&K!u`;!uW$1IQ37Q4>!u`Z\p+01[p+01Z!u`:Yp!v/2!ut$!u`Z!vP3!u`%P!u`&O!u`;!uW$1IQ39Q4=!u`Z`p+01_p+01^!u`:]p!v/2!ut$!u`Z!vP3!u`%T!u`&S!u`;!uW$1IQ3:Q4<!u`Zdp+01cp+01b!u`:ap!v/2!ut$!u`Z!vP3!u`%X!u`&W!u`;!uW$1IQ3<Q4;!u`Zhp+01gp+01f!u`:ep!v/2!ut$!u`Z!vP3!u`%\!u`&[!u`;!uW$1IQ3>Q4:!u`Zlp+01kp+01j!u`:ip!v/2!ut$!u`Z!vP3!u`%`!u`&_!u`;!uW$1IQ3@Q49!u`Y20p+01op+01n!u`:mp!v/2!ut$!u`Z!vP3!u`%d!u`&c!u`;!uW$1IQ3BQ48!u`Z4p+023p+022!u`921!v/3!ut$!u`Z!vP3!u`%h!u`&g!u`;!uW$1IQ3DQ47!u`Z8p+027p+026!u`:5!v/3!ut$!u`Y!vP4!u`%l!u`&k!u`;!uW$1IQ3FQ46!u`Z<p+02;p+02:!u`:9!v/3!ut$!u`Z!vP3!u`$20!u`&o!u`;!uW$1IQ3HQ45!u`Z@p+02?p+02>!u`:=p!v/2!ut$!u`Z!vP3!u`%4!u`%23!u`;!uW$1IQ3JQ44!u`ZDp+02Cp+02B!u`:Ap!v/2!ut$!u`Z!vP3!u`%8!u`&7!u`;!uW$1IQ3LQ43!u`ZHp+02Gp+02F!u`:Ep!v/2!ut$!u`Z!vP3!u`%<!u`&;!u`;!uW$1IQ3OQ42!u`ZLp+02Kp+02J!u`:Ip!v/2!ut$!u`Z!vP3!u`%@!u`&?!u`;!uW$1IQ3UQ41!u`ZPp+02!t=$!#QV92Mp!v/2!ut$!u`Z!vP3!u`%!#QV%2!#QV:!uW%1IQ3WQ40!u`Z!uC$Sp+0!sI$!u`7Qp!v/2!ut$!u`Z!vP3!u`%!#QV%2!#QV;!uW$1IQ3\Q3~!u`ZXp+02Wp+02!#QV9!tR%!v//!ut$!u`Z!vP3!u`%!#QV%2!#QV;!uW$1IQ3^Q3}!u`Z\p+02[p+02!#QV92Yp!v/2!ut$!u`Z!vP3!u`%!#QV%2!#QV;!uW$1IQ3dQ3|!u`Z`p+02_p+02!#QV92]p!v/2!ut$!u`Z!vP3!u`%!#QV%2!#QV;!uW$1IQ3lQ3{!u`Zdp+02cp+02!#QV92ap!v/2!ut$!u`Z!vP3!u`%!#QV%2!#QV;!uW$1IQ3pQ3z!u`Zhp+02gp+02!#QV92ep!v/2!ut$!u`Z!vP3!u`%!#QV%2!#QV;!uW$1IQ3uQ3y!u`Zlp+02kp+02!#QV92ip!v/2!ut$!u`Z!vP3!u`%!#QV%2!#QV;!uW$1IQ3vQ3x!u`Y30p+02op+02!#QV92mp!v/2!ut$!u`Z!vP3!u`%!#QV%2!#QV;!uW$!$q7+!s/~!s/@NQ1KO1S4BQ4BQ1wQ!s/<Ig01`OS4C!$::+1Ag01ahS4DQ2vfAQ33Q36Q38!$2l%Q1b!#n_0Q3sO3O1S4EQ2}Q3;f@f?Q3=f8f>f7f6Q3GQ3If5f=Q3PQ3Vg01c@!#nI4!$3p%2g0O5S4Fg01dYS4!#q[8f3O5S4Hf2OHS4!$]K%!u8,!$93'1f1O2S4Jg01gMS4Kf<Q3Yf:f;f4f9f1f0O8S4LO4S4M!v#%heS4N!ti?f@f?fA!$yK'!$un+AS4O!sj%j?S4P!$6J>!$5t;!t-'<O<!sq%kVS4Q!sq8!$76P2mEQ4J!t/%:f9O?!t,%m0g01nM!twQg0O7S4RO1S4S!$ny,!#u>%!$nn$2_Q1`!$$}%!$no%4RO3S4TO2S4UO2S4VO2S4W!$_`&O2p!sO%OO2i2P2p1!s4$PO2i2Q4pad!s6%QO2i2R4pad0!s6$RO2i2S2ao!s4$SO2i2T3rst!s5$TO2i2U4pa!s6&UO2i2V3eof!s5$VO2i2W3how!s5$WO2i2X2t!sq%XO2i2Y2ti!s4$YO2i2Z2n!sB%ZO2i2[2n!sB%[O2i2\4skip!s6$\O2i2]5star!tE%]O2i2^4out!sG%^O2i2_3in!s5%_O2S4Xi2`3nx!sW%`!#5uY4p+033p+032!#5u831!#6D2+02!#]kZ!#6e3!#5u$!#]k%2!#]k7p+01`Q1PQ4XQ!#5o~!#5o>!#5gEQ!#5b0Q!#5]$B!#5]'Q!#5>IQ4FQ!#4R&Y!#4R%M!s+$!#3iDB!#3i8ZQ!|B'!yA$O!s-&P!s-&Q!s-&R!s-&S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&Y!s-&Z!s-&[!s-&\!s-&]!s-&^!s-&_!ziZ8p+037p+036!zi:5!{83!z}$!ziY!{Y4!zi%!#bt%2!#bt:1!zZ~!zZrD!zZ`[!zZRD!zZ9\!zZ~!zZQ!w~~!w~qE!w~6A!w~L]!w~NAf?fE!w~9^!se$!#@@\A!#@@%4V!xl%!xn~!xnH!#4BY<p+03;p+03!#mV939!#4i2+035!#4BZ!#522OOp+03!#mV%2o!#4B~!#4BF!{9\G!{96C!{9L_!{9NCf?fG!{99`!{9bC!{9~!{9Q!x]~!x]hH!x]6Df@!x]Ja!x]NDf@fH!x]9b!x]bDf@!x]~!x]M!#4hY@p+03?p+03!#x^93=p!#571+03!#x^Z!#5X3!#4h$!#x^%33!#4h~!#4h=!{$\J!{$6FfB!{$Jc!{$NFfBfJ!{$9d!{$bFfB!{$~!{$G!xL~!xL_K!xL6GfC!xL%?!xLCe!xLNGfCfKf?!xL7f!xLbGfC!xL~!xLE!#4FYDp+03Cp+03!$'D93Ap!#4m1+03!$'DZ!#563!#4F$!$'D%37!#4F~!#4F4!zo\M!zo6IfE!zo%A!zoCg!zoNIfEfMfA!zo7h!zobIfE!zo~!zo?!x;~!x;VN!x;6JfF!x;%B!x;0>!x;5i!x;NJfFfNfBf>!x;5j!x;bJfF!x;~!x;=!#3|YHp+03Gp+03!$5`93Ep!#4K1+03!$5`Z!#4l3!#3|$!$5`%3;!#3|~!#3|'!z^\P!z^6LfH!z^%D!z^0@!z^5k!z^NLfHfP!#H7$!z^3l!z^bLfH!z^~!z^7!x&~!x&MQ!x&6MfI!x&%E!x&0A!x&5m!#v234JQ4Kf=!#uw5n!sR&!xPAMfIfQfEfAf=!xP3o!xPbMfIf=!xP~!xP3!#4$YLp+03Kp+03!$@$93Ip!#4O1+03!$@$Z!#4p3!#4$$!$@$%3?!#4$~!zs\S!zs6OfK!zs%G!zs0C!zs5p!zs:?!zs6q!zsHOfKfSfGfCf?!zs3r!zsbOfKf?!zs~!zs,!x?~!x?DT!x?6PfL!x?%H!x?0D!x?5s!x?:@!x?%<!x?/t!x?HPfLfTfH!#9`%!x?0u!x?bPfLf@!x?~!x?'!#4+YPp+03!~a$!$JL93Mp!#4S1+03!$JLZ!#4t3!#4+$!$JL%3C!#4+u!zb\V!zb6RfN!zb%J!zb0F!zb5v!zb:B!zb%>!zb/w!zbHRfNfVfJfFfBf>!zb1x!zbbRfNfB!zb~!#3s^!x-\W!x-6SfO!x-%K!x-0G!x-5y!x-:CQ3Yf;f?!x-/z!x-HSfOfWfK!#9,%!x-0{!x-bSfOfCO<!sl$!$7_r;f9O?Q4U!y0'!y2s!#4fYTp+03Sp+03R!#4f9Qp!#551+03!$URZ!#5V3!#4f$!$UR%3G!#4fl!{U\Y!{U6UfQ!{U%M!{U0I!{U5|!{U:EQ3Yf=fA!{U/}!{UHUfQfYfMfIfEfA!{U1~!{UbUfQfE!{Uz=!{U|!xy~!xy2Z!xy6VfR!xy%N!xy0J!xy450!xy:FQ3Yf>fBf4f:!xy&51!xyHVfRfZfN!#:Z%!xy/52!xybVfRfF!xyz>f:!xyx!#5HYXp+03Wp+03!$a:93Up!#5o1+03!$a:Z!#683!#5H$!$a:%3K!#5Hc!{D\\!{D6XfT!{D%P!{D0L!{D53!{D:HQ3Yf@fDf4f<!{D'4!{DHXfTf\fPfLfHfD!{D15!{DbXfTfH!{Dz@f<!{Dr!xh~!xh%]!xh6YfUQ3=f9fQ!xh0M!xh56!xh:IQ3YfAfEf4f=!xh'7!xhHYfUf]fQ!#;'%9!xh/8!xhbYfUfI!xhzAf=!xhp!#4~Y\p+03[p+03!$lX93Yp!#5M1+03!$lXZ!#5n3!#4~$!$lX%3O!#4~Z!{3\_!{36[fWQ3=f;fS!{30O!{359!{3:KQ3YfCfGf4f?!{3':!{3H[fWf_fSfOfKfGf;!{3/;!{3b[fWfK!{3zCf?!{3j!xW{`!xW6\fXQ3=f<fTf8!xW-P!xW5<!xW:LQ3YfDfHf4f@!xW'=!xWH\fXf`fT!#:P%<f8!xW,>!xWb\fXfL!xWzDf@!xWh!#4\Y`p+03_p+03!$wT93]p!#5'1+03!$wTZ!#5L3!#4\$!$wT%3S!#4\Q!zz\b!zz6^fZQ3=f>fVf:!zz-R!zz5?!zz:NQ3YfFfJf4fB!zz'@!zzH^fZfbfVfRfNfJf>f:!zz,A!zzb^fZfN!zzzFfB!zzb!xFrc!xF6_f[Q3=f?fWf;f7!xF+S!xF5B!xF:OQ3YfGfKf4fC!xF'C!xFH_f[fcfW!#9u%?f;!&j_%AS5D!xFb_f[fO!xFzGfC!xF`!#4:Ydp+03cp+03!%&-93ap!#4a1+03!%&-Z!#5&3!#4:$!%&-%3W!#4:H!zi\e!zi6af]Q3=fAfYf=f9!zi+U!zi5E!zi:QQ3YfIfMf4fE!zi'F!ziHaf]fefYfUfQ!$:f%9!zi'G!zibaf]fQ!zizIfE!ziZ!x5if!x56bf^Q3=fBfZf>f:!x5&6fV!x55H!x5:RQ3YfJfNf4fF!x5'I!x5Hbf^fffZ!#9B%B!#9B%!x5$J!x5bbf^fR!x5zJfF!x5X!#3pYhp+03gp+03!%4>93ep!#4?1+03a!#3pZ!#4`2!#3p$!%4>%3[!#3p?!zX\h!zX6df`Q3=fDf\f@f<!zX&8fX!zX5K!zX:TQ3YfLfPf4fH!zX'L!zXHdf`fhf\fXfT!$:Z'8!zX%M!zXbdf`fT!zXzLfH!zXR!w|`i!w|6efaQ3=fEf]fAf=!w|&9fY!w|5N!w|:UQ3YfMfQf5fI!w|'O!w|Hefafif]!#8g%E!#8g&OAS5P!w|befafU!w|zMfI!w|P!#3NYlp+03kp+03!%>+93ip!#3u1+03!%>+Z!#4>3!#3N$!%>+%3!%>+:!zGYk!zG6gfcQ3=fGf_!$nC$!zG$;f[!zG5Q!zG:WQ3YfOfSf7fK!zG'R!zGHgfcfkf_f[fW!$9Z,7OAS5S!zGbgfcfW!zGzOfK!zGJ!wkWl!wk6hfdQ3=fHf`!$mQ$!wk$<f\!wk-!%=\94O5!x+%T!x+:XQ3YfPfTf8fL!x+'U!x+Hhfdflf`!#8M%!$9G'OAS5V!x+bhfdfX!x+zPfL!x+H!#3EX40p+03op+03!%Gi93mp!#3l1+03!%GiZ!#453!#3E$!%Gi%3c!#3EO!zO:n!zO6jffQ3=fJfb!$lx$!zO$>f^!zOE6!zO'W!zO:ZQ3YfRfVf:fN!zO'X!zOHjfffnfbf^fZ!$94,:OAS5Y!zObjfffZ!zOzRfN!zOB!wsNo!ws6kfgQ3=fKfc!$lG$!ws$?f_!wsE7O5f3OHS5Z!ws:[Q3YfSfWf;fO!ws'[!wsHkfgfofc!#8L%!$8y&;OAS5\!wsbkfgf[!wszSfO!ws@!#3<Y4p+043p+042!#3<841!#3c2+03!%E0Z!#4+3!#3<$!%E0%3g!#3<F!z>:q!z>6mfiQ3=fMfe!$kn$!z>$Afa!z>E9O5f5OHS5]!z>:]Q3YfUfYf=fQ!z>'^!z>Hmfifqfefaf]!$7b,=OAS5_!z>bmfif]!z>zUfQ!z>:!wbEr!wb6nfjQ3=fNff!$k=$!wb$Bfb!wbE:O5f6OHS5`!wb:^Q3YfVfZf>fRf2!wb%a!wbHnfjfrff!#7q%!$6K&>OAS5!%-Gbnfjf^!wbzVfR!wb8!~rZ8p+047p+046!~r:5!#3A2+04!%I9Z!#3b3!~r%!%I9%3k!~r>!z,:t!z,6pflQ3=fPfh!$jd$!z,$Dfd!z,E<O5f8OHS5c!z,:`Q3YfXf\f@fTf4!z,%d!z,Hpflftfhfdf`!$54,@OAS5e!z,bpflf`!z,zXfT!z,2!wQ<u!wQ6qfmQ3=fQfi!$j3$!wQ$Efe!wQE=O5f9OHS5f!wQ:aQ3YfYf]fAfUf5f1O8S5g!wQHqfmfufi!#7>%!$3u&AOAS5!$|`bqfmfa!wQzYfU!wQ0!~PZ<p+04;p+04!%GG949!~w3!~d$!~PZ!#3@2!~P$4!%GG%3!%GG:!yw8w!yw6sfoQ3=fSfk!$i7$!yw$Gfg!ywE?O5f;OHS5i!yw:dQ3Yf\f`fDfXf8f4O8S5j!ywHtfpfxfl!~L&!$,0&DOAS5k!ywbtfpfd!ywz\fX!yw0!#7R$,2g0Q2sp,3Hm0!'IE%]!&_3&?g01oc!'I[+!s9%219O3S5l!s<-=!&ai$5mQ3f!t+%S5n!sr1=g022OS5o!&~0$3Q1]Q5m!sg-!&_\$O3!sd%p!t+-Y!t+&q!sx1C!s=$!s4-!sh'S5rO2S5sQ1!&c]-v!sl&tO1S5u!s<'0Q2{Q!&rB$~!&`m'5v!t8&3e!&dC+3;O3O2S5w!sB$!%jh&3;!&e[%;!&g',2Q2g!&nX&O2S5xQ!&fG&Q38O2S5y!u@1Vg022mO3S5z!s<24C!vH%!s9-5`!uk,Vg027>O3S5{!t:'!&#e$eQ1}g028[!yR,O2S5}g02:3!s:,!&go$5~g02;!&hf,!&cp,6!&0[$fQ1w!|l'ISQ1}Q5}Q!s^$<!&hf,f0O3O3i2a1!%k=$aO!&h4%S61Q1Ig02>8!}e8O4S62Q!&e%1!vO$f0O2S63Q!&dh,3oO3S64!va/g02?!&nK;65Q!z4-!vW$65!x{$O2S66Q1IQ5{!s+$rQ5l!u%,7!w+'w!yP%68O2S69O2S6:O2S6;O2S6<O2S6=O2S6>O2S6?O2S6@O2S6AO2S6BO2S6CO2S6DO2S6EO2S6F!#<S$5nQ6F!#83YAp+04@p+04?!#839>p+04=p!#8_4!#83V!#9$2!#83$5!#83$44!#839!uW%1IQ5pQ6E!u`ZEp+04Dp+04C!u`:Bp!v/2!ut$!u`Z!vP3!u`%9!u`&8!u`;!uW$1IQ5qQ6D!u`ZIp+04Hp+04G!u`:Fp!v/2!ut$!u`Z!vP3!u`%=!u`&<!u`;!uW$1IQ5sQ6C!u`ZMp+04Lp+04K!u`:Jp!v/2!ut$!u`Z!vP3!u`%A!u`&@!u`;!uW$1IQ5vQ6B!u`ZQp+04Pp+04O!u`:Np!v/2!ut$!u`Z!vP3!u`%E!u`&D!u`;!uW$1IQ5wQ6!&q\Y4!t0$!uH$S!u`:Rp!v/2!ut$!u`Z!vP3!u`%I!u`&H!u`;!uW$1IQ5xQ6!&q\Y4Yp+04Xp+04W!u`:Vp!v/2!ut$!u`Z!vP3!u`%M!u`&L!u`;!uW$1IQ5yQ6!&q\Y4]p+04\p+04[!u`:Zp!v/2!ut$!u`Z!vP3!u`%Q!u`&P!u`;!uW$1IQ5|Q6!&q\Y4ap+04`p+04_!u`:^p!v/2!ut$!u`Z!vP3!u`%U!u`&T!u`;!uW$1IQ60Q6!&q\Y4ep+04dp+04c!u`:bp!v/2!ut$!u`Z!vP3!u`%Y!u`&X!u`:!uW%1IQ61Q6!&q\Y4ip+04hp+04g!u`:fp!v/2!ut$!u`Z!vP3!u`%]!u`&\!u`;!uW$1IQ62Q6!&q\Y4mp+04lp+04k!u`:jp!v/2!ut$!u`Z!vP3!u`%a!u`&`!u`;!uW$1IQ64Q6!&q\Y51p+050p+04o!u`:n!v/3!ut$!u`Z!vP3!u`%e!u`&d!u`;!uW$1IQ66Q6!&q\Y55p+054p+053!u`952!v/3!ut$!u`Z!vP3!u`%i!u`&h!u`;!uW$1IQ67Q6!&q\Y59p+058p+057!u`:6!v/3!ut$!u`Y!vP4!u`%m!u`&l!u`;7Q68g02@mS6G!#O}&8Q38O3!'G[&3O2Q2r!s?%O2g02AHQ2ZQ2dQ16O1S6HO2S6!'Fr'ZO!'IJ$MQ6H!s1'g02B9Q2Z!s9$S6JO2S6K!+-?-S6Lg02BYS6MQ2eQ2jO2S6N!#W/%2eO2S6O!t/'j!'G{%!'Aw$!sf'P!s/'Q!sN'!s\$RQ2Jg02CAS6S!t$%f1O3pB0000i2b2HapB012bS6TQ!sS$!sd'kO2S6U!'YK,bS6VQ!tm%3ZO2S6WQ!tb+3Z!tb+3[!tb,X!s/'Y!t&&!tR%3Z!tR,!tL'Z!tL03[O2S6[!tL1\!tL&2wO2S6]!tL,2w!v0,x!tL,^!s/'_!tL02w!tL5`!ur1xO2S6a!tL1bf1Q2rg02CeS6cg02DK!w+'O2Q6OeS6dO1S6eQ6^f4Q!s3%fQ6Xf7!s3&gQ6!#XN$mg02DlS6hO1Q1NQ6hO1g02EXS6iQ1Pf1O2S6jg02F6S6k!'>@%2FTS6lg02G8S6m!s;'GcS6ng02HBS6oQ6og02HbS6pg02IBS6q!#Y6$ImS6!z}$13O2S6sg02JPS6tQ6sO4g02K7S6uO7g02KWQ!t'&Q6pO2S6vg02L9f0f!{h$3Qg02LkS6wO2Q1}!s6%MKf0f!uz$wO3dg02N7Q1PQ2Mf1O3O4S6xi2c4__ffpB212ci2d8__varmap!s8$di2e5__wit!s5$ei2f4__x!&JP$f!u-$^f0f0!xH$12ff0Q33O1i2g7__arith!s^$gi2h8__sat102!s8$hi2i!s8'0!s8$ii2j7!s8$98!s7$ji2k!s7&7!s7$k!s='l!s=&9!s7$l!se'm!sw'1!s8$m!t7'n!s>'3!s8$nS6y!vz$NV!#]B$1Q6IQ6LQ6NQ6QQ6TQ6VQ6WQ6YQ6ZQ6\Q6]Q6_Q6`Q6bQ!yZ$Q!yS$Q!yL-Q!yG/Q6jQ!y3,PCS6z!x%,nQ!x|$Q!xw$PgS6{!sB7Q6l!s=9!yM&QK!s-&nS6|!s1%RQS6!#dc$eO2S6~Q11Q2hO1O3S70O2Q!yj&Q6uO7!t,@Q!zD$S4S71Q70!sX&S72O7S73Q2VQ6oO1Q73O8Q6vQ6x!yQ%!yE%!y<%!y4%S74!#b1+31Q2xO1S75f0!~p$f0!~&%76!#`#$1^Q75f1!sB%1!sB&!+>[-!sx$8f0Q3Vp+02cO!y_%g!xT%!xr%!y7%!yC/!y8/!y+/!xx%!tG+Q3V!#gw%V!'X]&79fp!#pA7p+029!#pD4p!''v&1Q3=p!'AC&mp!'D/&M!#pV$p+01!s'$i!#p\Cp+01AO5f|OH!zn$S[!sM9!tm+!tj%:!tj96p+022!tj&V!'+u'Rp+01N!tj,Jp+01j!tj+p+01Bf}!#ng$f0OP!v12g02U6S7:!tJJQ65!tM$Q3w!tPDVQ4Fg02VNS7;Q1Kg02VmS7<Q!s%'g02WLS7=O1O1S7>!s,%?!u#$O3Q!sZ$Q7?g02WkS7@!s4$<!s%:?O1S7AO1S7BO1S7CO1S7DO1S7E!'Oj$S7!v#%O3O3f}OJ!wU$XIS7G!#hx%1!v63Q!v1+<!v198p+024!v1,Xf0p!'1[&Tp+01P!v0,Lp+01l!yC&!uO'p+01D!u_-Q!uZ&F!s?&O3p+01@OJO4i2o1z!}K$of0Q2Mf4O6!t~<;!t~97p+023!t~,WQ2Mp!'3W&Sp+01O!u#,Kp+01k!u#6C!u#;C!vy$~!vy'eS7HQ!+Gg%Q2BO2S7IQ3QQ7Ig02YCS7J!+=5%!#t,'2S7Kg02Y`S7LQ!+HIBQ2BQ1k!+AE$Q1AQ2V!+I@+O4S7MO7S7N!t?+[5!#oK:7OQ7Ng02\RS7P!tEE1@Q2Bg02]h!sRD!t0%6S7QQ1@Q!t'HOQ1@!+k6$7R!t6%_FS7SQ!+KOJ!+gF$2`gS7T!+A4&1O9i2p2g!+BY$pS7UO9S7V!'Y\/1S7W!s71Q7I!#K^0f0!#K]HBp+05Ap+05@!#K]9?p+05>p+05=p+05<p+05;!#K]Z:p!#Ly0OOp+056!#K]$55!#K]4S7XO7!v%$4g02bL!y9$Kg02bhS7Y!#vC,}!s@$Jf1f0O2Q7YO3Q1^f1f2O2S7Z!#:s$!#Ar$1!#C6&Q7Jf2!s5$7Y!#xW'7[Q7Z!sF,3f2!sF0g02c!$f8$2f0n20!wL'12!s-%0i2q1y!u#$q!s+$F!tr&7[pB1!s;$112Ff0!|]2!#AH^p-0!#AK@Q!#AF8Q!#AAUQ!#A%%!~c,\!#@w/S7]g02chS7^!sk7f3O6O7S7_!#@e+]!#@eBi2r4__!&jc%r!uc'!'pD'3O!wT$S7`f!t^$a!s?/1!#@^0!s+$rf0Q2_!wF+xO2S7b!s5&p,5H!}=$3S7c!#@}dO3i2s1H!s3$sO4!ym'YQ7KO3Q7G!s4&3!$XP23QQ7If0Q7NQ!~H3!~5IC!~:-!~59@!~:8!~5Z;!~:2!~5%7!~5&6!#Vl6i2t1b!xA$tQ7O!uy$rQ3Q!+ec$!vE%Of!wN$d!s3$d!vA81!vA$V!vAWFp+05Ep+05D!vA:!vc/!vP,!vAZ!#6@2!vA%:!vA&9!vA9u3Enr!zs$uf1!v5+Q6wO3g02dLS7eQ2BQ7M!uiI!ud&!uQ$!ui9!ud4!u0$!uiZ!#8~-+05!$#L$5!$#L%5!$#L5g02f9p,2g0!xu%]Q3cQ!$4K-3V!$,y$7fO1S7g!sB35oQ1<O1S7hO3S7iO1S7jQ1IQ68Q5tO2S7kO2S7lO2S7m!t-+7mg02ggS7n!yp$!+a8~!+a8Q!+`d%HQ2O!xQ'OQS7o!xSAGp!{C,!xS9!xp&!#><4!xSW!#3I2!xS%;!xS&:!#=h6pO3f0Q3cg02i;Q!w>%!uLCH!uQ-!uL9E!uQ8!uLZ!#5t2!uL%!&;O%5!&;O63f0!$>[%1O2i2v2HcpB012vf0O1Q7mQ1IQ7gQ7l!ugJI!ul-!ug9F!ul8!ugZ!~R3!ug%!$/N%5<!ug9!uG&1IQ7jQ7k!uPJMp+05Lp+05!$/>95Jp!uw2!xe'!uPW!v@3!uP%!$/>%5@!uP;!uG$!#3B&!uPJQp+05Pp+05!$/-95Np!uw2!ud$!uPZ!v@3!uP%!$/-%5D!uP:!uG&GQ!$Cs$!#SO6!#Rx$P!#QN8Lp+02H!#QN+l!#QN$2Dp!'cM&d!#QN+`p+02@!#QN5XO3S7q!#QQ8XO3O3S7rp+01TOJO4!#SP%C!$@v$!#SP7!tQ$O!u$9Kp+02G!u$,k!sU&Cp!'eJ&c!u$,_p+02?!u$6W!#SP:W!#UQ&S!#SS%iZS7sQ1>g02k3S7t!#7t%M!+r14loQ2ZO!+q{%7uQ1M!uR%f0!uO1Q!uO9!sB$I!uO,m!sU&Ep!'kO&e!uO,ap+02A!uO6Y!uO;Y!uO'U!wK+9!#;@u!{0,,2mEOG!|uD!{E$!|]$!$6C95Rp!}D2!}1$!tkZ!}e3!|u%!$6C%5H!#@U7lUp!+IU$lo!|Q?p!'j-%2D!|A-!#a;%TQ65Q7qQ7r!#jL|!#P#;!#OhEMO2S7vQ71!#Oc-w!#O>+w!#O>BQ1PQ3q!+20%1O2S7x!#Nj-!{j%p,3HA0!#hIg2`eS7y!vkd!vq7g02n;S7z!v=$iQ1P!#Vu${f1!s5&3O2S7|O4S7}!wB_g02nYS7~!t6$sQ!#tw%!+UO%2S80O3S81Q6t!sA';!sA+2!wj'8!#mi+8!#miCi2w4__x!$Pa$wi2x4__x3!s4$x!v+-^Q20!#YP$S84!ur$85!s<&1f2O2!uv$86!#T93w!s+$xf0!#5b%a!xa%4HAloO4!xbf1^Q2b!t'$O2eS87!+{5-p!#;&%p!#:V'!#:K&!#4#O!#3v~p!#AC1,2mEp+04K!{+jjQ6hg02o<S88g02ohS89!y}$30QS8:Q1PQ7>O2S8;Q!s?$Q!s:&<Q7=!ym%<!s9'=O2S8=O3O3g031:S8>O2!|5'O3!#4&'!{fa!#\l,2!s%U!+^C'8?!+LB&S8@O1!s$;S8AO2S8B!#wp0!|K'!u5XsQ6tg031fS8C!vn$0Q82O3!t&h!v9'8@O1S8DO2S8EQ6tQ!~Y-F!t0,!tuDQ!tp,E!tp+O8O8!#3:B!#32$!#3&58A!#U,$^f1g032IS8Gf!~y$!$28$8Df4!sE%3Q8Gf4Q8DO2O!,9c8!#3G58stack_ofg032fS8HO1Q2Z!+gN%4Hlo!#`k&Ep,4Hs96O6!#3gdS8IQ1^!#4l$8GQ2Z!u'&eS8J!#=M~!#=MVsQ71Q6|!s2$!$$;$iO1O3S8K!y6+L!#8i+L!#=UF!$#<$k!$#&'k!#eE0f0!wH$5Hsp63!#=ZfS8MQ2_Q2Z!t9$eS8Nf0!#jXf!#5j2Q88!#5G0CO2!s71BO2S8OQ!#5H$Q!#5C:z!sR$z!#6Q$4DS8P!wd$f2Q!#>j-5O2f4Q!sB&O4O4f!sa+|f5!s?/!#l?v!#l/%!#?1'<!#8#$Q!#4B&!#l797O6!#4_a!#@U'8QO3Q71Q!zG+!s}C!#E=,!{pX!ub$8?O2S8R!tGP!s}@!#8w%!vg%<O2S8S!|g+T!t$aS!#76,RQ80!#76'S8U!t$a!#8p$!$3;'8V!su,{!wB;8LO7S8W!#8Z$!s$'!#8bLi2y4__x!#P_$yi2z4__x5!s4$!$%j$r!}M7!#rN/4O2f5!$@6%0f1!s2%k!$@G&f2!#4?$6!s:%!#9p$6!#9Q$7Q8Gf8f6O2O2S8X!#9n%7O2S8YQ!+V^'7!sg%7!'`D'!#9y5!s+;!#:91!s+$y!s+$z!#t,'!#sv'!#:@+!#:]'Q8HO!,B5&!#t;$p,5HBf63p,3H!s<%sp63!#:s9=!#6dd!u~+!,E5%Q2_!,J]%k!#:z%Z!#:z~!#:z9!zM:]Q72!}o/!zt<72O7!#:rF1IQ7`Q!$;+&7xQ!$:s2!#}R'!#x{'2!w:p!,FD%Q7b!w2$[!#g}$!w8`74Q!$<x+3;!u#h79e!tbMg034b!$Nr'8\!#qm+6H!#r1$8]O1!s9&2ZQ20Q2|Q6Hg035C!s^,^O2Q6J!$|e,8_g035`!sH%Q2rQ6cg036G!$L2'6HO2eO3S8`Q1IQ6KQ2_Q6J!s=$O2S8ag036mS8bg037I!t7,ceS8dQ8cf0Q2JQ6Rf5!#R=$i2{1!$OK${S8eQ6RQ6a!y+${S8ff6!$Kc$8gQ6^f3!s`&:!s`%!s['h!s[$[!s['if;!s[&jQ6Xf6!s[&?!s[1k!s[$U!s['lf@!s[&m!#O60!#@S:Og038hS8n!#?p$9QQ1P!$~''2S8oQ8=O3S8p!#@Z%S8q!#A?9AO2Q!sM+!#A%+!#A'8Q!#@~+!#@x$4O2S8r!#@o06!sR25!sh0!s^%6O2S8sf6!#AB+!s2/!s$%S8t!#3JC!s=8g03:2S8u!#?/U!{$&O2S8vg03:VS8wQ7v!#MC&6S8x!#N0H8RQ8w!#AH$g03;=!s:$v!#Zd,!s%%4!#QM$yO1O2O3S8z!sH&2fO2S8{!#Ne,S8|!#>WB!uhXsQ8w!un&7hO!#Ph+}O6S8~!tA}!vs+S90O6S91!t9D!#BQa{!tD22!t?D!#BhC!#B;,91!#AtZ!#Al$!#Ad$i2|4__x6!s4$|Q!~f58]g03;`S9!#6-&94!#6b$f4!#6a'f6!#B'$!#6R'95!sJ&1Q7hO3S96Q!sf,!%1c%f2!%8c$!s?,8!#BF%5O2S99!sL&8!#8&$9:Q8XQ8Y!s<&7!sb3;!#B?o|f0Q8^Q6J!#B;:Q3Vf<fJfN!#Ay'4HspE!#B$3S9<!#;n3mi2}2z!s2%}!#;b,l!s8-!#<4-}Q7gei2~2H!$X2$~i302H0pB213!$Y=$s!sT-!#<bB3`Q5zO1!#<gMQ8\Q8_Q8`Q8aQ!#:q,8eQ8fQ!#:H,8hQ8iQ!#9|,8kQ8lQ!#9XAq!#RT5!#7-D!#4JE!#3QC!~`g!~3r8~!~3g!~'<95Q97Q98Q99Q!|`47h!|`-!|]qQ!{m7!s+$!{gJje!s0$~p!{[]{O1ep+04JOxg03<=S9=Q!#|G,!#|%=R!#|%8Np+02J!#|%+n!sU&Fp!+b7&f!#w9+bp+02B!#|%5Z!#|%:Z!#|%&V!#|%~!#m5,,2mEf0OHQ1!--5-!s/~!s/=!,z|$IQ1}Q9=f@!#}b<!'a4$!uy,Q2N!-%\/5!v2W!-$`'OS9>p+05Zg03=DS9?!tQ$O!vS$YQ2Wf0!$/?-!u#$iQ7u!vh'3S9!,9M$l!$,B&!s;%A!s;$T!z$$O2S9B!s6$W!z8&!$'X&S9C!zM9a!zM9]p+02Y!zM+2=!sU&Up!+eA&5!zM+!+jm$Q!zM6i!zM;i!zM'eOJ!,q\-!zW%O2i312t6pB0131O2i322t5!s4$2O2i332t!{%$33O2i342t3!s4$4O2i352a7!s4$5O2i362a!sl%6O2i372a!sl%7O2i382a!sl%8O2i392a!sl%!tL$:2a!tZ$3:O2i3;2a1!s4$;O2i3<2t!sB%<O2i3=2t!sB%=O2i3>2t0!s4$!$BW~!$BWgf2ORf0!|pj!}NgBQ2QQ!|0%\Q!|'0[!|'8!{t%!{e%!{[%!{I;c!{I9_p+02[!{I,?!sU&Wp!+gN&7!{I,3p+02S!{I6kO3S9D!{L9kO3O3S9Ep+01g!{O9!{I'!{C'!{='!{7'!{1'!{''!z}'!zw'!zq'!zk'!ze'!z_'!zY'!xT~!xTPC!#6|=?!#6|~Op+05]!yo1\!yobd!yo9`p+02\!yo,@!sU&Xp!+nD&8!yo,4p+02T!yo6l!#6::l!#6:&h!yi~!yiD!#56~!#56g6!#56~!#56>!{W1E!{W>A!{W~!{W%_!{W1^!{Wbf!{W9bp+02^!{W,B!sU&Zp!+t1&:!{W,6p+02V!{W6nO3S9F!{Z9n!#6H$Gp+01j!{]~!{]>!y^~!y^GF!y^>Bf>!y^~p+05`!y^1_!y^bg!y^9cp+02_!y^,C!sU&[p!+zn&;!y^,7p+02W!y^6o!#67:o!#67&k!yX~!yX<!#6/~!#6/g:!#6/~!#6/5!{F1H!{F>Df@!{F~p+05b!{F1a!{Fbi!{F9ep!#N/$!{F'E!sU&]p!,-j&=!{F,9p!#N@$!{F321O3S9H!{I821!#5~$Ip+01m!{L~!{L6!yM~!yM>I!yM>EfAf=!yM~05c!yM1b!yMbj!yM9fp+02b!yM,F!sU&^p!,-v&>!yM,:p+02Z!yM62!#5m922!#5m&n!yG~!yG4!#5e~!#5eg>!#5e~!#5e+!{51K!{5>GfC!-It$!{5|e!{51d!{5bl!{59hp!#MQ$!{5'H!sU&`p!,77&@!{5,<p!#Mb$!{544O3S9J!{894!#5\$Kp+020!{;~!{;-!y<~!y<5L!y<>HfDf!%4h/N!-r=%!y<lf!y<1e!y<bm!y<9ip+02e!y<,I!sU&ap!,@|&A!y<,=p+02]!y<65!#5K:5!#5K%21!y6~!y6+!#5C~!#5CgB!#5C~!z|2N!z|>JfFf!+D}/Nf>!z|qh!z|1g!z|bo!z|9kp!#LT$!z|'K!sU&cp!,Bd&C!z|,!zh$_!z|67O3S9L!{#97!#5:$!s|$3!{&~9!#52z!y'1O!y'>KfGf!%1V/Nf?f;!y'oi!y'1h!y'a30!y'9lp+02h!y',L!y'&dp!,Hn&!$pD+!,NB$`!y'68!#5%:8!#5%&4!x}~9!#4y~!#4ygF!#4yv!zk1Q!zk>MfIf!%3n/N!'$r%!zklk!zk1j!zkb2!zk9np!#KW$!zk'N!zk&fp!,Mo&F!zk,Bp!#Kh$!zk4:O3S9N!zn9:!#4p$Op+026!zqy!xr~R!xr>NfJf!%7</!';@&!xrll!xr1k!xrb3!xr9op+02k!xr,O!xr&gp!%,[,!xr'Cp!#vi$!xr4;!#4_:;!#4_&7!xlw!#4W~!#4WgJ!#4Wm!zZ1T!zZ>PfL!-q80N!+<<0p!zZdn!zZ1m!zZb5!zZ831p!#JZ$!zZ'Q!zZ&ip!%2f,!zZ'Ep!#Jk$!zZ4=O3S9P!z]9=!#4N$Qp+029!z`q!xauU!xa>QfMf!-M6/N!'<#'!xajo!xa1n!xab6!xa92p+02n!xa,R!xa&jp!$;F,!xa'!x1$f!xa6>!#4=:>!#4=&:!x[o!#45~!#45gN!#45d!zI1W!zI>SfOf!%Fc/N!'<%+!zIh61!zI060!zIb8!zI94!#I]%!zI'T!zI&lp!,em&L!zI,Hp!#In$!zI4@O3S9R!zL9@!#4+$Sp+02<!zOi!xPlX!xP>TfP!/%X0N!+Nn,!xPh2!xP11!xPb!%|78!,E9$1!xP,U!xP&mp!,nn&!%|=+!,tB$i!xP6A!#3s:A!#3s&=!xJg!#3k~!#3kgR!#3k[!z81Z!z8>VfRf!+R{/!''C'!'n~$p!z8d4!z813!z8b!%{-8!,0K$!%{-+2!%{-%!#H\$!~n$!%{-+!#HT$!%{-52CO3S9T!z;9C!#3b$Up+02?!z>a!x?c[!x?>WfSf!%V6/N!'<Z+f7!x?g5!x?14!x?b!&&G8!,5i$!&&G+2X!sU&0p!,u0&!&&H+!%Ly$!&&H52!&&H:2!&&H&2@!x9_!#3I~!#3IgV!#3IR!z#1]!z#>YfUfQp!z#0!'<C'f9!z#g7!z#16!z#b>!z#9:p!#Gc$!z#'Z!sU&2p!,yE&R!z#,Np!#Gt$!z#4FO3S9V!z&9F!#3@$Wp+02B!z,Y!x-Z^!x->ZfVfR!x-1!#8J/!x-e8!x-17!x-b?!x-9!#8M$!x-,[!sU&!~<$!w:$S!x-,Op!#n=$!x-4G!#3/:G!#3/&C!x$W!#3#~!#3#gZ!#3#I!yn1`!yn>\fX!/D\0N!'<P+f<f8p!ynd:!yn19!ynbA!yn9=p!#Ff$!yn']!sU&!s3$Yp+02U!yn,Qp!#Fw$!yn4IO3S9X!yq9I!~v%!sr$E!ytQ!wuQa!wu>]fYfU!wu1Q!#7o-!wuX5!wu/;!wu1:!wubB!wu9>p+03:!wu,^!sU&6p!$M&&V!wu,Rp!#l2$!wu4J!~e;J!~e'F!woO!~]~!~]i^!~]A!y]1c!y]>_f[!/KM$!y],!+H=&Cf?f!&=AWf7!y]/=!y]1<!y]bD!y]9@p!#Ei$!y]'`!sU&8p!-6;&X!y],Tp!#Ez$!y]4LO3S9Z!y`9L!~T%[p+02H!ycI!wdHd!wd>`f\!/R`0N!'A@+!$I]&!wdT8!/ty%!wd$>!wd1=!wdbE!wd9Ap+03=!wd,a!sU&9p!$pL,!wd'Up!#j#$!wd4M!~C;M!~C'I!w^G!~;~!~;ib!~;8!yL1f!yL>bf^f!+We/N!+Et'FfBf>!u2Wf:f6!yL,@!yL1?!yLbG!yL9Cp!#Dl$!yL'c!sU&;p!$nO,!yL'Wp!#D}$!yL4OO3S9\!yO9O!~2%!z@$K!yRA!wS?g!wS>cf_f!'+H/N!+E%'!$Ez'!wST;f7f3!wS'A!wS1@!wSbH!wS9Dp+03@!wS,d!sU&<p!$l3,!wS'Xp!#gt$!wS4P!}y;P!}y'L!wM?!}q~!}qif!}q/!y;1i!y;>efaf]p!y;0!+CS&IfEf!&:#W!+D3%!y;&C!y;1B!y;bJ!y;9Fp!#Co$!y;'f!sU&>p!$io,!y;'Zp!#D$$!y;4RO3S9^!y>9R!}h%!~\$N!yA9!wB6j!wB>ffbf!+Y5/N!+B`'!$B?'!wBT!#e\$2!wB%D!wB1C!wBbK!wB9Gp+03C!wB,g!sU&!vq$!$gS&!wB'[p!#ei$!wB4S!}W;S!}W'O!w<7!}O~!}Oij!}O%!y&-l!y&>hfd!/ip0N!+A2'LfH!/z,$!y&T!+Aj&!y&$F!y&1E!y&bM!y&9Ip!#Br$!y&'i!sU&Ap!$e7,!y&']p!#C'$!y&4UO3S9`!y,9U!}F%ap+02Q!y01!w1,m!w1>ifefa!w11]!#5S-!w1X!+@w&!w1$G!w11FQ2Wf1!w13!%8L,1O3S9b!s;$!%8L+!s;$c!s;$TQ1>f1O2S9d!s6$WQ!0%A%!%8L%!wh&1!wh1N!wh9Jp+03F!wh,j!sU&Bp!$cR,!wh'^p!#d=$!wh4V!}l;V!}l'R!wb/!}d~!}din!}d%!yS$!&=e=fkfg!/ok$!yS,!+?K&OfK!0#FY!+@'&!yS$I!yS1HQ2Wf3!yS07HQ9=!tr>lfh!/t40N!+<9'!$9U'!trT!+<q&!tr$J!tr1IQ2Wf4!tr,Q9=!{H25O3S9e!{H2!s;$f!s;$U!{>,5!{>45!{>1!%H08!,0n$!%H0+2!%H0%3!zT$j!{C$!{>,b!{X$!{>6ZO3S9g!{A9Z!#4$$h!{M%!{D+S9i!{G~!{Gk1OR!%NA$i3?3ms'pB013?!wm24O3S9j!wm2!s;$k!#47+4O2S9l!ww,4!ww44!ww1!&J+8!,Rp$!&J++2!&J+%3Ep!$b>,!ww'ap!#eV$!ww4!&J+:2!&J+&2U!#47/1IQ9eQ9i!ww~!wwh!~>>nfjf!+\w/N!+@$'RfNf!&TNW!+@`'!~>$L!~>1KQ2Wf6!#42,Rf0!yM/!#:p&!yJ,8O3S9m!yJ,8O2S9n!yJ,8!yJ48!yJ1U!yJ9Q!yO$!yJ+31!sU&!y:$m!yO$!yJ,e!yd$!yJ6]O3S9o!yM9]!~C%p!yY%!yP+!uV29O3S9!'tf$q!uL,9!uL49!uL1V!uL9Rp!#=E$!uL'2!#Lb&p!$U@,!uL'fp!#=V$!uL4^O3S9r!uL9^!uL%sp+02Z!uL'!{i~!{i~!{i$rfnf!+Y:/N!+7z'!$3n'!{iT!+8Z&!{i$P!{i1OQ2Wf:!{i3!y#,;!{i&!{T$<O2S9t!y-,<!y-4<!y-1Y!y-9U!{Y$!y-,5!#HJ&p!$Mx,!y-'i!{n$!y-6aO3S9u!y-9a!y-%v!{`%!y-'!u?+=O2S9w!u?,=!u?4=!u?1Z!u?9V!{L$!u?,6!#Ey&p!$JV,!u?'j!{a$!u?6b!#89:b!#89&^!u9%!{?~!{?~!{?$vfrf!+U4/Nfj!{A/!tdW!#VV&!{?%T!{?1SQ2Wf>!{?3!xl$?!xy&!xi$@!xi4@!xi1]!xi9Y!{/$!xi,9!#>S&p!$CL,!xi'mp!#8,$!xi4e!xi;e!xi'a!xi&!u#+A!u#4A!u#1^!u#9Z!zo$!u#,!#EM'p!-G[&2!u#,np!#7`$!u#4fO3S9x!u&9f!}'%y!zy%JO4!zn~!zn~!zn$zfvfrp!zn0n!zp/!tdW!#^H&!zn%X!zn1WQ2WfB!zn3!x`$C!x`4D!x`1!%d;8!,9i$!%d;+3!%d;%!#6}$9p!#rz$!x`&!-q=$!%d;52iO3S9z!x`9i!x`%{!zp%JO4g03>]Q1!zP$!&[&/!xQ{lop!xV+fEf}fyfufqfm!+AG'!#XO'p+06[p+06Z!09e&p+05[g03@I!z\+!'Jd16W!&yB%6p+06VQ1@Q2]g03AgQ2@!s4$!0cS$@Q1@f0f0!s^$i3@1on10113@!0]],i3A1epB013A!09I+1O2f0O6Q1}Q!13W%f!+1l&!s5&2O3Q7G!s5'!t9$!13i3f0!%p&%Lp+06\f3f0O!&$[$sf0O1!%s0&012J!sM%!':D~!':D;!'8{,!&KV@v!':$09|!%xQG!&F+&!'9/%!&iA$9}!%wF3rQ!'8`fp+06Tp,4HBfs!$C4%+06SOei3B2_H!xV$Bi3C4STK!#QJ$!,;:$2n201100001012!s/$0!'`@$si3D3MI!sS%D!sSEE2WM!sR$E!sREF2MU!sR$F!sRCfp!yR-!sR&1!sR:!s+$9!sx7!0c&$!tL'G2w!%o4$G!sREH2w!%oR$H!sREI2w!%op$I!sREJ2w!%p6$J!sREK2d!%qB$K!sREL2d!uR%L!sREM2d!uR%M!sREN2d!uR%N!sREO2d!uR%O!sREP2d!#xP$P!sREQ2!/-`$3Q!sRER2w!s~%R!sRES2w!s~%S!sRET2w!s2$3T!sRC!sL$?O6i3U2GKpB213Ui3V3Eh!sg%V!s+$B!sm+0!sm,0!s#$!tA'W2E!uA%W!sREX2E!uA%X!sRCf0O1!sD-2!u<$!s'$!ty$@!}'&uQ!'>\'7YO3g03BDp!'<8+IQ3bQ1]Q7f!s+$iQ1]Q3`Q68O1Q5u!#`F&~!sQ+9!/Oy27Vp!#A0$PQ7pO7f0!sL&!'V4,1@O2S:0Q!'UeF!1G+&7S:1Q:!/Sp2!'U0Kf0Q7UO9!ti+!#Bv;p!&qD1!#C#,!'#],!'3t-!'DK/!#?KS!'<O5OOp+05?!'#]%>!'Cw6!x8$4g03CnS:2!uY%Q:1Q7U!uXI!&sq0!uX7!uS4!'D:&!uXW!'D[2!uX%>!uX&!0nT5S:3Q7e!xk'!uJ%!s3$StQ9=!xsV7R!sP$!'YhM2O7Q!'Yc/f1Q2P!15h$013?!wI$!0u;${Q:3g03E]S:4Q1>!tp~!tp/!{~+5!tv1S:6!xs'!t|,Q:3Q:2!t3&!sX1!yH+!u;$G6!u/+7RQ:!xM$EQ7R!wB;!sn'f2O2!v@>S:7g03HRS:8!#I0%log03J3S:9!#I=-!&8/9vp!%6V$!#KK5!%[/'!#KK%1b!#KK$2:p!/{>&Z!#KK'1Vp+026!#KK41N!#S-91N!#S-%1JO!&8/~!'GB+,2mEOJ!wT%KXp!'2|=!%dH&=p!'7\&9!u`,U!'2|%IQ65!u`0!$B9:1MO3O3Q7yQ!'%t0!wD&E!'%w%]p!002%25!'%w=!#3g7!#3^~p!'K$1,2!'%w$@Q8JQ8Nf9Q8ZQ!&_Iu!&aJh!&_IO!&e?~6pQ9|Q72O7S::!#Md'::!&d~I63!&d~'9}!&d~5!yb%44!vSh2z!&M5~!&M56!&nm6!&M>1!&_+'n!s+$o!&_5&EO2S:;O3S:<Q8<!&_d&:=!s^3:<Q8;!&_\'!sB2;!s}4DO2O!&z6&S:>!sX&!s/6=!&`Q-!s$'!&`Y7!&`3%sf8!&_k,2!&`J14!&`J57O2!sZ08!&`G0!&aA'!sj'3!&aFE8!szA!&{oE!&O39!&`=J{!&`='Q!&_k'15O2S:?!&_k,!&PJAg03M<S:@!|~90Q!s@:8}!s@<!&_EV!&~7&!&b4$!&^40:AO6!s|X80Q!&d81:BO7O7!&|QD:A!&`FC!'$sVv!&{-/!'$c::!'$cc!&~C$8R!'#7f:?!vc0!tfaR!'#%,{!'9'N!'8C,!ziX!xf%8!&Xili3Y4__x!#D}$Yi3Z4__x8!s4$Z!sH$r!#77>!&d0'5!&d0+8O2f6!&d0+!+oU'f1!+uQ%]Q96!s+$;Q98!$$O%9!0dl$^!+&}$2S:Cf!0dN%8A!1^V$!si$:!si&^f9Q8Gf:f!sf$!'#^%9O2!s}$:!tA,8!&Zi$!s3%9!&dX0O2O2!&[$vpB113Y!s+$Z!#c2$f0Q2yQ8^Q3w!&dw>2v!&dz$DfRp+04=!&e#@A!#=t3!&\5N!#V|-!#Vq$!&\E`1]Q!+xU$5{!sv++04?OyQ9=Q!#KW,Q!#KRL!$]]8!%UB$!$]]+1!$]]%2;p!0Go&!$]]+1Wp!&Ly$!#KR3O!#Hp:O!#KR&K!#KR~!#Gq,,!&X\$K!$tzB!s/~!s/~!s/&!$V>0J!#Y0$fH!1LO&0Q2ZQ5oQ8@O1O2S:DO2S:E!#wp,GfFfE!#Y0$fD!1Jn+f>f=Q2S!1i|%!%cn,3!${t/S:Fp!&]?$!t=$:9O2S:Gp+05X!$P76g03M`S:Hf0!xb'!xl%!x]WO>S:I!#~6+0!{k&DO4S:!,t3$!{a7`!{a9!$q/&!$?;&<!{a&Tp!+;Y,!#~<&!'SY&!{a4h!{a;h!{a'dOJ!,2s$!$S8'9BO2O2S:KO!$[d1pB!%1$@i3[3x2!#j|$[O2i3\3x2!#j_$\O2i3]3x2!#jB$]O2i3^3x2!#i}$^O2i3_3x2!sq%_O2i3`3x2!#f$$`O2i3a3x2!#g=$aO2i3b3x19!s5$b!tN&!&8XUi3c2a!s{%c!s<&!&W0,!s-$>O2i3d3ra!#rD$!+%B/!#Zn,:7f2O7f!&]=~!&]=D!s/}!~01LQ2QQ!|t%[Q!|i%Z!$Yz7!{s%!{a>b!{a9^p!&8i$!{a'>!{a&Vp!&9-&6!{a,2p!%9e$!{a4j!{a;j!{a'f!{a$!{NU!s-$!/Em%3!/S=%3!/a/%3!/nS%3_!s-&`!s-&a!s-&!zn^!s-$!zh>!yI~!yIT!s/k!z91M!#9C%IQ!#9$oLp+05\!{2&[!{2Y!&f;s9DQ!&eh,!ze~!ze~!ze6!#6@<6!#6@~!#6@~!#6@<!z|1!&,R%fK!z|qMp+05^!z|&]!z|Ye!z|9ap!&:N$!z|'A!z|&Yp!&:k&!#j@+!+Zq$U!#705m!#70:m!#70&i!{I~!{I~!{I4!z:~!z:T!s/b!zy1!#{F%fL!zy1H!zybNp+05_!zy&^!zyY!&fjs9FQ!&f?,!zT~!zT~!zT-!#6o<:!#6o~!#6o~!#6o3!zk1!&/Y%fN!zk1J!zkbOp+05a!zk&`!zkYh!zk9dp!#Oo$!zk'D!zk&\p!&<P&<!zk,8p!#P$$!$I/30!$Pj:0!#6f&l!{8~!{8~!{8+!z2~!z2T!s/Y!zh1S!zh&O!zh1KfG!zh`Pp+05b!zh&a!zhY!&gAs9HQ!&fn,!zC~!zC~13<!#6M<>!#6M~!#6M~!#6M&!zZ1!&1`%fQ!zZ1MfI!zZ`Qp+05d!zZ&c!zZYk!zZ9gp!#NF$!zZ'G!zZ&_p!#gq,!zZ'!sX$[!#6D53!#6D:3!#6D&o!{#~!{#~!#6<~!#6<~!zW3V!zW&R!zW1NfJfF!zW^Rp+05e!zW&d!zWY!&gps9JQ!&gE,!z2~!z2y!#6'<B!#6'~!#6'}!zI1!&3g%fT!zI1PfLfH!zI^Sp+05g!zI&f!zIYn!zI9!%2^&!zI'J!zI&bp!&?r&B!zI,>p!#MZ$!#5z36!#5z:6!#5z%22!zn~!znw!yz~!yzT!s/G!zF1Y!zF&U!zF1QfMfI!zF&E!zFVTp+05h!zF&g!zFY!&hGs9LQ!&gt,!yy~!yyq!#5a<F!#5a~!#5at!z81!&5n%fW!z81SfOfK!z8&G!z8VUp+05j!z8&i!z8X31!z89!%5s&!z8'M!z8&ep!&AW&E!z8,Ap!#L]$!#5X39!#5X:9!#5X&5!z]~!z]o!yr~!yrT!s/>!z51\!z5&X!z51TfPfL!z5&HfD!z5TVp+05k!z5&j!z5Y!&hvs9NQ!&hK,!yh~!yhi!#5?<J!#5?~!#5?k!z#1!&7u%fZ!z#1VfRfN!z#&!%;t$!z#QWp+05m!z#&l!z#Y4!%+380p!#KO$!z#'P!z#&hp!+i7,!z#'Dp!#K`$!#563<!#56:<!#56&8!zL~!zLg!yj~!yjT!s/5!y|1_!y|&[!y|1WfSfO!y|&!%tb$!y|QXp+05n!y|&m!y|Y!&iMs9PQ!&hz,!yW~!yWa!#4u<N!#4u~!#4ub!yn1!&9|%f]!yn1YfUfQ!yn&!&9n&!ynOYp+060!yn&o!ynY7!yn93p!#JR$!yn'S!yn&kp!&Dy&K!yn,Gp!#Jc$!#4l3?!#4l:?!#4l&;!z;~!z;_!yb~!ybT!yk:b!yk&^!yk1ZfVfR!yk&!&-n&!ykOZp+061!yk%!&j,9!ykD!&i|s9RQ!&iQ,!yF~!yFY!#4S<R!#4S~!#4SY!y]1!&<'%f`!y]1\fXfT!y]&!&;u+!y]M[p+063!y]&2!y]Y!,e28!%Lb'!y]'V!y]&np!1T^&!,e2+!#II$j!#4J5B!#4J:B!#4J&>!z&~!z&W!yZ~!yZbe!yZ&a!yZ1]fYfU!yZ&!&Mp+!yZM\p+064!yZ&3!yZY!&jSs9TQ!&j$,!y5~!y5Q!#41<V!#41~!#41P!yL1!&>2%fc!yL1_f[fW!yL&!&M_-!yLK]p+066!yL&5!yLY=!yL9!%T&&!yL'Y!yL%!#HT$!y'$Q!yL,!yf$m!#4$5E!#4$:E!#4$&A!yq~!yqO!yI~!yIYh!yI&d!yI1`f\fX!yI&!#:M-!yIK^p+067!yI&6!yIY!&k&s9VQ!&jW,!x|~!x|I!#3g<Z!#3g~!#3gG!y;1!&@9%ff!y;1bf^fZ!y;&!&O3/!y;J_p+069!y;&8!y;Y@!y;9<p!#G[$!y;'\!y;&4p!+7,&T!y;,Pp!#Gl$!#3^3H!#3^:H!#3^&D!y`~!y`G!y8~!y8Pk!y8&g!y81cf_f[!y8&!&Pp/!y8J`p+06:!y8&9!y8Y!&kYs9XQ!&k-,!xk~!xkA!#3E<^!#3E~!#3E>!y&1!&B@%fi!y&1efaf]!y&&!&P_/!y&Jap+06<!y&&;!y&YC!y&9?p!#F^$!y&'_!y&&7p!+42&W!y&,Sp!#Fo$!#3<3K!#3<:K!#3<&G!yO~!yO?!y#~!y#Gn!y#&j!y#1ffbf^!y#&!&RD/f>!y#Hbp+06=!y#&<!y#Y!&l0s9ZQ!&k],!xZ~!xZ9!~{=b!~{~!~{7!xq1p!xq&l!xq1hfdf`!xq&!&R3/f@!xqHcp+06?!xq&>!xqY!%Td8!0wc$!%Td+2!%Td%3:p!$w7,!xq'Vp!#Er$!~r4!%Td:2!%Td&2J!y>~!y>7!xn~!xn>q!xn&m!xn1ifefa!xn&!&Sp/fAQ2S!3`r-!xn9dp+06@!xn&?!xnY!&l_s9\Q!&l4,!xI~!xI1!~Y=f!~Y~!~Y-!x`1s!x`&o!x`1kfgfc!x`&!&R}/fCQ2Sf?!x`Cep+06B!x`&A!x`YI!x`9Ep!#Dd$!x`'e!x`&=p!$rW,!x`'Yp!#Du$!~P4Q!~P;Q!~P'M!y,~!y,/!x]~!x]5t!x]&p!x]1lfhfd!x]&!&Vh/fDQ2Sf@!+4Q2!x]3fp+06C!x]&B!x]Y!&m6s9^Q!&lc,!x8~!x8%!~7=j!~7~!xO3v!xO&r!xO1nfjff!xO&!&Py/fFQ2S!'CN%!xO>gp+06E!xO&D!xOYL!xO9Hp!#Cg$!xO'h!xO&@p!$mw,!xO'\p!#Cx$!~-4T!~-;T!~-'P!xt~3_!}~{!xL1w!xL&s!xL1ofkfg!xL&c!#7V0Q2S!&b|%!xL>hp+06F!xL&E!xLY!&mes9`Q!&m:,!x#|!}m=n!}mw!x>1y!x>&u!x>1qfmfi!x>&!&=s1Q2S!'S>'!x><ip+06H!x>&G!x>Y!--Y8!0~:$!--Y+2!--Y%3Cp!$i?,!x>'_p!#B{$!}d4!--Y:2!--Y&2S!xcz!x;~z!x;&v!x;1rfnfj!x;&!&X1/fJQ2S!'SK'!x;<jp+06I!x;&H!x;Y!-5p8!1'T$!-5p+2!-5p%3Dp!$f{,!x;'`p!#fN$!x;4X!x;;X!x;'T!x;x!}p=r!}pn!xR1|!xR&x!xR1tfpfl!xR&!/gR&!#Az%Q2S!1AG2!xR5kp+06K!xR&J!xRY!&pds9gQ!&p9,!x,n!w]u}!w]&y!w]1ufqfm!w]&!&M=1Q2S!'b`,!w]:lp+06L!w]&K!w]YS!w]9Op!'0e$!w]'o!w]&Gp!$bC,!w]'cp!#dC$!}14[!}1;[!}1'W!x&p!}%=v!}%e!xA0p+01!,=`%f{!xD1wfsfo!xD&kfg!#A$-Q2S!'o%/!xD8mp+06N!xD&M!xDY!&oDs9oQ!&nq,!wwf!wOoA!wO&|!wO1xftfp!wO&l!#5N0Q2S!'`W-!wO9np+06O!wO&N!wOY!&qGs9rQ!&pt,!wOd!|@=z!|@\!wf4!,6s%f~!wf1zfvfr!wf&!&`b/fRQ2Sf!'}U3!wf3op+06Q!wf&P!wfYX!wf9Tp!#?|$!wf'4!wf&Lp!$[P,!wf'hp!#@5$!#5U3`!#5U:`!#5U&\!x3b!wcfD!wc%!#5#$!wf0{fwfs!wf&o!#4y0Q2!'^Q/!'||$!wf3pp+06R!wf&Q!wfY!&tgs9uQ!&t<,!wA\!|F=~!|FS!wX4F!wX,B!wX1}fyfu!wX&!&e21Q2S!'id0!wX7qp+06T!wX&S!wXY[!wX9Wp!#?3$!wX'7!wX&Op!$V|,!wX'kp!#?D$!|@4c!|@;c!|@'_!w}Z!wU]G!wU,C!wU1~fzfv!wU&r!#4q0Q2S!$4A/:f6!wU5rp+06U!wU&T!wUY\!wU9Xp+03T!wU,8!wU&Pp!$Tf,!wU'lp!#^=$!wU4d!wU;d!wU'`!wUX!|L<!w'$!|OJ!wo4I!wo,E!wo0p+01Af|fx!wr&tfp!#>O-Q2S!'gj0f8!wr5sp+06W!wr&V!wrY!&x_s9xQ!&x4-!wMM!vzTJ!vz,F!vz4Bf}fy!vz&!&rS1Q2S!$0s0f!%}'$!'vW,S:tp+06X!vz&W!vzY_!vz9[p+03W!vz,;!vz&Sp!$PC,!vz'op!#\G$!{n4g!{n;g!{n'c!wGP!{f@G!{fA!wa4L!wa,H!wa4Dp+01@f{!wd&wfs!#=a-Q2S!$;_1;!wd&!'t^'S:up+06Z!wd&Y!wdY!&{_s9zQ!&{4,!w?F!vlKM!vl,I!vl4E!#3P%!vl&x!#3P0Q2S!$,S0f<!vl&!'sf'S:vp+06!%}6%6!%}6X3!%}68!0w3$!%}6+3!%}6%!&T/$!$K~&!vl'2p!#Z2$!{R4!%}6:2!%}6&2!%}6H!{J@K!{J8!wS4O!wS,K!wS4Gp+01Cf~!wS&z!'4I$!#<s&Q2S!$7u2!wS&!'qm'S:wp+06]!wS&\!wSY!,Y{8!0{j$!,Y{+3!,Y{%!#=/$!$J>&!wS'4p!#=D$!wS4!,Y{:2!,Y{&2h!wSB!w$BP!w$,L!w$4H!#3H+!w'&{!#3H0Q2S!$&[0f?!w'&!'qE'S:xp+06!%u^%6!%u^X3!%u^8!15V$!%u^+3!%u^%!'7z$!$H1&!w''!sH$!%u^52!%u^:2!%u^&2!%u^@!{P@O!{P/!wE4R!wE,N!wE4Jp!3r+&B!wE&!'/|1Q2S!$4^2!wE&!'oO'S:yp+06`!wE&_!wEY!,S68!0wa$!,S6+3!,S6%!#<c$!$FL&!wE'7p!#<x$!wE4!,S6:2!,S6&2k!wE:!vr9S!vr,O!vr4K!#3@+!vr&~!#3@0Q2S!$#f0fB!vr&!'o#'S:zp+06!%n1%6!%n1X3!%n18!0{Z$!%n1+3!%n1%!1=4$!$D?&!vr'8p!#Wi$!vr33!%n1:3!%n1&2!%n18!{1@S!{1%!w41U!w4,Q!w44Mp!/[2&!%by%p!#HX&!#<$+Q2S!$1J2!w7&!'m4'S:{p+06c!w7&b!w7Y!,LL8!0sB$!,LL+3!,LL%!#<<$!$B]&!w7':p!#<Q$!w74!,LL:3!,LL&2n!w72!vd0V!vd,R!vd4Np!~k+!vd,B!~k1Q2S!#|w0fE!vd&!'lg'S:|p+06!%fb%6cQ!'lc6:Hf1p!&GXg}!uW$!'lx-!&GX$~!wg,1!wg1!%ge8!0x0$!%ge+3!%ge%!197$!$AV&!wg'!#Ik$!wg6!%ge:3!%ge&2!%ge$1IQ!'oP$9cQ9d!ws'O!#@]@W!|$%!x<'X!x<,T!x<4Pp!/]f&H!x<,!#Hu&!#<M+Q2S!$/R2!x?&!'kS'S;0p+06f!x?&eQ!'kO?!}b$!t[3!/en$p!#SC$!t['!#Fd&!}\,Q2S!#y+0fH!t[&!'k<'S;1p+06!%^\%6fQ!'k87:Hf5!yuh;!'M_,5!yu-;3!yu,5!yu1!%X@8!0ri$!%X@+3!%X@%!#:{$G!yz$!yu,!ya$!,Aa537!yu;!5-y$!y~$!yu'e!s+$fQ1!0Wy'S;4!yx>f1!4O:&i3e3ms!&MU$e!vn&4!vni5!vn,4!vn/6!vn,4!vn1!%cP8!0vT$!%cP+3!%cP%!17I$!v1$!%cP+!+Kq$!%cP53!%cP:3!%cP&32!vn+j!s+$kQ9l!}e-1IQ;2Q;!#\Y<!{},W!{}4!/fL$p!403$!{}'!#K6&!#>n+Q2S!$/Y2!{}&!'h{'S;7p+06i!{}&hQ!'hw17f0Q:Hf7!x3i8!x3,8!x3/9!x3,8!x304!%Rt8!0om$!%Rt+3!%Rt%!#;s$!'}7&!x3'B!xM$!x36:!x3;:!x3'6!x3'!'ks,8!#:$$9mQ9n!#;s/!'i9-!uN%:!uN,9!uN1!,9H8!0rB$!,9H+3!,9H%!#9Z$!$8J&!uN'Cp!#9o$!uN4!,9H:3!,9H&37!uN69!uN&qQ1q!#9JA!zZ,[!zZ4W!z_,!zZ,K!z_7Q2S!#vT0fN!z]&!'go'S;;p+06!%RP%6lQ!'gk17f!'Wb&;!w>/<!w>,<!w>1!,0I842p!#37$!w>'!,0I%!#33$!$1y&!w>'!vi$!,0I53!,0I:3!,0I&3:!w>6<!w>%!'j&,<O3Q9t!yp,!u@%=!u@1!%G/84!t5$!%G/+3!%G/%!#9=$!$/\&!u@'Gp!#9R$!u@4!%G/:3!%G/&3;!u@6=!u@4=O3Q9w!ybJ_!yb4[!yg,!yb,O!yg:Q2S!#}=2!ye&!'f='S;=p+07!%D\%70Q!'f917!0pR&f?!w31!,%{8!0}{$!,%{+3!,%{%!1>E$!$-K&!w3'!s'$!,%{53!,%{:3!,%{&3=!w36@!w34!s8$TQ1>f@O2S;>!#4G'!s[,A!s[4A!s[+AO2S;?!wpHc!wp4_!wu,!wp,S!wu=Q2S!#tA2!ws&!'cB'S;@p+075!ws&4Q!'c>1!~Z$!uQ,C!uQ4D!uQ+DO2S;AO!'y{2E!sG+EO2S;B!upFg!up4c!uu,!up,W!uu@Q2S!#aC0fZ!us&!#=<%OOS;Cp+07!%+,%78Q2WfF!us3!u@,G!u@+HO2S;Dg03ODfIf5f1f0fAp+06<!sv$!ss$p+077p+076O:g03Q6S;E!ua$fIp,2g0O3S;FQ!13z-1}!-hw$RbS;Gg03SBS;HQ1Kf0O2O1!'Dr&3S;Ig03SbS;J!ti'p,2Bff0O4O2S;KpB012M!5>J%K!5>J0S;L!tb$Q4BQ;K!tD+Q;GQ!t:%1!t:2MQ!t531O4!t&&O!t&3N!#Lo$!sv/3!sv2O!sv44O4g03U7S;P!v&,;I!sN%fS!uR-!uO%S;Qf5Q!0FH'!t8+5O2S;RO1S;S!t>-T!sn&R!sn%5O4S;Uf1g03UQS;V!zD$!{C&!sI'f0f>f:!t0$]!/GV$!-}?$;SO2p,2loO!0Fr$Z!-}`%S;WO2Q2JQ7HQ1P!&{W&1P!se1f0!sd,;!2R0&og03W0Q;RO1!'%k$!t3$!/Dvi!'@64!'9k/rf2!'8;,1Q7|!'80D!'-P:3!'5eG4!0<-1O7S;X!'/n';X!'/$T!ud1]Q85Q1^!5[C$O2!s7$6Q1^f4!{=$2!'+&@f!/+f,!'oM&!{D$HBfsO5!tW$!'A{_i3f4cstrpB213fQ;Sf1O6Q8b!{f$WU!zF%!y~%3eO:O4O4i3g3Hb!'^L$gi3h3Hbl!s3$h!']8100!'fM6M!sL7!'_M$!}y&J!}y1f1Q!#4T&K!#4T%!5WO'!'w,'fLQ2Y!#7I$tp!{9%7!sL$!'xR$!'wU-!'r&&Lp,2spQ2F!5Mh$:H!s8&!#L[aQ1!5Q`~!5Q`'!ul&p,!5,#$!#7S$!4nv$!+L>$FQ1G!#Dx$S;Y!#IMKn!#;,3!-dQ$p!'S_$!#;,&!'S]$p!0?U&!#m>$p!#m12S!#m-2!#;3%!#aD%OOp+07!$z=%7?Q2WfM!#;00!xS3N!xSTOp!xS3!s8%!xS~!xStO!xS,!x8+!ulAP!ul4P!ul~!ulyP!ul3!z|E22!z|4n!{%,!z|,b!{%FQ2Sp!#iD4!{#&!#iG%!{#%D!{#&CQ2WfQ!{#3!wk=R!wk4S!wk~!wkyS!wk4!u@%T!u@~!u@yT!u@1!z'F6!z'322!z0,!z',f!z0F!z'&F!z04!z-&!$9j%!z-%!$mv%7GQ2WfU!#`A4V!wB~!wByW!wB2!tJ~!tJ4X!tJ/!xdF:!xd46!xi,!xd,j!xiF!xd&J!xi7!xg&!$?U%!xg%!$d?%7KQ2WfY!#Oz2!vO~!vO0Z!vO/f1!tG~!tG2\!#@z/!5H;~ksf]!t;'@!5Af1!y,:?!y,4;p!0Sa+!y,+op!4bq&!0#4$p!#Y80p!#^/$!#Y5=fr!y0&!#VA%!y0%!$[r%7PQ2Wf^!y02!vH~cksf_!vH,1IQ2oQ!5FP~ksf`p!5FM+!wbIC!wb4?!wg,!wb+23!wgF!wb&!wg>!we&!#[&%!we%!$Rh%7TQ2Wfb!we/!#Od$f0!vV~!vV'c!vV21!2[t?!s/~!s/'!2%z;!1ii2fw!yy$!4?W/fwQ4JQ4!2:0&O!s+$!1U=Qfw!v,$f@!4>:'!1U:f!th$!t#%:!3,Q~!43E]!s-&`!|JFG!|J4C!|O,!|J,7!|OF!|J&!#dP@!|M&!#dS%!|M%Y!|M&XQ2Wff!#54/1!zIi1!{#~Q1>fy!{#6y!{#fy!{#xy!{#~!{#kQ!xc~!xcjz!xc%Y!xc/z!xc0Z!xcXz!xcxz!xc~!xci!#4\E!$SR3!&fX%p!'L7$!#4\&;!#4aE!#4\%[!#4aB!#4_%!$$h%!#4_$!$T#%7\Q2Wfj!#Hw2!zq~!zqc|!zq%[!zq/|!zq0!21=Wf|!zqx|!zq~!zqc!xR~!xRb}!xR%!20K-f}!xR0!4@$Wf}!wQ%A!xRq}!xR~!xRa!#4=E!$TT3!-IR%p!/&a$!#4=&?!#4BE!#4=%_!#4BE!#4@%!#P=%!#4@$!$U%%7`Q2Wfn!#4@~!#4@>!zcLp!5jC$1AQ!4@%'!s=+!zi0!4?XX!5kI%!4?X,!zli!tn'!zo~!zoX!xM~!xM\!+rq$!4?q'!s=+!xM0b!xM[!#RG$!$O'$!xMpA!xM~!xMY!#46ES!#463O!#4;+!#46+C!#4;E!#46%!#]O7p!#4;1,3!+#3$!#Xi&!#49$!':P%7dQ2Wfr!#49~!#495!zaPC!za%c!za2C!za0d!za[C!y]%F!4?%%!zamC!za~!zaS!x<~!x<S!+z0$!4?B'!s=+!x<0f!x<[!+d1%G!4>q%!x<mD!x<~!x<Q!#3oE!$Vo3!&V`%p!'6/$!#3o&G!#3tE!#3o%!#jE<p!#3t+!#3o'!#\6+!#3r$!$WD%7hQ2Wfv!#3r~!#3r+!zSPF!zS%g!zS2F!zS0h!zS[F!yO%I!4>U%!zSmF!zS~!zSK!x'~!x'JG!x'%i!x'2G!x'0j!x'[G!w#%J!4>E%!x'mG!x'~!x'I!#3PE!$[e3!-==%p!-p<$!#3P&K!#3UE!#3P%!#vtAp+01O!#3P+!#[&/!#3S$!$\:%7lQ2Wfz!#3S~!zEQI!zE%k!zE2I!zE0l!zE[!$O?$f!4>+&!zEmI!zE~!zEC!wr~!wrAJ!wr%m!wr2J!wr$!4>/&o!wr[!vn&M!4=N%!wrmJ!wr~!wrA!#31E!$a43!&Oy%p!''T$!#31&O!#36E!#31%!$'+F!#31+!#Yv2OOp+08!$aa%80Q2Wf~!#34v!z7P!$I_$!4=a0+01L!z7$!4=K&r!z7[L!y3%!4<j&!z7mL!z7~!z7;!wa~!wa8M!wa%s!wa2M!wa$!4<m&u!wa[M!v]%P!4<4%!wamM!wa~!wa9!~jF!$h-3!&J%%!~o$!~j,S!~oF!~j%!$24G!~j,!#XR2!~j%!$hX%84Q2Wp+01C!~mn!z%P!$Op$!4<J0+01O!z%$!4<4&x!z%[O!x}%R!4;S%!z%mO!z%~!z%3!wP~!wP/!$QT$!4;l0+01P!wP$!4;V&{!wP[P!vL%!4:uq!tn&!t&%!4:u~!4:u2!~K:!$pa3!-4%%!~P$!~K,W!~PF!~K&!$45F!~K,!#W-2!~K%!$q0%88!~K&G!~Ke!ypPR!yp%|!yp2R!yp$!49q&~!yp[R!xl%!498q!tn&!t&%!498~!498{!#DA$1AQ!48M0+01SQ4JQ!487&!47VY!t+%2!47Vt!tn&!t&%!47V~!47V&!~%:k!~%4g!~-,!~%,[!~-F!~%&!$1ZF!~%,!#U_2!~%%!&n{%8<!~%&K!~%\!y_PU!y_%3!y_2U!y_$!46R%!45qY!6Dy%!45qt!tn&!t&%!45q~!45qj!6K1$1AQ!45-0+01V!w-$!44p%!447Y!6L7%!447t!tn&!t&%!447~!}_:o!}_4k!}d,!}_,_!}dF!}_&!$-|F!}_,!#T52!}_%A!}_&@!}_&O!}_S!yNP!$a%$!43I0+01X!yN$!433%!42RY!t+%2!42Rt!tn&!t&%!42R~!42RY!6O`$1AQ!41g0+01Y!vu$!41Q%!40pY!6Pf%!40pt!tn&!t&%!40pv!}=933!}=4o!}B,!}=,c!}BF!}=&!$+'F!}=,!#R`2!}=%!&gN%8D!}=&S!}=J!y=P[!y=%?!y=2[!y=$!4/l%!4/3Y!t+%2!4/3t!tn&!t&%!4/3~!4/3H+01!$j'$!4-H0+01\!vd$!4-2%!4,QY!t+%2!4,Qt!tn&!t&%!4,Qn!|s:7!|s3!&<]%!|x$!|s,g!|xF!|s&G!|xG!|s+!#Q02!|s%!&aH%8H!|s&W!|sA!y+P^!y+%E!y+2^!y+$!4+M%!4'lY!6a=%!4'lt!tn&!t&%!4'l~!4'l7!#Je$1AQ!4'%0+01_!vS$!$`A%!4&2Y!t+%2!4&2t!tn&!t&%!4&2f!|Q:;!|Q47!|V,!|Q,k!|VF!|Q&!#~0F!|Q,!#OX2!|Q%M!|Q&L!|Q&[!|Q8!xsPa!xs%K!xs2a!xs$!#|s%!4$MY!6do%!4$Mt!tn&!t&%!4$M~!v'&b!vB%N!vB2b!vB$!4#L%!3~kY!6kA%!3~kt!tn&!t&%!3~k^!|/:!$~63!%ee$!|4%!|/,o!|4FQ!#o=G!|4%!|/+!#N$2!|/%!$~N%8P!|/&_!|/2!xbMd!xb%Q!xb2d!xb$!3}g%!3}-Y!t+%2!3}-t!tn&!t&%!3}-q!6m:$1AQ!3|&0+01e!v1$!3{l%!3{3Y!6n@%!3{3t!tn&!t&%!3{3V!{e:!%&93!&54%!#B]$!{e'!#BV-!{j<!{e&!{jH!{e'!#LP3!{e%!%&N%8T!{e&c!{eH!x:-g!xQ%W!xQ2g!xQ$!3yn%!3y5Y!t+%2!3y5t!tn&!t&%!3y5`+01h!ux%Z!ux2h!ux$!$m6%!3w:Y!t+%2!3w:t!tn&!t&%!3w:N!{C:!%%23!&0c%!#AO$!{C+7!{HF!{C&W!{HG!{C+!#Jx2!{C%!%%D%8X!{C&g!{C?!x%-j!x@%]!x@2j!x@$!3uu%!3u<Y!6|S%!3u<t!tn&!t&%!3u<O!#NH$1AQ!3t80+01k!ug$!$bV%5!$b@[k!tc%!3sAq!tn&!t&%!3sAF!zy:!${O3!&1g%!z~$!zy,;!z~F!zy&!#qqF!zy,!#IH2!zy%!${^%8\!zy&k!zy6!wp-m!x/%!$_f2m!x/$!3q|%!3qCY!6~U%!3qCt!tn&!t&%!3qC>!7'5$1AQ!3p?0+01n!uV$!$Ui%5!$US[n!tR%!3oHq!tn&!t&%!3oH>!zW:!$ui3!&,s%!z\$!zW,?!z\F!zW&!#niF!zW,!#Gp2!zW%!$uu%8`!zW&o!zW3!wb&!6WG$Q!3nA0+021!wy$!3n'%!3mJY!7'F%!3mJt!tn&!t&%!3mJ2!u=02Q4JQ4KfeQ3Yf]fafEfYf9f5O8!uf&!3pU@ufqfy!&iZ'!&H='O!#fKZ22!s~,e!v-p2!v-+]fY!v--!{#F!$pZ3!&/B%!{+$!{#,C!{+F!{#&!#lSF!{#,!#G22!{#%!$pc%8d!{#%23!{#;4!xQ&gQ3Yf_fcfGf[f;f7!xQJxftf|!&fY'!&Fr'!xQ]5!s~,h!xQp5!xQ+`f\!xQ/!u[Eyfuf}!%n3'!&PG'!u[]6!s~,i!u[p6!u[+af]!u[+!{+F!$ko3!&rV$!{1%!{+,G!{1F!{+&!#jdF!{+,!#Fs2!{+%!$ku%8h!{+&7!{+3!w~A{fwp+01@!&e_'!&P1'!x%]!2lS%|fxfl!x%p9!x%+df`!x%,!tuZ:!sq%}fyfm!tup:!tu+efa!tu&!yvF!$f=3!'/,%!y{$!yv,K!y{F!yv&!#h1F!yv,!#Ep2!yv%!$f@%8l!yv&;!yv3!w@V<!v<$!z6%{fo!wCp=!wC+hfd!wC'!t,m>!t,+ife!t,$!xHF!$_T3!'#0%!xM$!xH,O!xMF!xH&!#dJF!xH,!#Ca2!xH$9!$_T%90!xH&?!xH3!vPi!%7C+kfg!vP%1IQ4SQ4!#z-F!$WC3!&`8$!v^%!vY,S!v^F!vY%!#_>G!vY,!#?;2!vY%!$WC%9!$WC%2!$WC2!uT$f=!#6{Ap!%nG/Np!%nL,!'-q'!#7+$!4,P%!sq%3ptrQ!&<_%J!s5%O1g03Y4S;Z!sE&3iO2Q1!7vg%f0O2S;[O3S;\!&;3$p!$]{$!tY$f0O1O3S;]O2i3i1ppB013iO!&5;%!tL$m!tLCQ!tG,nO2Q!t:%^!t:,I!t:0!#TB$!t243bQ5u!s8%S;_!sc,QQ!3Be$IQ2{!->E+!sa-b!t^'!sU$DQ3!&G_&}Q1PfkQ3?!s6/gQ3CO!-=Y&cQ3EO3S;`!#@w$!s{-c!sX,_Q3KO3Q;`!sG/!sA%~Q3M!t'%3`Q5qO1S;ag03ZKS;bp-0g03[e!xk,!43/$;c!sc&|!uO&Mf0O2O3Q2Ji3j3offi3k5bytesn!8Z7-3j2013k13j!tT+g03]!7ye;;d!tv,w!t9&HQ3]!t:$!s=%[Q3_!wV%!sw%}Q1!7uH$3^VO3S;e!z;&!uC$Q;cQ1]!sz,}!sz&N!u5&!-VI$1^f0Q3jO2O2S;fO2!sV0M!wO/0!2#e$;gQ5qO2S;h!#Bf$J!ukA!&c1$1}Q;bQ;cg03`!sn$1O3!sm$!yV'!ys+!#Ns&!#KsKh!#3x3!&vD$p!5#<$!#3x&!'@b$p!'@T&!'gD$p!/q?'p!6;`$Sp!0GY'p!'Nk'p!'gW'p!/qR'!#3x+!+NP$p!+ns'!#3x$!+Io%99!#3x%H!#3x1!#3$7!~M/O!~M2j!}<:!sl6!~#-L!~#G!}s/T!y;&L!}sIG!}s2n!}s2j!}s/f!}s&k!}s?b!}s&k!}s4p+01B!}v+;a!{L-!sE'@!u4&P!}X+!}HCQ!}+/z!se&K!}+1^!}+1!|t@p!'\@$!sm$Q!tT%S;lQ!|h0!sJ&MO3Q!|SJ!|,<!xr>;]!x]FU!#5%&!x]IH!x]2o!x]2k!x]/g!x]&m!x]?c!x]&m!x]8C!x]8;l!xGS{!{<+!xG0_!xGRB!sm&R!yu&!xD4B!xDf!#5IEl!#5I3h!#5N+!#5I+\!#5NE!#5I%<!#5NF!#5I'\!#5N1!#5I$>!#5I%=!#5I%L!#5I2!zg;j!zgFX!~8'!zgIK!zg2r!zg2n!zg/j!zg&n!zg?f!zg&n!zg8F!#4F@D!u4&T!#4FX~!se&O!z}1b!z}RE!sm&U!#4F&o!{$5E!{$g!x,5Y!#5i&!x,IL!x,2s!x,2o!x,/k!x,&p!x,?g!x,&p!x,8G!#3n8o!woRp!#9y-!wr1c!wrRF!sm&V!#3q:F!wod!#3oD40!#3o3l!#3t+!#3o+`!#3tE!#3o%@!#3tF!#3o'`!#3t1!#3o$!+Ga%9A!#3o%P!#3o4!z:/[!vi&S!z:IO!z:2v!z:2r!z:/n!z:&q!z:?j!z:&q!z:8J!#3A@H!u4&X!#3AWp!%&h$!uv&!zP0f!zPRI!sm&Y!#3D&r!zS5I!zSe!wW5P!wW2w!wW2s!wW/o!wW&s!wW?k!wW&s!wW8K!~k9r!wAV!#8F'!wA1g!wARJ!sm&Z!~k;J!w>b!~iF4!~i3!4uN$!~n%!~i,d!~nF!~i&D!~nG!~i+d!~n2!~i%!+Bv%9E!~i&T!~i3!ya1R!ya2y!ya2u!ya/q!ya$!y^?n!y^%!s3%r!sU&!yh6N!~AAL!xM&\!~A\G!sh&W!y~1j!y~RM!sm&]!~A't!z%5M!z%c!vb2o!vb/s!vb=O!}L9t!vLV!#6Q'!vL1k!vLRN!sm&^!}L;N!vI`!}JF8!}J44!}O,!}J,h!}OF!}J&H!}OG!}J+!#Xc2!}J%J!}J&I!}J&X!}J3!xl-q!xl/u!xl=R!|PAP!wQ&`!|P\K!sh&[!y&1n!y&R!#d&&a!|P'u!y,5Q!y,a!sq/S!{{9u!uwV!#43'!uw1o!uwRR!sm&b!{{;R!ut^!{yF<!{y48!{~,!{y,l!{~F!{y&L!{~G!{y+!#S;2!{y%!+<?%9M!{y&\!$_s2!v<'U!{NA!#`+&d!{N\O!sh&_!xU1r!xUR!#[~&e!xU;U!xU_7HQ1PQ3MQ!3]e'!#V~$1!48Q+1!'^@8!8DR$`!/H=%Dp!8J$&@f{!'8:$fwf0!5%~DoO5fkOHO4!#rpEep!8L&&ip+01]f1p!49t&Qp!'Ro1OA!{%FB!{%4>p+04:p+046!{%+!'AL%p!'MK'p!'M=&!'r$$p+03V!{%&Rp!'A_'p!'M^'p!0rK'p!7]C$!{%&!0$@%p!+Lp'!{%%!+1o%9S!{%&!&YY/i3l3Hf1pB113li3m3Hh!s3%mi3n3sk!'Q'$n!x;,_!x;1!'gI8!&DT&!x;%Cp+01[f~fz!x8&vQ3M!x9EnO5fj!x9J!yS%p!3PP&\Q3Mp!48^'p!'Y`1OAg03aJ!8k%&g03ajS;v!{i%!s<&3S;wQ3`Q;wO1S;xO2Q;vQ;wQ;x!xv23Q!/__'7RO2S;yg03bJS;zQ3SO1S;{g03bh!/VvS;|!/`OG7RQ1k!44m$!s`$Q2MO4S;}O7S;~!8fQ0!zn5!$]v3!4v[$;p+04!$]v+!'Fz%p!'Y''p!'lr'p!#~_,!zn$!#~\F!zn,!#~_2!zn%!$]v%9!$]v%2!$]v2;w!#3m&TQ1PQ;gpB012o!s;&2MQ1P!x9'!8kI%!#uW$2S<0Q!8pZ:!xb$!so&!4Xe$2MO2Q3!3i_$3Pp+07A!/x7%PQ3!sE$3!tA0!y,4;yQ;zQ<0O1Q;|Q!wTE!+0/3!4~j$!#3I$!wT,6!#3IE!wT&!04M$p!#3I@!wT+!+39$!#3I+!wT%!+0n%9W!wT&!&\P,S<1!/dZ%oQ7eQ7RQ;}!uM5!+6R3!4}b$=p!5$8$!uM'!'Ij$p!'I\&ip!5yt&!'x;$p+03Y!uM&!+CL$p!0H9'p!+|,'p!'xN'!uM,5p!+Cb'p+!7rq&9!+79%9V!uM&e!uM/2f5!#5G+e!#5G0!2+f8!3lT'=p!'oa&ap!#99'!#5M%|!#5MGtO5S<3fpOHO4!3r}%!#<>1g!t`1!'cg8!&:0&!t`%Kp!#7;&Gp!#qT$!t`$~!#<AFvO5S<4frOH!3r`'0!3Cd$6!tb,f!tb1!'a[8!2ro'!tb$Jp!&xN&!'5$%!tb%}Q2!vDFuO5S<5fq!4OH$3dAQ1>Q!/d+0eYS<6!/?X/1nQ!/?X1!4QN'!1|&8!8X3$h!u#&Lp!#9`&!+%X$!'Q:'1@!u&HwO5fs!vd+!/?Ax9Y!}k$!#6M$J!/gx=Q;}O2S<!sp$!/iC0S<8!}t,!$gL3!5,l$!#8v$!}t,7p!#8vD!}t&!$<:$p!#8v@!}t+!$H^2!}t%!$gL%9!$gL%2!$gL,g03g?p!/fU<!{~7!{t'Q3PQ4FQ<4fr!yN0!|v,p!|P-Vp!54k%!/ey6!vE/!xC-!vIJ!xkZ!$T76!w6I!yO1p!$lH+8IQ8M!4#n$NO|!/IH2!|nM!-CD8!4[+$i!wS&Mp!#Hc&!'~z%!|n+A!|nHxO5ft!|n~!|n$Z!vJ'2h!/I1~!/I1~!/I1^:Fp+0:4!/Gu%<6O2S<9p+0:!,qNP!y-+!,558!-Wa'!y-$fp!-Wc%!'2L%!y-,Z!y-Gp+01RO5p+01NO!%:f%1iQ1np+03Bf!5Ol&l!#:h$!s8&!/Ft$!s$'!yg%!s-%!,&zd!s-&!-Byc!s-&!/>IE!s-$d!45T%<8f2O3f!-#u~!-#uV!s/k!zs1!/Et+:6Q!zh%5!zhY!,7N8!2;G'!zh$hp!-}w%!#Wt'!zh'\!zhKTO5S<:p+01P!zk4D!zk4D!zk-S<;!zn~!zn~!zn5!yf~!yfT!s/k!zV1M!zV$Lp+0:7!zV&6!zVY!,9X8!-XI'!zV$ip!-XK%!#^2%!zV,]!zVKU!#6@$Q!zS4E!zS4E!#6@~!#6@~!#6@;!#68+6!#68~!#68~!#68<!zW1O!zW$Mp+0:9!zW&8!zWY!4CLBp!#H[%2Cp!%C#'!zW,_!zWKWO5S<<p+01S!zZ4G!zZ4G!#6//=!z]~!z]~!z],!y^~!y^T!s/b!zE1P!zE$Np+0::!zE&9!zEY!4LmBp!4CB'p!4Lg6!zEKX!#5v$T!zB4H!zB4H!#5v~!#5v~!#5v3!#5n+:!#5n~!#5n~!#5n3!zF1R!zF$Op+0:<!zF&;!zFY!3R_Bp!']t%!3RY9!zFKZO5S<>p+01V!zI4J!zI4J!#5e/?!zL~!zL~!#5]~!#5]~!#5]-!z41S!z4$Pp+0:=!z4&<!z4Y!,BF8!%k~&!z4%op!$sv%!#^Z'!z4'c!z4K[!#5T$W!z14K!z14K!#5T~!#5T~!#5T'!#5L+>!#5L~!#5L~!#5L&!z51U!z5$Qp+0:?!z5&>!z5Y!,D78!2?g'=p!3Y5&!y}$!#a<&!z5'e!z5K]O5S<@p+01Y!z84M!z84M!#5C/A!z;~!z;x!yN~!yNT!s/P!y{1V!y{$Rp+0:@!y{&?!y{Y!,Fc82Rp!-ZY$!y{$2p!-Z[%!'s@&!y{+f!y{K^!#52$Z!yx4N!yx4N!#52~!#52~c!#5&+B!#5&~!#5&}!y|1X!y|$Sp+0:B!y|&A!y|Y!,Hy8!$iv%!y|&4p!#Jp&!yH$!,Hs+1h!y|K`O5S<Bp+01\!z#4P!z#4P!#4y/C!z&~!z&p!yF~!yFT!s/G!yj1Y!yj$Tp+0:C!yj&B!yjY!,J}8!-[A'!yj$5p!-[C&1p!$,N$!yj'i!yjKa!#4h$]!yg4Q!yg4Q!#4h~!#4hw!#4`+F!#4`~!#4`t!yk1[!yk$Up+0:E!yk&D!ykY!,M88!%>a%!yk&7p!#Is&!%bX$!yk,k!ykKcO5S<Dp+01_!yn4S!yn4S!#4W/E!yq~!yqh!y>~!y>T!s/>!yY1\!yY$Vp+0:F!yY&E!yYY!,O<8!-\%'!yY$8p!%4_&4p!$5O$!yY'l!yYKd!#4F$`!yV4T!yV4T!#4F~!#4Fo!#4>+J!#4>~!#4>k!yZ1^!yZ$Wp+0:H!yZ&G!yZY!,P|8!2D/'!yZ$:p!#Hv&!5c#&!yZ'n!yZKfO5S<Fp+01b!y]4V!y]4V!#45/G!y`~!y``!y6~!y6T!s/5!yH1_!yH$Xp+0:I!yH&H!yHY!,SJ8!&-w&!yH%!s8$Sp!'3R+!yH+o!yHKg!#3|$c!yE4W!yE4W!#3|~!#3|g!#3t+N!#3t~!#3tb!yI1a!yI$Yp+0:K!yI&J!yIY!46}Bp!0?7&!46w8!yIKiO5S<Hp+01e!yL4Y!yL4Y!#3k/I!yO~!yOX!y-~!y-T!y7:b!y7$Zp+0:L!y7&K!y7Y!0UbBp!/o6&!0U\8!y7Kj!#3Z$f!y44Z!y44Z!#3Z~!#3Z_!#3R+R!#3R~!#3RY!y81d!y8$[p+0:N!y8&M!y8Y!444Bp!0;r&Xp!44-6!y8KlO5S<Jp+01h!y;4\!y;4\!#3I/K!y>~!y>P!x~~!x~be!x~$\p+0:O!x~&N!x~Y!0QjBp!/ln&!0Qd8!x~Km!#38$i!x{4]!x{4]!#38~!#38W!#30+V!#30~!#30P!y#1g!y#$]p+0:Q!y#&P!y#Y!40|Bp!%v>&[p!';0+!y#+7!y#KoO5S<Lp+01k!y&4_!y&4_!#3#/M!y,~!y,H!xm~!xmYh!xm$^p+0:R!xm&Q!xmY!0MrBp!/jN&!0Ml8!xmJ20!~n%l!xj4`!xj4`!~n~!~nQ!~f,Z!~f~!~fI!xn1j!xn$_p+0:T!xn&S!xnY!4,lBp!$\U&!4,f8!xnK2O5S<Np+01n!xq4b!xq4b!~]0O!xt~!xt@!x\~!x\Pk!x\$`p+0:U!x\&T!x\Y!0IzBp!&&1&_p!&/]'!x\,;!x\K3!~L%o!xY4c!xY4c!~L~!~LI!~D,^!~D~!~D@!x]1m!x]$ap+0:W!x]&V!x]Y!4&\Bp!$XP&!4&V8!x]K5O5S<Pp+021!x`4e!x`4e!~;0Q!xc~!xc8!xK~!xKGn!xK$bp+0:X!xK&W!xKY!0F&Bp!/ef&!0E|8!xKK6!~&$22!xH4f!xH4f!~&~!~&A!}z,b!}z~!}z7!xL1p!xL$cp+0:Z!xL&Y!xLX!4#LCp!$0Y&dp!4#F6!xLK8O5S<Rp+024!xO4h!xO4h!}q0S!xR~!xR0!x:~!x:>q!x:$dp+0:[!x:&Z!x:Y!0B2Bp!$/%&!0B+8!x:K9!}`%5!x74i!x74i!}`~!}`9!}X,f!}X~!}X-!x;1s!x;$ep+0:]!x;&\!x;Y!3|<Bp!$,Q&gp!$fE,!x;'C!x;K;O5S<Tp+027!x>4k!x>4k!}O0U!xA~!xA$!x%~!x%5t!x%$fp+0:^!x%&]!x%Y!0>:Bp!$'y&hp!0>46!x%K<!}>%8!w~4l!w~4l!}>~!}>1!}6,j!}6~!x&3v!x&$gp+0:`!x&&_!x&Y!3y+Bp!$&I&jp!3x~6!x&K>O5S<!#p;$!x,4n!x,4n!},0W!x0{!wp~!wp+w!wp$hp+0:a!wp&`!wpY!0:BBp!$$q&kp!$_I,!wp'G!wpK?!|t%;!wm4o!wm4o!|t~!|t%!|l,n!|lw!wq1y!wq$ip+0:c!wq&b!wqY!3utBp!$#A&!3un8!wqKAO5S<Xp+02=!wt341!wt3!s8&!|c'Y!wws!w_~z!w_$jp+0:d!w_&c!w_Y!06JBp!#}i&np!06D6!w_KB!|R%>!w\42!w\42!|R|!|J,r!|Jn!w`1|!w`$kp+0:f!w`&e!w`Y!3rdBp!3D<&!w#$!$XM&!w`'L!w`KDO5S<Zp+02@!wc44!wc44!|A0[!wfk!wNu}!wN$lp+0:g!wN&f!wNY!02RBp!/Yv&1p!02L6!wNKE!|0%A!wK45!wK45!|0t!|$,v!|$e!wO0p!/57&:mp+0:i!wR&h!wRY!3oWBp!#y4%!#>B$!$Sp&!wR'O!wRKGO5S<\p+02C!wU47!wU47!{z0]!wXc!w@oA!w@$np+0:j!w@&i!w@Y!0-`Bp!/W\&!0-Z8!w@KH!{l%D!w=48!w=48!{ll!{d,z!{d\!wA4C!wA$op+0:l!wA&k!wAY!3lMBp!3@N&!3lG8!wAKJO5S<^p+02F!wD4:!wD4:!{[0_!wG[!w/fD!w/$pp+0:m!w/&l!w/Y!0&nBp!#t]%!0&h9!w/KK!{J%G!w+4;!w+4;!{Jd!{B,~!{BS!w04F!w0$qp+0:o!w0&n!w0Y!3iCBp!3;P&9p!3i=6!w0KMO5S<`p+02I!w34=!w34=!{90a!w6S!vv]G!vv$rp+0;0!vv&o!vvY!/~|Bp!/R[&!/~v8!vvKN!{$%J!vs4>!vs4>!{$\!zx+p+01C!z{J!vz4I!vz$sp+0;2!vz%;1!vzY!3f<Bp!#p1%!3f69!vzKPO5S<bp+02L!v}4@!v}4@!zr0c!w$K!veT!%gR$tp+0;3!ve&2!veY!/{5Bp!/PA&!~c+!/{//!veKQ!za%M!vb4A!vb4A!zaT!zY0G!zYA!vi4!%cH$up+0;5!vi&4!viY!3c5Bp!#m2%!3c/9!viKSO5S<dp+02O!vl4C!vl4C!vlN!vQK!%_C$vp+0;!%fs%;!%fsX!/wCCp!/NF&!/w=8!vQKT!z<%!%fp34!%fp34D!vNL!z40K!z48!vX4!%[D$wp+0;8!vX&7!vXY!3_LBp!3@`&!3_F8!vXKVO5S<ep+02R!v[4F!v[4F!v[F!v@B!%W?$xp+0;!%^^%;!%^^X!/sQCp!%}X&Cp!$:h,!v@'!%^^J2WO5S<!v~$!%^^34!%^^34G!v@D!ym0O!ym/!vJ4!%SC$yp+0;;!vJ&:!vJY!3XyBp!3A[&!3Xs8!vJKY!}>%U!vG4I!vG4I!vG>!v+9!%O;$zp+0;!%VI%;!%VIX!/o:Cp!/I#&Fp!/o46!v+KZO5S<!z6$!%VI34!%VI34J!v/<!yH0S!yH%!v91!%K?${p+0;>!v9&=!v9YT!v99Pp!#7s$=p!#d/%3Hp!$3{,!v9'd!v9K\!y?%X!v64L!v64L!v66!us0!%G7$|p+0;!%N4%;>Q!/&C7}!s+$!/%@3!us+!/kEBp!/FM&!uc$!/k?3!usK]!us%!%N134M!3?c$!us-!s8%!/%G/!x{/W!x{%!v$'XQ2QQ;0p+0;A!v$&@Q!/$+<;1p+0;!%Ce%;AQ!-~y7!-~0$!-}v4!vS+!/`yBp!#s~&Mp!/`s6!vSKaO5S<h!v]%!vV3Qf5!vV2!s8&!$/V'S<i!vY-f!=1%'i3o3ms!#7@$o!u_$5!s+$!-|m3!ue+!/hHBp!&]q&!/hB8!ueK`!y:%!%FJ34Pf4!ub2!s8%!-|t5<i!uh+!x]$7p+0;D!x]&CQ!-{Y13f0Q!-zh$!-zV4!ut+!/]MBp!#p@&Pp!/]G6!utK!%57$2!%5734T!-zE&!ut+!s8%!-zQ0!-z?4!u7+!3VLBp!#n%&!3VF8!u7Ke!u7%a!u74U!-z-&!u7+!s8&q!~=2!wx$;p+0;!%3V%;GQ!-xt1!wx$<!ua,<!ua1!2Wp8!&f'%!ua&<p!zz'!#u>&!ua&30!uaKh!ua%d!ua4X!-xQ0!s8+!-xQ:!u/+!/VtBp!&Pt&!/Vn8!u/Ki!u/%!%$h34Y!-x@0!s8+!-x@%!wh0=p+0;!$}B%;KQ!-vw13!-vw1!uY+!2Ke8!&Hw&!uT%?p!&Dl&!sB$!2K_+33!uYKk!uY%g!uY4\!-vf0!s8+!-v\/!sQ%]!-v\0!s8+;?!v&3@p+0;P!v&&OQ!-u-13f0!s{,_!-u-0+04`fDO3Q!-t|0+04afEO3Q;B!t81Cp+0;!$cf%;SQ!-sK1!t8$!sg'cfGO3Q;Dg03hfS<jp,2sEp+04e!-rt%p+04K!-sX&O9Q;FQ!3:F$!&NE,1!+y83!-&k0!&NE%!-&nDQ2S!/X@2!&FY$!/+X&OOp+0;!$UW%;WQ2WfJ!uQ,S<kg03jW!u/%,2sEfJp+0!,PLH+!-H?7!/#B2fN!tO$!tL$!&K>$!&ml'3Q1PQ1^Q33f!=NY&oQ6yg03lJ!zA8O4S<lg03mh!zP+2O2O6Q!+5h-!-s~&p!8Ga%!-t%0Q;L!wg$!sS6i!sS-!sB$M!sB,j!sB%1O4Q;Nf0Q!-u['+04m!-u['Q!-uV$!-u4&;TQ;Uf1Q!-tR$!zg%n!-tR28b!-m>$pB013g!s+$!-m0cp+06!w8$PO!9[Q2!&Uw+Q<kO7eO4i3p5Hinv2pB213pi3q3MI!#@P$qi3r3WM!s3%r!3MTDs3MU!sS%s!sSC!sL$!3N{'1!sy<t4STK!sz%t!3P@6!sT1u3FR!sS%u!sSCp!';G%!3XjNA!3QjBi3v2v!2j@$v!sREw2v!2j]$w!sREx2v!y9%x!sREy2v!2k?$y!sREz3u!2lA%z!sSE{3u!2l_%{!sSE|3u!2l}%|!sSE}3u!2mC%}!sSE~3u!2ma%~!sSD403u!2n#$40!sSE13u!2nE$41!sSE23u!2nc$42!sSE32c7!sR$3!sRE42c!wY$44!sRE52c!wX$45!sRE62c!wW$46!sRE72c!wV$47!sRE82c!wU$48!sRE92c!wT%!3bFD4:2c!wS%:!sRE;2v!tR%;!sRE<2v!tR%<!sRE=2v!tR%=!sRE>2r!s~%>!sRCpB013oO6i4?3G!6i8$4?!s+%O6!&t$:3RQ2!&{$$!&t0A<2O7eQ3Mf1O6i4@3Es0!t&$@i4A3Ek!uF%Af0O1Q;xQ7H!7{4+!3]B$6wQ;z!'h6$!t}$t!7xQ$Q;zQ7YO1O2Q3Sg03oP!sV&3SQ7YO3S<mQ;!7V%%Q;xQ<m!s2%g03ok!&}3&f0O4!&vu$!t7&{O!7|_&6wQ3Q!us7f0!ueA!&td&tg040LQ7Rg042;!&}8M!&}@-8S<n!vh-Q!7ah%43YS<op!&dX&!&dU/3M!&dX=!&pI`!&sg-!&p,&!ub$!&d<yWp+09V!#L5$!&n+27RQ!v9,!3X:,<2g045<p!&kj=!&vL5!uY&|Q!&kj%3fp!&kj5m!&kj%!&vv&M!&km%E!&km:!&z&,p!&km/5p!&z-D!vTZ!&z13p!&zsJ!w81p!$/R+!&km$5!3N/~!3N/C!/90>PQ1!3Jr63!3LI0|f3!/9V,3!3Kg9!s+0{!sY;!se1S<p!/:GB!6twD!3G9[9|Q8L!3DgE!3Gw[!7,v+5O1!7+<+<q!3H/:5O6S<r!ta-!7D5+!/<?Q!3Ck0;g!7#5+<sQ!'?I$3!'5g$<!4>8$^!7C`%S<uQ2_f!7Cw$!#MX$:C!7Ce$!7CE&4O2S<vQ2_f4!7CHD!/=86!3Av%3wQ2vQ3MfEp!8fv%7Zp+08VO!8X?$!3AA[!9:t'MO2S<wQ3N!3ADap+02LO~Q9=Q!#94X!'+;^!#940!''x-!#94yX!#5#&2f!&vJ~!&vJ~!&vJ9!$V[0!6OK%f!'7H0!=^;$!#Z[$!&vN%!y^%x!23F-f<Q2S!sE&!7>$+<y!131A<zp+0:!=g,%g046aO2S<{p+09!$>jX!3lNCp!6}7&!3lH8!'4jFp+01!$>j$1!$>j33!$>j33!$>j\!s-&!%1LZ!&<TZ!&w@<!#Am;!3>F~!3>F~!3>F4!{y1JQ2QQ!zc%2Q!zV$:!$BFX2!$BF8!2_-'!zV$dp!%a9%!'IZ$!$BF+1X!zVKP!zV%!$BC33!$BC33@!zV~!zV~!zV0!yP~!yPT!s/Y!z-1!6Pp%fG!#7%<!#6v6!#6fBp+0:3!z~&!$F_X2!$F_8!%F2'!z~$ep!%c9%!'DD$!$F_+1Y!z~K!$F_$1!$F_33!$F_33A!z~~!z~~!z~-!#6N<!3>T~!3>T~!3>T'!{=1!3F@9!{=g5!{=&!$K3X2!$K38!,cc&!{=%gp!%eO%!'[6'!{='[!{=KS!{=%!$K033!$K033C!{=~!{=~!{=$!z@~!z@T!s/P!zm1!6Rb%fJ!zm1F!zmf6!zm&!'7D~!'7D=!#MQ/!'6},!'6R~!'6R5!z%d!#68<!3=u~!3=u~!z@1!3EP;!z@e8!z@&!$S7X2!$S78!2aB'!z@$jp!#N0%!/fq&!z@+^!#6/JV!#6/$!$S433!$S433F!#6/~!#6/y!z8~!z8T!s/G!z\1!6Sh%fM!z\1IfE!z\d9!z\&!'73~!'73=!#5v/!'6l,!'6A~!'6A5!yp\!#5n<!3=>~!3=>u!z/1!3D`=!z/c;!z/&!$[8X!8X9Cp!&y-%!8X39!#5eJ!$[8$1!$[833!$[833I!#5e~!#5eq!z0~!z0T!s/>!zK1!6Tn%fP!zK1!1jN%!zK`<!zK&!'6z~!'6z=!#5T/>p!'6['!'60~!'605!y_T!#5L<!3<_~!3<_l!yv1!3CpD!yv\>!yv&!$c<X2!$c<8!2bj'=p!4&s&Hp!'s[,!yv'd!#5CJ!$c<$1!$c<33!$c<33L!#5C~!#5Ci!z$~!z$T!s/5!z:1!6Ut%f!,F_0!1mc&!z:'C!z:W?!z:&!'6i~!'6i=!#52/!'6J,!'5w~!'5w5!yNL!#5&<!3<$~!3<$c!ye1!3C$DQ<x!2wo-!yeMA!ye&@!yeYW!ye9Sp!#Jc$!ye$3p!#JY%!/3T&!ye+g!#4yJ_!#4y$[!#4y3O!#4y3O!#4y~!#4ya!yx~!yxT!z%:!6Vz%fV!z%1!1px%!z%'!2x,,!z%MB!z%&!'6X~!'6X=!#4h/!'69,!'5f~!'5f5!y=D!#4`<!3;I~!3;IZ!yT1!3B8DQ<x!2w|-!yTMD!yT&C!yTY!5Mi8!2d:'!yT$6p!#I\&!02`%!yT+j!#4WJb!#4W$^!#4W3R!#4W3R!#4W~!#4WY!yp~!ypb!6X$%fY!yp1!1t5%!yp'!2x:,!ypME!yp&!'6G~!'6G=!#4F/!'6$,!'5U~!'5U5!y+<!#4><!3:j~!3:jQ!yC1!3AHDQ<x!2x1-!yCMG!yC&F!yCY!$}g8!2dz'!yC$9p!#H_&5p!+:j$!yC'm!#45J!$}g$1!$}g33U!#453U!#45~!#45Q!y_~!y_Y!6Y-%f\!y_1!1wD%!y_'!2xG,!y_MH!y_&!'66~!'66=!#3|/!'5o,!'5D~!'5D5!xs4!#3t<!3:3~!3:3H!y21!3@XDQ<x!2x>-!y2MJ!y2&I!y2Y!4`cBp!&{$&Tp!4`]6!#3kJ!%/q$1!%/q33X!#3k3X!#3k~!#3kI!yN~!yNP!6Z4%f!,f{0!1zP&!yN'!2xT,!yNMK!yN&!'5}~!'5}=!#3Z/!'5^,!'53~!'535!xb+!#3R<!39T~!39T?!xy1!3?hDQ<x!1nV/!xyLM!xy&L!xyY!4\?Bp!&{J&Wp!-%t'!xy,3!#3IJ!%7X$1!%7X33[!#3I3[!#3I~!#3IA!y=~!y=G!6[:%fb!y=1!1}Y%!y='!1}_-!y=LN!y=&!'5l~!'5l=!#38/!'5M,!'4z~!'4z55!#30<!38u~!38u6!xh1!3>xDQ<x!1r'0!xhKP!xh&O!xhY!4XGBp!$`{&!4XA8!#3#Jn!#3#$j!#3#3^!#3#3^!#3#~!#3#9!y+~!y+>!6\@%fe!y+1!2$Y%!y+'!32T2!y+HQ!y+&!'5[~!'5[=!~n0!'5<,!'4i~!'4i-!~f=!38>~!38>,!xW1!3>0DQ<x!1u00!xWKS!xW&R!xWY!4TOBp!$]&&!4TI8!~]J21!~]%m!~]4a!~]4a!~]~!~]3!xs~!xs5!6]F%f!,yv0!2'S&!xs'!32-2Q<y!2x~@p!'5J$!xs$!'5J~!'5J=!~L0!'5',!'4X~0!2xs4!~D-!37_~!xF3!3=@DQ<x!1x20!xF&>!xFCV!xF&U!xFY!4PWBp!$X9&`p!4PQ6!~;K4!%ZM$0!~;4d!~;4d!~;~!~;'!xb~!xb+!6]j%f!%YW0!2,}&!xb'!31`2Q<y!2y3@p!'59$!xb$!'59~!'59=!~&0!'4r,!'4Gz!}z=!37$w!x51!3<PDQ<x!1{-0!x5&!2y&?p+0:Y!x5&X!x5Y!4L_Bp!$T4&cp!$j},!x5'?!}qK7!}q%3!}q4g!}q4g!}q~!xQ~r!xQ&!1G&0!20L&!xQ'!31:2Q<y!2y@@p!'5$$!xQ$!'5$~!'5$=!}`0!'4a,!'46r!}X=!36In!w|1!3;`DQ<x!1~a0!w|&!2xj?p+0:\!w|&[!w|Y!4HgBp!$,Q&fp!4Ha6!}OK:!}O%6!}O4j!}O4j!}Ov!x@uu!x@&q!x@1!22m%!x@'!30l2Q<y!2yM@p!'4o$!x@$!'4o~!'4o=!}>0!'4P,!'3}j!}6=!35je!wk1!3:pDQ<x!22G0!wk&!2xt?p+0:_!wk&^!wkY!4DoBp!$&I&!4Di8!},K=!},%9!},4m!},4m!},n!x/lx!x/&t!x/1!25m%!x/'!3/y2Q<y!2yT@p!'4^$!x/$!'4^~!'4^=!|t0!'4?,!'3lb!|l=!34f\!wZ1!3:$DQ<x!%zj0!wZ&!2yH?p+0:b!wZ&a!wZY!4@wBp!$#A&lp!4@q6!|cK@!|c%<!|c340!|c3!s8&!|ca!wvc{!wv&w!wv1sfofk!wv,!3/P2Q<y!2yX@p!'4M$!wv$!'4M~!'4M=!|R0!'4-,!'3[Z!|J=!34/S!wI1!398DQ<x!39;0!wI&!2yI?p+0:e!wI&d!wIY!4=#Bp!#|9&op!$XM,!wI'K!|AKC!|A%?!|A43!|A43!|A^!weZ~!we&z!we1!27m%!we'!3/I2Q<y!2yY@p!'4<$!we$!'4<~!'4<=!|00!'3u,!'3JR!|$=!33oJ!w80p!38EGQ<x!38H0!w;&!2xz?p+0:h!w;&g!w;Y!492Bp!3aB&!49+8!{zKF!{z%B!{z46!{z46!{zV!wWTB!wW&}!wW1yfufq!wW,!3-u2Q<y!2yW@p!'4-$!wW$!'4-~!'4-=!{l0!'3g,!'3<J!{d=!335A!w&4!37UGQ<x!37X0!w,&!2xx?p+0:k!w,&j!w,Y!45CBp!3_'&!zv$!45=3!{^KI!{^%E!{^49!{^49!{^N!wIKE!wI,A!wI1|fxft!wI,!3,|2Q<y!2yU@p!'3{$!wI$!'3{~!'3{=!{P0!'3\,!'31B!{H<p+!321:!vw4!36hGQ<x!&F'0!vw&!2xy?p+0:n!vw&m!vwY!41ZBp!#s<%!41T9!{BKL!{B%H!{B4<!{B4<!{BF!w8BH!w8,D!w80p!-0t&!w;,!3,P2Q<y!2y1@p!'3v$!w;$!'3v~!'3v=!{40!'3W,!'3+:!{+@!31O/!vi4!35xJQ<x!35{0!vi&!2xU?p+0;1!vi%;0!viY!4,wBp!#pI%!#`z$!$FM&!vi'W!z~KO!z~%K!z~4?!z~4?!z~>!w&9K!w&,!,{V3!2JY&!w&'!3+|2Q<y!2xe@p!'3q$!w&$!'3q~!'3q=!zm0!'3R,!'3#2!ze@!30j%!vX1!35,MQ<x!3500!v[&!2x1?p+0;4!v[&!,t0X!4&?Cp!3XY&>p!4&96!z_K!,t0$2!,t034!,t034!,t06!vt0N!vt,J!vt4!&>P$f}!vt,!3+'2Q<y!2xA@p!'3r$!vt$4Q!&tyW!'3rb!zQ0!'3S;!&t]2C!&t]4!zq?!303%}!'+I-!vu%!34CEQ<x!34F0!vx&!2vz?p+0;7!vx&6Q!2vwBM!tT4I!|F,!tT,!3%N2Q<y!2vs@p!'2=$!tT$7Q!&vuX!'-|b!xO0!'-];!&vV2G!&vV3|!xR>!2uX+pB!&v_K!'4gb!uO0!'4H;!&vC2F!&vC;|!uU<!y?,!33wEQ<x!&eI0!y?&!2t5?p+0;:!y?&9Q!2t25!&wWC!'-ib!vl0!'-J;!&w;2J!&w;P!3t;Bp!#a}%!3t59!#8QJ!,Xs$2!,Xs34K!&w;3K!&w;0!xpE!/eO3!&k7-!xp+p+!2z%4Q<y!2rK@p!'1L$!xs$=Q!2rH5!&xR=!3nFBp!3J1&Jp!3n@6!vxK!,Na$2!,Na34N!&xR3N!&xRH!%A=8!/ZA&!u/%3p!#5G%!$$1'!u/'!%A=J2!%A=$2!%A=34O!&xR3O!2ql<!y#7!3$+E!y#&!&qF2!y&&!2qh?p!'1/$!y&$AQ!2qeA!vs+!'0yb!~k0!'0Z9R!&yP3R!&yP:S!&yP3S!&yP+!w$E!2|RE!w$&!&uM5!w'&!2px?p+0;F!w'&EQ!2pu8!u@%U!&zm3V!&zm8W!&zm&!uUE!2xEE!uU&O!uZ8!uX&!2p]?p+0;!$|I%;IQ!2pZ;+04Y!&|5%Q!&|0,[!&|0,A!&|0/g048G!&`6/!s[$!&zK$!&zAi!s'$M!:zVO!&Yji!&Ym?!&X7~!&X7F!&VT/!sdQ!&WU<6!6x^/7w!&WRZi4B4__!?S\$4B!vi3<sQ!&WJ$<uf5O!&W8&7O2Q<v!&VwRpB114Bf!&V}$N!&W$'p!$}G%6cp+09Qp+0:MO!</t$!&W'Z<w!6q6`!-bb%!$FC$MO2S<}!v-$^Q<}f!'&F,!2sgd!&aW8{f1!&`8+!zz,!6|3?1Q6tQ81!6|$&!xtF!tR'^Q84Q84O2!x#/f!%00$3O!74ff<lg04:4!#>1::BO5!',X=]!',X:A!sS6_!',X=`!',X=c!',XNd!',X~!',X-Np+0;FORpB213!/hk$q!s+$!'+xC!sL$!'+qi!sL$!'+iC!sL$!'+bGQ!'+br!tI$v!sLHw!sLHx!sLHy!sLHz!sLH{!sLH|!sLH}!sLH~!sLG!''xD!sL$1!sLH3!sLH4!sLH5!sLH6!sLH7!sLH8!sLH9!sLH;!sLH<!sLH=!sLH!'&-K!'%s3;|!#G/'<2O7S<~eQ<~eQ;{!}}%212si4C2Ek!t7$C!7_|'125!7_|$13A1!AXF$212!53u<!#H6'4A!#H62!&z,&!<y&$L!-j@%!&z%B!3@5$Sp!&y<G3!$<@%p!&y~3!?wx%9S!-j@%R!-j@%a!#Hg-!7t5$!3,,$mp+01Wf1f^fVO8i4D3_H!'2T$Di4E3Es!vH%!7m{D4F3_H!'2b$!7m|Ci4G3_H!#CM$G!sSEH3_H!'08$H!sSEI3_H!s3$4I!sSCp!#9H/!sL7!yF%J5Hrng!tP%Ji4K6Hdisj!s6%!7m:+!'?z:4L3Hz!sS%L!u5EM5Hmem!sU%M!u7Hl!s{EN4Hz!3[F$4N!szHm!sL'!#;2:i4O2z!x/%!7n4D4P2!uw&!7n4D4Q2q!sR%!7n4D4R2q!xY%!7n4D4S3ao!t#%!7n5D4T3r!vN&!7n6Ci4U3p!:dW$4U!sSEV3e!tU&V!sSEW3h!7p9$4W!sSEX3t!t$&X!sSEY3ti!sS%Y!sSEZ3n!t$&Z!sSE[3n!t$&[!sSCpB013n!syE\3s!w#&\!sSE]3o!<8r$4]!sSE^3i!sS&^!sSE_3n!<Yw$4_!sSA3Bi4`5Hrel!sU%`i4a6Hfile!s6%a!se+!#3:9!t,7!sF%i4b5Hgf1'pB214b!su$Gi4c4Hgf!t'%c!t'C!sL$!#6GC!sL$!#6@Q!#336!#6@$d5Harr!'@G$di4e5Hinv!s5%ei4f3MI!u3%fi4g3WM!s3%g!u@Ci4h3MU!sS%h!umG!'PPE4i4STK!sz%i!uuCi4j3FR!sS%j!vJD!'PPUB!zTC!uL$G!sLHH!sLHI!sLH!8%|D4k3y!'P8$4k!sSEl3y!'P8$4l!sSEm3y!'P8$4m!sSEn3y!'P8$4!#3oEo3y!'P8$4o!sSEp3y!'P8%p!sSEq3y!'P8%q!sSEr3y!'P8%r!sSEs2b!'P8$s!sREt2b!wY%t!sREu2b!wX%u!sREv2b!wW%!'WlD4w2b!wV%!'WlD4x2b!wU%!'WlD4y2b!wT%!'WlD4z2b!wS%!#RNHR!sLHS!sLH!#?6E{2r!tl%!#SnHeO:O!<z+2!7y[+Q:3O7eO4O6O8Q7Qg04;!1]z%>O2O6i4|3Hrd!t=$|pB!8/HB212{!tI$un0112t01020101!8>e'u!s+$t!t]27W!t]+7XO7eQ7K!#NN+Q2Dg04=!8#3&!3Pf$2!sD%3U!s+/i4}6Herr0!#;D$}i4~6Hfrom!'Qf$~i503HagpB0150i514_H1!y&$51!uK?!w<$524_H1!s4$52!sTE33_H!}Y$5!#V#7!sS143_H8!sS$4!sSE53_H!~/$55!sSE63_H!~0$56!sSE75!v[$!sU$7!sUE83_H!~`$58!sSCpB014D!sLHF!sLHG!sLH!#OtD594Eain!u<$9!szH!#PCh!|3$3Bi5:5Hhea!|n$5!'],'!#>1?!#MeC!s+$P!sLHQ!sLH!#55G2!#55G2!8<UG2U!sLHV!sLHW!sLHX!sLHY!sLHZ!sLH!#LlG2\!sLH]!sLH^!sLH_!sLH`!sL=i5;4Ok!#Cb$5;i5<4Ok!#CC$5!#a;+!#67;=4Ok!#CD$5=!sTE>4Ok!#CE$5!#aK7!sT1?4Ok!#CF$5?!sTE@4Ok!#CG$5@!sT'!#X=;5A4Ok!#CH$5A!t&EB4Ok!#CI$5B!sTEC4Ok1!#8o$!8OLD5D4Ok1!#8p$!8OMD5E4Ok1!wr%!#`RD5F4Ok1!x:%!#`SD5G4Ok1!x:%!#`TD5H4Ok1!x:%!#7_EI4Ok1!x:%!#79Ci5J4Ok!#>%%J!sTEK4Ok!#>%%K!sTEL3Ok!x9%!#`MD5M3Ok!x8%!#`KCi5N3Ok!x7%!#_|Ci5O3Ok!x6%O!sSEP3Ok!x5%P!sSEQ3Ok!x4%Q!sSER3Ok!x3%R!sSES3Ok!x2%S!sSET3O!/mE$5T!sS?2!sS$U4HA6!tV%Ui5V3HA'!s3$!#9&+!#3Z;W4Hgok!sT$!8N`?212{i5X3H!sS&Xi5Y4Hrel!s4$Yi5Z5Hfile!s5$Z!tFC!uI=i5[3Hf!t?$5[i5\2MI!s2$\i5]3STK!s3$]i5^3Lcw!t;$^i5_5Lcsep!s5$!#7x'!#4l<`6Labov!tz%`!sVEa5Lmo!@Zy$5a!sUEb6Ltrans!sV$b!sVEc5Lref!vg%c!sUEd4Lloc!sT$d!sTEe4Lpo!v8%e!sTEf5Lpush!sU$f!sUEg4Low!#D~$g!sTEh5Lperm!sU$h!sUEi4L!xB'i!sTEj4Lst!zY%j!sTEk3Lmi!sS$k!sS=i5l1L!z-$li5m3Hf!w;%mi5n4Harr!s4$ni5o3Hc!x+%oi5p4Hr!|1&pi5q3He!sN%qi5r4Hsr!sj%ri5s3Hgf!s3$si5t2!t'&ti5u1F!s1$upB013!~b$3!$j8$!+'j$!$-%$!++x$!+,S$!'sR$!8,C$!7qo$<!s+$=!s+$>o").
Qed.

End Paths.

(* ------------------------------------------------------------------------- *)
(* gzgets                                                                    *)
(* ------------------------------------------------------------------------- *)

(** [GzReadContracts.gzgets_stmt]. *)
Theorem gzgets_ok :
  gzgets_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client
    rd_eof.
Proof.
  unfold gzgets_stmt, gz_contract, call_contract. intros f file Bf len Hlen Hapi Hroom.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as ([Hf Ha0] & Ha1 & Ha2 & Hbuf & Hrok). subst a1 a2. rewrite (pa_gzw_wz len). laws.
  change (wz (gzio_pc FGzgets)) with (wz GZ_GETS).
  destruct (law_img _ _ _ _ _ _ _ Henv) as [Hlo0 Hsp63].
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as STK. pose proof (Lmi _ _ _ _ _ _ _ Henv) as MI.
  pose proof Hbuf as (HBf0 & HBf63 & Hcl & bs & Hbl & Hbs).
  pose proof (pg_client_stack c s m _ sp tp lo Bf (Z.max len 0) Henv Hcl) as HBfs.
  unfold in_int in Hlen.
  assert (Harr : rd_arr psegs m Bf (Z.max len 0)) by (exists bs; exact (conj Hbl Hbs)).
  destruct f as [g|].
  2: { (* NULL: NULL *)
    destruct Hf as [Hfile _]. cbn in Hfile. subst file a0.
    unfold gzgets. apply pg_implM_gret.
    eapply evt_mono; [eapply ggt_null with (lo := lo); first [exact STK | exact MI | lia]|].
    intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m' & -> & MU & WM & MI' & STK' & _).
    eapply (pg_ret_entry None 0 Bf (Z.max len 0));
      [exact Henv| exact I| exact Hapi| exact Hrok| intros g E; discriminate E| lia| exact Harr| exact HBfs| exact MU|
       exact WM| exact MI'| exact Hfc]. }
  pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  subst file. subst a0.
  destruct (Hapi g eq_refl) as (Hsrc & _ & _).
  pose proof (api_er (Some g) Hapi) as Her.
  pose proof (law_below _ _ _ _ _ _ _ Henv) as Hbelow.
  change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hbelow.
  assert (HAlo : addr (g_self g) + GZ_STATE_SIZE <= lo).
  { rewrite Forall_forall in Hbelow. exact (Hbelow _ (in_gzfp_self addr dblocks iblocks g)). }
  pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & _).
  unfold in_int in Ok4.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & _).
  destruct (Z.ltb_spec len 1) as [Hl1|Hl1].
  - (* len < 1: NULL *)
    rewrite pg_unfold. replace (len <? 1) with true by (symmetry; apply Z.ltb_lt; exact Hl1). cbv iota.
    apply pg_implM_gret.
    eapply evt_mono; [eapply ggt_len0 with (A := addr (g_self g)) (lo := lo); first [exact STK | exact MI | lia]|].
    intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m' & -> & MU & WM & MI' & STK' & _).
    eapply (pg_ret_entry (Some g) (addr (g_self g)) Bf (Z.max len 0));
      [exact Henv| exact Hf0| exact Hapi| exact Hrok| intros g' E; injection E as <-; exact Hsrc| lia| exact Harr|
       exact HBfs| exact MU| exact WM| exact MI'| exact Hfc].
  - destruct (Z.eq_dec (g_mode g) GZ_READ) as [Hm|Hm].
    2: { (* not a read handle: NULL *)
      rewrite pg_unfold. replace (len <? 1) with false by (symmetry; apply Z.ltb_ge; exact Hl1). cbv iota.
      replace (not_reading g) with true by (unfold not_reading; rewrite (proj2 (Z.eqb_neq _ _) Hm); reflexivity).
      apply pg_implM_gret.
      eapply evt_mono.
      { eapply ggt_notread with (A := addr (g_self g)) (lo := lo) (mode := g_mode g) (fd := g_fd g)
          (path := addr (fst (g_path g))) (size := g_size g) (want := g_want g) (inp := inp) (outp := outp)
          (direct := g_direct g) (how := how) (start := start) (eof := eof) (level := g_level g)
          (strategy := g_strategy g) (reset := rst) (skip := skip) (seek := g_seek g) (err := g_err g)
          (msg := msg_addr addr g) (pad0 := pad0_14 g pad0) (pad1 := pad1);
          first [exact STK | exact Hhead | exact MI | lia]. }
      intros ms' (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m' & -> & MU & WM & MI' & STK' &
                  _).
      eapply (pg_ret_entry (Some g) (addr (g_self g)) Bf (Z.max len 0));
        [exact Henv| exact Hf0| exact Hapi| exact Hrok| intros g' E; injection E as <-; exact Hsrc| lia| exact Harr|
         exact HBfs| exact MU| exact WM| exact MI'| exact Hfc]. }
    pose proof (Hroom g eq_refl) as HU.
    rewrite (Z.max_l len 0) in * by lia.
    eapply (pg_entry ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c lo s m g (addr (g_self g)) Bf len);
      first [exact Henv | exact Hlo | exact Hsp | exact Hlo0 | exact Hsp63 | exact HAlo | exact Hnz | exact HBf0 |
             exact HBfs | exact Hm | exact Hf0 | exact Hsrc | exact Her | exact Hrok | exact Hcl | exact Harr | exact Hfc |
             (unfold gz_used; lia) | lia].
Qed.

End Gets.
