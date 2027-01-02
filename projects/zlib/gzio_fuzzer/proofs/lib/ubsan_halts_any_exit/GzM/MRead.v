(* SPDX-License-Identifier: MIT *)
(** * GzM.MRead — the model side's read half: the read-side gz API on GSt

    The harness always reads an empty file (its mkstemp truncates, [MHandle.h_file] keeps [rd_emptyb]), so every
    read the gz layer makes returns 0: gz_look allocates [in] / [out] and inflate's state on first use, then finds
    the end of the file, and no read handle ever leaves LOOK.
    - [g_sys_read_spec_s]: [MFile.g_sys_read_spec] with the state after it ([GzSt.read_ghost]);
    - [read_ghost_facts]: that read re-inserts the fd's entry on the same, still empty file ([MApiS.gmove]);
    - [seek_cur0]: lseek(fd, 0, SEEK_CUR) on the fd of [MHandle.h_file] keeps its file facts;
    - [gz_avail_m], [gz_look_m]: gz_avail and gz_look on a read handle;
    - [g_sys_close_open]: close on an open fd removes its entry;
    - [gz_look_rd], [gz_fetch_rd], [skip_pending_rd], [gz_read_rd]: the read path on [rd_at] (the handle's blocks,
      its fd on the empty file, the ghost moved only there); the loops end within three rounds ([GFUEL]);
    - the rows ([MApiS]): [gzclearerr_m], [gzoffset_m], [gzdirect_m], [gzbuffer_m], [gzgetc_m], [gzungetc_m],
      gzclose's read arm [gzclose_r_m] ([gzclose_r_s]), and [gzread_m] / [gzfread_m] / [gzgets_m] for the sizes the
      harness passes (a C int; gzfread_stmt's sizes; [len >= 0]): beyond them gzread and gzfread set
      Z_STREAM_ERROR, which [er_api] forbids, and a negative [k] breaks [gz_step] on the paths that keep the handle;
      [gzread_row] / [gzfread_row] / [gzgets_row] are MApiS's rows with those premises;
    - [gzseek_m]: a read handle seeks forward by skipping and back
      by gzrewind then skipping, a write handle forward as a pending skip of zeros; it also takes [OB_SEEK2]
      (obound counts a pending seek's zeros).
    The rows take [MApiS.ob_laws] ([obound] / [wcost]), [GFUEL] (as the write side states it) and
    inflateInit2 / inflateEnd at [own_k] ([I_INIT_K], [I_END_K]: MStream's proofs with the [own_k] allocator specs),
    discharged at the instance with the rest of the rows. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe STree Malloc Stdio Prog KInv KStep KStepC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzLib GzRead.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MOwn MHandle MDriver MFile MApi MApiS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzR Require GzReadContracts PAvail PLook PRead.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzR Require LookKit14.   (* zlib 1.4: gz_look's inflateReset arm *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzM Require MLib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_MRead () := KReplay.lz_vm "#%QII99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit2Gz6GzDefs4gzst00C!st_6GzInst4GzSt4gptrC;!st^3GzM5MRead;WithCeiling4Rows6rfactsC47Corelib4Init5Logic3notI!s?72eq00!s@,7Numbers7BinNums1Z!utb!vj,6g_sizeK!t:?1!t:mjunk!t:@3!sD=8positive03!y_m_z!vil3s_z!w\ntrmK!u]o3!z$83and!ycomode!stj7GZ_READ!suc;GzContracts6er_api!syo5gz_ok!tspsrc_okC56Stdlib6ZArith6BinInt1Z2l!w%k6in_off!y~p2!u->t!y1kg_start!t9<3pow!#3n?2!#3nF!sKH!#5t`3GzM7MHandle5isinv!sucR9LookKit148reset_of!#:{z8look_rel!#3b19Datatypes6option!#3ia3GzR?GzRead!}-0erK!tGC1!tGt9!tG$_api!#=k77f_equal!sC86eq_indK!#71;1!s]85proj1!y0oer_!y3$K!#?e:!t<p!y;$se!#@{85False!#@~-!sC-4True00K!sB=!vP99!s{$_ind!#=%melf!stj4g_fd!|C<4prod!v/4!sF-li!#G#c!uP0path!stmwan!#FU9or!u+l8g_direc!#9Ij5g_how!xMkGZIP!z7nkip!{,oek!vSkx_pos!ssj3g_x!u\kx_haveK!zC;2!t6`4Spec4Prog4bptrC4ELinuxProcessSemantics?!s<22Fs4path!#L'_!#Qn-3GS!~df!#EP-7gz_room!#8JbM5MApiS7gz_low1!suj5fd_on!sskw_cap!xve5MSafe5mspecI!xxJ5State5Model!#APd!#Dn+h_own!|QfRead8gzungetc!vAgonad1MC!{_k5gzops!xwj3hd1!|Rsstep!tmj6w_gr!#:7a!{\-gmo!#5n3!#G[42I45stdpp9bitvector;definitions2bv!#Bq-!#Mu3N02!{qQ7FdEntry!#`cm6gs_fds!#7CM2Fs!z`ns_fs!#QU<eqb!#Cd<bool00C!sF<negb!}Lk4mr!#I{3!#E_21!t;k5mbind!uO=andb!#4meDefs4LOOK!#5ai!#:e$ok!u/<3or!u-k5g_err!u{kZ_!u{hDefs;Z_BUF_ERROR!syj7g_agai!#:Pj<read_unstall!szj?gz_skip_pending!~0=lt!xqk8set_pas!#^kk!sv$o!#4<=su!u2pou!v&l5lset!#n>kb_data!}`mou!#b`=mul!sC<4la!#W?k9set_xnext!x2ohav!#h3c5GzOps8gz_erro!#5'j<Z_DATA!#48o;msg_no!#Ljd!z'-x_!wZn4lpu!srmsub!zv=addK!#@%@1!sc<6eqb_eq!tw`!#Ml,?mspec_pointwise!#`x78!#e%$_!yva3GzM4MOwn5own_g!#>%<ap!#IPd!#No&4hblk!stn_ok!#lXz>!$$U$_of_h!#uEb!#GO-9fd_rangeb!symrd_empty!#9{ks_!#@4h!#9,%eo!#gmj;Z_MEM!#5a$!#wko1!$,m9x!#\^p6msg_ok!t;,5Lists7ListDef6Foral!#Xqn7rd_offb!swd!#SU$:gmove_refl!}/{<offb!},+:!t3t5rd_a!#@U=opp!x`o7POS_MAX!#8qj:!#8q$!#Pf?3fst!sC=s!#Bha!t[-9!#:N%re!x|{:!#QA%_r!u'sr!#xZ:or01!#>OA2!ue{=!$#F&!|q%4!zc&4Bool!s'$>andb_f!#x:$ff!{,<7eqb_neq!sG34Znat5Nat2Z9is_nonne!#OK<6of_n!|;>>pow_po!snD:pow!sJ&!#[L;:comparison00!uN=!sL%!#``<!#xy$2I!vY'9micromega:ZM!s1';!s|%!x#$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!t5K5!sOK7!v+N1!wLB!tl76VarMap1t03!sD@2!sD@1I!sD?!x@75Tauto8GFormula08I!v/C7!sQ'0C!su;5eKin!$$e=uni!t\?4kind!vD8!t|34K!t|L!su77EnvRing5PExpr!w@8!sI2!{OE3Op2!t;G5!sIE!y^>!v`$!v@G7!sJF5!uKI3!sqF3!y&<8B!sJ&!sH6!|W-CZ!sT$Checker_sound!sXA=!sX0!sR6!{g&4f!$1{e!#F3/in_in!#T<j6g!#`zog_level!suj:g_strategy!tomrese!v\ls_nou!stna!stm4zle!#PDj4g_!#Q8d5GzRel8out_liv!#Ez{9look_use!}+p7gz!sz%!u+z;rd_api_pos!#Cg<8max_spec!#fu=ax!#6UC!#?B%4!#8Y=3Pol!#87G6!t{>in!t{Cin!#8RH!#:TE4!#I{{read_r!#H%$t!$F^<!#KL{?!#s_-!#N8m!#Qr%pu!#P>|5skre!#WB{?!#uq-_rd!#ev;tran!#t-<8eqb!zg$!#Dh;7reflec!$:Lq:gz_ok!$@^d3GzR5PRead8pr_used!#No<6ltb_g!x^|7land25!}eF7!#8M{!#gP%ug!#4lE:!sJ<!#J'$2!sjF2!ucE6!$Wg|put_len!#[7{!t/$bytesK!#dTA2!sGC1!ts{2ug!{7|ug!#8E$!}Wb!#r;,!$eBo:err_resul!$PWmmsg!uffApi:!#|j&_m!v_i;!v_$_intro!sxi8ghost_i!$Olj7set!v_d!su2er!$x,{=!#6+%seterr!#lNu@!v~%same_!$y@$!w}c!#oa$;!#oa$!#=p$!u,u9offb!u+$K!#U\?!#_g/3!#:r{p!vb'!#NBeOps4gr!#Rad!sq%5gb!#X-b!xC,:!$Ns&_!y=e!#vq&9h_ok_So!vZe!#Y{/w!$w/g!~D&8GZ_WRITE!ull4!$w{c!st/6h_fi!$w\k:set_skip14!tpc!#Fv%6pr_upd!$26>_d!#IV36Specif7sum!$Ky%!#U2zseek_post14!%+%i5gzbuf00!suj6gzstrm!$$xe4MLib6ml!$vT0!$yu<!w;}used!y}g!#5A$Lib6gz!$hJf!ss&not_r!$kwj8SEEK_SET!svpCUR!#ZZ<g!$GKk:GZ_OFF!$&uc!#c5,COPY!#T|;3sum!#Txd!#;E$7c_l!$nOm!#Cu$!$6^k!su$a!#f8gL!sT$rewind_!#mFd!#XV2!}c$ok!$&A6neg!$&A-!sH5<orb_tru!$&a@8eqb!$'M$!sH<lt!#[NA8BoolSpec!$xUk9!wh$g!$=6l8set_jun!zPph!$f?e4MLib<ml_!yZ,!#8Hy>seek!#K8$po!t5}9!#g9&4!yh=g!yh&!tR{A!ua$rbac!#?F&!t8{4upd0!#gM}_eq!t+{@!vC%fwd!vB'!#5edRel9comp!#tx~!xL&w!#i\$!u0e!#M~+8!#@X$_s".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

Section WithCeiling.
Context {CE__ : Ceiling}.

(* ------------------------------------------------------------------------- *)
(* The read at the end of an empty file                                      *)
(* ------------------------------------------------------------------------- *)

(** [MFile.g_sys_read_spec], with the state after it. *)
Lemma g_sys_read_spec_s : forall X fd n s0,
  mspec (fun s mo => s = s0 /\ own_g X s mo /\ fd_rangeb fd = true /\ 0 < n <= 0x7ffff000 /\ rd_emptyb s fd = true
                     (* off lps's -EINVAL position *)
                     /\ rd_posb s fd n = true)
        (g_sys_read fd n) (fun r s mo => own_g X s mo /\ r = (0, []) /\ s = read_ghost fd s0).
Proof.
  intros X fd n s0. unfold g_sys_read.
  eapply mspec_bind; [apply mspec_get|]. intros s1.
  apply mspec_pointwise. intros s2 mo1 [-> (-> & Ho & Hr & Hn & He & Hpb)].
  assert (Hc : fd_rangeb fd && (0 <? n) && (n <=? 0x7ffff000) && rd_emptyb s0 fd = true).
  { rewrite Hr, He. replace (0 <? n) with true by (symmetry; apply Z.ltb_lt; lia).
    replace (n <=? 0x7ffff000) with true by (symmetry; apply Z.leb_le; lia). reflexivity. }
  rewrite Hc.
  unfold rd_emptyb, gfd in He.
  destruct (fd_lookup (gs_fds s0) (wz fd)) as [e|] eqn:Hg; [|discriminate].
  destruct e as [ch|p0 off0|p0 off0|p0 off0|p0 off0| |sk|pid pw|rd wr|  |si_ ss_ st_|ctx_|fam_|ai_ af_]; try discriminate.
  destruct (fs_lookup (gs_fs s0) p0) as [[|b d]|] eqn:Hfs; try discriminate.
  unfold rd_posb, gfd in Hpb. rewrite Hg in Hpb. apply negb_true_iff in Hpb.
  destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
  set (e' := FdFile p0 (off0 + len_word (@nil byte))%bv).
  eapply mspec_bind with (Q1 := fun _ s mo => s = s0 /\ mo = mo1).
  { unfold pick_z. eapply mspec_bind; [apply mspec_pick|]. intros bs. apply mspec_ret. intros s mo [H _]. exact H. }
  intros B.
  eapply mspec_bind with (Q1 := fun _ s mo => s = s0 /\ OWN X (Gg (fd_insert (gs_fds s0) (wz fd) e') (gs_fs s0)) (gs_p s0) mo).
  { apply mspec_sys. intros s mo [-> ->]. split; [exact I|]. intros rsp mo' evs Hst.
    pose proof (nstep_dec_read fd B n mo1 rsp mo' evs ltac:(lia) Hst) as (_ & a & Hdec & Ha).
    assert (Hlk : fd_lookup (m_fds mo1) (wz fd) = Some (FdFile p0 off0)) by (rewrite EF; exact Hg).
    destruct a as [err|bs].
    - exfalso. destruct Ha as (_ & [(_ & H)|[(_ & H)|[(_ & q & o & [H|H])|(_ & q & o & H & Hq)]]]);
        rewrite Hlk in H; try discriminate H.
      injection H as <- <-. rewrite Hpb in Hq. discriminate Hq.
    - destruct Ha as (q & o & data & Hlk' & Hfs' & Hbs & Emo).
      rewrite Hlk in Hlk'. injection Hlk' as <- <-.
      rewrite EFS, Hfs in Hfs'. injection Hfs' as <-.
      rewrite mf_file_read_nil in Hbs. subst bs.
      exists tt. split; [unfold dec_eof; rewrite Hdec; reflexivity|]. split; [reflexivity|].
      eapply own_g_node; [exact Ho| exact Hst| exact I| subst mo'; reflexivity| |].
      + subst mo'. cbn [m_fds with_fds]. rewrite EF. reflexivity.
      + subst mo'. cbn [m_fs with_fds]. exact EFS. }
  intros u. eapply mspec_bind with (Q1 := fun _ s mo => own_g X s mo /\ s = read_ghost fd s0).
  { apply mspec_upd'. intros s mo [-> H]. unfold own_g, read_ghost. rewrite Hg. cbn [gs_p gs_fds gs_fs set_ghost].
    split; [exact H| reflexivity]. }
  intros u'. apply mspec_ret. intros s mo [H E]. split; [exact H|]. split; [reflexivity| exact E].
Qed.

(** That read moves the ghost as [gmove] allows: the fd's entry re-inserted on the same file, still empty. *)
Lemma read_ghost_facts : forall s fd p, rd_emptyb s fd = true -> fd_on s fd p ->
  rd_emptyb (read_ghost fd s) fd = true /\ fd_on (read_ghost fd s) fd p /\ gmove fd p s (read_ghost fd s)
  /\ gs_fs (read_ghost fd s) = gs_fs s /\ gs_p (read_ghost fd s) = gs_p s.
Proof.
  intros s fd p H (e & He & Hp). unfold rd_emptyb in H. rewrite He in H.
  destruct e as [ch|p0 off0|p0 off0|p0 off0|p0 off0| |sk|pi pw|rd wr|  |si_ ss_ st_|ctx_|fam_|ai_ af_]; try discriminate.
  cbn [fe_file option_map fst] in Hp. injection Hp as <-.
  unfold read_ghost. unfold gfd in He. rewrite He.
  set (e' := FdFile p0 (off0 + len_word (@nil byte))%bv).
  cbn [set_ghost gs_fds gs_fs gs_p].
  split; [| split; [| split; [| split]]].
  - unfold rd_emptyb, gfd. cbn [gs_fds gs_fs]. rewrite md_lookup_insert_same. exact H.
  - exists e'. split; [unfold gfd; cbn [gs_fds]; apply md_lookup_insert_same| reflexivity].
  - split; [left; exists e'; split; reflexivity| left; reflexivity].
  - reflexivity.
  - reflexivity.
Qed.

(** A state with [s0]'s ghost keeps [s0]'s facts about the fd. *)
Lemma ghost_same_facts : forall s0 s fd p, gs_fds s = gs_fds s0 -> gs_fs s = gs_fs s0 ->
  rd_emptyb s0 fd = true -> fd_on s0 fd p -> rd_emptyb s fd = true /\ fd_on s fd p /\ gmove fd p s0 s.
Proof.
  intros s0 s fd p E1 E2 He Hon. unfold rd_emptyb, fd_on, gfd in *. rewrite E1, E2.
  split; [exact He|]. split; [exact Hon|]. split; [right; exact E1| left; exact E2].
Qed.

(** the read fd's offset stays below 2^62 ([MHandle.rd_offb]). The read at the end of
    the empty file moves it by 0; a state with the same fds keeps it; and below 2^62 a read of at most 0x7ffff000
    bytes is off lps's -EINVAL position ([MFile.rd_posb]). *)
Lemma offb_read_ghost : forall s fd, rd_offb s fd = true -> rd_offb (read_ghost fd s) fd = true.
Proof.
  intros s fd H. unfold read_ghost. cbv zeta.
  destruct (fd_lookup (gs_fds s) (wz fd)) as [e|] eqn:He; [| exact H].
  destruct e as [ch|p0 off0|p0 off0|p0 off0|p0 off0| |sk|pi pw|rd wr|  |si_ ss_ st_|ctx_|fam_|ai_ af_]; try exact H.
  unfold rd_offb, gfd in *. rewrite He in H. cbv beta iota in H.
  cbn [set_ghost gs_fds]. rewrite md_lookup_insert_same. cbv beta iota.
  apply Z.ltb_lt in H. apply Z.ltb_lt. pose proof (bv_unsigned_in_range 64 off0) as R. unfold bv_modulus in R.
  rewrite GzGhost.unsigned_add_len; cbn [length Z.of_nat]; lia.
Qed.

Lemma offb_same : forall s0 s fd, gs_fds s = gs_fds s0 -> rd_offb s0 fd = true -> rd_offb s fd = true.
Proof. intros s0 s fd E H. unfold rd_offb, gfd in *. rewrite E. exact H. Qed.

Lemma posb_of_offb : forall s fd n, rd_offb s fd = true -> 0 <= n <= 0x7ffff000 -> rd_posb s fd n = true.
Proof.
  intros s fd n H Hn. unfold rd_posb, rd_offb in *. destruct (gfd s fd) as [e|]; [| reflexivity].
  destruct e; try reflexivity. apply Z.ltb_lt in H. unfold rw_pos_einvalb. apply negb_true_iff, Z.ltb_ge. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* lseek(fd, 0, SEEK_CUR)                                                    *)
(* ------------------------------------------------------------------------- *)

Lemma lseek_base_cur : forall cur len, lseek_base (Z_to_bv 64 SEEK_CUR) cur len = Some cur.
Proof. intros cur len. reflexivity. Qed.

Lemma lseek_dest_0 : forall cur, lseek_dest cur (Z_to_bv 64 0) = if bv_unsigned cur <? 2 ^ 63 then Some cur else None.
Proof.
  intros cur. unfold lseek_dest. cbv zeta.
  replace (bv_signed (Z_to_bv 64 0)) with 0 by reflexivity. rewrite Z.add_0_r.
  pose proof (bv_unsigned_in_range 64 cur) as Hc.
  replace (0 <=? bv_unsigned cur) with true by (symmetry; apply Z.leb_le; lia). cbn [andb].
  rewrite Z_to_bv_bv_unsigned. reflexivity.
Qed.

(** lps's answer to lseek(fd, 0, SEEK_CUR) on a fd of a file: an error, or the entry where it was. *)
Lemma seek_cur0_ans : forall s fd e p, gfd s fd = Some e -> option_map fst (fe_file e) = Some p ->
  (exists data, fs_lookup (gs_fs s) p = Some data) ->
  (exists e', seek_ghost s fd 0 SEEK_CUR = SkErr e') \/ exists r, seek_ghost s fd 0 SEEK_CUR = SkTo r e.
Proof.
  intros s fd e p He Hp (data & Hd). unfold seek_ghost. rewrite He.
  destruct (fe_file e) as [[p' cur]|] eqn:Ef; [| discriminate Hp]. cbn [option_map fst] in Hp. injection Hp as ->.
  rewrite Hd, lseek_base_cur. cbv iota. rewrite lseek_dest_0.
  destruct (bv_unsigned cur <? 2 ^ 63); cbv iota; [right; exists cur; f_equal| left; eexists; reflexivity].
  destruct e; cbn [fe_file] in Ef; try discriminate Ef; injection Ef as -> ->; reflexivity.
Qed.

(** lseek(fd, 0, SEEK_CUR) on the fd of [MHandle.h_file] (a read fd of an empty file, or a proper write fd): lps
    answers, and the fd's entry stays on its file with [rd_emptyb], [wr_roomb] and [flen] as they were. *)
Lemma seek_cur0 : forall s fd p, fd_rangeb fd = true -> fd_on s fd p ->
  (rd_emptyb s fd = true \/ wr_roomb s fd 0 = true) ->
  lseek_okb s fd 0 SEEK_CUR = true
  /\ forall v s', lseek_res_g s fd 0 SEEK_CUR v s' ->
       gmove fd p s s' /\ fd_on s' fd p /\ (rd_emptyb s fd = true -> rd_emptyb s' fd = true)
       /\ (wr_roomb s fd 0 = true -> wr_roomb s' fd 0 = true) /\ flen s' fd = flen s fd
       /\ (rd_offb s fd = true -> rd_offb s' fd = true).
Proof.
  intros s fd p Hr (e & He & Hp) Hrw.
  assert (Hd : exists data, fs_lookup (gs_fs s) p = Some data).
  { destruct (fs_lookup (gs_fs s) p) as [data|] eqn:Hfs; [exists data; reflexivity| exfalso].
    unfold rd_emptyb, wr_roomb in Hrw. rewrite He in Hrw.
    destruct e as [ch|p0 off0|p0 off0|p0 off0|p0 off0| |sk|pi pw|rd wr|  |si_ ss_ st_|ctx_|fam_|ai_ af_];
      cbn [fe_file option_map fst] in Hp; try discriminate Hp; injection Hp as ->; try rewrite Hfs in Hrw;
      destruct Hrw as [H|H]; cbn in H; discriminate H. }
  destruct (seek_cur0_ans s fd e p He Hp Hd) as [(e' & Ek)|(r & Ek)].
  - unfold lseek_okb, lseek_res_g. rewrite Ek, Hr. split; [reflexivity|].
    intros v s' (_ & ->). split; [apply gmove_refl|]. split; [exists e; split; [exact He| exact Hp]|].
    split; [intros H; exact H|]. split; [intros H; exact H|]. split; [reflexivity| intros H; exact H].
  - assert (Hg' : gfd (set_ghost (fd_insert (gs_fds s) (wz fd) e) (gs_fs s) s) fd = gfd s fd)
      by (rewrite gfd_set_ghost, md_lookup_insert_same; symmetry; exact He).
    assert (Hw' : wr_roomb s fd 0 = true -> wr_roomb (set_ghost (fd_insert (gs_fds s) (wz fd) e) (gs_fs s) s) fd 0 = true).
    { intros Hw. unfold wr_roomb in Hw |- *. rewrite Hg'. rewrite He in Hw |- *.
      destruct e as [ch|p0 off0|p0 off0|p0 off0|p0 off0| |sk|pi pw|rd wr|  |si_ ss_ st_|ctx_|fam_|ai_ af_]; cbn [set_ghost gs_fs gs_fds] in Hw |- *;
        try exact Hw; destruct (fs_lookup (gs_fs s) p0); try exact Hw;
        apply andb_true_iff in Hw as (Hw & Ho); rewrite Hw; cbn [andb]; apply only_fd_insert_same; exact Ho. }
    unfold lseek_okb, lseek_res_g. rewrite Ek, Hr. cbn [andb].
    split.
    { destruct Hrw as [Hrd|Hw].
      - unfold rd_emptyb in Hrd. unfold is_wfd. rewrite He in Hrd |- *.
        destruct e as [ch|p0 off0|p0 off0|p0 off0|p0 off0| |sk|pi pw|rd wr|  |si_ ss_ st_|ctx_|fam_|ai_ af_]; try discriminate Hrd; reflexivity.
      - rewrite (Hw' Hw). apply orb_true_r. }
    intros v s' (_ & ->).
    split; [split; [left; exists e; split; [exact Hp| reflexivity]| left; reflexivity]|].
    split; [exists e; split; [rewrite Hg'; exact He| exact Hp]|].
    split; [intros Hrd; unfold rd_emptyb in *; rewrite Hg'; exact Hrd|].
    split; [exact Hw'|].
    split; [unfold flen; rewrite Hg'; reflexivity| intros Hof; unfold rd_offb in *; rewrite Hg'; exact Hof].
Qed.

(** close on an open fd in open's range: lps closes it, so the ghost loses the fd's entry ([GzSt.close_ghost]). *)
Lemma g_sys_close_open : forall X fd s0 e, fd_rangeb fd = true -> gfd s0 fd = Some e ->
  mspec (fun s mo => s = s0 /\ own_g X s mo) (g_sys_close fd)
        (fun r s mo => own_g X s mo /\ s = close_ghost fd s0).
Proof.
  intros X fd s0 e Hr He. unfold g_sys_close. cbv zeta.
  assert (Hn : (fd =? -1) = false).
  { apply Z.eqb_neq. pose proof Hr as Hr'. unfold fd_rangeb in Hr'. apply andb_true_iff in Hr' as [H1 _].
    apply Z.leb_le in H1. lia. }
  rewrite Hn, Hr. cbn [orb].
  eapply mspec_bind with (Q1 := fun v s mo => s = s0 /\ v = 0
                                  /\ OWN X (Gg (fd_remove (gs_fds s) (wz fd)) (gs_fs s)) (gs_p s) mo).
  - apply mspec_sys. intros s mo [Es Ho]. split; [exact I|]. intros rsp mo' evs Hst.
    destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
    assert (Hlk : fd_lookup (m_fds mo) (wz fd) = Some e) by (rewrite EF, Es; exact He).
    pose proof Hst as (_ & _ & H). rewrite Hlk in H. destruct H as [-> Emo].
    exists 0. split; [apply dec_rz_val; [lia| reflexivity]|]. split; [exact Es|]. split; [reflexivity|].
    eapply own_g_node; [exact Ho| exact Hst| exact I| subst mo'; reflexivity| |].
    + subst mo'. cbn [m_fds with_fds]. rewrite EF. reflexivity.
    + subst mo'. cbn [m_fs with_fds]. exact EFS.
  - intros v. apply mspec_pointwise. intros s mo (Es & -> & H).
    replace (0 =? 0) with true by reflexivity.
    eapply mspec_bind with (Q1 := fun _ s' mo' => own_g X s' mo' /\ s' = close_ghost fd s0).
    + apply mspec_upd'. intros s' mo' [-> ->]. split; [| rewrite Es; reflexivity].
      unfold own_g, close_ghost. cbn [gs_p gs_fds gs_fs set_ghost]. exact H.
    + intros u. apply mspec_ret. intros s' mo' H'. exact H'.
Qed.

(* ------------------------------------------------------------------------- *)
(* gz_avail on a read handle                                                 *)
(* ------------------------------------------------------------------------- *)

Section Read.
Context {DS IS : Type}.
Context {ISI__ : ISInv IS}.
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> Monad.M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> Monad.M GSt Z.
Variable i_init2 : Monad.M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> Monad.M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> Monad.M GSt Z.
Variable gfuel : nat.
Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                               i_reset i_end).
Local Notation G := (gzst gptr DS IS).
Local Notation hblk := (hblk dblocks iblocks).

(** What the read path carries along: the handle's blocks owned, its fd on the empty file [p], the ghost moved
    only there since [s0]. *)
Definition rd_at (Y : list bptr) (g : G) (p : path) (s0 : GSt) : @assn GSt :=
  fun s mo => own_g (hblk (Some g) ++ Y) s mo /\ rd_emptyb s (g_fd g) = true /\ fd_on s (g_fd g) p
              /\ gmove (g_fd g) p s0 s
              (* the fd's offset below 2^62 ([MHandle.rd_offb]) *)
              /\ rd_offb s (g_fd g) = true.

Lemma rd_at_same : forall Y g g' p s0 s mo, hblk (Some g') = hblk (Some g) -> g_fd g' = g_fd g ->
  rd_at Y g p s0 s mo -> rd_at Y g' p s0 s mo.
Proof. intros Y g g' p s0 s mo E1 E2 (H1 & H2 & H3 & H4 & H5). unfold rd_at. rewrite E1, E2. auto. Qed.

(** The handle after a read at the end of the file. *)
Lemma hblk_pa_after : forall g : G, hblk (Some (GzR.PAvail.pa_after g)) = hblk (Some g).
Proof. intros g. rewrite !hblk_eq. reflexivity. Qed.

(** gz_avail on a read handle with buffers: -1 (a fatal error already), 0 at the end of the file, or the read
    of 0 bytes. *)
Lemma gz_avail_m : forall Y (g : G) p s0, (1 <= gfuel)%nat ->
  g_mode g = GZ_READ -> er_api g -> g_size g <> 0 -> fd_rangeb (g_fd g) = true ->
  mspec (rd_at Y g p s0) (gz_avail gops gfuel g)
        (fun r s mo => (snd r = -1 /\ fst r = g /\ g_err g <> Z_OK /\ g_err g <> Z_BUF_ERROR /\ rd_at Y g p s0 s mo)
                       \/ (snd r = 0 /\ fst r = g /\ g_eof g <> 0 /\ rd_at Y g p s0 s mo)
                       \/ (snd r = 0 /\ fst r = GzR.PAvail.pa_after g /\ rd_at Y g p s0 s mo)).
Proof.
  intros Y g p s0 Hf Hm Her Hsz Hfd. pose proof (Her Hm) as (_ & _ & Hain & _ & _ & Hs & Hw & _).
  unfold gz_avail. cbn [gbind gret gzops].
  destruct (negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR))) eqn:Eerr.
  { apply negb_true_iff, orb_false_iff in Eerr as (E1 & E2). apply Z.eqb_neq in E1, E2.
    apply mspec_ret. intros s mo H. left. auto. }
  destruct (negb (g_eof g =? 0)) eqn:Ee.
  { apply mspec_ret. intros s mo H. right. left. split; [reflexivity|]. split; [reflexivity|].
    split; [apply negb_true_iff, Z.eqb_neq in Ee; exact Ee| exact H]. }
  cbv zeta. rewrite Hain. cbn [negb Z.eqb].
  destruct gfuel as [|n]; [lia|]. unfold gz_load. cbn [gz_load_loop gbind gret gzops].
  replace (Z.min (g_size g - 0 - zlen (@nil Z)) GZ_MAXPUT) with (g_size g)
    by (unfold GZ_MAXPUT, zlen; cbn [length Z.of_nat]; destruct Hs as [Hs|Hs]; [contradiction| lia]).
  unfold c_read. cbn [gbind gret gzops gsys_read].
  assert (Hn : 0 < g_size g <= 0x7ffff000) by (destruct Hs as [Hs|Hs]; [contradiction| lia]).
  eapply mspec_bind with (Q1 := fun r s mo => rd_at Y g p s0 s mo /\ r = (set_eof 1 (set_again 0 g), [], 0)).
  { eapply mspec_bind with (Q1 := fun r s mo => rd_at Y g p s0 s mo /\ r = inl (0, [])).
    { eapply mspec_bind with (Q1 := fun r s mo => rd_at Y g p s0 s mo /\ r = (0, [])).
      { apply mspec_pointwise. intros s1 mo1 (Ho & He & Hon & Hmv & Hof).
        eapply mspec_conseq; [apply (g_sys_read_spec_s (hblk (Some g) ++ Y) (g_fd g) (g_size g) s1)| |].
        - intros s mo [-> ->]. split; [reflexivity|]. split; [exact Ho|]. split; [exact Hfd|]. split; [lia|].
          split; [exact He| exact (posb_of_offb s1 (g_fd g) (g_size g) Hof ltac:(lia))].
        - intros r s mo (Ho' & Er & ->).
          destruct (read_ghost_facts s1 (g_fd g) p He Hon) as (He' & Hon' & Hmv' & _ & _).
          split; [| exact Er]. split; [exact Ho'|]. split; [exact He'|]. split; [exact Hon'|].
          split; [exact (gmove_trans _ _ _ _ _ Hmv Hmv')| exact (offb_read_ghost s1 (g_fd g) Hof)]. }
      intros x. apply mspec_pure. intros ->. apply mspec_ret. intros s mo H. split; [exact H| reflexivity]. }
    intros r. apply mspec_pure. intros ->. cbn. apply mspec_ret. intros s mo H. split; [exact H| reflexivity]. }
  intros x. apply mspec_pure. intros ->. cbn. apply mspec_ret. intros s mo H.
  right. right. split; [reflexivity|]. split; [| exact H].
  exact (PAvail.pa_after_eq g).
Qed.

End Read.

(* ------------------------------------------------------------------------- *)
(* The handle invariant across updates that keep the buffers and the stream  *)
(* ------------------------------------------------------------------------- *)

Section Upd.
Context {DS IS : Type}.
Context {ISI__ : ISInv IS}.
Local Notation G := (gzst gptr DS IS).
Variable dsinv : bool -> DS -> Prop.
Variable obound : G -> Z.
(** The write side's output bound reads none of the fields the read half and the lib calls change ([GzMW.MWCompTop.obound] reads [direct], [size], [reset], [next_out], [x.next], the stream, [avail_in] and a
    pending seek's zeros: its [obound_frame]). *)
Hypothesis OB_frame : forall g g' : G, g_direct g' = g_direct g -> g_size g' = g_size g -> g_reset g' = g_reset g ->
  g_strm g' = g_strm g -> x_next (g_x g') = x_next (g_x g) -> g_seek g' = g_seek g -> g_skip g' = g_skip g ->
  obound g' = obound g.

(** What every update below keeps: the buffers, the stream, the mode, the fd and the configuration. *)
Definition rel_core (g g' : G) : Prop :=
  g_self g' = g_self g /\ g_mode g' = g_mode g /\ g_fd g' = g_fd g /\ g_path g' = g_path g
  /\ g_size g' = g_size g /\ g_want g' = g_want g /\ g_in g' = g_in g /\ g_out g' = g_out g
  /\ g_direct g' = g_direct g /\ g_how g' = g_how g /\ g_start g' = g_start g /\ g_level g' = g_level g
  /\ g_strategy g' = g_strategy g /\ g_reset g' = g_reset g /\ g_strm g' = g_strm g.

Lemma rel_core_refl : forall g : G, rel_core g g.
Proof. intros g. repeat split. Qed.

Lemma rel_core_blk : forall dblocks iblocks (g g' : G), rel_core g g' -> option_map fst (g_msg g') = option_map fst (g_msg g) ->
  hblk dblocks iblocks (Some g') = hblk dblocks iblocks (Some g).
Proof.
  intros dblocks iblocks g g' (E1 & _ & _ & E4 & E5 & _ & E7 & E8 & _ & _ & _ & _ & _ & _ & E15) Em.
  rewrite !hblk_eq. rewrite E1, E4, E5, E7, E8, E15, Em. reflexivity.
Qed.

(** [h_ok] of an updated handle: [rel_core], the ghost's facts, and the changed fields' ranges. *)
Lemma h_ok_upd : forall s s' (g g' : G) C,
  h_ok dsinv obound s (Some g) C -> rel_core g g' ->
  fd_rangeb (g_fd g) = true ->
  (g_mode g = GZ_WRITE -> wr_roomb s' (g_fd g) 0 = true /\ flen s' (g_fd g) = flen s (g_fd g)) ->
  (g_mode g = GZ_READ -> rd_emptyb s' (g_fd g) = true /\ rd_offb s' (g_fd g) = true) ->
  0 <= x_have (g_x g') < 2 ^ 31 -> 0 <= x_next (g_x g') <= 2 * g_size g -> - POS_MAX <= x_pos (g_x g') <= POS_MAX ->
  (g_mode g = GZ_READ ->
     (x_have (g_x g') <> 0 -> x_next (g_x g') + x_have (g_x g') = 2 * g_size g) /\ (g_eof g' = 0 \/ g_eof g' = 1)
     /\ (g_err g' = Z_OK \/ g_err g' = Z_MEM_ERROR \/ g_err g' = Z_DATA_ERROR)
     (* er_api's junk and again slots, kept by the update *)
     /\ g_junk g' = g_junk g /\ g_again g' = g_again g) ->
  (g_mode g = GZ_WRITE -> x_next (g_x g') = x_next (g_x g)) ->
  (g_mode g = GZ_WRITE -> g_seek g' = g_seek g /\ g_skip g' = g_skip g /\ 0 <= x_pos (g_x g')) ->
  in_int (g_eof g') -> in_int (g_past g') -> 0 <= g_skip g' < 2 ^ 63 -> in_int (g_seek g') -> in_int (g_err g') ->
  msg_ok g' ->
  (* gz_ok's seek law and again field; the update keeps seek, skip and again *)
  g_seek g' = g_seek g /\ g_skip g' = g_skip g /\ g_again g' = g_again g ->
  h_ok dsinv obound s' (Some g') C.
Proof.
  intros s s' g g' C H R Hfd HW HR Hh Hn Hp HRd HWr HSk He Hpa Hsk Hse Her Hmsg (ESe & ESk & EAg).
  destruct (h_ok_Some _ _ _ _ _ H) as (Hsrc & Hwr & Her0 & Hm & Hok & Hz & Hf).
  destruct R as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15).
  apply h_ok_intro.
  - unfold src_ok in *. rewrite E15. exact Hsrc.
  - unfold wr_api in *. rewrite E2. intros Hw. destruct (Hwr Hw) as (Hfr & Hroom & Hs & _ & Hout & Hfl).
    split; [unfold fresh_ok in *; rewrite E5, E15, E9, E8; exact Hfr|].
    split; [unfold in_off; rewrite E5, E15; exact Hroom|].
    split; [rewrite E15; exact Hs|]. split; [exact Hmsg|].
    split; [| unfold in_off in *; rewrite E15, E5, E6; exact Hfl].
    unfold out_ok, comp_live in *. rewrite E5, E2, E9, E15, (HWr Hw). exact Hout.
  - unfold er_api in *. rewrite E2. intros Hrd.
    destruct (Her0 Hrd) as (A1 & A2 & A3 & _ & _ & A6 & A7 & A8 & _ & A10 & A11 & _ & A13 & A14 & _ & A16).
    destruct (HRd Hrd) as (B1 & B2 & B3 & B4 & B5).
    rewrite E10, E9, E15, E5, E6, E3, E8, B4, B5.
    split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact B2|]. split; [exact B1|].
    split; [exact A6|]. split; [exact A7|]. split; [exact A8|].
    split; [destruct B3 as [E|[E|E]]; rewrite E; [left| right; left| right; right; left]; reflexivity|].
    split; [exact A10|]. split; [exact A11|]. split; [exact Hmsg|]. split; [exact A13|]. split; [exact A14|].
    split; [| exact A16].
    intros Eb. exfalso. destruct B3 as [E|[E|E]]; rewrite E in Eb;
      unfold Z_OK, Z_MEM_ERROR, Z_DATA_ERROR, Z_BUF_ERROR in Eb; lia.
  - rewrite E2. exact Hm.
  - unfold gz_ok in *.
    destruct Hok as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18 &
                     O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
    rewrite E2, E3, E5, E6, E9, E10, E11, E12, E13, E14, E15, E7, E4.
    unfold out_live in *. rewrite E5, E2, E9, E8.
    rewrite ?ESe, ?ESk, ?EAg.
    repeat (split; [assumption|]). assumption.
  - unfold z_ok, comp_live, in_off in *. destruct Hz as (Z1 & Z2 & Z3 & Z4 & _ & Z6).
    rewrite E5, E6, E2, E9, E14, E15.
    split; [exact Z1|]. split; [exact Z2|]. split; [exact Z3|]. split; [exact Z4|].
    split; [intros Hw; exact (proj2 (proj2 (HSk Hw)))| exact Z6].
  - unfold h_file in *. rewrite E3, E2. destruct Hf as (F1 & F2 & F3).
    split; [exact F1|]. split.
    + intros Hw. destruct (F2 Hw) as (G1 & G2 & G3). destruct (HW Hw) as (W1 & W2).
      split; [exact W1|]. split; [| exact G3].
      rewrite W2, (OB_frame g g' E9 E5 E14 E15 (HWr Hw) (proj1 (HSk Hw)) (proj1 (proj2 (HSk Hw)))). exact G2.
    + intros Hrd. destruct (HR Hrd) as [R1 R2]. destruct (F3 Hrd) as (_ & _ & R3).
      split; [exact R1|]. split; [exact R2| rewrite E11; exact R3].
Qed.

(** [h_ok] of the same handle in a state where its file facts hold. *)
Lemma h_ok_file : forall s s' (g : G) C, h_ok dsinv obound s (Some g) C -> h_file obound s' g C ->
  h_ok dsinv obound s' (Some g) C.
Proof.
  intros s s' g C (HA & HM & HG) Hf. split; [exact HA|]. split; [exact HM|].
  intros g' E. injection E as <-. destruct (HG g eq_refl) as (H1 & H2 & _). exact (conj H1 (conj H2 Hf)).
Qed.

End Upd.

(* ------------------------------------------------------------------------- *)
(* The rows                                                                  *)
(* ------------------------------------------------------------------------- *)

Section Rows.
Context {DS IS : Type}.
Context {ISI__ : ISInv IS}.
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).
Variables (dsinv : bool -> DS -> Prop) (obound : gzst gptr DS IS -> Z).
Variable wcost : Z -> Z.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> Monad.M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> Monad.M GSt Z.
Variable i_init2 : Monad.M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> Monad.M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> Monad.M GSt Z.
Variable gfuel : nat.
Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                               i_reset i_end).
Local Notation G := (gzst gptr DS IS).
Local Notation h_own := (h_own dblocks iblocks dsinv obound).
Local Notation hblk := (hblk dblocks iblocks).
Local Notation rd_at := (rd_at dblocks iblocks).
Local Notation ml_rewind_st := (MLib.ml_rewind_st dblocks iblocks dsinv obound strerror vsnprintf d_init2 d_deflate
                                 d_reset d_params d_end i_init2 i_inflate i_reset i_end).
Local Notation gz_error_m := (gz_error_m dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end
                                         i_init2 i_inflate i_reset i_end).

(** What the rows need of the write side's [obound] and [wcost] ([MApiS.ob_laws], discharged at the instance). *)
Hypothesis OBL : ob_laws obound wcost.

Lemma OB_frame : forall g g' : G, g_direct g' = g_direct g -> g_size g' = g_size g -> g_reset g' = g_reset g ->
  g_strm g' = g_strm g -> x_next (g_x g') = x_next (g_x g) -> g_seek g' = g_seek g -> g_skip g' = g_skip g ->
  obound g' = obound g.
Proof. exact (ob_frame _ _ OBL). Qed.

Lemma WC_nn : forall k, 0 <= k -> 0 <= wcost k.
Proof. exact (wc_nn _ _ OBL). Qed.
(** inflateInit2 and inflateEnd keep the ghost (on the instance they only allocate / free: [MStream]).  zlib 1.4
: inflateInit2's state satisfies [isinv], and inflateEnd frees the
    blocks of a state that does (IRealS's inflateEnd frees nothing on a state that fails inflateStateCheck). *)
Hypothesis I_INIT_K : forall X F FS, mspec (own_k X F FS) i_init2
  (fun r => match r with inl i => fun s mo => own_k (iblk iblocks i ++ X) F FS s mo /\ isinv i
                    | inr _ => own_k X F FS end).
Hypothesis I_END_K : forall X F FS i, isinv i ->
  mspec (own_k (iblk iblocks i ++ X) F FS) (i_end i) (fun _ => own_k X F FS).
(** The model's fuel, as the write side takes it ([GzMW.MWComp.GFUEL]); the read loops run at most a
    few rounds on the empty file. *)
Hypothesis GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel.
(** inflateReset keeps the inflate state's blocks (gz_look's 'G' arm resets the
    stream; on the instance GzI/ILB's reset keeps the state and window pointers). *)
Hypothesis I_RESET_BLK : forall i, iblocks (i_reset i) = iblocks i.
Hypothesis I_RESET_INV : forall i, isinv i -> isinv (i_reset i).

Lemma fuel_pos : (4 <= gfuel)%nat.
Proof. pose proof GFUEL as H. assert (H0 : 0 <= 2 ^ 62) by (apply Z.pow_nonneg; lia). lia. Qed.

(** [h_ok] of a read handle from its read-side facts (no deflate state, its file empty). *)
Lemma h_ok_read_intro : forall s (g : G) C, g_mode g = GZ_READ -> er_api g -> gz_ok g -> src_ok g -> 0 <= in_off g ->
  (forall d, s_z (g_strm g) <> ZDef d) -> fd_rangeb (g_fd g) = true -> rd_emptyb s (g_fd g) = true ->
  rd_offb s (g_fd g) = true -> g_start g < 2 ^ 62 -> (forall i, s_z (g_strm g) = ZInf i -> isinv i) ->
  h_ok dsinv obound s (Some g) C.
Proof.
  intros s g C Hm Her Hok Hsrc Hio Hz Hfd He Hof Hst Hinv. apply h_ok_intro.
  - exact Hsrc.
  - intros Hw. exfalso. rewrite Hm in Hw. discriminate Hw.
  - exact Her.
  - left. exact Hm.
  - exact Hok.
  - split; [intros (_ & Hw & _); exfalso; rewrite Hm in Hw; discriminate Hw|].
    split; [intros d Ed; exfalso; exact (Hz d Ed)|]. split; [exact Hio|].
    destruct (Her Hm) as (_ & _ & _ & _ & _ & A6 & _). split; [exact A6|].
    split; [intros Hw; exfalso; rewrite Hm in Hw; discriminate Hw| intros _; exact Hinv].
  - split; [exact Hfd|]. split; [intros Hw; exfalso; rewrite Hm in Hw; discriminate Hw|].
    intros _. split; [exact He| split; [exact Hof| exact Hst]].
Qed.

(** A call that leaves the handle and the state as they were (an error path) meets its row's post. *)
Lemma post_same : forall Y C (f : option G) p s0 mo k, 0 <= k -> h_own Y C f s0 mo ->
  h_own Y C f s0 mo /\ gz_step f f k /\ w_grow obound wcost s0 s0 f f k
  /\ (forall g, f = Some g -> gmove (g_fd g) p s0 s0) /\ (f = None -> f = None /\ gs_fds s0 = gs_fds s0 /\ gs_fs s0 = gs_fs s0).
Proof.
  intros Y C f p s0 mo k Hk H. split; [exact H|]. split; [apply gz_step_same; exact Hk|].
  split; [intros g g' E1 E2 _; rewrite E1 in E2; injection E2 as <-; pose proof (WC_nn k Hk); lia|].
  split; [intros g _; apply gmove_refl| intros E; split; [exact E| split; reflexivity]].
Qed.

(** gzclearerr: past and eof cleared on a read handle, then gz_error(state, Z_OK, NULL). *)
Lemma gzclearerr_m : gzclearerr_s dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                       d_params d_end i_init2 i_inflate i_reset i_end.
Proof.
  unfold gzclearerr_s, api_s. intros Y C f p s0 Hroom Hlow Hon Hcap.
  destruct f as [g|].
  2:{ cbn [gzclearerr gret gzops]. apply mspec_ret. intros s mo [-> H]. exact (post_same Y C None p s0 mo 0 ltac:(lia) H). }
  unfold gzclearerr. cbn [gret gbind gzops].
  destruct (not_rw g) eqn:Enrw.
  { apply mspec_ret. intros s mo [-> H]. exact (post_same Y C (Some g) p s0 mo 0 ltac:(lia) H). }
  cbv zeta.
  set (g1 := if g_mode g =? GZ_READ then set_past 0 (set_eof 0 g) else g).
  assert (R1 : rel_core g g1) by (unfold g1; destruct (g_mode g =? GZ_READ); repeat split).
  assert (Ex1 : g_x g1 = g_x g /\ g_msg g1 = g_msg g /\ g_err g1 = g_err g /\ g_skip g1 = g_skip g /\ g_seek g1 = g_seek g)
    by (unfold g1; destruct (g_mode g =? GZ_READ); repeat split).
  assert (Ee1 : g_mode g = GZ_READ -> g_eof g1 = 0 /\ g_past g1 = 0).
  { intros Hm. unfold g1. rewrite Hm. cbn. split; reflexivity. }
  assert (Ee1' : g_mode g <> GZ_READ -> g_eof g1 = g_eof g /\ g_past g1 = g_past g).
  { intros Hm. unfold g1. replace (g_mode g =? GZ_READ) with false by (symmetry; apply Z.eqb_neq; exact Hm).
    split; reflexivity. }
  apply mspec_pointwise. intros s1 mo1 [-> (Ho & Hok)].
  destruct (h_ok_Some _ _ _ _ _ Hok) as (_ & Hwr & Her & Hm & Hgok & Hz0 & Hf).
  assert (Hmsg : msg_ok g1).
  { unfold msg_ok. destruct Ex1 as (_ & -> & -> & _). destruct Hm as [Hm|Hm].
    - destruct (Her Hm) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HM & _). exact HM.
    - destruct (Hwr Hm) as (_ & _ & _ & HM & _). exact HM. }
  assert (Eb : hblk (Some g1) = hblk (Some g))
    by (apply rel_core_blk; [exact R1| destruct Ex1 as (_ & -> & _); reflexivity]).
  eapply mspec_bind with (Q1 := fun g2 s mo => own_k (hblk (Some g2) ++ Y) (gs_fds s0) (gs_fs s0) s mo
                                               /\ err_result g1 Z_OK g2 /\ msg_ok g2).
  { eapply mspec_conseq; [eapply gz_error_m; exact Hmsg| |].
    - intros s mo [-> ->]. rewrite Eb. apply own_k_intro. exact Ho.
    - intros g2 s mo (Hk & Her2 & Hm2 & _). exact (conj Hk (conj Her2 Hm2)). }
  intros g2. apply mspec_ret. intros s mo ((Ho2 & E1 & E2) & (h & e & m' & -> & He & Hh) & Hm2).
  assert (Hok1 : h_ok dsinv obound s (Some g) C) by (exact (h_ok_ghost _ _ _ _ _ _ E1 E2 Hok)).
  set (g2 := set_msg m' (set_err e (set_have h g1))).
  assert (R2 : rel_core g g2) by (unfold g2, g1; destruct (g_mode g =? GZ_READ); repeat split).
  assert (Ex2 : g_x g2 = mkX h (x_next (g_x g)) (x_pos (g_x g)) /\ g_err g2 = e /\ g_skip g2 = g_skip g
                /\ g_seek g2 = g_seek g /\ g_eof g2 = g_eof g1 /\ g_past g2 = g_past g1).
  { destruct Ex1 as (Ex & _ & _ & Esk & Ese). rewrite <- Ex, <- Esk, <- Ese. repeat split. }
  destruct Ex2 as (Ex & Ee & Esk & Ese & Eeo & Epa). destruct Ex1 as (Ex0 & _ & _ & _ & _).
  pose proof Hgok as Hg. unfold gz_ok in Hg.
  destruct Hg as (O1 & O2 & O3 & _ & _ & _ & _ & _ & _ & _ & O11 & O12 & _ & _ & _ & O16 & O17 & O18 & _).
  assert (Hh' : 0 <= h < 2 ^ 31) by (rewrite Ex0 in Hh; destruct Hh as [->| ->]; lia).
  split.
  { split; [exact Ho2|].
    apply (h_ok_upd dsinv obound OB_frame s s g g2 C Hok1 R2).
    - destruct Hf as (F1 & _). exact F1.
    - intros Hw. destruct (h_ok_Some _ _ _ _ _ Hok1) as (_ & _ & _ & _ & _ & _ & (_ & F2 & _)).
      split; [exact (proj1 (F2 Hw))| reflexivity].
    - intros Hrd. destruct (h_ok_Some _ _ _ _ _ Hok1) as (_ & _ & _ & _ & _ & _ & (_ & _ & F3)).
      destruct (F3 Hrd) as (F3a & F3b & _). exact (conj F3a F3b).
    - rewrite Ex. cbn. exact Hh'.
    - rewrite Ex. cbn. exact O2.
    - rewrite Ex. cbn. exact O3.
    - intros Hrd. rewrite Ex, Ee, Eeo. cbn. destruct (Ee1 Hrd) as (-> & _).
      split; [| split; [left; reflexivity| split; [destruct He as [->| ->]; [left| right; left]; reflexivity|
        split; unfold g2, g1; destruct (g_mode g =? GZ_READ); reflexivity]]].
      intros Hnz. destruct (Her Hrd) as (_ & _ & _ & _ & A5 & _). rewrite Ex0 in Hh.
      destruct Hh as [-> | ->]; [contradiction| exact (A5 Hnz)].
    - intros Hw. rewrite Ex. reflexivity.
    - intros Hw. split; [exact Ese|]. split; [exact Esk|]. rewrite Ex.
      exact (proj1 (proj2 (proj2 (proj2 (proj2 Hz0)))) Hw).
    - rewrite Eeo. destruct (Z.eq_dec (g_mode g) GZ_READ) as [Hrd|Hrd];
        [destruct (Ee1 Hrd) as (-> & _); unfold in_int; lia| destruct (Ee1' Hrd) as (-> & _); exact O11].
    - rewrite Epa. destruct (Z.eq_dec (g_mode g) GZ_READ) as [Hrd|Hrd];
        [destruct (Ee1 Hrd) as (_ & ->); unfold in_int; lia| destruct (Ee1' Hrd) as (_ & ->); exact O12].
    - rewrite Esk. exact O16.
    - rewrite Ese. exact (gz_seek_int g O17).
    - rewrite Ee. destruct He as [->| ->]; unfold in_int, Z_OK, Z_MEM_ERROR; lia.
    - exact Hm2.
    - split; [exact Ese|]. split; [exact Esk|]. unfold g2, g1; destruct (g_mode g =? GZ_READ); reflexivity. }
  split.
  { split; [intros E; discriminate E|]. intros g' g'' E3 E4. injection E3 as <-. injection E4 as <-.
    pose proof R2 as (_ & Em & Efd & _). rewrite Em, Efd. split; [reflexivity| split; [reflexivity|]].
    unfold gz_used. rewrite Ex, Esk, Ese. cbn. lia. }
  split.
  { intros g' g'' E3 E4 Hw. injection E3 as <-. injection E4 as <-.
    destruct R2 as (_ & _ & Efd & _ & Esz & _ & _ & _ & Edi & _ & _ & _ & _ & Ers & Est). rewrite Efd.
    rewrite (OB_frame g g2 Edi Esz Ers Est ltac:(rewrite Ex; reflexivity) Ese Esk).
    assert (Efl : flen s (g_fd g) = flen s0 (g_fd g)) by (unfold flen, gfd; rewrite E1, E2; reflexivity).
    pose proof (WC_nn 0 ltac:(lia)). lia. }
  split.
  { intros g' E3. injection E3 as <-. split; [right; exact E1| left; exact E2]. }
  intros E3. discriminate E3.
Qed.

Lemma perm_look : forall (I : list bptr) o i sf pa L Y,
  Permutation (I ++ o :: i :: sf :: pa :: L ++ Y) (sf :: i :: o :: pa :: L ++ I ++ Y).
Proof.
  intros I o i sf pa L Y.
  eapply perm_trans; [apply Permutation_app_comm|]. cbn [app].
  eapply perm_trans; [apply perm_skip; apply perm_swap|].
  eapply perm_trans; [apply perm_swap|]. apply perm_skip.
  eapply perm_trans; [apply perm_swap|]. apply perm_skip. apply perm_skip. apply perm_skip.
  rewrite <- app_assoc. apply Permutation_app_head. apply Permutation_app_comm.
Qed.

(** gzclose_r's order: inflate's state, [out], [in], then the rest. *)
Lemma perm_close_big : forall (I bi bo M Y : list bptr) sf pa,
  Permutation ((sf :: (bi ++ bo) ++ pa :: M ++ I) ++ Y) (I ++ bo ++ bi ++ sf :: pa :: M ++ Y).
Proof.
  intros I bi bo M Y sf pa.
  replace ((sf :: (bi ++ bo) ++ pa :: M ++ I) ++ Y) with ((sf :: bi ++ bo ++ pa :: M) ++ I ++ Y)
    by (cbn [app]; rewrite <- ?app_assoc; cbn [app]; rewrite <- ?app_assoc; reflexivity).
  eapply perm_trans; [apply Permutation_app_swap_app|]. apply Permutation_app_head.
  cbn [app]. rewrite <- ?app_assoc. cbn [app].
  rewrite (app_assoc bo bi). apply Permutation_cons_app.
  rewrite app_assoc. apply Permutation_app_tail, Permutation_app_comm.
Qed.

(** The read handle's facts [h_ok_read_intro] takes, but the ghost's. *)
Definition rfacts (g : G) : Prop :=
  g_mode g = GZ_READ /\ er_api g /\ gz_ok g /\ src_ok g /\ 0 <= in_off g /\ (forall d, s_z (g_strm g) <> ZDef d)
  (* gzrewind's offset [start] below 2^62 ([MHandle.h_file]) *)
  /\ g_start g < 2 ^ 62
  /\ (forall i, s_z (g_strm g) = ZInf i -> isinv i).

(** What gz_look keeps of a read handle.  zlib 1.4: its 'G' arm sends the handle to GZIP with direct 0
    ([LookKit14.reset_of]), so direct and how are kept or become 0 / GZIP. *)
Definition look_rel (g g' : G) : Prop :=
  g_self g' = g_self g /\ g_mode g' = g_mode g /\ g_fd g' = g_fd g /\ g_path g' = g_path g /\ g_want g' = g_want g
  /\ (g_direct g' = g_direct g \/ g_direct g' = 0) /\ (g_how g' = g_how g \/ g_how g' = GZIP)
  /\ g_skip g' = g_skip g /\ g_seek g' = g_seek g
  /\ x_pos (g_x g') = x_pos (g_x g) /\ x_have (g_x g') = x_have (g_x g).

Lemma look_rel_trans : forall g1 g2 g3 : G, look_rel g1 g2 -> look_rel g2 g3 -> look_rel g1 g3.
Proof.
  intros g1 g2 g3 (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11)
    (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11).
  split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [congruence|].
  split; [destruct E6 as [E6|E6], F6 as [F6|F6]; [left; congruence| right; exact F6| right; congruence| right; exact F6]|].
  split; [destruct E7 as [E7|E7], F7 as [F7|F7]; [left; congruence| right; exact F7| right; congruence| right; exact F7]|].
  repeat split; congruence.
Qed.

Lemma look_rel_refl : forall g : G, look_rel g g.
Proof. intros g. repeat split; left; reflexivity. Qed.

(** gz_error(state, Z_MEM_ERROR, msg) on a read handle with nothing in [out]. *)
Lemma rfacts_err : forall g0 g2 : G, rfacts g0 -> x_have (g_x g0) = 0 -> err_result g0 Z_MEM_ERROR g2 -> msg_ok g2 ->
  rfacts g2 /\ g_err g2 = Z_MEM_ERROR /\ look_rel g0 g2 /\ g_size g2 = g_size g0 /\ g_strm g2 = g_strm g0.
Proof.
  intros g0 g2 (Hm & Her & Hok & Hsrc & Hio & Hz) Hh0 (h & e & m' & -> & He & Hh) Hmo.
  assert (Ee : e = Z_MEM_ERROR) by (destruct He; assumption). subst e.
  assert (Eh : h = 0) by (destruct Hh as [-> | ->]; [reflexivity| exact Hh0]). subst h.
  assert (Hgr : GzReadContracts.gz_er (Some g0))
    by (apply GzReadContracts.gz_er_api; intros g' E; injection E as <-; exact Her).
  pose proof (PLook.pl_er_err g0 0 Z_MEM_ERROR m' Hgr Hm eq_refl eq_refl Hmo) as Hgr2.
  split; [| split; [reflexivity| split; [repeat split; first [left; reflexivity | symmetry; exact Hh0]| split; reflexivity]]].
  split; [exact Hm|]. split; [exact (proj1 (GzReadContracts.gz_er_api _) Hgr2 _ eq_refl)|].
  split; [exact (PLook.pl_ok_err g0 0 Z_MEM_ERROR m' Hok eq_refl eq_refl)|].
  split; [exact Hsrc|]. split; [exact Hio| exact Hz].
Qed.

(** The handle with both buffers, before inflateInit2 ([PLook.pl_gb]) and after it. *)
Lemma rfacts_gb0 : forall (g : G) i o inb outb, rfacts g -> g_size g = 0 -> x_have (g_x g) = 0 ->
  Forall (fun c => 0 <= c < 256) outb ->
  rfacts (set_size 0 (PLook.pl_gb g i o inb outb)) /\ look_rel g (set_size 0 (PLook.pl_gb g i o inb outb)).
Proof.
  intros g i o inb outb (Hm & Her & Hok & _ & _ & Hz & Hst) Es0 Hh0 Hob.
  assert (Hgr : GzReadContracts.gz_er (Some g))
    by (apply GzReadContracts.gz_er_api; intros g' E; injection E as <-; exact Her).
  split; [| repeat split; try (left; reflexivity)].
  split; [exact Hm|].
  split; [exact (proj1 (GzReadContracts.gz_er_api _) (PLook.pl_gen_er_g0 g i o inb outb Hob Hgr Hm Es0 Hh0) _ eq_refl)|].
  split; [exact (PLook.pl_gen_ok_g0 g i o inb outb Hok Es0)|].
  split; [intros _; exists 0; reflexivity|]. split; [exact (Z.le_refl 0)|].
  split; [intros d E; exact (Hz d E)| exact Hst].
Qed.

Lemma rfacts_gb1 : forall (g : G) i o inb outb is, rfacts g -> g_size g = 0 -> x_have (g_x g) = 0 ->
  Forall (fun c => 0 <= c < 256) outb -> zlen inb = g_want g -> zlen outb = g_want g * 2 -> isinv is ->
  rfacts (set_z (ZInf is) (PLook.pl_gb g i o inb outb)) /\ look_rel g (set_z (ZInf is) (PLook.pl_gb g i o inb outb)).
Proof.
  intros g i o inb outb is (Hm & Her & Hok & _ & _ & _ & Hst & _) Es0 Hh0 Hob Hi Ho Hinv.
  assert (Hgr : GzReadContracts.gz_er (Some g))
    by (apply GzReadContracts.gz_er_api; intros g' E; injection E as <-; exact Her).
  pose proof (Her Hm) as (_ & _ & _ & _ & _ & _ & A7 & _).
  split; [| repeat split; try (left; reflexivity)].
  split; [exact Hm|].
  split; [exact (proj1 (GzReadContracts.gz_er_api _) (PLook.pl_gen_er_g1 g i o inb outb is Hob Hgr Hm Hh0) _ eq_refl)|].
  split; [exact (PLook.pl_gen_ok_g1 g i o inb outb is Hok Es0 Hm A7 Hi Ho)|].
  split; [intros _; exists 0; reflexivity|]. split; [exact (Z.le_refl 0)|].
  split; [intros d E; change (ZInf is = ZDef d) in E; discriminate E|].
  split; [exact Hst| intros i0 E; change (ZInf (DS:=DS) is = ZInf i0) in E; injection E as <-; exact Hinv].
Qed.

(** The handle after the read of 0 bytes ([PAvail.pa_after]). *)
Lemma rfacts_after : forall g : G, rfacts g -> rfacts (PAvail.pa_after g) /\ look_rel g (PAvail.pa_after g).
Proof.
  intros g (Hm & Her & Hok & _ & _ & Hz).
  assert (Hgr : GzReadContracts.gz_er (Some g))
    by (apply GzReadContracts.gz_er_api; intros g' E; injection E as <-; exact Her).
  split; [| repeat split; try (left; reflexivity)].
  split; [exact Hm|]. split; [exact (proj1 (GzReadContracts.gz_er_api _) (PAvail.pa_er_after g Hgr Hm) _ eq_refl)|].
  split; [exact (PAvail.pa_ok_after g Hok)|]. split; [intros _; exists 0; reflexivity|].
  split; [exact (Z.le_refl 0)| exact Hz].
Qed.

(** gz_look's 'G' arm ([LookKit14.reset_of], the inflate state reset) keeps the
    handle's blocks and its read facts. *)
Lemma hblk_reset : forall (g : G) is, s_z (g_strm g) = ZInf is ->
  hblk (Some (LookKit14.reset_of g (i_reset is))) = hblk (Some g).
Proof.
  intros g is Ez. unfold MHandle.hblk.
  rewrite (LookKit14.own_reset dblocks iblocks g is (i_reset is) Ez (I_RESET_BLK is)). reflexivity.
Qed.

Lemma rfacts_reset : forall (g : G) is, rfacts g -> g_size g <> 0 -> g_junk g = -1 -> s_z (g_strm g) = ZInf is ->
  rfacts (LookKit14.reset_of g (i_reset is)) /\ look_rel g (LookKit14.reset_of g (i_reset is)).
Proof.
  ltac2:(KReplay.run1z (kr_t_MRead ()) [] "##tkp%1p%2p'2g0000g001>S10p,2DSp,2ISO3S11!s0$g002LS12f1O1g003kS13g004DS14g004^S15g005<Q!sf/f2O4g006JS16O3O1Q14Q!sN$6h!sN13!sN$86g008TS17O1O3Q!t$$99S18!t`-2S19g00:GS1:!s=,g00;RS1;!s|14O4O3g00<`S1<!t<03O3f3Q12f5!uE$=nS1=!tk+>IS1>!sp16!tn$?WS1?O3Q1=g00@fS1@!sL4!sB%B9S1A!sB:CKS1B!sB:D^S1CQ16g00E:S1D!sM4O2Q1=!s9$Q13!u#$9Q!u~/Q!uy37O4O3S1Eg00FHS1F!sA-0O3S1GO3O1i201dpB1120!tV%GVS1Hg00H2S1I!v$7IAg00I^S1Jg00J<S1KQ!w{$1Q1JQ1Kg00JaS1LQ!s%,!sD$!s$+2S1MO2!u%&!u<%EQ!wj0!tl$N!x,$KFS1O!s<$p,5ISI__f1O3S1PpB1000i211i!u4$1O2!s$,Q1=Q12g00LUS1Q!v42p,7i_resetf6O1O5S1R!xw$MiS1Sf7Q1RO2O2f0!y&%Q!x}38O4Q!xx&Q!xs39!x;$Q!xn3!s='B!s=9CQ16Q!x_39!x_V:!x_%TQ!xI%!xD+Q1HQ!x:3!tK$!wN3TQ1NO3Q!v|'!vw:@!tD4!uk7:!uk9:!uk?:!ukV;!uk%U!ukG:!uk7U!ukA!yb%Q!y]3;!y]-:!y]%VO1Q1Sf;Q1V!yX'!vI2<!vI9=!vI9=!vI?=!vIV>!vI%W!vIG=!vI7W!vIFA!tB4!uR7>!uR?>!uRV?!uR%X!uRG>!uR7X!uR?!xs:?!xs->!xs%Y!xs%?Q1Y!xs'!v02@!v09A!v0?A!v0VB!v0%Z!v0GA!v07Z!v0DB!t@4!u9=B!u9VC!u9%[!u9GB!u97[!u9=!xA:C!xA-B!xA%\!xA%CQ1\!xA'!uo2D!uo?E!uoVF!uo%]!uoGE!uo7]!uoB!tx8F!txVG!tx%^!txGF!tx7^!tx;!wg:G!wg-F!wg%_!wg%GQ1_!wg'!uV8H!uVVJ!uV%`!uVGI!uV7`!uV>!tWOK!tW%a!tWGJ!tW7a!tW9!w,:K!w,-J!w,%b!w,%KQ1b!w,%!u5OMO4O3!u2GM!u27!t$?N!t$%!uR<!t15N!t1SO!t1;!v[:O!v[-N!v[%c!v[%OQ1c!zb'!tg5P!tgSR!tg;g00OJS1dQ11O1S1e!#IR$OlS1f!sh10O4Q1!#N[$ef2g00QCS1gQ11f0O2S1hO3!#@T31O4S1i!#HO&21g!tA$2S1j!s:%!sv,1Q!sg%i!ti-2Q!tQ31O4!sF%S1kQ1j!sF42!sF'g00QeS1l!u84f0n20010!s#$12!s-%0i231fpB0123Q1eQ1k!tN$3f0Q!uW%SO2!ty+!s9&TO2!u%$g00S@S1m!s@$1!s+$d!s/$1f0f0fVi241on10112400021012200i251e!t@$5!sw&UO2!s0&1O2f0O6!t=$1fUf!#RD$Q11fVf2!t@%]S1nQ11fW!t9$@!u]4i262g'!t-$6fJf3f0O6i271H!s9$7f0O1pB2127i281E!s;$8!sT%O2!s?%!vz3!tj&RO!#T[$T9S1o!{77S!{7-R!{7%p!{7%SQ1pO2Q1o!uC$!#ME3Q1pO4S1q!#MI:!sF&r!sA$A!sA7s!sA$B!sA7t!#:i;!sG$O2S1u!#6dP!uo4T!uo-S!uo%v!#7/$wQ1GO3S1xO1S1y!#5%$S1z!#3y8!t^$!~9$S1{!s8&!t[%w!}t$S1|!}w2S1}O2S1~O2S20O2S21O2S22O2S23O2fJ!w8$rQ23g00TT!xF9!wa$S24!~A-!s?'!u]2U!u]-TO1O5!{n&!}q2!~>2!ss'vO2S25!~JGQ25!~''Q!}~2Q24!zB%o!z9@f0fJfPfOO9Q1pg00VCS26Q1eQ24O2O6!v5$sQ22g00V]!spABfJO7!sW$tQ21f>!s1$uQ20f:!s1$zQ1~!yR&xQ1n!wu$!#WM,!vQ23S27!sI$!#]H,p-0f0g00X1S28Q28g00XNn20011220003001012!s'$1!#3>$g00XjQ!#ZK/1O!~H$!sf%YFQ28f0!~/'!~C%Q1y!#3}$0!u/${Q1}f!#9;&|Q1mQ19!s4&!tn2!t-$0!u@-UO1!s4-VO1!#6Y%!t~<Q27!#Z[0!t|'14!vD6!#5L%!s@3UO1f2O3Q1n!s@3VO!#bb$Q!#[L20O3i292i0!tU$9p,;I_RESET_INVfVf5fVf!#Zg$!t]$!#5x2!#5s,9O4!s$/!#4y&0g00YeS29!~#6!s;2fSO4S2:!#57%!#5]$q!#\#3!sK$;O3S2<!sN+g00[3S2=!t27=!se6>O3S2?!se%g00\?!tv%\_Q15O1O2S2@g00]?S2!#6J5Q!s;2!sy%BO3S2C!t`/^MS2!#6M5Q!s;2!se%EO3S2F!#?E$_[S2G!sm+`5S2H!sm5S2IQ!s>2fSO4O3S2J!v[&2IQ16O3S2KO2S2LQ1=Q!s~-aES2M!s~7NQ!s>2!s~'O!s~'Ng00bRS2PO3S2QO2S2R!uo/c^S2S!uo7S!uo6TO3S2U!se/dlS2V!se7V!se6WO3S2X!se/f:S2Yg00gGS2Z!uV7[O1Q2YQ!sC2!su%\O1S2]O3S2^!sw+hRS2_Q!s]%_Q!sI%`O3S2aO2S2bO2S2cO2S2dO2S2eO2S2fO2S2gO2S2hO2S2iO2Q26Q10Q2:!#=z$2<Q2i!s:$5Q2;!s:&?Q2h!s:'>!s:&CQ2gQ26Q2@Q2B!s:&FQ2f!sN'E!s:&LQ2eg00i`S2jQ2JQ2K!sH&16O!~p$oQ2RQ2dQ2jQ2OQ2Q!sg'P!sE+UQ2c!s<'T!s}&XQ2b!s:'W!s:&^Q2a!s:']!uP&5Q2`O2!~_1!s$'i2:3HgrpB212:i2;4HinvpB012;i2<3Hst!s3$<f1f0O2!#EW/!s/&!#3{$i2=2Hz!s2$=!sRE>3Hio!s3$>!sS+1!sS;?4Hsrc!s4$?!sTE@3Hok!s3$@!sSEA3Her!s3$A!sSEB2Hm!s2$B!sR?!#Ep$C3Eis!sS$Ci2D2Hj!s2$Di2E3Hs!vE%Ei2F3Hr!#I2$Fi2G2!sX&G!s+$2o").
Qed.

(** [h_own] of a read handle from [rfacts], its own blocks and its file still empty. *)
Lemma h_own_read : forall Y C (g g' : G) s mo, rfacts g' -> look_rel g g' -> fd_rangeb (g_fd g) = true ->
  own_g (hblk (Some g') ++ Y) s mo -> rd_emptyb s (g_fd g) = true -> rd_offb s (g_fd g) = true ->
  h_own Y C (Some g') s mo.
Proof.
  intros Y C g g' s mo (Hm & Her & Hok & Hsrc & Hio & Hz & Hst & Hinv) (_ & _ & Efd & _) Hfd Ho He Hof.
  split; [exact Ho|]. apply h_ok_read_intro; try assumption; rewrite Efd; assumption.
Qed.

(** What gz_look keeps is a step of any [k >= 0]. *)
Lemma look_step : forall (g g' : G) k, 0 <= k -> look_rel g g' -> gz_step (Some g) (Some g') k.
Proof.
  intros g g' k Hk (_ & Em & Efd & _ & _ & _ & _ & Esk & Ese & Ep & _). split; [intros E; discriminate E|].
  intros g1 g1' E1 E2. injection E1 as <-. injection E2 as <-.
  split; [exact Em|]. split; [exact Efd|]. unfold gz_used. rewrite Esk, Ese, Ep. lia.
Qed.

(** gz_look on a read handle, on the read path's assertion [rd_at]: the buffers and inflate's state on first use,
    then the end of the file (eof set), or a fatal error. *)
Lemma gz_look_rd : forall Y (g : G) p s0, rfacts g -> fd_rangeb (g_fd g) = true ->
  mspec (rd_at Y g p s0) (gz_look gops gfuel g)
        (fun r s mo => rd_at Y (fst r) p s0 s mo /\ rfacts (fst r) /\ look_rel g (fst r)
                       /\ ((snd r = 0 /\ g_size (fst r) <> 0 /\ g_err (fst r) = g_err g /\ g_eof (fst r) <> 0)
                           (* zlib 1.4: the 'G' arm, GZIP with nothing read yet *)
                           \/ (snd r = 0 /\ g_size (fst r) <> 0 /\ g_err (fst r) = g_err g /\ g_how (fst r) = GZIP)
                           \/ (snd r = -1 /\ g_err (fst r) <> Z_OK /\ g_err (fst r) <> Z_BUF_ERROR))).
Proof.
  intros Y g p s0 Hrf Hfd.
  apply mspec_pointwise. intros s1 mo1 (Ho & Hrd & Hon & Hmv & Hof).
  pose proof Hrf as (Hm & Her & Hgok & Hsrc & Hio & Hz & _).
  pose proof (Her Hm) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13).
  set (F := gs_fds s1). set (FS := gs_fs s1).
  unfold gz_look. cbn [gbind gret gzops gmalloc gfree gfresh gi_init2].
  (* phase 1: the buffers and inflate's state *)
  eapply mspec_bind with (Q1 := fun x s mo => own_k (hblk (Some (fst x)) ++ Y) F FS s mo /\ look_rel g (fst x)
                                  /\ rfacts (fst x)
                                  /\ (snd x = 0 -> g_size (fst x) <> 0 /\ g_err (fst x) = g_err g)
                                  /\ (snd x <> 0 -> snd x = -1 /\ g_err (fst x) <> Z_OK /\ g_err (fst x) <> Z_BUF_ERROR)).
  { destruct (g_size g =? 0) eqn:Es0.
    2:{ apply mspec_ret. intros s mo [-> ->]. split; [apply own_k_intro; exact Ho|]. cbn [fst snd].
        split; [repeat split; try (left; reflexivity)|]. split; [exact Hrf|].
        split; [intros _; split; [apply Z.eqb_neq; exact Es0| reflexivity]| intros E; exfalso; apply E; reflexivity]. }
    apply Z.eqb_eq in Es0.
    assert (Hh0 : x_have (g_x g) = 0).
    { destruct (Z.eq_dec (x_have (g_x g)) 0) as [E|E]; [exact E|]. pose proof (A5 E) as H5. rewrite Es0 in H5.
      unfold gz_ok in Hgok. destruct Hgok as ((H1a & H1b) & (H2a & H2b) & _). lia. }
    assert (Hz0 : s_z (g_strm g) = ZNone) by exact (A10 Es0).
    assert (Hw0 : 0 <= g_want g) by lia.
    assert (Hwz : (g_want g =? 0) = false) by (apply Z.eqb_neq; lia).
    set (X := hblk (Some g) ++ Y).
    eapply mspec_bind with (Q1 := fun pi s mo => own_k (oblk pi ++ X) F FS s mo).
    { eapply mspec_pre; [apply (g_malloc_spec_k X (g_want g) F FS Hw0)|].
      intros s mo [-> ->]. apply own_k_intro. exact Ho. }
    intros pi.
    eapply mspec_bind with (Q1 := fun po s mo => own_k (oblk po ++ oblk pi ++ X) F FS s mo).
    { apply (g_malloc_spec_k (oblk pi ++ X) (g_want g * 2) F FS ltac:(lia)). }
    intros po.
    destruct pi as [i|]; [destruct po as [o|]|].
    - eapply mspec_bind; [apply g_fresh_spec|]. intros inb.
      eapply mspec_bind; [apply g_fresh_spec|]. intros outb.
      apply mspec_pointwise. intros s2 mo2 ((Hk & Hib & Hil) & Hob & Hol).
      eapply mspec_bind;
        [eapply mspec_pre; [apply (I_INIT_K (oblk (Some o) ++ oblk (Some i) ++ X) F FS)| intros s mo [-> ->]; exact Hk]|].
      intros [is|e].
      + apply mspec_ret. intros s mo (Hk2 & Hinv2). cbn [fst snd].
        assert (Hi : zlen inb = g_want g) by (unfold zlen; rewrite Hil; lia).
        assert (Ho' : zlen outb = g_want g * 2) by (unfold zlen; rewrite Hol; lia).
        destruct (rfacts_gb1 g i o inb outb is Hrf Es0 Hh0 Hob Hi Ho' Hinv2) as (Hrf1 & Hlr1).
        split.
        { eapply own_k_perm; [| exact Hk2]. unfold X. rewrite !hblk_eq.
          cbn [g_self g_size g_in g_out g_path g_msg g_strm s_z set_z set_src set_ain set_size set_out set_in set_strm
               b_ptr oblk zblk]. rewrite Es0, Hz0, Hwz. cbn [Z.eqb oblk zblk app].
          rewrite app_nil_r, <- app_assoc. apply perm_look. }
        split; [exact Hlr1|]. split; [exact Hrf1|].
        split; [intros _; split; [change (g_want g <> 0); lia| reflexivity]| intros E; exfalso; apply E; reflexivity].
      + (* inflateInit2 failed: both buffers freed, then gz_error on the handle with [size = 0] again *)
        eapply mspec_seq; [apply g_free_spec_k|]. intros _.
        eapply mspec_seq; [apply g_free_spec_k|]. intros _.
        destruct (rfacts_gb0 g i o inb outb Hrf Es0 Hh0 Hob) as (Hrf1 & Hlr1).
        eapply mspec_bind.
        { eapply mspec_pre; [apply (gz_error_m Y (set_size 0 (PLook.pl_gb g i o inb outb)) Z_MEM_ERROR
                                    (Some msg_out_of_memory) F FS A12)|].
          intros s mo Hk3. replace (hblk (Some (set_size 0 (PLook.pl_gb g i o inb outb)))) with (hblk (Some g))
            by (symmetry; rewrite !hblk_eq; rewrite Es0; reflexivity). exact Hk3. }
        intros g2. apply mspec_ret. intros s mo (Hk3 & Herr & Hmo2 & _). cbn [fst snd].
        destruct (rfacts_err _ g2 Hrf1 Hh0 Herr Hmo2) as (Hrf2 & Ee2 & Hlr2 & _).
        split; [exact Hk3|]. split; [exact (look_rel_trans _ _ _ Hlr1 Hlr2)|]. split; [exact Hrf2|].
        split; [intros E; discriminate E|]. intros _. rewrite Ee2.
        split; [reflexivity| unfold Z_MEM_ERROR, Z_OK, Z_BUF_ERROR; lia].
    - (* the second malloc failed *)
      eapply mspec_seq; [apply g_free_o_spec_k|]. intros _.
      eapply mspec_seq; [apply g_free_o_spec_k|]. intros _.
      eapply mspec_bind; [apply (gz_error_m Y g Z_MEM_ERROR (Some msg_out_of_memory) F FS A12)|].
      intros g2. apply mspec_ret. intros s mo (Hk3 & Herr & Hmo2 & _). cbn [fst snd].
      destruct (rfacts_err g g2 Hrf Hh0 Herr Hmo2) as (Hrf2 & Ee2 & Hlr2 & _).
      split; [exact Hk3|]. split; [exact Hlr2|]. split; [exact Hrf2|].
      split; [intros E; discriminate E|]. intros _. rewrite Ee2.
      split; [reflexivity| unfold Z_MEM_ERROR, Z_OK, Z_BUF_ERROR; lia].
    - (* the first malloc failed *)
      eapply mspec_seq; [apply g_free_o_spec_k|]. intros _.
      eapply mspec_seq; [apply g_free_o_spec_k|]. intros _.
      eapply mspec_bind; [apply (gz_error_m Y g Z_MEM_ERROR (Some msg_out_of_memory) F FS A12)|].
      intros g2. apply mspec_ret. intros s mo (Hk3 & Herr & Hmo2 & _). cbn [fst snd].
      destruct (rfacts_err g g2 Hrf Hh0 Herr Hmo2) as (Hrf2 & Ee2 & Hlr2 & _).
      split; [exact Hk3|]. split; [exact Hlr2|]. split; [exact Hrf2|].
      split; [intros E; discriminate E|]. intros _. rewrite Ee2.
      split; [reflexivity| unfold Z_MEM_ERROR, Z_OK, Z_BUF_ERROR; lia]. }
  (* phase 2 (zlib 1.4, gzread.c 1.4 l.121-177): 'G' (direct -1) or a later member (junk 0) skip the header test;
     else the header bytes are loaded.  The file is empty, so nothing is read *)
  intros [g1 r1]. cbn [fst snd]. apply mspec_pointwise. intros s mo ((Ho1 & E1 & E2) & Hlr1 & Hrf1 & H0 & H1).
  pose proof Hlr1 as (_ & _ & Efd & _).
  destruct (ghost_same_facts s1 s (g_fd g) p E1 E2 Hrd Hon) as (He1 & Hon1 & Hmv1).
  pose proof (gmove_trans _ _ _ _ _ Hmv Hmv1) as Hmv2.
  assert (Hrd1 : rd_at Y g1 p s0 s mo).
  { split; [exact Ho1|]. rewrite Efd. split; [exact He1|]. split; [exact Hon1|].
    split; [exact Hmv2| exact (offb_same s1 s (g_fd g) E1 Hof)]. }
  destruct (r1 =? -1) eqn:Er.
  { apply Z.eqb_eq in Er. subst r1. apply mspec_ret. intros s' mo' [-> ->]. cbn [fst snd].
    split; [exact Hrd1|]. split; [exact Hrf1|]. split; [exact Hlr1|].
    right. right. split; [reflexivity|]. destruct (H1 ltac:(discriminate)) as (_ & Hf). exact Hf. }
  apply Z.eqb_neq in Er.
  assert (Er0 : r1 = 0) by (destruct (Z.eq_dec r1 0) as [E|E]; [exact E| exfalso; exact (Er (proj1 (H1 E)))]).
  subst r1. destruct (H0 eq_refl) as (Hsz1 & Eerr1).
  pose proof Hrf1 as (Hm1 & Her1 & _).
  pose proof (Her1 Hm1) as (_ & _ & Hain1 & _ & _ & _ & _ & _ & _ & _ & B11 & _ & _ & Hjk & _).
  (* gz_avail on g1 at the empty file: an error already, eof already, or the read of 0 bytes *)
  assert (AV : mspec (fun s' mo' => s' = s /\ mo' = mo) (gz_avail gops gfuel g1)
    (fun x s' mo' => rd_at Y (fst x) p s0 s' mo' /\ rfacts (fst x) /\ look_rel g (fst x)
       /\ s_ain (g_strm (fst x)) = 0
       /\ ((snd x = 0 /\ g_size (fst x) <> 0 /\ g_err (fst x) = g_err g /\ g_eof (fst x) <> 0)
           \/ (snd x = -1 /\ g_err (fst x) <> Z_OK /\ g_err (fst x) <> Z_BUF_ERROR)))).
  { eapply mspec_conseq.
    - apply (gz_avail_m dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end
               i_init2 i_inflate i_reset i_end gfuel Y g1 p s0 ltac:(pose proof fuel_pos; lia) Hm1 Her1 Hsz1
               ltac:(rewrite Efd; exact Hfd)).
    - intros s' mo' [-> ->]. exact Hrd1.
    - intros [ga ra] s' mo' Hav. cbn [fst snd] in Hav |- *.
      destruct Hav as [(-> & -> & Hn1 & Hn2 & Hrd')|[(-> & -> & Heof & Hrd')|(-> & -> & Hrd')]].
      + split; [exact Hrd'|]. split; [exact Hrf1|]. split; [exact Hlr1|]. split; [exact Hain1|].
        right. split; [reflexivity| split; assumption].
      + split; [exact Hrd'|]. split; [exact Hrf1|]. split; [exact Hlr1|]. split; [exact Hain1|].
        left. split; [reflexivity|]. split; [exact Hsz1|]. split; [exact Eerr1| exact Heof].
      + destruct (rfacts_after g1 Hrf1) as (Hrfa & Hlra).
        split; [exact (rd_at_same dblocks iblocks Y g1 _ p s0 s' mo' (hblk_pa_after dblocks iblocks g1) eq_refl Hrd')|].
        split; [exact Hrfa|]. split; [exact (look_rel_trans _ _ _ Hlr1 Hlra)|]. split; [reflexivity|].
        left. split; [reflexivity|]. split; [exact Hsz1|]. split; [exact Eerr1| change (1 <> 0); lia]. }
  destruct ((g_direct g1 =? -1) || (g_junk g1 =? 0)) eqn:Edj.
  - destruct ((g_junk g1 =? 0) && (s_ain (g_strm g1) =? 0)) eqn:Ejk.
    + (* a later member: wait for input; the file is empty, so gz_look stops with eof set, or an error *)
      eapply mspec_bind with (Q1 := fun x s' mo' => snd x = true /\
          (rd_at Y (fst (fst x)) p s0 s' mo' /\ rfacts (fst (fst x)) /\ look_rel g (fst (fst x))
           /\ ((snd (fst x) = 0 /\ g_size (fst (fst x)) <> 0 /\ g_err (fst (fst x)) = g_err g
                /\ g_eof (fst (fst x)) <> 0)
               \/ (snd (fst x) = 0 /\ g_size (fst (fst x)) <> 0 /\ g_err (fst (fst x)) = g_err g
                   /\ g_how (fst (fst x)) = GZIP)
               \/ (snd (fst x) = -1 /\ g_err (fst (fst x)) <> Z_OK /\ g_err (fst (fst x)) <> Z_BUF_ERROR)))).
      2:{ intros [[g2 r2] stop]. cbn [fst snd]. apply mspec_pointwise. intros s' mo' (-> & HQ). cbv beta iota.
          apply mspec_ret. intros s'' mo'' [-> ->]. exact HQ. }
      eapply mspec_bind; [exact AV|].
      intros [ga ra]. apply mspec_pointwise. intros s' mo' (Hrd' & Hrf' & Hlr' & Hain' & Hres). cbn [fst snd] in *.
      destruct Hres as [(-> & Hsz' & Eerr' & Heof')|(-> & Hn1 & Hn2)].
      * cbn [Z.eqb Pos.eqb]. rewrite Hain'. cbn [Z.eqb]. apply mspec_ret. intros s'' mo'' [-> ->]. cbn [fst snd].
        split; [reflexivity|]. split; [exact Hrd'|]. split; [exact Hrf'|]. split; [exact Hlr'|].
        left. split; [reflexivity|]. split; [exact Hsz'|]. split; [exact Eerr'| exact Heof'].
      * cbn [Z.eqb Pos.eqb]. apply mspec_ret. intros s'' mo'' [-> ->]. cbn [fst snd].
        split; [reflexivity|]. split; [exact Hrd'|]. split; [exact Hrf'|]. split; [exact Hlr'|].
        right. right. split; [reflexivity| split; assumption].
    + (* 'G' at the first member (junk -1): straight to GZIP, the inflate state reset *)
      assert (Hj1 : g_junk g1 = -1).
      { destruct Hjk as [Hj|Hj]; [exact Hj|]. exfalso. rewrite Hj, Hain1 in Ejk. discriminate Ejk. }
      destruct (B11 Hsz1) as (is & Eis).
      eapply mspec_bind with (Q1 := fun x s' mo' => x = (g1, 0, false) /\ s' = s /\ mo' = mo).
      { apply mspec_ret. intros s' mo' [-> ->]. auto. }
      intros x. apply mspec_pointwise. intros s' mo' (-> & -> & ->). cbv beta iota. rewrite Eis. cbv iota.
      apply mspec_ret. intros s'' mo'' [-> ->]. cbn [fst snd].
      destruct (rfacts_reset g1 is Hrf1 Hsz1 Hj1 Eis) as (Hrfz & Hlrz).
      split; [exact (rd_at_same dblocks iblocks Y g1 _ p s0 s mo (hblk_reset g1 is Eis) eq_refl Hrd1)|].
      split; [exact Hrfz|]. split; [exact (look_rel_trans _ _ _ Hlr1 Hlrz)|].
      right. left. split; [reflexivity|]. split; [exact Hsz1|]. split; [exact Eerr1| reflexivity].
  - (* auto-detect at the first member: the header bytes are loaded, and there are none *)
    eapply mspec_bind; [exact AV|].
    intros [ga ra]. apply mspec_pointwise. intros s' mo' (Hrd' & Hrf' & Hlr' & Hain' & Hres). cbn [fst snd] in *.
    destruct Hres as [(-> & Hsz' & Eerr' & Heof')|(-> & Hn1 & Hn2)].
    + cbn [Z.eqb Pos.eqb]. rewrite Hain'. cbn [Z.eqb orb]. apply mspec_ret. intros s'' mo'' [-> ->]. cbn [fst snd].
      split; [exact Hrd'|]. split; [exact Hrf'|]. split; [exact Hlr'|].
      left. split; [reflexivity|]. split; [exact Hsz'|]. split; [exact Eerr'| exact Heof'].
    + cbn [Z.eqb Pos.eqb]. apply mspec_ret. intros s'' mo'' [-> ->]. cbn [fst snd].
      split; [exact Hrd'|]. split; [exact Hrf'|]. split; [exact Hlr'|].
      right. right. split; [reflexivity| split; assumption].
Qed.

(** A read handle's facts from [h_own]: [rfacts], its fd in range and its file empty. *)
Lemma rfacts_of_h_ok : forall s (g : G) C, h_ok dsinv obound s (Some g) C -> g_mode g = GZ_READ ->
  rfacts g /\ fd_rangeb (g_fd g) = true /\ rd_emptyb s (g_fd g) = true.
Proof.
  intros s g C Hok Hm.
  destruct (h_ok_Some _ _ _ _ _ Hok) as (Hsrc & _ & Her & _ & Hgok & Hz & (Hfd & _ & Hrd)).
  pose proof (Her Hm) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & A10 & A11 & _).
  destruct (Hrd Hm) as (He & _ & Hst).
  split; [| split; [exact Hfd| exact He]].
  split; [exact Hm|]. split; [exact Her|]. split; [exact Hgok|]. split; [exact Hsrc|].
  unfold z_ok in Hz. split; [exact (proj1 (proj2 (proj2 Hz)))|].
  split; [| split; [exact Hst| exact (proj2 (proj2 (proj2 (proj2 (proj2 Hz)))) Hm)]]. intros d Ed.
  destruct (Z.eq_dec (g_size g) 0) as [E0|E0]; [rewrite (A10 E0) in Ed; discriminate Ed|].
  destruct (A11 E0) as (i & Ei). rewrite Ei in Ed. discriminate Ed.
Qed.

(** R1: a read handle's fd offset below 2^62, from [h_ok]. *)
Lemma offb_of_h_ok : forall s (g : G) C, h_ok dsinv obound s (Some g) C -> g_mode g = GZ_READ ->
  rd_offb s (g_fd g) = true.
Proof.
  intros s g C Hok Hm. destruct (h_ok_Some _ _ _ _ _ Hok) as (_ & _ & _ & _ & _ & _ & (_ & _ & Hrd)).
  exact (proj1 (proj2 (Hrd Hm))).
Qed.

(** gz_look on a read handle, at [h_own]. *)
Lemma gz_look_m : forall Y C (g : G) p s0, g_mode g = GZ_READ -> fd_on s0 (g_fd g) p ->
  mspec (fun s mo => s = s0 /\ h_own Y C (Some g) s mo) (gz_look gops gfuel g)
        (fun r s mo => h_own Y C (Some (fst r)) s mo /\ look_rel g (fst r) /\ gmove (g_fd g) p s0 s
                       /\ fd_on s (g_fd g) p).
Proof.
  intros Y C g p s0 Hm Hon.
  apply mspec_pointwise. intros s1 mo1 [-> (Ho & Hok)].
  destruct (rfacts_of_h_ok s0 g C Hok Hm) as (Hrf & Hfd & Hrd).
  pose proof (offb_of_h_ok s0 g C Hok Hm) as Hof.
  eapply mspec_conseq; [apply (gz_look_rd Y g p s0 Hrf Hfd)| |].
  - intros s mo [-> ->]. split; [exact Ho|]. split; [exact Hrd|]. split; [exact Hon|].
    split; [apply gmove_refl| exact Hof].
  - intros r s mo ((Ho' & He' & Hon' & Hmv' & Hof') & Hrf' & Hlr & _). pose proof Hlr as (_ & _ & Efd & _).
    rewrite Efd in He', Hon', Hmv', Hof'.
    split; [exact (h_own_read Y C g (fst r) s mo Hrf' Hlr Hfd Ho' He' Hof')|].
    split; [exact Hlr|]. split; [exact Hmv'| exact Hon'].
Qed.

(** zlib 1.4's gz_skip_have with nothing in [out] is the handle itself (by gz_ok's seek law). *)
Lemma skip_have0 : forall g : G, x_have (g_x g) = 0 -> 0 <= g_skip g ->
  g_seek g = (if g_skip g =? 0 then 0 else 1) -> gz_skip_have g = g.
Proof.
  intros g Hh Hk Hs. unfold gz_skip_have. cbv zeta. rewrite Hh.
  replace (0 >? g_skip g) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; lia).
  change (if false then g_skip g else 0) with 0.
  rewrite Z.sub_0_r, !Z.add_0_r. unfold set_skip14. rewrite <- Hs.
  destruct g as [gself [gh gn gp] gmode gfd gpath gsize gwant gin gout gdirect gjunk ghow gagain gstart geof gpast
                 glevel gstrategy greset gskip gseek gerr gmsg gstrm].
  cbn [g_x x_have] in Hh. subst gh. reflexivity.
Qed.

(** gzdirect: gz_look first on a read handle in LOOK with nothing in [out]. *)
Lemma gzdirect_m : gzdirect_s dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                     d_params d_end i_init2 i_inflate i_reset i_end gfuel.
Proof.
  unfold gzdirect_s, api_s. intros Y C f p s0 Hroom Hlow Hon Hcap.
  destruct f as [g|].
  2:{ cbn [gzdirect gret gzops]. apply mspec_ret. intros s mo [-> H]. exact (post_same Y C None p s0 mo 0 ltac:(lia) H). }
  unfold gzdirect. cbn [gret gbind gzops].
  destruct ((g_mode g =? GZ_READ) && (g_how g =? LOOK) && (x_have (g_x g) =? 0)) eqn:Ec.
  2:{ eapply mspec_bind with (Q1 := fun g0 s mo => g0 = g /\ s = s0 /\ h_own Y C (Some g) s mo).
      { apply mspec_ret. intros s mo [-> H]. auto. }
      intros g0. apply mspec_ret. intros s mo (-> & -> & H). exact (post_same Y C (Some g) p s0 mo 0 ltac:(lia) H). }
  apply andb_true_iff in Ec as (Ec & Eh). apply andb_true_iff in Ec as (Em & _). apply Z.eqb_eq in Em.
  apply Z.eqb_eq in Eh.
  eapply mspec_bind with (Q1 := fun g0 s mo => h_own Y C (Some g0) s mo /\ look_rel g g0 /\ gmove (g_fd g) p s0 s).
  { eapply mspec_bind; [apply (gz_look_m Y C g p s0 Em (Hon g eq_refl))|].
    intros [g' r]. apply mspec_ret. intros s mo (H & Hlr & Hmv & _). cbn [fst].
    (* zlib 1.4: gz_skip_have on what gz_look buffered, which is nothing *)
    assert (Eg : gz_skip_have g' = g').
    { destruct (h_ok_Some _ _ _ _ _ (proj2 H)) as (_ & _ & _ & _ & Hgok' & _).
      pose proof (gz_ok_seek g' Hgok') as Hse'.
      assert (Hsk' : 0 <= g_skip g') by (unfold gz_ok in Hgok'; tauto).
      apply skip_have0; [| exact Hsk'| exact Hse'].
      destruct Hlr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E11). rewrite E11. exact Eh. }
    rewrite Eg. exact (conj H (conj Hlr Hmv)). }
  intros g0. apply mspec_ret. intros s mo (H & Hlr & Hmv).
  split; [exact H|]. split; [exact (look_step g g0 0 ltac:(lia) Hlr)|].
  split; [intros g1 g1' E1 _ Hw; injection E1 as <-; rewrite Em in Hw; discriminate Hw|].
  split; [intros g1 E1; injection E1 as <-; exact Hmv| intros E; discriminate E].
Qed.

(** gzoffset: lseek(fd, 0, SEEK_CUR); the handle as it was. *)
Lemma gzoffset_m : gzoffset_s dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                     d_params d_end i_init2 i_inflate i_reset i_end.
Proof.
  unfold gzoffset_s, api_s. intros Y C f p s0 Hroom Hlow Hon Hcap.
  destruct f as [g|].
  2:{ cbn [gzoffset gzoffset64 gret gzops]. apply mspec_ret. intros s mo [-> H].
      exact (post_same Y C None p s0 mo 0 ltac:(lia) H). }
  unfold gzoffset, gzoffset64. cbn [gret gbind gzops].
  destruct (not_rw g) eqn:Enrw.
  { apply mspec_ret. intros s mo [-> H]. exact (post_same Y C (Some g) p s0 mo 0 ltac:(lia) H). }
  apply mspec_pointwise. intros s1 mo1 [-> (Ho & Hok)].
  destruct (h_ok_Some _ _ _ _ _ Hok) as (_ & _ & _ & Hm & _ & _ & (Hfd & HW & HR)).
  assert (Hrw : rd_emptyb s0 (g_fd g) = true \/ wr_roomb s0 (g_fd g) 0 = true)
    by (destruct Hm as [Hm|Hm]; [left; exact (proj1 (HR Hm))| right; exact (proj1 (HW Hm))]).
  destruct (seek_cur0 s0 (g_fd g) p Hfd (Hon g eq_refl) Hrw) as (Hok0 & Hres).
  assert (HP : forall s mo, own_g (hblk (Some g) ++ Y) s mo -> (exists v, lseek_res_g s0 (g_fd g) 0 SEEK_CUR v s) ->
     h_own Y C (Some g) s mo /\ gz_step (Some g) (Some g) 0 /\ w_grow obound wcost s0 s (Some g) (Some g) 0
     /\ (forall g', Some g = Some g' -> gmove (g_fd g') p s0 s)
     /\ (Some g = None -> Some g = None /\ gs_fds s = gs_fds s0 /\ gs_fs s = gs_fs s0)).
  { intros s mo Ho' (v & Hv). destruct (Hres v s Hv) as (Hmv & _ & HR' & HW' & Hfl & HO').
    split.
    { split; [exact Ho'|]. apply (h_ok_file dsinv obound s0 s g C Hok). split; [exact Hfd|]. split.
      - intros Hw. destruct (HW Hw) as (W1 & W2 & W3). split; [exact (HW' W1)|]. rewrite Hfl. split; assumption.
      - intros Hrd. destruct (HR Hrd) as (R1 & R2 & R3). split; [exact (HR' R1)| split; [exact (HO' R2)| exact R3]]. }
    split; [apply gz_step_same; lia|].
    split; [intros g1 g1' E1 E2 _; injection E1 as <-; injection E2 as <-; rewrite Hfl; pose proof (WC_nn 0 ltac:(lia)); lia|].
    split; [intros g1 E1; injection E1 as <-; exact Hmv| intros E; discriminate E]. }
  unfold c_lseek. cbn [gbind gret gzops gsys_lseek].
  eapply mspec_bind with (Q1 := fun _ s mo => own_g (hblk (Some g) ++ Y) s mo
                                              /\ exists v, lseek_res_g s0 (g_fd g) 0 SEEK_CUR v s).
  { eapply mspec_bind; [eapply mspec_pre; [apply (g_sys_lseek_spec (hblk (Some g) ++ Y) (g_fd g) 0 SEEK_CUR s0)|]|].
    - intros s mo [-> ->]. split; [reflexivity|]. split; [exact Ho| exact Hok0].
    - intros v. apply mspec_ret. intros s mo (Ho' & Hv). split; [exact Ho'| exists v; exact Hv]. }
  intros r. destruct r as [o|e]; apply mspec_ret; intros s mo (Ho' & Hv); exact (HP s mo Ho' Hv).
Qed.

(** gzbuffer: a new [want] before the first allocation (for a size below 2^30: a read handle keeps [er_api]'s
    [want < 2^30]; the harness passes a byte). *)
Lemma gzbuffer_m : gzbuffer_s dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                     d_params d_end i_init2 i_inflate i_reset i_end.
Proof.
  unfold gzbuffer_s. intros sz Hsz. unfold api_s. intros Y C f p s0 Hroom Hlow Hon Hcap.
  destruct f as [g|].
  2:{ cbn [gzbuffer gret gzops]. apply mspec_ret. intros s mo [-> H]. exact (post_same Y C None p s0 mo 0 ltac:(lia) H). }
  unfold gzbuffer. cbn [gret gzops].
  destruct (not_rw g) eqn:Enrw.
  { apply mspec_ret. intros s mo [-> H]. exact (post_same Y C (Some g) p s0 mo 0 ltac:(lia) H). }
  destruct (negb (g_size g =? 0)) eqn:Es.
  { apply mspec_ret. intros s mo [-> H]. exact (post_same Y C (Some g) p s0 mo 0 ltac:(lia) H). }
  destruct (sz >=? 2 ^ 31) eqn:Eb.
  { apply mspec_ret. intros s mo [-> H]. exact (post_same Y C (Some g) p s0 mo 0 ltac:(lia) H). }
  apply negb_false_iff, Z.eqb_eq in Es. rewrite Z.geb_leb, Z.leb_gt in Eb.
  apply mspec_ret. intros s mo [-> (Ho & Hok)]. cbn [hd1 fst].
  destruct (h_ok_Some _ _ _ _ _ Hok) as (Hsrc & Hwr & Her & Hm & Hgok & Hz & Hf).
  assert (Eb' : hblk (Some (set_want (Z.max sz 8) g)) = hblk (Some g)) by (rewrite !hblk_eq; reflexivity).
  assert (Eob : obound (set_want (Z.max sz 8) g) = obound g) by (apply OB_frame; reflexivity).
  split.
  { split; [rewrite Eb'; exact Ho|]. apply h_ok_intro.
    - exact Hsrc.
    - (* zlib 1.4: wr_api's size / want clause holds with size 0 *)
      intros Hw. destruct (Hwr Hw) as (W1 & W2 & W3 & W4 & W5 & W6 & _).
      refine (conj W1 (conj W2 (conj W3 (conj W4 (conj W5 (conj W6 _)))))). left. exact Es.
    - unfold er_api in *. intros Hrd. destruct (Her Hrd) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13).
      cbn [g_how g_direct g_strm g_eof g_x g_size g_want g_fd g_err g_msg g_out set_want].
      repeat (split; [assumption|]). split; [left; exact Es|]. split; [lia|]. repeat (split; [assumption|]). exact A13.
    - exact Hm.
    - unfold gz_ok in *. cbn [set_want g_x g_mode g_fd g_size g_want g_direct g_how g_start g_eof g_past g_level
                              g_strategy g_reset g_skip g_seek g_err g_strm g_in g_out g_path].
      destruct Hgok as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 &
                        O18 & O19 & O20 & O21 & O22 & O23 & O24 & O25 & ?Hag).
      unfold out_live in *. cbn [set_want g_size g_mode g_direct g_out].
      repeat (split; [assumption|]). split; [lia|]. repeat (split; [assumption|]). first [exact O25 | assumption].
    - destruct Hz as (Z1 & Z2 & Z3 & _ & Z5). split; [exact Z1|]. split; [exact Z2|]. split; [exact Z3|].
      split; [left; exact Es| exact Z5].
    - unfold h_file in *. destruct Hf as (F1 & F2 & F3). split; [exact F1|]. split; [| exact F3].
      intros Hw. destruct (F2 Hw) as (G1 & G2 & G3). split; [exact G1|]. split; [| exact G3].
      rewrite Eob. exact G2. }
  split.
  { split; [intros E; discriminate E|]. intros g1 g2 E3 E4. injection E3 as <-. injection E4 as <-.
    split; [reflexivity|]. split; [reflexivity|]. unfold gz_used. cbn. lia. }
  split.
  { intros g1 g2 E3 E4 Hw. injection E3 as <-. injection E4 as <-.
    rewrite Eob. pose proof (WC_nn 0 ltac:(lia)). cbn [g_fd set_want]. lia. }
  split; [intros g1 _; apply gmove_refl| intros E; discriminate E].
Qed.

(** gz_error(state, err, NULL) owning only the message's block of the handle's (gzclose_r calls it with the
    buffers and inflate's state already freed). *)
Lemma gz_error_none_k : forall X (g : G) err F FS, msg_ok g ->
  mspec (own_k (oblk (option_map fst (g_msg g)) ++ X) F FS) (gz_error gops g err None)
        (fun g' s mo => own_k X F FS s mo /\ g_self g' = g_self g /\ g_path g' = g_path g /\ g_fd g' = g_fd g).
Proof.
  intros X g err F FS Hmo. unfold gz_error. cbn [gbind gret gfree gmalloc gzops].
  eapply mspec_bind with (Q1 := fun g1 s mo => own_k X F FS s mo /\ g1 = set_msg None g).
  - destruct (g_msg g) as [[p bs]|] eqn:Em.
    + assert (Hne : g_err g <> Z_MEM_ERROR) by (intros E; pose proof (Hmo E) as E'; congruence).
      replace (negb (g_err g =? Z_MEM_ERROR)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hne); reflexivity).
      cbv iota. eapply mspec_seq; [apply (g_free_spec_k X p F FS)|].
      intros _. apply mspec_ret. intros s mo H. split; [exact H| reflexivity].
    + apply mspec_ret. intros s mo H. split; [exact H|]. rewrite <- Em. symmetry. apply set_msg_same.
  - intros g1. apply mspec_pure. intros ->. cbv zeta. apply mspec_ret. intros s mo H.
    split; [exact H|]. destruct ((err =? Z_OK) || (err =? Z_BUF_ERROR)); repeat split.
Qed.

(** gzclose_r, the read arm of gzclose: inflate's state and the buffers freed, then the message, the path, the fd
    closed (lps removes its entry) and the handle. *)
Lemma gzclose_r_m : gzclose_r_s dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                      d_params d_end i_init2 i_inflate i_reset i_end.
Proof.
  unfold gzclose_r_s, gzclose_arm_s. intros Y C g p s0 Hm Hon Hcap.
  unfold gzclose_r. cbn [gret gbind gfree gzops gi_end].
  replace (negb (g_mode g =? GZ_READ)) with false by (rewrite Hm; reflexivity). cbv iota.
  apply mspec_pointwise. intros s1 mo1 [-> (Ho & Hok)].
  destruct (h_ok_Some _ _ _ _ _ Hok) as (_ & _ & Her & _ & _ & Hzk & (Hfd & _ & _)).
  pose proof (Her Hm) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & A10 & A11 & A12 & _).
  destruct Hon as (e & He & Hp).
  set (F := gs_fds s0). set (FS := gs_fs s0).
  (* inflate's state and the buffers *)
  eapply mspec_seq with
    (R := own_k (fst (g_self g) :: fst (fst (g_path g)) :: oblk (option_map fst (g_msg g)) ++ Y) F FS).
  { destruct (negb (g_size g =? 0)) eqn:Es.
    - apply negb_true_iff, Z.eqb_neq in Es. destruct (A11 Es) as (is & Ez). rewrite Ez. cbv iota.
      eapply mspec_seq.
      { eapply mspec_seq.
        { eapply mspec_pre; [apply (I_END_K (oblk (b_ptr (g_out g)) ++ oblk (b_ptr (g_in g))
                                              ++ fst (g_self g) :: fst (fst (g_path g))
                                              :: oblk (option_map fst (g_msg g)) ++ Y) F FS is
                                              (proj2 (proj2 (proj2 (proj2 (proj2 Hzk)))) Hm is Ez))|].
          intros s mo [-> ->]. eapply own_k_perm; [| apply own_k_intro; exact Ho].
          rewrite hblk_eq. replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Es).
          rewrite Ez. cbn [zblk]. apply perm_close_big. }
        intros _. apply mspec_ret. intros s mo H. exact H. }
      intros _. eapply mspec_seq; [apply g_free_o_spec_k|]. intros _. apply g_free_o_spec_k.
    - apply negb_false_iff, Z.eqb_eq in Es. apply mspec_ret. intros s mo [-> ->].
      eapply own_k_perm; [| apply own_k_intro; exact Ho].
      rewrite hblk_eq, Es, (A10 Es). cbn [Z.eqb zblk app]. rewrite app_nil_r. apply Permutation_refl. }
  intros _. cbv zeta.
  (* gz_error(state, Z_OK, NULL): the message *)
  eapply mspec_bind with (Q1 := fun g1 s mo => own_k (fst (g_self g) :: fst (fst (g_path g)) :: Y) F FS s mo
                                               /\ g_self g1 = g_self g /\ g_path g1 = g_path g /\ g_fd g1 = g_fd g).
  { eapply mspec_pre; [apply (gz_error_none_k (fst (g_self g) :: fst (fst (g_path g)) :: Y) g Z_OK F FS A12)|].
    intros s mo Hk. eapply own_k_perm; [| exact Hk].
    exact (Permutation_app_swap_app [fst (g_self g); fst (fst (g_path g))] (oblk (option_map fst (g_msg g))) Y). }
  intros g1. apply mspec_pointwise. intros s2 mo2 ((Hk2 & E1 & E2) & Esf & Epa & Efd).
  rewrite Epa, Efd, Esf.
  (* the path *)
  eapply mspec_seq; [eapply mspec_pre; [apply (g_free_spec_k (fst (g_self g) :: Y) (fst (g_path g)) F FS)|]|].
  { intros s mo [-> ->]. eapply own_k_perm; [apply perm_swap|]. split; [exact Hk2| split; assumption]. }
  intros _.
  (* close(fd) *)
  unfold c_close. cbn [gbind gret gzops gsys_close].
  eapply mspec_bind with (Q1 := fun _ s mo => own_g (fst (g_self g) :: Y) s mo
                                              /\ gs_fds s = fd_remove F (wz (g_fd g)) /\ gs_fs s = FS).
  { apply mspec_pointwise. intros s3 mo3 (Hk3 & E31 & E32).
    eapply mspec_bind; [eapply mspec_pre; [apply (g_sys_close_open (fst (g_self g) :: Y) (g_fd g) s3 e Hfd)|]|].
    - unfold gfd. rewrite E31. exact He.
    - intros s mo [-> ->]. split; [reflexivity| exact Hk3].
    - intros r. cbv zeta. apply mspec_ret. intros s mo (Hk4 & ->). split; [exact Hk4|].
      unfold close_ghost. cbn [set_ghost gs_fds gs_fs]. rewrite E31, E32. split; reflexivity. }
  (* the handle *)
  intros rc. apply mspec_pointwise. intros s4 mo4 (Hk4 & E41 & E42).
  eapply mspec_seq; [eapply mspec_pre; [apply (g_free_spec_k Y (g_self g) (gs_fds s4) (gs_fs s4))|]|].
  { intros s mo [-> ->]. split; [exact Hk4| split; reflexivity]. }
  intros _. apply mspec_ret. intros s mo (Hk5 & E51 & E52).
  split; [exact Hk5|]. split; [rewrite E51, E41; reflexivity| left; rewrite E52, E42; reflexivity].
Qed.


(* ------------------------------------------------------------------------- *)
(* gz_fetch, gz_skip, gz_read on a read handle                               *)
(* ------------------------------------------------------------------------- *)

(** What the read path keeps of a read handle: the blocks' owners, the mode, the fd, a pending seek, and the
    position (never lowered). *)
Definition rdrel (g g' : G) : Prop :=
  g_self g' = g_self g /\ g_mode g' = g_mode g /\ g_fd g' = g_fd g /\ g_path g' = g_path g /\ g_seek g' = g_seek g
  /\ x_pos (g_x g) <= x_pos (g_x g').

Lemma rdrel_refl : forall g : G, rdrel g g.
Proof. intros g. repeat split. lia. Qed.

Lemma rdrel_trans : forall g1 g2 g3 : G, rdrel g1 g2 -> rdrel g2 g3 -> rdrel g1 g3.
Proof.
  intros g1 g2 g3 (E1 & E2 & E3 & E4 & E5 & E6) (F1 & F2 & F3 & F4 & F5 & F6).
  split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [congruence| lia].
Qed.

Lemma look_rdrel : forall g g' : G, look_rel g g' -> rdrel g g'.
Proof.
  intros g g' (E1 & E2 & E3 & E4 & _ & _ & _ & _ & E9 & E10 & _).
  split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [exact E4|]. split; [exact E9| lia].
Qed.

Lemma upd_pos : forall (g : G) k, x_pos (g_x (PRead.pr_upd g k)) = x_pos (g_x g) + k.
Proof. reflexivity. Qed.

Lemma upd_have : forall (g : G) k, x_have (g_x (PRead.pr_upd g k)) = x_have (g_x g) - k.
Proof. reflexivity. Qed.

Lemma upd_rdrel : forall (g : G) k, 0 <= k -> rdrel g (PRead.pr_upd g k).
Proof. intros g k Hk. repeat split. rewrite upd_pos. lia. Qed.

Lemma past_rdrel : forall g : G, rdrel g (set_past 1 g).
Proof. intros g. repeat split. change (x_pos (g_x g) <= x_pos (g_x g)). lia. Qed.

Lemma hblk_upd : forall (g : G) k, hblk (Some (PRead.pr_upd g k)) = hblk (Some g).
Proof. intros g k. rewrite !hblk_eq. reflexivity. Qed.

Lemma rd_at_upd : forall Y (g : G) k p s0 s mo, rd_at Y g p s0 s mo -> rd_at Y (PRead.pr_upd g k) p s0 s mo.
Proof. intros Y g k p s0 s mo H. exact (rd_at_same dblocks iblocks Y g _ p s0 s mo (hblk_upd g k) eq_refl H). Qed.

Lemma rd_at_past : forall Y (g : G) p s0 s mo, rd_at Y g p s0 s mo -> rd_at Y (set_past 1 g) p s0 s mo.
Proof.
  intros Y g p s0 s mo H. refine (rd_at_same dblocks iblocks Y g _ p s0 s mo _ eq_refl H).
  rewrite !hblk_eq. reflexivity.
Qed.

Lemma rd_at_seek0 : forall Y (g : G) p s0 s mo, rd_at Y g p s0 s mo -> rd_at Y (set_seek 0 g) p s0 s mo.
Proof.
  intros Y g p s0 s mo H. refine (rd_at_same dblocks iblocks Y g _ p s0 s mo _ eq_refl H).
  rewrite !hblk_eq. reflexivity.
Qed.

Lemma rfacts_upd : forall (g : G) k, rfacts g -> 0 < k <= x_have (g_x g) -> x_pos (g_x g) + k <= POS_MAX ->
  rfacts (PRead.pr_upd g k).
Proof.
  intros g k (Hm & Her & Hok & Hsrc & Hio & Hz) Hk Hp.
  assert (Hgr : GzReadContracts.gz_er (Some g))
    by (apply GzReadContracts.gz_er_api; intros g' E; injection E as <-; exact Her).
  pose proof (Her Hm) as (_ & _ & _ & _ & A5 & _).
  split; [exact Hm|]. split; [exact (proj1 (GzReadContracts.gz_er_api _) (PRead.pr_upd_er g k Hgr Hm Hk) _ eq_refl)|].
  split; [exact (PRead.pr_upd_ok g k Hok A5 Hk Hp)|]. split; [exact Hsrc|]. split; [exact Hio| exact Hz].
Qed.

Lemma rfacts_past : forall g : G, rfacts g -> rfacts (set_past 1 g).
Proof.
  intros g (Hm & Her & Hok & Hsrc & Hio & Hz).
  assert (Hgr : GzReadContracts.gz_er (Some g))
    by (apply GzReadContracts.gz_er_api; intros g' E; injection E as <-; exact Her).
  split; [exact Hm|]. split; [exact (proj1 (GzReadContracts.gz_er_api _) (PRead.pr_past_er g Hgr) _ eq_refl)|].
  split; [exact (PRead.pr_past_ok g Hok)|]. split; [exact Hsrc|]. split; [exact Hio| exact Hz].
Qed.

(** the end of a skip (gz_skip_loop's eof arm): skip 0 (so seek 0, by the law) and
    past set. *)
Lemma rfacts_skip0 : forall g : G, rfacts g -> rfacts (set_past 1 (set_skip14 0 g)).
Proof.
  intros g (Hm & Her & Hok & Hsrc & Hio & Hz).
  split; [exact Hm|]. split; [exact Her|]. split.
  - unfold gz_ok in *.
    destruct Hok as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                     H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26).
    refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
           (conj _ (conj H13 (conj H14 (conj H15 (conj _ (conj _ (conj H18 (conj H19 (conj H20 (conj H21
           (conj H22 (conj H23 (conj H24 (conj H25 H26))))))))))))))))))))))))).
    + change (in_int 1). unfold in_int. lia.
    + change (0 <= 0 < 2 ^ 63). lia.
    + reflexivity.
  - split; [exact Hsrc|]. split; [exact Hio| exact Hz].
Qed.

Lemma used_ge_pos : forall g : G, gz_ok g -> x_pos (g_x g) <= gz_used g.
Proof.
  intros g Hok. unfold gz_used.
  destruct Hok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & O16 & _).
  destruct (g_seek g =? 0); lia.
Qed.

(** [h_own] of a read handle from [rfacts], its own blocks, its fd that of [g] and its file still empty. *)
Lemma h_own_rd : forall Y C (g g' : G) s mo, rfacts g' -> g_fd g' = g_fd g -> fd_rangeb (g_fd g) = true ->
  own_g (hblk (Some g') ++ Y) s mo -> rd_emptyb s (g_fd g) = true -> rd_offb s (g_fd g) = true ->
  h_own Y C (Some g') s mo.
Proof.
  intros Y C g g' s mo (Hm & Her & Hok & Hsrc & Hio & Hz & Hst & Hinv) Efd Hfd Ho He Hof.
  split; [exact Ho|]. apply h_ok_read_intro; try assumption; rewrite Efd; assumption.
Qed.

(** an [rd_at] after a call that kept the ghost ([own_k] at the call's entry). *)
Lemma rd_at_k : forall Y (g g' : G) p s0 s mo s' mo', rd_at Y g p s0 s mo -> g_fd g' = g_fd g ->
  own_k (hblk (Some g') ++ Y) (gs_fds s) (gs_fs s) s' mo' -> rd_at Y g' p s0 s' mo'.
Proof.
  intros Y g g' p s0 s mo s' mo' (Ho & He & Hon & Hmv & Hof) Efd (Ho' & E1 & E2).
  destruct (ghost_same_facts s s' (g_fd g) p E1 E2 He Hon) as (He' & Hon' & Hmv').
  split; [exact Ho'|]. rewrite Efd. split; [exact He'|]. split; [exact Hon'|].
  split; [exact (gmove_trans _ _ _ _ _ Hmv Hmv')| exact (offb_same s s' (g_fd g) E1 Hof)].
Qed.

(** zlib 1.4: gz_error(state, Z_BUF_ERROR, "unexpected end of file") on a GZIP read handle at the end of the file,
    with nothing in [out]. *)
Lemma rfacts_buf : forall (g g' : G), rfacts g -> g_how g = GZIP -> g_eof g <> 0 -> x_have (g_x g) = 0 ->
  err_result g Z_BUF_ERROR g' -> msg_ok g' ->
  rfacts g' /\ look_rel g g' /\ g_eof g' = g_eof g /\ g_size g' = g_size g
  /\ s_aout (g_strm g') = s_aout (g_strm g) /\ s_nout (g_strm g') = s_nout (g_strm g) /\ g_how g' = g_how g.
Proof.
  intros g g' (Hm & Her & Hok & Hsrc & Hio & Hz & Hst) Hhow Heof Hh0 (h & e & m' & -> & He & Hh) Hmo.
  pose proof (Her Hm) as (_ & _ & _ & A4 & _).
  assert (Eh : h = 0) by (destruct Hh as [-> | ->]; [reflexivity| exact Hh0]). subst h.
  assert (E1 : g_eof g = 1) by (destruct A4 as [E|E]; [contradiction| exact E]).
  assert (Hie : in_int e) by (destruct He as [-> | ->]; unfold in_int, Z_BUF_ERROR, Z_MEM_ERROR; lia).
  split; [| split; [| split; [reflexivity| split; [reflexivity| split; [reflexivity| split; reflexivity]]]]].
  - split; [exact Hm|].
    split; [exact (PDecomp.pd_ge_er g 0 e m' Her Hm He (fun _ => conj E1 Hhow) (or_introl eq_refl) Hmo)|].
    split; [exact (PDecomp.pd_ge_ok g 0 e m' Hok (or_introl eq_refl) Hie)|].
    split; [exact Hsrc|]. split; [exact Hio|]. split; [exact Hz| exact Hst].
  - repeat split; first [left; reflexivity | symmetry; exact Hh0].
Qed.

(** gz_fetch's GZIP arm sets [avail_out] / [next_out] to the whole of [out] first. *)
Lemma rfacts_out : forall g : G, rfacts g ->
  rfacts (set_nout 0 (set_aout (g_size g * 2) g)) /\ look_rel g (set_nout 0 (set_aout (g_size g * 2) g)).
Proof.
  intros g (Hm & Her & Hok & Hsrc & Hio & Hz & Hst).
  split; [| repeat split; try (left; reflexivity)].
  split; [exact Hm|]. split; [exact Her|]. split.
  - unfold gz_ok in *.
    destruct Hok as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                     H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26).
    refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
           (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj _ (conj _
           (conj H22 (conj H23 (conj H24 (conj H25 H26))))))))))))))))))))))))).
    + change (0 <= 0 <= 2 * g_size g). lia.
    + change (0 <= g_size g * 2 < 2 ^ 32 /\ (g_mode g <> GZ_READ -> g_size g * 2 <= 2 * g_size g)). split; lia.
  - split; [exact Hsrc|]. split; [exact Hio|]. split; [exact Hz| exact Hst].
Qed.

(** zlib 1.4: gz_decomp on a GZIP read handle at the empty file (gz_fetch's GZIP arm): gz_avail reads nothing, so
    "unexpected end of file" (Z_BUF_ERROR, again being 0), and nothing is produced. *)
Lemma gz_decomp_rd : forall Y (g : G) p s0, rfacts g -> fd_rangeb (g_fd g) = true -> g_how g = GZIP ->
  x_have (g_x g) = 0 -> (g_err g = Z_OK \/ g_err g = Z_BUF_ERROR) -> 0 <= s_nout (g_strm g) <= 2 * g_size g ->
  mspec (rd_at Y g p s0) (gz_decomp gops gfuel g false)
        (fun r s mo => rd_at Y (fst (fst r)) p s0 s mo /\ rfacts (fst (fst r)) /\ look_rel g (fst (fst r))
                       /\ snd r = 0 /\ g_eof (fst (fst r)) <> 0 /\ g_size (fst (fst r)) <> 0
                       /\ x_have (g_x (fst (fst r))) = 0 /\ g_how (fst (fst r)) = GZIP).
Proof.
  intros Y g p s0 Hrf Hfd Hhow Hh0 Herr Hno.
  pose proof Hrf as (Hm & Her & Hgok & _).
  pose proof (Her Hm) as (A1 & _ & Hain & A4 & _ & _ & _ & _ & _ & _ & _ & A12 & _ & _ & _ & Hag).
  assert (Hsz : g_size g <> 0)
    by (destruct A1 as [E|(_ & _ & E)]; [rewrite Hhow in E; unfold GZIP, LOOK in E; lia| exact E]).
  unfold gz_decomp. cbv zeta.
  eapply mspec_bind with (Q1 := fun x s mo => rd_at Y (fst (fst x)) p s0 s mo /\ rfacts (fst (fst x))
      /\ look_rel g (fst (fst x)) /\ snd (fst x) = [] /\ snd x = Z_OK /\ g_eof (fst (fst x)) <> 0
      /\ s_aout (g_strm (fst (fst x))) = s_aout (g_strm g) /\ s_nout (g_strm (fst (fst x))) = s_nout (g_strm g)
      /\ g_size (fst (fst x)) = g_size g /\ g_how (fst (fst x)) = GZIP).
  2:{ intros [[g1 acc] rc]. cbn [fst snd]. apply mspec_pointwise.
      intros s mo (Hrd1 & Hrf1 & Hlr1 & -> & -> & Heof1 & Eao & Eno & Esz & Ehow1).
      cbv beta zeta. rewrite Eao. replace (s_aout (g_strm g) - s_aout (g_strm g)) with 0 by lia.
      change (Z_OK =? Z_STREAM_END) with false. cbv beta iota. change (Z_OK =? Z_OK) with true. cbv beta iota.
      apply mspec_ret. intros s' mo' [-> ->]. cbn [fst snd].
      replace (s_nout (g_strm (set_have 0 g1)) - 0) with (s_nout (g_strm g)) by (cbn [g_strm set_have set_x]; lia).
      pose proof Hrf1 as (Hm1 & Her1 & Hok1 & Hsrc1 & Hio1 & Hz1 & Hst1).
      split.
      { refine (rd_at_same dblocks iblocks Y g1 _ p s0 s mo _ eq_refl Hrd1). rewrite !hblk_eq. reflexivity. }
      split.
      { split; [exact Hm1|]. split; [exact (PDecomp.pd_er_h g1 (s_nout (g_strm g)) Her1)|].
        split; [apply PDecomp.pd_ok_h; [exact Hok1| rewrite Esz; exact Hno]|].
        split; [exact Hsrc1|]. split; [exact Hio1|]. split; [exact Hz1| exact Hst1]. }
      split.
      { destruct Hlr1 as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & _).
        refine (conj E1 (conj E2 (conj E3 (conj E4 (conj E5 (conj E6 (conj E7 (conj E8 (conj E9 (conj E10 _)))))))))).
        exact (eq_sym Hh0). }
      split; [reflexivity|]. split; [exact Heof1|]. split; [change (g_size g1 <> 0); rewrite Esz; exact Hsz|].
      split; [reflexivity| exact Ehow1]. }
  pose proof fuel_pos as FP. destruct gfuel as [|n]; [lia|].
  cbn [gz_decomp_loop gbind gret gzops]. rewrite Hain. cbn [Z.eqb].
  eapply mspec_bind; [apply (gz_avail_m dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end
                               i_init2 i_inflate i_reset i_end (S n) Y g p s0 ltac:(lia) Hm Her Hsz Hfd)|].
  intros [ga ra]. apply mspec_pointwise. intros s mo Hav. cbn [fst snd] in Hav.
  destruct Hav as [(-> & -> & Hn1 & Hn2 & Hrd')|[(-> & -> & Heof & Hrd')|(-> & -> & Hrd')]].
  - exfalso. destruct Herr as [E|E]; [exact (Hn1 E)| exact (Hn2 E)].
  - (* eof already: gz_error(Z_BUF_ERROR) at once *)
    cbn [Z.eqb Pos.eqb]. rewrite Hain. cbn [Z.eqb]. rewrite Hag. cbn [Z.eqb].
    eapply mspec_bind.
    { eapply mspec_pre; [apply (gz_error_m Y g Z_BUF_ERROR (Some msg_unexpected_eof) (gs_fds s) (gs_fs s) A12)|].
      intros s' mo' [-> ->]. apply own_k_intro. exact (proj1 Hrd'). }
    intros g'. apply mspec_ret. intros s' mo' (Hk & Herr' & Hmo' & _). cbn [fst snd].
    destruct (rfacts_buf g g' Hrf Hhow Heof Hh0 Herr' Hmo') as (Hrf' & Hlr' & Eeof' & Esz' & Eao' & Eno' & Ehow').
    split; [exact (rd_at_k Y g g' p s0 s mo s' mo' Hrd' (proj1 (proj2 (proj2 Hlr'))) Hk)|].
    split; [exact Hrf'|]. split; [exact Hlr'|]. split; [reflexivity|]. split; [reflexivity|].
    split; [rewrite Eeof'; exact Heof|]. split; [exact Eao'|]. split; [exact Eno'|].
    split; [exact Esz'| rewrite Ehow'; exact Hhow].
  - (* the read of 0 bytes ([PAvail.pa_after]), then gz_error(Z_BUF_ERROR) *)
    destruct (rfacts_after g Hrf) as (Hrfa & Hlra).
    assert (Hrda : rd_at Y (PAvail.pa_after g) p s0 s mo)
      by exact (rd_at_same dblocks iblocks Y g _ p s0 s mo (hblk_pa_after dblocks iblocks g) eq_refl Hrd').
    cbn [Z.eqb Pos.eqb].
    replace (s_ain (g_strm (PAvail.pa_after g)) =? 0) with true by reflexivity. cbv beta iota.
    replace (g_again (PAvail.pa_after g) =? 0) with true by reflexivity. cbv beta iota.
    eapply mspec_bind.
    { eapply mspec_pre; [apply (gz_error_m Y (PAvail.pa_after g) Z_BUF_ERROR (Some msg_unexpected_eof) (gs_fds s)
                                  (gs_fs s) A12)|].
      intros s' mo' [-> ->]. apply own_k_intro. exact (proj1 Hrda). }
    intros g'. apply mspec_ret. intros s' mo' (Hk & Herr' & Hmo' & _). cbn [fst snd].
    destruct (rfacts_buf (PAvail.pa_after g) g' Hrfa Hhow ltac:(change (1 <> 0); lia) Hh0 Herr' Hmo')
      as (Hrf' & Hlr' & Eeof' & Esz' & Eao' & Eno' & Ehow').
    split; [exact (rd_at_k Y (PAvail.pa_after g) g' p s0 s mo s' mo' Hrda (proj1 (proj2 (proj2 Hlr'))) Hk)|].
    split; [exact Hrf'|]. split; [exact (look_rel_trans _ _ _ Hlra Hlr')|]. split; [reflexivity|].
    split; [reflexivity|]. split; [rewrite Eeof'; change (1 <> 0); lia|]. split; [exact Eao'|]. split; [exact Eno'|].
    split; [exact Esz'| rewrite Ehow'; exact Hhow].
Qed.

(** zlib 1.4: gz_fetch's loop on a GZIP read handle at the empty file: one decompress that produces nothing. *)
Lemma fetch_gz : forall n Y (g : G) p s0, (1 <= n)%nat -> rfacts g -> fd_rangeb (g_fd g) = true -> g_how g = GZIP ->
  x_have (g_x g) = 0 -> (g_err g = Z_OK \/ g_err g = Z_BUF_ERROR) ->
  mspec (rd_at Y g p s0) (gz_fetch_loop gops gfuel n g)
        (fun r s mo => rd_at Y (fst r) p s0 s mo /\ rfacts (fst r) /\ look_rel g (fst r)
                       /\ snd r = 0 /\ g_eof (fst r) <> 0 /\ g_size (fst r) <> 0 /\ x_have (g_x (fst r)) = 0).
Proof.
  intros n Y g p s0 Hn Hrf Hfd Hhow Hh0 Herr. destruct n as [|n]; [lia|].
  destruct (rfacts_out g Hrf) as (Hrfo & Hlro).
  pose proof Hrf as (Hm & _ & Hgok & _).
  assert (Hsz6 : 0 <= g_size g < 2 ^ 31) by (unfold gz_ok in Hgok; tauto).
  cbn [gz_fetch_loop gbind gret gzops]. rewrite Hhow.
  replace (GZIP =? LOOK) with false by reflexivity. replace (GZIP =? COPY) with false by reflexivity.
  replace (GZIP =? GZIP) with true by reflexivity. cbv beta iota zeta.
  eapply mspec_bind with (Q1 := fun x s mo => snd x = false /\ snd (fst x) = 0 /\ rd_at Y (fst (fst x)) p s0 s mo
      /\ rfacts (fst (fst x)) /\ look_rel g (fst (fst x)) /\ g_eof (fst (fst x)) <> 0 /\ g_size (fst (fst x)) <> 0
      /\ x_have (g_x (fst (fst x))) = 0 /\ s_ain (g_strm (fst (fst x))) = 0).
  2:{ intros [[g1 r1] d]. cbn [fst snd]. apply mspec_pointwise.
      intros s mo (-> & -> & Hrd1 & Hrf1 & Hlr1 & Heof1 & Hsz1 & Hh1 & Hain1).
      cbv beta iota. rewrite Hh1, Hain1.
      replace (g_eof g1 =? 0) with false by (symmetry; apply Z.eqb_neq; exact Heof1). cbn [Z.eqb andb orb negb].
      apply mspec_ret. intros s' mo' [-> ->]. cbn [fst snd].
      split; [exact Hrd1|]. split; [exact Hrf1|]. split; [exact Hlr1|]. split; [reflexivity|].
      split; [exact Heof1|]. split; [exact Hsz1| exact Hh1]. }
  eapply mspec_bind.
  { eapply mspec_pre; [apply (gz_decomp_rd Y (set_nout 0 (set_aout (g_size g * 2) g)) p s0 Hrfo Hfd Hhow Hh0 Herr
                                ltac:(cbn [g_strm set_nout set_aout set_strm s_nout g_size]; lia))|].
    intros s mo H. refine (rd_at_same dblocks iblocks Y g _ p s0 s mo _ eq_refl H). rewrite !hblk_eq. reflexivity. }
  intros [[gb acc] rb]. apply mspec_pointwise. intros s mo (Hrdb & Hrfb & Hlrb & Erb & Heofb & Hszb & Hhb & Hhowb).
  cbn [fst snd] in *. subst rb. cbn [Z.eqb Pos.eqb].
  apply mspec_ret. intros s' mo' [-> ->]. cbn [fst snd].
  pose proof Hrfb as (Hmb & Herb & _). pose proof (Herb Hmb) as (_ & _ & Hainb & _).
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Hrdb|]. split; [exact Hrfb|].
  split; [exact (look_rel_trans _ _ _ Hlro Hlrb)|]. split; [exact Heofb|]. split; [exact Hszb|].
  split; [exact Hhb| exact Hainb].
Qed.

(** gz_fetch's loop on a read handle with nothing in [out] (zlib 1.4): gz_look, then (the 'G' arm) one decompress;
    the file is empty, so it ends at eof, or with a fatal error. *)
Lemma gz_fetch_loop_rd : forall n Y (g : G) p s0, (2 <= n)%nat -> rfacts g -> fd_rangeb (g_fd g) = true ->
  x_have (g_x g) = 0 -> (g_err g = Z_OK \/ g_err g = Z_BUF_ERROR) ->
  mspec (rd_at Y g p s0) (gz_fetch_loop gops gfuel n g)
        (fun r s mo => rd_at Y (fst r) p s0 s mo /\ rfacts (fst r) /\ look_rel g (fst r)
                       /\ ((snd r = 0 /\ g_eof (fst r) <> 0 /\ g_size (fst r) <> 0) \/ snd r = -1)).
Proof.
  intros n Y g p s0 Hn Hrf Hfd Hh0 Herr.
  pose proof Hrf as (Hm & Her & _). pose proof (Her Hm) as (A1 & _).
  destruct A1 as [Hlook|(Hgz & _ & _)].
  2:{ eapply mspec_conseq; [apply (fetch_gz n Y g p s0 ltac:(lia) Hrf Hfd Hgz Hh0 Herr)| intros s mo H; exact H|].
      intros r s mo (H1 & H2 & H3 & H4 & H5 & H6 & _). split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
      left. split; [exact H4|]. split; [exact H5| exact H6]. }
  destruct n as [|n]; [lia|].
  cbn [gz_fetch_loop gbind gret gzops]. rewrite Hlook. replace (LOOK =? LOOK) with true by reflexivity. cbv beta iota.
  eapply mspec_bind with (Q1 := fun x s mo =>
      (snd x = true /\ (rd_at Y (fst (fst x)) p s0 s mo /\ rfacts (fst (fst x)) /\ look_rel g (fst (fst x))
         /\ ((snd (fst x) = 0 /\ g_eof (fst (fst x)) <> 0 /\ g_size (fst (fst x)) <> 0) \/ snd (fst x) = -1)))
      \/ (snd x = false /\ snd (fst x) = 0 /\ rd_at Y (fst (fst x)) p s0 s mo /\ rfacts (fst (fst x))
          /\ look_rel g (fst (fst x)) /\ g_how (fst (fst x)) = GZIP /\ g_size (fst (fst x)) <> 0
          /\ g_err (fst (fst x)) = g_err g)).
  2:{ intros [[g1 r1] d]. cbn [fst snd]. apply mspec_pointwise.
      intros s mo [(-> & HQ)|(-> & -> & Hrd1 & Hrf1 & Hlr1 & Hgz1 & Hsz1 & Eerr1)].
      - cbv beta iota. apply mspec_ret. intros s' mo' [-> ->]. exact HQ.
      - cbv beta iota.
        pose proof Hlr1 as (_ & _ & Efd1 & _ & _ & _ & _ & _ & _ & _ & Eh1).
        pose proof Hrf1 as (Hm1 & Her1 & _). pose proof (Her1 Hm1) as (_ & _ & Hain1 & _).
        rewrite Eh1, Hh0, Hain1. cbn [Z.eqb andb negb].
        destruct (g_eof g1 =? 0) eqn:Ee1; cbn [orb andb].
        + (* nothing read yet: the GZIP arm *)
          eapply mspec_conseq; [apply (fetch_gz n Y g1 p s0 ltac:(lia) Hrf1 ltac:(rewrite Efd1; exact Hfd) Hgz1
                                 ltac:(rewrite Eh1; exact Hh0) ltac:(rewrite Eerr1; exact Herr))| |].
          * intros s' mo' [-> ->]. exact Hrd1.
          * intros r s' mo' (H1 & H2 & H3 & H4 & H5 & H6 & _). split; [exact H1|]. split; [exact H2|].
            split; [exact (look_rel_trans _ _ _ Hlr1 H3)|]. left. split; [exact H4|]. split; [exact H5| exact H6].
        + apply mspec_ret. intros s' mo' [-> ->]. cbn [fst snd].
          split; [exact Hrd1|]. split; [exact Hrf1|]. split; [exact Hlr1|]. left. split; [reflexivity|].
          split; [apply Z.eqb_neq; exact Ee1| exact Hsz1]. }
  eapply mspec_bind; [apply (gz_look_rd Y g p s0 Hrf Hfd)|].
  intros [ga ra]. cbn [fst snd]. apply mspec_pointwise. intros s mo (Hrd' & Hrf' & Hlr & Hres).
  pose proof Hrf' as (Hm' & Her' & _).
  destruct Hres as [(-> & Hsz & Eerr & Heof)|[(-> & Hsz & Eerr & Hgz)|(-> & _)]].
  - cbn [Z.eqb Pos.eqb].
    destruct (g_how ga =? LOOK) eqn:El; apply mspec_ret; intros s' mo' [-> ->]; cbn [fst snd].
    + left. split; [reflexivity|]. split; [exact Hrd'|]. split; [exact Hrf'|]. split; [exact Hlr|].
      left. split; [reflexivity|]. split; [exact Heof| exact Hsz].
    + right. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hrd'|]. split; [exact Hrf'|].
      split; [exact Hlr|]. split; [| split; [exact Hsz| exact Eerr]].
      destruct (Her' Hm') as ([E|(E & _)] & _); [apply Z.eqb_neq in El; contradiction| exact E].
  - cbn [Z.eqb Pos.eqb]. rewrite Hgz. replace (GZIP =? LOOK) with false by reflexivity. cbv beta iota.
    apply mspec_ret. intros s' mo' [-> ->]. cbn [fst snd].
    right. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hrd'|]. split; [exact Hrf'|].
    split; [exact Hlr|]. split; [exact Hgz|]. split; [exact Hsz| exact Eerr].
  - cbn [Z.eqb Pos.eqb]. apply mspec_ret. intros s' mo' [-> ->]. cbn [fst snd].
    left. split; [reflexivity|]. split; [exact Hrd'|]. split; [exact Hrf'|]. split; [exact Hlr| right; reflexivity].
Qed.

(** gz_fetch (zlib 1.4): after a serious error, -1 at once; else its loop. *)
Lemma gz_fetch_rd : forall Y (g : G) p s0, rfacts g -> fd_rangeb (g_fd g) = true -> x_have (g_x g) = 0 ->
  mspec (rd_at Y g p s0) (gz_fetch gops gfuel g)
        (fun r s mo => rd_at Y (fst r) p s0 s mo /\ rfacts (fst r) /\ look_rel g (fst r)
                       /\ ((snd r = 0 /\ g_eof (fst r) <> 0 /\ g_size (fst r) <> 0) \/ snd r = -1)).
Proof.
  intros Y g p s0 Hrf Hfd Hh0. unfold gz_fetch.
  pose proof Hrf as (Hm & Her & _).
  pose proof (Her Hm) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hag).
  rewrite Hag. cbn [Z.eqb].
  destruct ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)) eqn:Eok; cbn [negb andb].
  - apply (gz_fetch_loop_rd gfuel Y g p s0 ltac:(pose proof fuel_pos; lia) Hrf Hfd Hh0).
    apply orb_true_iff in Eok. destruct Eok as [E|E]; apply Z.eqb_eq in E; [left| right]; exact E.
  - apply mspec_ret. intros s mo H. split; [exact H|]. split; [exact Hrf|].
    split; [apply look_rel_refl| right; reflexivity].
Qed.

(** What zlib 1.4's skip keeps of a read handle: the blocks' owners, the mode, the fd; the position not lowered, the
    position used (with a pending skip) not grown. *)
Definition skrel (g g' : G) : Prop :=
  g_self g' = g_self g /\ g_mode g' = g_mode g /\ g_fd g' = g_fd g /\ g_path g' = g_path g
  /\ x_pos (g_x g) <= x_pos (g_x g') /\ gz_used g' <= gz_used g.

Lemma skrel_trans : forall g1 g2 g3 : G, skrel g1 g2 -> skrel g2 g3 -> skrel g1 g3.
Proof.
  intros g1 g2 g3 (E1 & E2 & E3 & E4 & E5 & E6) (F1 & F2 & F3 & F4 & F5 & F6).
  split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [congruence|]. split; lia.
Qed.

Lemma look_skrel : forall g g' : G, look_rel g g' -> skrel g g'.
Proof.
  intros g g' (E1 & E2 & E3 & E4 & _ & _ & _ & E8 & E9 & E10 & _).
  split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [exact E4|]. split; [lia|].
  unfold gz_used. rewrite E8, E9, E10. lia.
Qed.

Lemma used_skip0 : forall g : G, gz_used (set_past 1 (set_skip14 0 g)) = x_pos (g_x g).
Proof. intros g. unfold gz_used. cbn. lia. Qed.

(** zlib 1.4: at the end of input inside a gzip member with no error yet, "unexpected end of file" (gz_skip's and
    gz_read's eof arms). *)
Lemma eof_err_rd : forall Y (g : G) p s0, rfacts g -> x_have (g_x g) = 0 -> g_eof g <> 0 ->
  mspec (rd_at Y g p s0)
    (if (g_how g =? GZIP) && (g_err g =? Z_OK) then gz_error gops g Z_BUF_ERROR (Some msg_unexpected_eof)
     else gret gops g)
    (fun g' s mo => rd_at Y g' p s0 s mo /\ rfacts g' /\ look_rel g g' /\ g_eof g' = g_eof g /\ g_size g' = g_size g
                    /\ g_past g' = g_past g).
Proof.
  intros Y g p s0 Hrf Hh0 Heof. pose proof Hrf as (Hm & Her & _).
  pose proof (Her Hm) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A12 & _).
  destruct ((g_how g =? GZIP) && (g_err g =? Z_OK)) eqn:Ec.
  - apply andb_true_iff in Ec as [Eh _]. apply Z.eqb_eq in Eh.
    apply mspec_pointwise. intros s mo Hrd.
    eapply mspec_conseq; [apply (gz_error_m Y g Z_BUF_ERROR (Some msg_unexpected_eof) (gs_fds s) (gs_fs s) A12)| |].
    + intros s' mo' [-> ->]. apply own_k_intro. exact (proj1 Hrd).
    + intros g' s' mo' (Hk & Herr' & Hmo' & _).
      destruct (rfacts_buf g g' Hrf Eh Heof Hh0 Herr' Hmo') as (Hrf' & Hlr' & Eeof' & Esz' & _ & _ & _).
      split; [exact (rd_at_k Y g g' p s0 s mo s' mo' Hrd (proj1 (proj2 (proj2 Hlr'))) Hk)|].
      split; [exact Hrf'|]. split; [exact Hlr'|]. split; [exact Eeof'|]. split; [exact Esz'|].
      destruct Herr' as (h & e & m' & -> & _). reflexivity.
  - cbn [gret gzops]. apply mspec_ret. intros s mo H. split; [exact H|]. split; [exact Hrf|].
    split; [apply look_rel_refl|]. split; [reflexivity|]. split; reflexivity.
Qed.

(** zlib 1.4's gz_skip_loop at the end of the file (nothing in [out], eof set): past set, skip 0. *)
Lemma skip_eof14 : forall n Y (g : G) p s0, (1 <= n)%nat -> rfacts g -> x_have (g_x g) = 0 -> g_eof g <> 0 ->
  mspec (rd_at Y g p s0) (gz_skip_loop gops gfuel n g)
        (fun r s mo => rd_at Y (fst r) p s0 s mo /\ rfacts (fst r) /\ skrel g (fst r)
                       /\ (snd r = 0 \/ snd r = -1) /\ (snd r <> -1 -> g_skip (fst r) = 0)
                       /\ (snd r <> -1 -> g_size g <> 0 -> g_size (fst r) <> 0)).
Proof.
  intros n Y g p s0 Hn Hrf Hh He. destruct n as [|n]; [lia|].
  pose proof Hrf as (Hm & Her & Hgok & _). pose proof (Her Hm) as (_ & _ & Hain & _).
  cbn [gz_skip_loop gbind gret gzops]. rewrite Hh, Hain.
  replace (negb (g_eof g =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact He).
  cbn [Z.eqb negb andb].
  eapply mspec_bind with (Q1 := fun x s mo => snd x = true /\ snd (fst x) = 0 /\ rd_at Y (fst (fst x)) p s0 s mo
       /\ rfacts (fst (fst x)) /\ skrel g (fst (fst x)) /\ g_skip (fst (fst x)) = 0
       /\ g_size (fst (fst x)) = g_size g).
  2:{ intros [[g1 r1] st]. cbn [fst snd]. apply mspec_pointwise. intros s mo (-> & -> & Hrd1 & Hrf1 & Hsk1 & Es1 & Esz1).
      cbv beta iota. apply mspec_ret. intros s' mo' [-> ->]. cbn [fst snd].
      split; [exact Hrd1|]. split; [exact Hrf1|]. split; [exact Hsk1|]. split; [left; reflexivity|].
      split; [intros _; exact Es1| intros _ Hs; rewrite Esz1; exact Hs]. }
  eapply mspec_bind; [apply (eof_err_rd Y g p s0 Hrf Hh He)|].
  intros g'. apply mspec_ret. intros s mo (Hrd' & Hrf' & Hlr' & Eeof' & Esz' & Epa'). cbn [fst snd].
  split; [reflexivity|]. split; [reflexivity|].
  split; [refine (rd_at_same dblocks iblocks Y g' _ p s0 s mo _ eq_refl Hrd'); rewrite !hblk_eq; reflexivity|].
  split; [exact (rfacts_skip0 g' Hrf')|].
  split; [| split; [reflexivity| exact Esz']].
  destruct Hlr' as (E1 & E2 & E3 & E4 & _ & _ & _ & _ & _ & E10 & _).
  split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [exact E4|].
  split; [change (x_pos (g_x g) <= x_pos (g_x g')); lia|].
  rewrite used_skip0, E10. exact (used_ge_pos g Hgok).
Qed.

(** zlib 1.4's gz_skip_loop with nothing in [out]: the end of the file, or a fetch (which reads nothing) and then the
    end, or the fetch's fatal error. *)
Lemma skip_B14 : forall n Y (g : G) p s0, (2 <= n)%nat -> rfacts g -> fd_rangeb (g_fd g) = true ->
  x_have (g_x g) = 0 ->
  mspec (rd_at Y g p s0) (gz_skip_loop gops gfuel n g)
        (fun r s mo => rd_at Y (fst r) p s0 s mo /\ rfacts (fst r) /\ skrel g (fst r)
                       /\ (snd r = 0 \/ snd r = -1) /\ (snd r <> -1 -> g_skip (fst r) = 0)
                       /\ (snd r <> -1 -> g_size g <> 0 -> g_size (fst r) <> 0)).
Proof.
  intros n Y g p s0 Hn Hrf Hfd Hh.
  destruct (Z.eq_dec (g_eof g) 0) as [He0|He0].
  2:{ exact (skip_eof14 n Y g p s0 ltac:(lia) Hrf Hh He0). }
  destruct n as [|n]; [lia|].
  pose proof Hrf as (Hm & Her & Hgok & _). pose proof (Her Hm) as (_ & _ & Hain & _).
  cbn [gz_skip_loop gbind gret gzops]. rewrite Hh, Hain, He0. cbn [Z.eqb negb andb].
  eapply mspec_bind with (Q1 := fun x s mo =>
     (snd x = true /\ snd (fst x) = -1 /\ rd_at Y (fst (fst x)) p s0 s mo /\ rfacts (fst (fst x))
      /\ skrel g (fst (fst x)))
     \/ (snd x = false /\ snd (fst x) = 0 /\ rd_at Y (fst (fst x)) p s0 s mo /\ rfacts (fst (fst x))
         /\ look_rel g (fst (fst x)) /\ g_eof (fst (fst x)) <> 0 /\ g_size (fst (fst x)) <> 0)).
  2:{ intros [[g1 r1] st]. cbn [fst snd]. apply mspec_pointwise.
      intros s mo [(-> & -> & Hrd1 & Hrf1 & Hsk1)|(-> & -> & Hrd1 & Hrf1 & Hlr1 & Heof1 & Hsz1)].
      - cbv beta iota. apply mspec_ret. intros s' mo' [-> ->]. cbn [fst snd].
        split; [exact Hrd1|]. split; [exact Hrf1|]. split; [exact Hsk1|]. split; [right; reflexivity|].
        split; intros E; exfalso; apply E; reflexivity.
      - cbv beta iota.
        pose proof Hlr1 as (_ & _ & _ & _ & _ & _ & _ & Esk1 & Ese1 & Epos1 & Eh1).
        destruct (g_skip g1 =? 0) eqn:Esk0.
        + apply Z.eqb_eq in Esk0. apply mspec_ret. intros s' mo' [-> ->]. cbn [fst snd].
          split; [exact Hrd1|]. split; [exact Hrf1|]. split; [exact (look_skrel _ _ Hlr1)|].
          split; [left; reflexivity|]. split; [intros _; exact Esk0| intros _ _; exact Hsz1].
        + eapply mspec_conseq; [apply (skip_eof14 n Y g1 p s0 ltac:(lia) Hrf1 ltac:(rewrite Eh1; exact Hh) Heof1)|
                                intros s' mo' [-> ->]; exact Hrd1|].
          intros r s' mo' (H1 & H2 & H3 & H4 & H5 & H6).
          split; [exact H1|]. split; [exact H2|]. split; [exact (skrel_trans _ _ _ (look_skrel _ _ Hlr1) H3)|].
          split; [exact H4|]. split; [exact H5| intros E _; exact (H6 E Hsz1)]. }
  eapply mspec_bind; [apply (gz_fetch_rd Y g p s0 Hrf Hfd Hh)|].
  intros [ga ra]. cbn [fst snd]. apply mspec_pointwise. intros s mo (Hrd' & Hrf' & Hlr & Hres).
  pose proof Hlr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Eha).
  rewrite Eha, Hh.
  destruct Hres as [(-> & Heofa & Hsza)| ->].
  - cbn [Z.eqb Pos.eqb andb]. apply mspec_ret. intros s' mo' [-> ->]. cbn [fst snd].
    right. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hrd'|]. split; [exact Hrf'|].
    split; [exact Hlr|]. split; [exact Heofa| exact Hsza].
  - cbn [Z.eqb Pos.eqb andb]. apply mspec_ret. intros s' mo' [-> ->]. cbn [fst snd].
    left. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hrd'|]. split; [exact Hrf'| exact (look_skrel _ _ Hlr)].
Qed.

(** zlib 1.4's gz_skip_loop: what [out] holds is skipped first ([gz_skip_have]); then as [skip_B14]. *)
Lemma skip_C14 : forall n Y (g : G) p s0, (3 <= n)%nat -> rfacts g -> fd_rangeb (g_fd g) = true -> g_skip g <> 0 ->
  x_pos (g_x g) + g_skip g <= POS_MAX ->
  mspec (rd_at Y g p s0) (gz_skip_loop gops gfuel n g)
        (fun r s mo => rd_at Y (fst r) p s0 s mo /\ rfacts (fst r) /\ skrel g (fst r)
                       /\ (snd r = 0 \/ snd r = -1) /\ (snd r <> -1 -> g_skip (fst r) = 0)
                       /\ (snd r <> -1 -> g_size g <> 0 -> g_size (fst r) <> 0)).
Proof.
  intros n Y g p s0 Hn Hrf Hfd Hs0 Hp. pose proof Hrf as (Hm & Her & Hgok & Hsrc & Hio & Hz).
  destruct (Z.eq_dec (x_have (g_x g)) 0) as [Hh|Hh].
  { exact (skip_B14 n Y g p s0 ltac:(lia) Hrf Hfd Hh). }
  assert (Hgr : GzReadContracts.gz_er (Some g))
    by (apply GzReadContracts.gz_er_api; intros g' E; injection E as <-; exact Her).
  pose proof (Her Hm) as (_ & _ & _ & _ & A5 & _).
  assert (Hh0 : 0 < x_have (g_x g)) by (unfold gz_ok in Hgok; lia).
  assert (Hsk : 0 <= g_skip g) by (unfold gz_ok in Hgok; tauto).
  pose proof (gz_ok_seek g Hgok) as Hse.
  destruct n as [|n]; [lia|].
  cbn [gz_skip_loop gbind gret gzops]. rewrite (proj2 (Z.eqb_neq _ _) Hh). cbn [negb].
  rewrite PRead.pr_skip_have_eq.
  set (k := Z.min (g_skip g) (x_have (g_x g))).
  assert (Hk : 0 < k <= x_have (g_x g) /\ k <= g_skip g) by (unfold k; lia).
  set (g1 := PRead.ps_upd g k).
  assert (Hrf1 : rfacts g1).
  { split; [exact Hm|].
    split; [exact (proj1 (GzReadContracts.gz_er_api _) (PRead.ps_upd_er g k Hgr Hm (proj1 Hk)) _ eq_refl)|].
    split; [exact (PRead.ps_upd_ok g k Hgok A5 (proj1 Hk) (proj2 Hk) ltac:(lia))|].
    split; [exact Hsrc|]. split; [exact Hio| exact Hz]. }
  assert (Hsk1 : skrel g g1).
  { split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [change (x_pos (g_x g) <= x_pos (g_x g) + k); lia|].
    unfold gz_used. rewrite Hse. change (x_pos (g_x g1)) with (x_pos (g_x g) + k).
    change (g_seek g1) with (if g_skip g - k =? 0 then 0 else 1). change (g_skip g1) with (g_skip g - k).
    destruct (Z.eqb_spec (g_skip g) 0) as [E0|E0]; [lia|]. cbn [Z.eqb].
    destruct (Z.eqb_spec (g_skip g - k) 0) as [E1|E1]; cbn [Z.eqb]; lia. }
  assert (Hrdk : forall s mo, rd_at Y g p s0 s mo -> rd_at Y g1 p s0 s mo).
  { intros s mo H. refine (rd_at_same dblocks iblocks Y g _ p s0 s mo _ eq_refl H). rewrite !hblk_eq. reflexivity. }
  eapply mspec_bind with (Q1 := fun x s mo => x = (g1, 0, false) /\ rd_at Y g p s0 s mo).
  { apply mspec_ret. intros s mo H. split; [reflexivity| exact H]. }
  intros x. apply mspec_pointwise. intros s mo (-> & H). cbv beta iota.
  change (g_skip g1 =? 0) with ((g_skip g - k) =? 0).
  destruct (Z.eqb_spec (g_skip g - k) 0) as [E0|E0].
  - apply mspec_ret. intros s' mo' [-> ->]. cbn [fst snd].
    split; [exact (Hrdk s mo H)|]. split; [exact Hrf1|]. split; [exact Hsk1|]. split; [left; reflexivity|].
    split; [intros _; exact E0| intros _ Hs; exact Hs].
  - (* [out] emptied: skip_B14 from there *)
    assert (Ek : k = x_have (g_x g)) by (unfold k in *; lia).
    eapply mspec_conseq; [apply (skip_B14 n Y g1 p s0 ltac:(lia) Hrf1 Hfd ltac:(change (x_have (g_x g) - k = 0); lia))|
                          intros s' mo' [-> ->]; exact (Hrdk s mo H)|].
    intros r s' mo' (H1 & H2 & H3 & H4 & H5 & H6).
    split; [exact H1|]. split; [exact H2|]. split; [exact (skrel_trans _ _ _ Hsk1 H3)|].
    split; [exact H4|]. split; [exact H5| exact H6].
Qed.

(** zlib 1.4's gz_skip_pending: a pending skip consumed ([gz_skip]); the position used not grown. *)
Lemma skip_pending_rd : forall Y (g : G) p s0, rfacts g -> fd_rangeb (g_fd g) = true -> gz_used g <= POS_MAX ->
  mspec (rd_at Y g p s0) (gz_skip_pending gops gfuel g)
        (fun r s mo => rd_at Y (fst r) p s0 s mo /\ rfacts (fst r) /\ skrel g (fst r)
                       /\ (snd r = 0 \/ snd r = -1) /\ (snd r <> -1 -> g_skip (fst r) = 0)
                       /\ (snd r <> -1 -> g_size g <> 0 -> g_size (fst r) <> 0)).
Proof.
  intros Y g p s0 Hrf Hfd Hu. pose proof Hrf as (Hm & Her & Hgok & _). unfold gz_skip_pending. cbn [gret gzops].
  pose proof (gz_ok_seek g Hgok) as Hse.
  destruct (negb (g_skip g =? 0)) eqn:Es.
  - apply negb_true_iff, Z.eqb_neq in Es. unfold gz_skip.
    assert (Hu' : x_pos (g_x g) + g_skip g <= POS_MAX).
    { unfold gz_used in Hu. rewrite Hse in Hu. destruct (Z.eqb_spec (g_skip g) 0) as [E|E]; [contradiction|].
      cbn [Z.eqb] in Hu. exact Hu. }
    exact (skip_C14 gfuel Y g p s0 ltac:(pose proof fuel_pos; lia) Hrf Hfd Es Hu').
  - apply negb_false_iff, Z.eqb_eq in Es. apply mspec_ret. intros s mo H. cbn [fst snd].
    split; [exact H|]. split; [exact Hrf|].
    split; [split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; lia|].
    split; [left; reflexivity|]. split; [intros _; exact Es| intros _ Hs; exact Hs].
Qed.

(** x.have cleared on a read handle (gz_decomp's [x.have] after a decompress into the
    caller's buffer). *)
Lemma rfacts_h0 : forall g : G, rfacts g -> rfacts (set_have 0 g).
Proof.
  intros g (Hm & Her & Hok & Hsrc & Hio & Hz & Hst).
  assert (Hx : 0 <= x_next (g_x g) <= 2 * g_size g) by (unfold gz_ok in Hok; tauto).
  change (set_have 0 g) with (PDecomp.pd_h (x_next (g_x g)) g).
  split; [exact Hm|]. split; [exact (PDecomp.pd_er_h g _ Her)|].
  split; [exact (PDecomp.pd_ok_h g _ Hok Hx)|]. split; [exact Hsrc|]. split; [exact Hio|]. split; [exact Hz| exact Hst].
Qed.

Lemma h0_look : forall g : G, x_have (g_x g) = 0 -> look_rel g (set_have 0 g).
Proof. intros g H. repeat split; first [left; reflexivity | symmetry; exact H]. Qed.

Lemma h0_rdrel : forall g : G, rdrel g (set_have 0 g).
Proof. intros g. repeat split. change (x_pos (g_x g) <= x_pos (g_x g)). lia. Qed.

(** zlib 1.4: gz_read's large GZIP arm sets [avail_out] to the length wanted ([k < 2^32]). *)
Lemma rfacts_aout : forall (g : G) k, rfacts g -> 0 <= k < 2 ^ 32 -> rfacts (set_aout k g) /\ look_rel g (set_aout k g).
Proof.
  intros g k (Hm & Her & Hok & Hsrc & Hio & Hz & Hst) Hk.
  split; [| repeat split; try (left; reflexivity)].
  split; [exact Hm|]. split; [exact Her|]. split.
  - unfold gz_ok in *.
    destruct Hok as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                     H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26).
    refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
           (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj _
           (conj H22 (conj H23 (conj H24 (conj H25 H26))))))))))))))))))))))))).
    change (0 <= k < 2 ^ 32 /\ (g_mode g <> GZ_READ -> k <= 2 * g_size g)). split; [lia| intros E; contradiction].
  - split; [exact Hsrc|]. split; [exact Hio|]. split; [exact Hz| exact Hst].
Qed.

(** zlib 1.4: gz_decomp into the caller's buffer (gz_read's large GZIP arm) on a read handle at the empty file:
    gz_avail reads nothing, so "unexpected end of file" (Z_BUF_ERROR) and 0; or -1 after a fatal error already.
    Nothing is produced. *)
Lemma gz_decomp_rdu : forall Y (g : G) p s0, rfacts g -> fd_rangeb (g_fd g) = true -> g_how g = GZIP ->
  x_have (g_x g) = 0 ->
  mspec (rd_at Y g p s0) (gz_decomp gops gfuel g true)
        (fun r s mo => rd_at Y (fst (fst r)) p s0 s mo /\ rfacts (fst (fst r)) /\ look_rel g (fst (fst r))
                       /\ x_have (g_x (fst (fst r))) = 0
                       /\ ((snd r = 0 /\ g_eof (fst (fst r)) <> 0) \/ snd r = -1)).
Proof.
  intros Y g p s0 Hrf Hfd Hhow Hh0.
  pose proof Hrf as (Hm & Her & Hgok & _).
  pose proof (Her Hm) as (A1 & _ & Hain & A4 & _ & _ & _ & _ & A9 & _ & _ & A12 & _ & _ & _ & Hag).
  assert (Hsz : g_size g <> 0)
    by (destruct A1 as [E|(_ & _ & E)]; [rewrite Hhow in E; unfold GZIP, LOOK in E; lia| exact E]).
  unfold gz_decomp. cbv zeta.
  eapply mspec_bind with (Q1 := fun x s mo => rd_at Y (fst (fst x)) p s0 s mo /\ rfacts (fst (fst x))
      /\ look_rel g (fst (fst x)) /\ s_aout (g_strm (fst (fst x))) = s_aout (g_strm g)
      /\ ((snd x = Z_OK /\ g_eof (fst (fst x)) <> 0) \/ (snd x <> Z_OK /\ snd x <> Z_STREAM_END))).
  2:{ intros [[g1 acc] rc]. cbn [fst snd]. apply mspec_pointwise.
      intros s mo (Hrd1 & Hrf1 & Hlr1 & Eao & Hrc).
      cbv beta zeta. rewrite Eao. replace (s_aout (g_strm g) - s_aout (g_strm g)) with 0 by lia.
      assert (Hh1 : x_have (g_x g1) = 0)
        by (destruct Hlr1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E11); rewrite E11; exact Hh0).
      assert (Hrd2 : rd_at Y (set_have 0 g1) p s0 s mo).
      { refine (rd_at_same dblocks iblocks Y g1 _ p s0 s mo _ eq_refl Hrd1). rewrite !hblk_eq. reflexivity. }
      pose proof (look_rel_trans _ _ _ Hlr1 (h0_look g1 Hh1)) as Hlr2.
      destruct Hrc as [(-> & Heof1)|(Hn1 & Hn2)].
      - change (Z_OK =? Z_STREAM_END) with false. cbv beta iota. change (Z_OK =? Z_OK) with true. cbv beta iota.
        apply mspec_ret. intros s' mo' [-> ->]. cbn [fst snd].
        split; [exact Hrd2|]. split; [exact (rfacts_h0 g1 Hrf1)|]. split; [exact Hlr2|].
        split; [reflexivity|]. left. split; [reflexivity| exact Heof1].
      - rewrite (proj2 (Z.eqb_neq _ _) Hn2), (proj2 (Z.eqb_neq _ _) Hn1). cbv beta iota.
        apply mspec_ret. intros s' mo' [-> ->]. cbn [fst snd].
        split; [exact Hrd2|]. split; [exact (rfacts_h0 g1 Hrf1)|]. split; [exact Hlr2|].
        split; [reflexivity| right; reflexivity]. }
  pose proof fuel_pos as FP. destruct gfuel as [|n]; [lia|].
  cbn [gz_decomp_loop gbind gret gzops]. rewrite Hain. cbn [Z.eqb].
  eapply mspec_bind; [apply (gz_avail_m dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end
                               i_init2 i_inflate i_reset i_end (S n) Y g p s0 ltac:(lia) Hm Her Hsz Hfd)|].
  intros [ga ra]. apply mspec_pointwise. intros s mo Hav. cbn [fst snd] in Hav.
  destruct Hav as [(-> & -> & Hn1 & Hn2 & Hrd')|[(-> & -> & Heof & Hrd')|(-> & -> & Hrd')]].
  - (* a fatal error already: gz_avail gives -1, the handle as it was *)
    cbn [Z.eqb Pos.eqb]. apply mspec_ret. intros s' mo' [-> ->]. cbn [fst snd].
    split; [exact Hrd'|]. split; [exact Hrf|]. split; [apply look_rel_refl|]. split; [reflexivity|].
    right. split; [exact Hn1|]. clear -A9 Hn1 Hn2.
    unfold Z_OK, Z_MEM_ERROR, Z_DATA_ERROR, Z_BUF_ERROR, Z_STREAM_END in *. lia.
  - (* eof already: gz_error(Z_BUF_ERROR) at once *)
    cbn [Z.eqb Pos.eqb]. rewrite Hain. cbn [Z.eqb]. rewrite Hag. cbn [Z.eqb].
    eapply mspec_bind.
    { eapply mspec_pre; [apply (gz_error_m Y g Z_BUF_ERROR (Some msg_unexpected_eof) (gs_fds s) (gs_fs s) A12)|].
      intros s' mo' [-> ->]. apply own_k_intro. exact (proj1 Hrd'). }
    intros g'. apply mspec_ret. intros s' mo' (Hk & Herr' & Hmo' & _). cbn [fst snd].
    destruct (rfacts_buf g g' Hrf Hhow Heof Hh0 Herr' Hmo') as (Hrf' & Hlr' & Eeof' & Esz' & Eao' & Eno' & Ehow').
    split; [exact (rd_at_k Y g g' p s0 s mo s' mo' Hrd' (proj1 (proj2 (proj2 Hlr'))) Hk)|].
    split; [exact Hrf'|]. split; [exact Hlr'|]. split; [exact Eao'|].
    left. split; [reflexivity| rewrite Eeof'; exact Heof].
  - (* the read of 0 bytes ([PAvail.pa_after]), then gz_error(Z_BUF_ERROR) *)
    destruct (rfacts_after g Hrf) as (Hrfa & Hlra).
    assert (Hrda : rd_at Y (PAvail.pa_after g) p s0 s mo)
      by exact (rd_at_same dblocks iblocks Y g _ p s0 s mo (hblk_pa_after dblocks iblocks g) eq_refl Hrd').
    cbn [Z.eqb Pos.eqb].
    replace (s_ain (g_strm (PAvail.pa_after g)) =? 0) with true by reflexivity. cbv beta iota.
    replace (g_again (PAvail.pa_after g) =? 0) with true by reflexivity. cbv beta iota.
    eapply mspec_bind.
    { eapply mspec_pre; [apply (gz_error_m Y (PAvail.pa_after g) Z_BUF_ERROR (Some msg_unexpected_eof) (gs_fds s)
                                  (gs_fs s) A12)|].
      intros s' mo' [-> ->]. apply own_k_intro. exact (proj1 Hrda). }
    intros g'. apply mspec_ret. intros s' mo' (Hk & Herr' & Hmo' & _). cbn [fst snd].
    destruct (rfacts_buf (PAvail.pa_after g) g' Hrfa Hhow ltac:(change (1 <> 0); lia) Hh0 Herr' Hmo')
      as (Hrf' & Hlr' & Eeof' & Esz' & Eao' & Eno' & Ehow').
    split; [exact (rd_at_k Y (PAvail.pa_after g) g' p s0 s mo s' mo' Hrda (proj1 (proj2 (proj2 Hlr'))) Hk)|].
    split; [exact Hrf'|]. split; [exact (look_rel_trans _ _ _ Hlra Hlr')|]. split; [exact Eao'|].
    left. split; [reflexivity| rewrite Eeof'; change (1 <> 0); lia].
Qed.

(** zlib 1.4's gz_read loop, one copy out of [out] (it stops after it on [len] reached or a deferred error). *)
Lemma read_step14 : forall n (g : G) len acc, x_have (g_x g) <> 0 -> 0 < len < 2 ^ 31 ->
  gz_read_loop gops gfuel (S n) g len acc =
  (if (len - Z.min len (x_have (g_x g)) =? 0) || negb (g_err g =? Z_OK)
   then gret gops (PRead.pr_upd g (Z.min len (x_have (g_x g))),
                   acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min len (x_have (g_x g))),
                   len - Z.min len (x_have (g_x g)))
   else gz_read_loop gops gfuel n (PRead.pr_upd g (Z.min len (x_have (g_x g)))) (len - Z.min len (x_have (g_x g)))
          (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min len (x_have (g_x g))))).
Proof.
  intros n g len acc Hh Hl. cbn [gz_read_loop]. cbv zeta.
  replace (Z.min len UINT_MAX) with len by (unfold UINT_MAX; lia).
  rewrite (proj2 (Z.eqb_neq _ _) Hh). reflexivity.
Qed.

(** zlib 1.4's gz_read loop at the end of the file: "unexpected end of file" inside a gzip member, then it stops. *)
Lemma read_eof14 : forall n Y (g : G) len acc p s0, (1 <= n)%nat -> rfacts g -> x_have (g_x g) = 0 -> g_eof g <> 0 ->
  mspec (rd_at Y g p s0) (gz_read_loop gops gfuel n g len acc)
        (fun r s mo => rd_at Y (fst (fst r)) p s0 s mo /\ rfacts (fst (fst r)) /\ rdrel g (fst (fst r))
                       /\ x_pos (g_x (fst (fst r))) = x_pos (g_x g)).
Proof.
  intros n Y g len acc p s0 Hn Hrf Hh He. destruct n as [|n]; [lia|].
  pose proof Hrf as (Hm & Her & _). pose proof (Her Hm) as (_ & _ & Hain & _).
  cbn [gz_read_loop gbind gret gzops]. cbv zeta. rewrite Hh, Hain.
  replace (negb (g_eof g =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact He).
  cbn [Z.eqb negb andb].
  eapply mspec_bind; [apply (eof_err_rd Y g p s0 Hrf Hh He)|].
  intros g'. apply mspec_ret. intros s mo (Hrd' & Hrf' & Hlr' & _). cbn [fst].
  split; [exact Hrd'|]. split; [exact Hrf'|]. split; [exact (look_rdrel _ _ Hlr')|].
  destruct Hlr' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & E10 & _). exact E10.
Qed.

(** zlib 1.4's gz_read loop with nothing in [out]: the end of the file; or a fetch (which reads nothing) and then
    the end, or its fatal error; or (GZIP, a large [len]) a decompress into the caller's buffer that produces
    nothing, then the end or its error.  (A read handle is LOOK or GZIP, never COPY.) *)
Lemma read_B14 : forall n Y (g : G) len acc p s0, (2 <= n)%nat -> rfacts g -> fd_rangeb (g_fd g) = true ->
  x_have (g_x g) = 0 -> 0 < len < 2 ^ 31 ->
  mspec (rd_at Y g p s0) (gz_read_loop gops gfuel n g len acc)
        (fun r s mo => rd_at Y (fst (fst r)) p s0 s mo /\ rfacts (fst (fst r)) /\ rdrel g (fst (fst r))
                       /\ x_pos (g_x (fst (fst r))) = x_pos (g_x g)).
Proof.
  intros n Y g len acc p s0 Hn Hrf Hfd Hh Hl.
  destruct (Z.eq_dec (g_eof g) 0) as [He0|He0].
  2:{ exact (read_eof14 n Y g len acc p s0 ltac:(lia) Hrf Hh He0). }
  destruct n as [|n]; [lia|].
  pose proof Hrf as (Hm & Her & _). pose proof (Her Hm) as (A1 & _ & Hain & _).
  cbn [gz_read_loop gbind gret gzops]. cbv zeta. rewrite Hh, Hain, He0. cbn [Z.eqb negb andb].
  replace (Z.min len UINT_MAX) with len by (unfold UINT_MAX; lia).
  destruct ((g_how g =? LOOK) || (len <? g_size g * 2)) eqn:Ef.
  - (* a fetch *)
    eapply mspec_bind; [apply (gz_fetch_rd Y g p s0 Hrf Hfd Hh)|].
    intros [g1 r1]. cbn [fst snd]. apply mspec_pointwise. intros s mo (Hrd1 & Hrf1 & Hlr1 & Hres).
    pose proof Hlr1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Ep1 & Eh1).
    rewrite Eh1, Hh.
    destruct Hres as [(-> & Heof1 & _) | ->].
    + cbn [Z.eqb Pos.eqb andb].
      eapply mspec_conseq; [apply (read_eof14 n Y g1 len acc p s0 ltac:(lia) Hrf1 ltac:(rewrite Eh1; exact Hh) Heof1)| |].
      * intros s' mo' [-> ->]. exact Hrd1.
      * intros r s' mo' (Hrd2 & Hrf2 & Hrel2 & Ep2).
        split; [exact Hrd2|]. split; [exact Hrf2|].
        split; [exact (rdrel_trans _ _ _ (look_rdrel _ _ Hlr1) Hrel2)| rewrite Ep2; exact Ep1].
    + cbn [Z.eqb Pos.eqb andb]. apply mspec_ret. intros s' mo' [-> ->]. cbn [fst].
      split; [exact Hrd1|]. split; [exact Hrf1|]. split; [exact (look_rdrel _ _ Hlr1)| exact Ep1].
  - (* GZIP, a large len: decompress into the caller's buffer *)
    apply orb_false_iff in Ef as [El _]. apply Z.eqb_neq in El.
    assert (Hgz : g_how g = GZIP) by (destruct A1 as [E|(E & _)]; [contradiction| exact E]).
    rewrite Hgz. replace (GZIP =? COPY) with false by reflexivity. cbv beta iota.
    destruct (rfacts_aout g len Hrf ltac:(lia)) as (Hrfa & Hlra).
    eapply mspec_bind.
    { eapply mspec_pre; [apply (gz_decomp_rdu Y (set_aout len g) p s0 Hrfa Hfd Hgz Hh)|].
      intros s mo H. refine (rd_at_same dblocks iblocks Y g _ p s0 s mo _ eq_refl H). rewrite !hblk_eq. reflexivity. }
    intros [[g1 got] r1]. apply mspec_pointwise. intros s mo (Hrd1 & Hrf1 & Hlr1 & Hh1 & Hres). cbn [fst snd] in *.
    cbv beta iota zeta. rewrite Hh1.
    replace (x_pos (g_x g1) + 0) with (x_pos (g_x g1)) by lia. replace (len - 0) with len by lia.
    change (set_pos (x_pos (g_x g1)) (set_have 0 g1)) with (set_have 0 g1).
    replace (len =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [orb].
    pose proof (look_rel_trans _ _ _ Hlra Hlr1) as Hlr.
    pose proof Hlr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Ep1 & _).
    assert (Hrd2 : rd_at Y (set_have 0 g1) p s0 s mo).
    { refine (rd_at_same dblocks iblocks Y g1 _ p s0 s mo _ eq_refl Hrd1). rewrite !hblk_eq. reflexivity. }
    pose proof (rdrel_trans _ _ _ (look_rdrel _ _ Hlr) (h0_rdrel g1)) as Hrel2.
    destruct Hres as [(-> & Heof1) | ->].
    + cbn [Z.eqb Pos.eqb].
      eapply mspec_conseq; [apply (read_eof14 n Y (set_have 0 g1) len (acc ++ got) p s0 ltac:(lia) (rfacts_h0 g1 Hrf1)
                                     eq_refl Heof1)| |].
      * intros s' mo' [-> ->]. exact Hrd2.
      * intros r s' mo' (Hrd3 & Hrf3 & Hrel3 & Ep3).
        split; [exact Hrd3|]. split; [exact Hrf3|].
        split; [exact (rdrel_trans _ _ _ Hrel2 Hrel3)| rewrite Ep3; exact Ep1].
    + cbn [Z.eqb Pos.eqb]. apply mspec_ret. intros s' mo' [-> ->]. cbn [fst].
      split; [exact Hrd2|]. split; [exact (rfacts_h0 g1 Hrf1)|]. split; [exact Hrel2| exact Ep1].
Qed.

(** zlib 1.4's gz_read loop: the bytes in [out] copied (then a stop on [len] reached or a deferred error), then as
    [read_B14]; the position grown by at most [len]. *)
Lemma read_C14 : forall n Y (g : G) len acc p s0, (3 <= n)%nat -> rfacts g -> fd_rangeb (g_fd g) = true ->
  0 < len < 2 ^ 31 -> x_pos (g_x g) + len <= POS_MAX ->
  mspec (rd_at Y g p s0) (gz_read_loop gops gfuel n g len acc)
        (fun r s mo => rd_at Y (fst (fst r)) p s0 s mo /\ rfacts (fst (fst r)) /\ rdrel g (fst (fst r))
                       /\ x_pos (g_x (fst (fst r))) <= x_pos (g_x g) + len).
Proof.
  intros n Y g len acc p s0 Hn Hrf Hfd Hl Hp. pose proof Hrf as (Hm & Her & Hgok & _).
  destruct (Z.eq_dec (x_have (g_x g)) 0) as [Hh|Hh].
  { eapply mspec_conseq; [apply (read_B14 n Y g len acc p s0 ltac:(lia) Hrf Hfd Hh Hl)| intros s mo H; exact H|].
    intros r s mo (Hrd1 & Hrf1 & Hrel & Ep). split; [exact Hrd1|]. split; [exact Hrf1|]. split; [exact Hrel| lia]. }
  assert (Hh0 : 0 < x_have (g_x g)) by (unfold gz_ok in Hgok; lia).
  destruct n as [|n]; [lia|]. rewrite (read_step14 n g len acc Hh Hl).
  set (k := Z.min len (x_have (g_x g))).
  assert (Hk : 0 < k <= x_have (g_x g) /\ k <= len) by (unfold k; lia).
  pose proof (rfacts_upd g k Hrf (proj1 Hk) ltac:(lia)) as Hrf1.
  destruct ((len - k =? 0) || negb (g_err g =? Z_OK)) eqn:E0.
  - apply mspec_ret. intros s mo H. cbn [fst].
    split; [exact (rd_at_upd Y g k p s0 s mo H)|]. split; [exact Hrf1|].
    split; [apply upd_rdrel; lia| rewrite upd_pos; lia].
  - apply orb_false_iff in E0 as [E0 _]. apply Z.eqb_neq in E0.
    assert (Ek : k = x_have (g_x g)) by (unfold k in *; lia).
    eapply mspec_conseq; [apply (read_B14 n Y (PRead.pr_upd g k) (len - k) _ p s0 ltac:(lia) Hrf1 Hfd
                                          ltac:(rewrite upd_have; lia) ltac:(lia))| apply rd_at_upd|].
    intros r s mo (Hrd1 & Hrf2 & Hrel & Ep). rewrite upd_pos in Ep.
    split; [exact Hrd1|]. split; [exact Hrf2|].
    split; [exact (rdrel_trans _ _ _ (upd_rdrel g k ltac:(lia)) Hrel)| lia].
Qed.

(** gz_read (zlib 1.4) on a read handle of the empty file: a pending skip consumed, then the bytes in [out], then
    past set if bytes were still wanted at the end; the position used grown by at most [len]. *)
Lemma gz_read_rd : forall Y (g : G) len p s0, rfacts g -> fd_rangeb (g_fd g) = true -> 0 <= len < 2 ^ 31 ->
  gz_used g + len <= POS_MAX ->
  mspec (rd_at Y g p s0) (gz_read gops gfuel g len)
        (fun r s mo => rd_at Y (fst r) p s0 s mo /\ rfacts (fst r) /\ g_mode (fst r) = g_mode g
                       /\ g_fd (fst r) = g_fd g /\ gz_used (fst r) <= gz_used g + len
                       /\ x_pos (g_x g) <= x_pos (g_x (fst r))).
Proof.
  intros Y g len p s0 Hrf Hfd Hl Hu. unfold gz_read. cbn [gbind gret gzops].
  destruct (len =? 0) eqn:El.
  { apply mspec_ret. intros s mo H. cbn [fst].
    split; [exact H|]. split; [exact Hrf|]. split; [reflexivity|]. split; [reflexivity|]. split; lia. }
  apply Z.eqb_neq in El.
  eapply mspec_bind; [apply (skip_pending_rd Y g p s0 Hrf Hfd ltac:(lia))|].
  intros [g1 r1]. cbn [fst snd]. apply mspec_pointwise.
  intros s mo (Hrd1 & Hrf1 & (E1 & E2 & E3 & E4 & E5 & E6) & Hr1 & Hs1 & _).
  destruct (Z.eqb_spec r1 (-1)) as [Er|Er].
  { apply mspec_ret. intros s' mo' [-> ->]. cbn [fst].
    split; [exact Hrd1|]. split; [exact Hrf1|]. split; [exact E2|]. split; [exact E3|]. split; lia. }
  specialize (Hs1 Er).
  pose proof Hrf1 as (_ & _ & Hgok1 & _).
  assert (Es1 : g_seek g1 = 0) by (rewrite (gz_ok_seek g1 Hgok1), Hs1; reflexivity).
  pose proof (PRead.pr_used0 _ Es1) as Eu1.
  eapply mspec_bind; [eapply mspec_pre; [apply (read_C14 gfuel Y g1 len [] p s0 ltac:(pose proof fuel_pos; lia) Hrf1
                                                 ltac:(rewrite E3; exact Hfd) ltac:(lia) ltac:(lia))|]|].
  { intros s' mo' [-> ->]. exact Hrd1. }
  intros [[g2 got] lft]. apply mspec_ret. intros s' mo' (Hrd2 & Hrf2 & (F1 & F2 & F3 & F4 & F5 & F6) & Hp2).
  cbn [fst snd] in *.
  pose proof (PRead.pr_used0 g2 ltac:(congruence)) as Eu2.
  destruct (negb (lft =? 0) && negb (g_eof g2 =? 0)); cbn [fst].
  - split; [exact (rd_at_past Y g2 p s0 s' mo' Hrd2)|]. split; [exact (rfacts_past g2 Hrf2)|].
    change (g_mode g2 = g_mode g /\ g_fd g2 = g_fd g /\ gz_used g2 <= gz_used g + len /\ x_pos (g_x g) <= x_pos (g_x g2)).
    split; [congruence|]. split; [congruence|]. split; lia.
  - split; [exact Hrd2|]. split; [exact Hrf2|]. split; [congruence|]. split; [congruence|]. split; lia.
Qed.

(** gz_read at [h_own]: the read rows' common call. *)
Lemma gz_read_api : forall Y C (g : G) len p s0, g_mode g = GZ_READ -> 0 <= len < 2 ^ 31 -> gz_room (Some g) len ->
  fd_on s0 (g_fd g) p ->
  mspec (fun s mo => s = s0 /\ h_own Y C (Some g) s mo) (gz_read gops gfuel g len)
        (fun r s mo => h_own Y C (Some (fst r)) s mo /\ gz_step (Some g) (Some (fst r)) len
                       /\ gmove (g_fd g) p s0 s /\ g_again (fst r) = 0).
Proof.
  intros Y C g len p s0 Hm Hl Hroom Hon.
  apply mspec_pointwise. intros s1 mo1 [-> (Ho & Hok)].
  destruct (rfacts_of_h_ok s0 g C Hok Hm) as (Hrf & Hfd & Hrd).
  assert (Hu : gz_used g + len <= POS_MAX) by (unfold gz_used; exact (Hroom g eq_refl)).
  pose proof (offb_of_h_ok s0 g C Hok Hm) as Hof.
  eapply mspec_conseq; [apply (gz_read_rd Y g len p s0 Hrf Hfd Hl Hu)| |].
  - intros s mo [-> ->]. split; [exact Ho|]. split; [exact Hrd|]. split; [exact Hon|].
    split; [apply gmove_refl| exact Hof].
  - intros r s mo ((Ho' & He' & Hon' & Hmv' & Hof') & Hrf1 & Em1 & Efd1 & Hu1 & Hp1).
    pose proof Hrf1 as (Hm1 & Her1 & _).
    pose proof (Her1 Hm1) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hag1).
    rewrite Efd1 in He', Hon', Hmv', Hof'.
    split; [exact (h_own_rd Y C g (fst r) s mo Hrf1 Efd1 Hfd Ho' He' Hof')|]. split; [| split; [exact Hmv'| exact Hag1]].
    split; [intros E; discriminate E|]. intros g' g'' E1 E2. injection E1 as <-. injection E2 as <-.
    split; [exact Em1|]. split; [exact Efd1|]. split; lia.
Qed.

(** not_reading is false only on a read handle. *)
Lemma reading_mode : forall g : G, not_reading g = false -> g_mode g = GZ_READ.
Proof.
  intros g E. unfold not_reading in E. apply orb_false_iff in E as [E _]. apply negb_false_iff, Z.eqb_eq in E. exact E.
Qed.

(** zlib 1.4's read_unstall on a read handle at [h_own]: the identity (no stall: [er_api]'s slot 16). *)
Lemma read_unstall_m : forall Y C (g : G) s0, g_mode g = GZ_READ ->
  mspec (fun s mo => s = s0 /\ h_own Y C (Some g) s mo) (read_unstall gops g)
        (fun g' s mo => (s = s0 /\ h_own Y C (Some g) s mo) /\ g' = g).
Proof.
  intros Y C g s0 Hm. apply mspec_pointwise. intros s mo [-> (Ho & Hok)].
  destruct (rfacts_of_h_ok s0 g C Hok Hm) as ((Hm' & Her & _) & _).
  pose proof (Her Hm') as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hag).
  unfold read_unstall. rewrite Hag. cbn [Z.eqb negb gret gzops].
  apply mspec_ret. intros s' mo' [-> ->]. split; [| reflexivity]. split; [reflexivity|]. split; assumption.
Qed.

(** The post of a read row from gz_read_api's. *)
Lemma read_row_post : forall Y C (g g1 : G) k p s0 s mo, g_mode g = GZ_READ ->
  h_own Y C (Some g1) s mo -> gz_step (Some g) (Some g1) k -> gmove (g_fd g) p s0 s ->
  h_own Y C (Some g1) s mo /\ gz_step (Some g) (Some g1) k /\ w_grow obound wcost s0 s (Some g) (Some g1) k
  /\ (forall g', Some g = Some g' -> gmove (g_fd g') p s0 s)
  /\ (Some g = None -> Some g1 = None /\ gs_fds s = gs_fds s0 /\ gs_fs s = gs_fs s0).
Proof.
  intros Y C g g1 k p s0 s mo Hm H1 H2 H3. split; [exact H1|]. split; [exact H2|].
  split; [intros g' g'' E1 _ Hw; injection E1 as <-; rewrite Hm in Hw; discriminate Hw|].
  split; [intros g' E1; injection E1 as <-; exact H3| intros E; discriminate E].
Qed.

(** gzread (for a C int [len]; zlib 1.4: read_unstall first, and a stall after no output is Z_ERRNO, which a read
    handle here never meets: [again] stays 0). *)
Lemma gzread_m : forall len, 0 <= len < 2 ^ 31 ->
  api_s dblocks iblocks dsinv obound wcost len hd2 (fun f => gzread gops gfuel f len).
Proof.
  intros len Hl. unfold api_s. intros Y C f p s0 Hroom Hlow Hon Hcap.
  destruct f as [g|].
  2:{ cbn [gzread gret gzops]. apply mspec_ret. intros s mo [-> H]. exact (post_same Y C None p s0 mo len ltac:(lia) H). }
  unfold gzread. cbn [gret gbind gzops].
  destruct (not_reading g) eqn:Enr.
  { apply mspec_ret. intros s mo [-> H]. exact (post_same Y C (Some g) p s0 mo len ltac:(lia) H). }
  pose proof (reading_mode g Enr) as Hm.
  eapply mspec_bind; [apply (read_unstall_m Y C g s0 Hm)|].
  intros g0. cbv beta. apply mspec_pure. intros ->.
  replace (len >? INT_MAX) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; unfold INT_MAX; lia).
  eapply mspec_bind; [apply (gz_read_api Y C g len p s0 Hm Hl Hroom (Hon g eq_refl))|].
  intros [g1 got]. cbn [fst snd]. cbv zeta. apply mspec_pointwise. intros s mo (H1 & H2 & H3 & Hag1).
  rewrite Hag1. cbn [Z.eqb negb]. rewrite andb_false_r. cbv beta iota.
  destruct ((zlen got =? 0) && negb ((g_err g1 =? Z_OK) || (g_err g1 =? Z_BUF_ERROR)));
    apply mspec_ret; intros s' mo' [-> ->]; exact (read_row_post Y C g g1 len p s0 s mo Hm H1 H2 H3).
Qed.

(** gzfread (gzfread_stmt's sizes). *)
Lemma gzfread_m : forall sz n, 0 <= sz < 2 ^ 31 -> 0 <= n < 2 ^ 31 -> sz * n < 2 ^ 31 ->
  api_s dblocks iblocks dsinv obound wcost (sz * n) hd2 (fun f => gzfread gops gfuel sz n f).
Proof.
  intros sz n Hs Hn Hsn. assert (Hk : 0 <= sz * n) by nia.
  unfold api_s. intros Y C f p s0 Hroom Hlow Hon Hcap.
  destruct f as [g|].
  2:{ cbn [gzfread gret gzops]. apply mspec_ret. intros s mo [-> H]. exact (post_same Y C None p s0 mo _ Hk H). }
  unfold gzfread. cbn [gret gbind gzops].
  destruct (not_reading g) eqn:Enr.
  { apply mspec_ret. intros s mo [-> H]. exact (post_same Y C (Some g) p s0 mo _ Hk H). }
  pose proof (reading_mode g Enr) as Hm.
  eapply mspec_bind; [apply (read_unstall_m Y C g s0 Hm)|].
  intros g0. cbv beta. apply mspec_pure. intros ->. cbv zeta.
  replace ((n * sz) mod 2 ^ 64) with (sz * n) by (rewrite Z.mod_small; nia).
  replace (negb (sz =? 0) && negb (sz * n / sz =? n)) with false.
  2:{ destruct (Z.eq_dec sz 0) as [-> | Hz]; [reflexivity|].
      rewrite (Z.mul_comm sz n), Z.div_mul by exact Hz. rewrite Z.eqb_refl. cbn [negb]. rewrite andb_false_r.
      reflexivity. }
  destruct (sz * n =? 0) eqn:Ez.
  { apply mspec_ret. intros s mo [-> H]. exact (post_same Y C (Some g) p s0 mo _ Hk H). }
  eapply mspec_bind; [apply (gz_read_api Y C g (sz * n) p s0 Hm ltac:(lia) Hroom (Hon g eq_refl))|].
  intros [g1 got]. cbn [fst snd]. apply mspec_ret. intros s mo (H1 & H2 & H3 & _).
  exact (read_row_post Y C g g1 (sz * n) p s0 s mo Hm H1 H2 H3).
Qed.

(** gzgetc: a byte out of [out], or gz_read of one (zlib 1.4: read_unstall first). *)
Lemma gzgetc_m : gzgetc_s dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                   d_params d_end i_init2 i_inflate i_reset i_end gfuel.
Proof.
  unfold gzgetc_s, api_s. intros Y C f p s0 Hroom Hlow Hon Hcap.
  destruct f as [g|].
  2:{ cbn [gzgetc gret gzops]. apply mspec_ret. intros s mo [-> H]. exact (post_same Y C None p s0 mo 1 ltac:(lia) H). }
  unfold gzgetc. cbn [gret gbind gzops].
  destruct (not_reading g) eqn:Enr.
  { apply mspec_ret. intros s mo [-> H]. exact (post_same Y C (Some g) p s0 mo 1 ltac:(lia) H). }
  pose proof (reading_mode g Enr) as Hm.
  eapply mspec_bind; [apply (read_unstall_m Y C g s0 Hm)|].
  intros g0. cbv beta. apply mspec_pure. intros ->.
  destruct (negb (x_have (g_x g) =? 0)) eqn:Eh.
  - apply negb_true_iff, Z.eqb_neq in Eh. apply mspec_ret. intros s mo [-> (Ho & Hok)].
    destruct (rfacts_of_h_ok s0 g C Hok Hm) as (Hrf & Hfd & Hrd). pose proof Hrf as (_ & _ & Hgok & _).
    assert (Hh0 : 0 < x_have (g_x g)) by (unfold gz_ok in Hgok; lia).
    pose proof (used_ge_pos g Hgok) as Hup. pose proof (Hroom g eq_refl) as Hr. fold (gz_used g) in Hr.
    pose proof (rfacts_upd g 1 Hrf ltac:(lia) ltac:(lia)) as Hrf1.
    change (set_xnext (x_next (g_x g) + 1) (set_pos (x_pos (g_x g) + 1) (set_have (x_have (g_x g) - 1) g)))
      with (PRead.pr_upd g 1).
    apply (read_row_post Y C g _ 1 p s0 s0 mo Hm).
    + rewrite <- (hblk_upd g 1) in Ho.
      exact (h_own_rd Y C g _ s0 mo Hrf1 eq_refl Hfd Ho Hrd (offb_of_h_ok s0 g C Hok Hm)).
    + split; [intros E; discriminate E|]. intros g' g'' E1 E2. injection E1 as <-. injection E2 as <-.
      split; [reflexivity|]. split; [reflexivity|]. unfold gz_used. rewrite upd_pos. split; [| lia].
      change (g_seek (PRead.pr_upd g 1)) with (g_seek g). change (g_skip (PRead.pr_upd g 1)) with (g_skip g). lia.
    + apply gmove_refl.
  - eapply mspec_bind; [apply (gz_read_api Y C g 1 p s0 Hm ltac:(lia) Hroom (Hon g eq_refl))|].
    intros [g1 got]. cbn [fst snd]. apply mspec_ret. intros s mo (H1 & H2 & H3 & _).
    exact (read_row_post Y C g g1 1 p s0 s mo Hm H1 H2 H3).
Qed.


(* ------------------------------------------------------------------------- *)
(* gzgets                                                                    *)
(* ------------------------------------------------------------------------- *)

(** gz_skip's and gzgets' copy, in form. *)
Lemma sk_eq : forall (g : G) k,
  set_pos (x_pos (g_x g) + k) (set_xnext (x_next (g_x g) + k) (set_have (x_have (g_x g) - k) g)) = PRead.pr_upd g k.
Proof. reflexivity. Qed.

(** memchr's hit in the window of [k] bytes: within it. *)
Lemma gets_k : forall (l : list Z) off k i c, 0 <= k ->
  find (fun p => snd p =? 10) (combine (seq 0 (length (lsub l off k))) (lsub l off k)) = Some (i, c) ->
  0 < Z.of_nat i + 1 <= k.
Proof.
  intros l off k i c Hk Hf. apply find_some in Hf as [Hin _]. apply in_combine_l, in_seq in Hin.
  unfold lsub in Hin. rewrite length_firstn in Hin. lia.
Qed.

(** gzgets' loop with nothing in [out] (zlib 1.4): a fetch, then the end of the file, or the fetch's failure with no
    output. *)
Lemma gets_A : forall n Y (g : G) left acc p s0, (1 <= n)%nat -> rfacts g -> fd_rangeb (g_fd g) = true ->
  x_have (g_x g) = 0 ->
  mspec (rd_at Y g p s0) (gzgets_loop gops gfuel n g left acc)
        (fun r s mo => rd_at Y (fst (fst r)) p s0 s mo /\ rfacts (fst (fst r)) /\ rdrel g (fst (fst r))
                       /\ x_pos (g_x (fst (fst r))) = x_pos (g_x g)).
Proof.
  intros n Y g left acc p s0 Hn Hrf Hfd Hh. destruct n as [|n]; [lia|].
  cbn [gzgets_loop gbind gret gzops]. rewrite Hh, Z.eqb_refl.
  eapply mspec_bind; [apply (gz_fetch_rd Y g p s0 Hrf Hfd Hh)|].
  intros [g1 r1]. cbn [fst snd]. apply mspec_pointwise. intros s mo (Hrd1 & Hrf1 & Hlr1 & Hres).
  pose proof Hlr1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Ep1 & Eh1).
  rewrite Eh1, Hh.
  destruct Hres as [(-> & _) | ->].
  - cbn [Z.eqb Pos.eqb andb].
    apply mspec_ret. intros s' mo' [-> ->]. cbn [fst].
    split; [exact (rd_at_past Y g1 p s0 s mo Hrd1)|]. split; [exact (rfacts_past g1 Hrf1)|].
    split; [exact (rdrel_trans _ _ _ (look_rdrel _ _ Hlr1) (past_rdrel g1))| exact Ep1].
  - cbn [Z.eqb Pos.eqb andb]. apply mspec_ret. intros s' mo' [-> ->]. cbn [fst].
    split; [exact Hrd1|]. split; [exact Hrf1|]. split; [exact (look_rdrel _ _ Hlr1)| exact Ep1].
Qed.

(** gzgets' loop: up to a newline or [left] bytes out of [out], then as [gets_A]; the position grown by at most
    [left]. *)
Lemma gets_B : forall n Y (g : G) left acc p s0, (2 <= n)%nat -> rfacts g -> fd_rangeb (g_fd g) = true ->
  0 < left -> x_pos (g_x g) + left <= POS_MAX ->
  mspec (rd_at Y g p s0) (gzgets_loop gops gfuel n g left acc)
        (fun r s mo => rd_at Y (fst (fst r)) p s0 s mo /\ rfacts (fst (fst r)) /\ rdrel g (fst (fst r))
                       /\ x_pos (g_x (fst (fst r))) <= x_pos (g_x g) + left).
Proof.
  intros n Y g left acc p s0 Hn Hrf Hfd Hl Hp. pose proof Hrf as (Hm & Her & Hgok & _).
  destruct (Z.eq_dec (x_have (g_x g)) 0) as [Hh|Hh].
  { eapply mspec_conseq; [apply (gets_A n Y g left acc p s0 ltac:(lia) Hrf Hfd Hh)| intros s mo H; exact H|].
    intros r s mo (H1 & H2 & H3 & H4). split; [exact H1|]. split; [exact H2|]. split; [exact H3| lia]. }
  assert (Hh0 : 0 < x_have (g_x g)) by (unfold gz_ok in Hgok; lia).
  destruct n as [|n]; [lia|]. cbn [gzgets_loop gbind gret gzops].
  rewrite (proj2 (Z.eqb_neq _ _) Hh). cbn [Z.eqb Pos.eqb].
  eapply mspec_bind with (Q1 := fun x s mo => x = (g, 0) /\ rd_at Y g p s0 s mo).
  { apply mspec_ret. intros s mo H. split; [reflexivity| exact H]. }
  intros [g1 r1]. apply mspec_pointwise. intros s mo (E & Hrd). injection E as -> ->.
  cbn [Z.eqb Pos.eqb andb]. rewrite (proj2 (Z.eqb_neq _ _) Hh). cbv zeta.
  set (k := Z.min (x_have (g_x g)) left).
  assert (Hk : 0 < k <= x_have (g_x g) /\ k <= left) by (unfold k; lia).
  assert (POST : forall k', 0 < k' <= k ->
     rd_at Y (PRead.pr_upd g k') p s0 s mo /\ rfacts (PRead.pr_upd g k') /\ rdrel g (PRead.pr_upd g k')
     /\ x_pos (g_x (PRead.pr_upd g k')) <= x_pos (g_x g) + left).
  { intros k' Hk'. split; [exact (rd_at_upd Y g k' p s0 s mo Hrd)|].
    split; [exact (rfacts_upd g k' Hrf ltac:(lia) ltac:(lia))|]. split; [apply upd_rdrel; lia| rewrite upd_pos; lia]. }
  destruct (find (fun p0 => snd p0 =? 10) _) as [[i c]|] eqn:Ef.
  - (* a newline: the copy ends after it *)
    pose proof (gets_k (b_data (g_out g)) (x_next (g_x g)) k i c ltac:(lia) Ef) as Hi.
    cbv beta iota. rewrite ?sk_eq. cbn [negb]. rewrite andb_false_r.
    apply mspec_ret. intros s' mo' [-> ->]. cbn [fst]. exact (POST (Z.of_nat i + 1) ltac:(lia)).
  - cbv beta iota. rewrite ?sk_eq. cbn [negb]. rewrite andb_true_r.
    destruct (left - k =? 0) eqn:Ez; cbn [negb].
    + apply mspec_ret. intros s' mo' [-> ->]. cbn [fst]. exact (POST k ltac:(lia)).
    + (* [out] emptied: as gets_A from there *)
      apply Z.eqb_neq in Ez.
      assert (Ek : k = x_have (g_x g)) by (unfold k in *; lia).
      eapply mspec_conseq; [apply (gets_A n Y (PRead.pr_upd g k) (left - k) _ p s0 ltac:(lia)
                                          (rfacts_upd g k Hrf (proj1 Hk) ltac:(lia)) Hfd ltac:(rewrite upd_have; lia))|
                            intros s' mo' [-> ->]; exact (rd_at_upd Y g k p s0 s mo Hrd)|].
      intros r s' mo' (H1 & H2 & H3 & H4). rewrite upd_pos in H4.
      split; [exact H1|]. split; [exact H2|]. split; [exact (rdrel_trans _ _ _ (upd_rdrel g k ltac:(lia)) H3)| lia].
Qed.

(** A read row's handle after the read path: [h_own], the step, the ghost's move. *)
Lemma rd_api_post : forall Y C (g g1 : G) k p s0 s mo, fd_rangeb (g_fd g) = true ->
  rd_at Y g1 p s0 s mo -> rfacts g1 -> g_mode g1 = g_mode g -> g_fd g1 = g_fd g ->
  gz_used g1 <= Z.max 0 (gz_used g) + k -> Z.min 0 (x_pos (g_x g)) - 1 <= x_pos (g_x g1) ->
  h_own Y C (Some g1) s mo /\ gz_step (Some g) (Some g1) k /\ gmove (g_fd g) p s0 s.
Proof.
  intros Y C g g1 k p s0 s mo Hfd (Ho' & He' & Hon' & Hmv' & Hof') Hrf1 Em1 Efd1 Hu1 Hp1.
  rewrite Efd1 in He', Hon', Hmv', Hof'.
  split; [exact (h_own_rd Y C g g1 s mo Hrf1 Efd1 Hfd Ho' He' Hof')|]. split; [| exact Hmv'].
  split; [intros E; discriminate E|]. intros g' g'' E1 E2. injection E1 as <-. injection E2 as <-.
  split; [exact Em1|]. split; [exact Efd1|]. split; lia.
Qed.

(** gzgets (for [len >= 0]: a negative [len] returns the handle as it was, and [gz_step f f len] needs
    [0 <= len]).  zlib 1.4: read_unstall first; a pending skip consumed; [len = 1] gives the empty string. *)
Lemma gzgets_m : forall len, 0 <= len ->
  api_s dblocks iblocks dsinv obound wcost len hd1 (fun f => gzgets gops gfuel f len).
Proof.
  intros len Hl. unfold api_s. intros Y C f p s0 Hroom Hlow Hon Hcap.
  destruct f as [g|].
  2:{ cbn [gzgets gret gzops]. apply mspec_ret. intros s mo [-> H]. exact (post_same Y C None p s0 mo len Hl H). }
  unfold gzgets. cbn [gret gbind gzops].
  destruct (len <? 1) eqn:E1.
  { apply mspec_ret. intros s mo [-> H]. exact (post_same Y C (Some g) p s0 mo len Hl H). }
  apply Z.ltb_ge in E1.
  destruct (not_reading g) eqn:Enr.
  { apply mspec_ret. intros s mo [-> H]. exact (post_same Y C (Some g) p s0 mo len Hl H). }
  pose proof (reading_mode g Enr) as Hm.
  eapply mspec_bind; [apply (read_unstall_m Y C g s0 Hm)|].
  intros g0. cbv beta. apply mspec_pure. intros ->.
  apply mspec_pointwise. intros s1 mo1 [-> (Ho & Hok)].
  destruct (rfacts_of_h_ok s0 g C Hok Hm) as (Hrf & Hfd & Hrd).
  assert (Hu : gz_used g + len <= POS_MAX) by (unfold gz_used; exact (Hroom g eq_refl)).
  assert (Hrd0 : rd_at Y g p s0 s0 mo1).
  { split; [exact Ho|]. split; [exact Hrd|]. split; [exact (Hon g eq_refl)|].
    split; [apply gmove_refl| exact (offb_of_h_ok s0 g C Hok Hm)]. }
  eapply mspec_bind; [eapply mspec_pre; [apply (skip_pending_rd Y g p s0 Hrf Hfd ltac:(lia))| intros s mo [-> ->]; exact Hrd0]|].
  intros [g1 r1]. cbn [fst snd]. apply mspec_pointwise.
  intros s mo (Hrd1 & Hrf1 & (E1' & Em1 & Efd1 & E4' & Ep1 & Eu1) & Hr1 & Hs1 & _).
  destruct (Z.eqb_spec r1 (-1)) as [Er|Er].
  { apply mspec_ret. intros s' mo' [-> ->].
    destruct (rd_api_post Y C g g1 len p s0 s mo Hfd Hrd1 Hrf1 Em1 Efd1 ltac:(lia) ltac:(lia)) as (H1 & H2 & H3).
    exact (read_row_post Y C g g1 len p s0 s mo Hm H1 H2 H3). }
  specialize (Hs1 Er).
  pose proof Hrf1 as (_ & _ & Hgok1 & _).
  assert (Es1 : g_seek g1 = 0) by (rewrite (gz_ok_seek g1 Hgok1), Hs1; reflexivity).
  pose proof (PRead.pr_used0 _ Es1) as Eu1'.
  destruct (len - 1 =? 0) eqn:E2.
  { apply mspec_ret. intros s' mo' [-> ->].
    destruct (rd_api_post Y C g g1 len p s0 s mo Hfd Hrd1 Hrf1 Em1 Efd1 ltac:(lia) ltac:(lia)) as (H1 & H2 & H3).
    exact (read_row_post Y C g g1 len p s0 s mo Hm H1 H2 H3). }
  apply Z.eqb_neq in E2.
  eapply mspec_bind; [eapply mspec_pre; [apply (gets_B gfuel Y g1 (len - 1) [] p s0 ltac:(pose proof fuel_pos; lia) Hrf1
                                                 ltac:(rewrite Efd1; exact Hfd) ltac:(lia) ltac:(lia))|]|].
  { intros s' mo' [-> ->]. exact Hrd1. }
  intros [[g2 got] failed]. cbn [fst snd].
  apply mspec_ret. intros s' mo' (Hrd2 & Hrf2 & (F1 & F2 & F3 & F4 & F5 & F6) & Hp2).
  pose proof (PRead.pr_used0 g2 ltac:(congruence)) as Eu2.
  destruct (rd_api_post Y C g g2 len p s0 s' mo' Hfd Hrd2 Hrf2 ltac:(congruence) ltac:(congruence) ltac:(lia) ltac:(lia))
    as (H1 & H2 & H3).
  exact (read_row_post Y C g g2 len p s0 s' mo' Hm H1 H2 H3).
Qed.


(* ------------------------------------------------------------------------- *)
(* gzungetc                                                                  *)
(* ------------------------------------------------------------------------- *)

Lemma lput_len : forall (l : list Z) off bs, 0 <= off -> off + zlen bs <= zlen l -> zlen (lput l off bs) = zlen l.
Proof. intros l off bs H1 H2. unfold lput, zlen in *. rewrite !length_app, length_firstn, length_skipn. lia. Qed.

Lemma lput_bytes : forall (l : list Z) off bs, Forall (fun c => 0 <= c < 256) l -> Forall (fun c => 0 <= c < 256) bs ->
  Forall (fun c => 0 <= c < 256) (lput l off bs).
Proof.
  intros l off bs Hl Hb. unfold lput. apply Forall_app. split.
  - rewrite <- (firstn_skipn (Z.to_nat off) l) in Hl. apply Forall_app in Hl as [H _]. exact H.
  - apply Forall_app. split; [exact Hb|].
    rewrite <- (firstn_skipn (Z.to_nat off + length bs) l) in Hl. apply Forall_app in Hl as [_ H]. exact H.
Qed.

Lemma land255 : forall c, 0 <= c -> 0 <= Z.land c 255 < 256.
Proof. intros c Hc. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2 ^ 8) with 256. apply Z.mod_pos_bound. lia. Qed.

(** gzungetc's handle: x.have, x.next, x.pos and [out]'s bytes set, past cleared. *)
Definition ug (g : G) (h n pos : Z) (ob : list Z) : G := set_past 0 (set_pos pos (set_outb ob (set_xnext n (set_have h g)))).

Lemma hblk_ug : forall (g : G) h n pos ob, hblk (Some (ug g h n pos ob)) = hblk (Some g).
Proof. intros g h n pos ob. rewrite !hblk_eq. reflexivity. Qed.

Lemma used_ug : forall (g : G) h n pos ob, g_seek g = 0 -> gz_used (ug g h n pos ob) = pos.
Proof.
  intros g h n pos ob Hs. unfold gz_used. change (g_seek (ug g h n pos ob)) with (g_seek g). rewrite Hs.
  change (x_pos (g_x (ug g h n pos ob))) with pos. cbn [Z.eqb]. lia.
Qed.

Lemma rfacts_ug : forall (g : G) h n pos ob, rfacts g -> g_size g <> 0 -> 0 < h < 2 ^ 31 -> 0 <= n ->
  n + h = 2 * g_size g -> - POS_MAX <= pos <= POS_MAX -> zlen ob = 2 * g_size g ->
  Forall (fun c => 0 <= c < 256) ob -> rfacts (ug g h n pos ob).
Proof.
  intros g h n pos ob (Hm & Her & Hok & Hsrc & Hio & Hz) Hs Hh Hn Hnh Hp Hl Hb.
  destruct (Her Hm) as (A1 & A2 & A3 & A4 & _ & A6 & A7 & A8 & A9 & A10 & A11 & A12 & _ & A14 & A15 & A16).
  split; [exact Hm|].
  split.
  { intros _. refine (conj A1 (conj A2 (conj A3 (conj A4 (conj _ (conj A6 (conj A7 (conj A8 (conj A9 (conj A10
                       (conj A11 (conj A12 (conj Hb (conj A14 (conj A15 A16))))))))))))))). intros _. exact Hnh. }
  split.
  { unfold gz_ok in *.
    destruct Hok as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                     H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26).
    refine (conj _ (conj _ (conj _ (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
           (conj _ (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj H21
           (conj H22 (conj _ (conj H24 (conj H25 H26))))))))))))))))))))))))).
    - change (0 <= h < 2 ^ 31). lia.
    - change (0 <= n <= 2 * g_size g). lia.
    - exact Hp.
    - change (in_int 0). unfold in_int. lia.
    - intros _. change (zlen ob = (if g_mode g =? GZ_READ then 2 else 1) * g_size g). rewrite Hm. exact Hl. }
  split; [exact Hsrc|]. split; [exact Hio| exact Hz].
Qed.

(** gz_error(state, err, msg) on a read handle: x.have kept or cleared, the error Z_MEM_ERROR or Z_DATA_ERROR. *)
Lemma rfacts_seterr : forall (g : G) h e m, rfacts g -> (h = 0 \/ h = x_have (g_x g)) ->
  (e = Z_MEM_ERROR \/ e = Z_DATA_ERROR) -> msg_ok (set_msg m (set_err e (set_have h g))) ->
  rfacts (set_msg m (set_err e (set_have h g))).
Proof.
  intros g h e m (Hm & Her & Hok & Hsrc & Hio & Hz) Hh He Hmo.
  destruct (Her Hm) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & _ & A10 & A11 & _ & A13 & A14 & _ & A16).
  split; [exact Hm|].
  split.
  { intros _. refine (conj A1 (conj A2 (conj A3 (conj A4 (conj _ (conj A6 (conj A7 (conj A8 (conj _ (conj A10
                     (conj A11 (conj Hmo (conj A13 (conj A14 (conj _ A16))))))))))))))).
    - change (h <> 0 -> x_next (g_x g) + h = 2 * g_size g). intros Hn.
      destruct Hh as [-> | ->]; [contradiction| exact (A5 Hn)].
    - change (e = Z_OK \/ e = Z_MEM_ERROR \/ e = Z_DATA_ERROR \/ e = Z_BUF_ERROR).
      destruct He as [-> | ->]; [right; left| right; right; left]; reflexivity.
    - change (e = Z_BUF_ERROR -> g_eof g = 1 /\ g_how g = GZIP). intros E. exfalso.
      destruct He as [-> | ->]; unfold Z_MEM_ERROR, Z_DATA_ERROR, Z_BUF_ERROR in E; lia. }
  split.
  { unfold gz_ok in *.
    destruct Hok as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                     H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26).
    refine (conj _ (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
           (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj _ (conj H19 (conj H20 (conj H21
           (conj H22 (conj H23 (conj H24 (conj H25 H26))))))))))))))))))))))))).
    - change (0 <= h < 2 ^ 31). destruct Hh as [-> | ->]; lia.
    - change (in_int e). destruct He as [-> | ->]; unfold in_int, Z_MEM_ERROR, Z_DATA_ERROR; lia. }
  split; [exact Hsrc|]. split; [exact Hio| exact Hz].
Qed.

Lemma look_used : forall g g' : G, look_rel g g' -> gz_used g' = gz_used g.
Proof. intros g g' (_ & _ & _ & _ & _ & _ & _ & E8 & E9 & E10 & _). unfold gz_used. rewrite E8, E9, E10. reflexivity. Qed.

(** The read row's post for gzungetc's handle. *)
Lemma ug_post : forall Y C (g g1 : G) h n pos ob p s0 s mo, fd_rangeb (g_fd g) = true ->
  rd_at Y g1 p s0 s mo -> rfacts (ug g1 h n pos ob) -> g_mode g1 = g_mode g -> g_fd g1 = g_fd g -> g_seek g1 = 0 ->
  pos <= gz_used g + 1 -> Z.min 0 (x_pos (g_x g)) - 1 <= pos ->
  h_own Y C (Some (ug g1 h n pos ob)) s mo /\ gz_step (Some g) (Some (ug g1 h n pos ob)) 1 /\ gmove (g_fd g) p s0 s.
Proof.
  intros Y C g g1 h n pos ob p s0 s mo Hfd Hrd Hrf Em Efd Es Hu Hp.
  apply (rd_api_post Y C g _ 1 p s0 s mo Hfd).
  - exact (rd_at_same dblocks iblocks Y g1 _ p s0 s mo (hblk_ug g1 h n pos ob) eq_refl Hrd).
  - exact Hrf.
  - exact Em.
  - exact Efd.
  - rewrite (used_ug g1 h n pos ob Es). lia.
  - exact Hp.
Qed.

(** zlib 1.4's read_unstall on a read handle, on [rd_at]: the identity (no stall: [er_api]'s slot 16). *)
Lemma read_unstall_rd : forall Y (g : G) p s0, rfacts g ->
  mspec (rd_at Y g p s0) (read_unstall gops g) (fun g' s mo => rd_at Y g p s0 s mo /\ g' = g).
Proof.
  intros Y g p s0 (Hm & Her & _).
  pose proof (Her Hm) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hag).
  unfold read_unstall. rewrite Hag. cbn [Z.eqb negb gret gzops].
  apply mspec_ret. intros s mo H. split; [exact H| reflexivity].
Qed.

(** gzungetc (zlib 1.4): gz_look first on a new read handle; after a serious error with no buffer, -1; else
    read_unstall, a pending skip consumed, then the byte put back before [x.next] (at [out]'s end when it is empty,
    the data slid to the end when it starts at [out]), also after a serious error; [out] full raises Z_DATA_ERROR
    unless a serious error is pending.  x.pos lowered by one, which [gz_low1] leaves room for. *)
Lemma gzungetc_m : gzungetc_s dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                     d_params d_end i_init2 i_inflate i_reset i_end gfuel.
Proof.
  ltac2:(KReplay.run1z (kr_t_MRead ()) [] "#RUbp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp%Sp%Tp%Up%Vp%Wp%Xp%Yp%Zp%[p%\p'2p'3p'4g004^S10g00\_S11g00j:S12O1Q!s;$OJS13g0000g001>S14p,2DSp,2ISO3S15O1S16g00kFg00l6S17g00mES18Q!sR/f2g00I^S19g008TS1:O1O5g00nYS1;!sN-3O3Q15g004DS1<Q16f5g00QCS1=Q15f0O2S1>O3g00ohS1?f4g00[3S1@!t=11O4S1Af5O3pB1000i201gpB1120g0115S1B!sT,p,6oboundp,5wcostf3f5Q19Q1:O1f6O8Q13Q15Q!uJ30!sJ'O5Q!u;01!u;$Q!u6%3Q1>O3Q1?f9Q1Af:!ta'!t\%Q!tWA8f3!tW+;O8g012BS1CQ!w,$\?S1DQ16Q1!v5$E!s<$13PS1Fg00=nS1G!tR$7f1f;O3g014FS1Hp,4CE__!tE/7dblocksp,7i!s0'5dsinvp,5ISI__!ti+f?f>f6f1f0O=O2i212mopB0121i221s!s1$2g015US1Ig016eS1JQ17O1!v[0g017o!tX68strerrorp,9vsnprintfp,7d_init2p,9d_deflate!s<$resetp,8d_param!u-$_endp,7i!sY+i_in!sY'i!sY'5i_endO>S1Kp,5gfuelf>f4O8Q!vh$Q1FQ1GQ!vMd@f?g019>S1L!si,Q10f7f2O5S1M!vi%Q1Gg01:IS1N!y{17Q1M!y~+6!sM%;]S1O!yM?<f1!s_19!uB$!zQ'8!zQ$g01<kS1PQ1A!xC$3O4!zX1!sR$7g01>8S1QQ!~K%RO3Q!yn&6Q!uJ38f3O5Q!sJ/1Q1Dg01>Zg01?=S1Sg00J<S1TQ!s%3:O1O1S1UO1S1VO1S1WO1S1XO1S1YO1O1g01?[O2O1S1Zg01@SS1[f2O1Q1[f=O!}%$<g01AcS1\g01BQS1]!sF%]!sF%O2O2!uW%O2!s$%!zv%!zq%i231r!s1$3O5i244Hcap!v$$4i253Hon!s3$5i264Hlow!s4$6i275Hroom!s5$7f6!#3-5Q1>!#3/9Q!#5'$1O2S1^!#3:,!s>&3O2S1_!#3E':Q1Af;!#3EO9Q1_!#3F'<O8g01C`S1`g00>IS1a!z%14O4g00?WS1bO2S1cg01D=S1dg00VCS1eQ1d!#7#$f!tu$dQ1`Q!sj35O4Q1bO2f0O3!sI$!sO;7!sO0C!}$$!}-/!#4f%@O3!}:eDfC!vq&:O2S1g!#4l&!xn/!tu$J!tU%O2S1hg01D]S1if!z:%E;S1j!sE%g01FHS1k!#6y$!t$&8O2S1lg0086S1m!x\%4S1nO3S1og01FhS1p!sf$5!u_$!t<+5O2S1qg01H6S1rQ!wc$aES1s!vN18O4S1tg01HTS1uO2!sO%hRS1vg00gGS1w!sW4O1g006JS1xO2O2Q!tN&D!tQ$!x7$yQ15g01I`S1zQ!#7M6Q!#5s,8O7Q1y!sf+Q1qf0Q!v2&5f1O3S1{i282x0i292g'i2:1zn200112800012012912:S1|i2;1x!w?$;S1}O5!sn,8O3n010!s#$20100!t<$dQ1hQ1r!s%$ig01JoS1~!uy$1KLS20!#=/1O4S21g01LYS2!up$`Q!s6$MeS2!~f$O1!sc%O8S24!sc4Q!vO'`g005<S25!sI;S26!u1'EQ!y$,>Q!xq,27O3S28Q!xl-g01PGS29!w9;f0O6S2:!sS$!s\%y!s\%Q[S2;!woD0O7S2<!wr1hf0!vd'`f0!tm+2S2=!u77^!u7/>O3S2?!se%g01S2S2@fH!ux$Q!s>'!~A$vQ!zC3!sf$AO1S2B!sV$S2C!t=7=!zF%SOS2D!uM2xg01T_S2E!#>}2UnS2Fg00f:S2GQ2AO1!#6d'2S2Hg01VKS2I!s]3W[S2Jg01XhS2KQ14g01Z6S2L!u-4O2S2MQ2Fg01[CS2NQ!xt31O4!t@$!#:Z'2OO2S2P!tU/Qg01[`S2RfHQ19g00JaS2SQ!s%5!si'TO1S2UO1S2VO1S2WO1!s>%XO2S2YO3g01\>S2Z!vD1!t6$]OS2[!v\2!#8I%1O5O5S2\O5!s$$2fHO4!#7F%!x$$2BQ2PO2S2]Q!#4S2qQ!|w$Q!|r3!xH$^Q!|m+^Q!|h%S2_g01^_S2`!{E<1g01_nS2a!xh$1Q10O1g01aBO2S2bO8S2cQ1{!~e-0!~e%28pB0129S2dO5S2e!ya;Q!y\5Q!yW2Q2FQ2G!zn3!uh$5!~y%bUS2f!yn&!{P$Z!sg5PQ2!u&$gQ!z#5ccS2hQ2MQ2gg01doS2iQ2M!tY$BO3O3!w[%f1!#5D0S2jO4S2k!{41l!t-3Q2JQ!z}$Q!zx2Q2j!zy%m!to$fQ!sq3nQ2YO3!uD5nQ!yS2g01f;S2oQ2B!sf,Q2j!ya%p!ya1!u;01!s4<0!s43i2<2g1i2=2r1!#8y/112<12=!#8q$O5i2>2g0!s4$>O5!sj3?2gl!sB$?!sB3!#IBpEfD!#Fq2!#><%;O2S2qf2O5S2r!#IH'Q!#IC1Q2qQ2r!#ID/Q!#I?@Af1!s[2!#I@/!tL&<O2S2sQ1>O3S2tQ!#II$DfC!#II8Q2qQ1RO3S2u!#I@;Q2s!#IA3ZQ!#H?+B!#H?%Q1\Q!#H5+B!#H5D!#H0+@2E!#G\$@f1!#DU<6!#DU%S2vg01fXS2wO3!w>$0!tf'dQ1`!w9$2S2xQ!sF%<Q10f2f1O3S2y!t\%S2z!s>&1f0O3S2{!sd,2f!|&$|!sd$S2}!sX%Q2}!sX&3f2O3S2~!s>%g01g8!t@%f!zt%!z0%12!s-%0i2A1m!u`$Ai2B1n!s1$BS3!u+%0Q2z!uo$A!s+$BS31f0!uo48O4S32Q1bf!w0'0Q!s6$O3g01gXS33!#5R&!#GZ2AO3S34!{Ui2q!#GS&S35!x7/S36!#8z6r!x3$!#F:19O4Q!#F2%!#>c69O4S37O1S38!#>c$39!#F++y!t-$!#EtD9O7Q!#Dx09O3S3:!#D{:26Q!#Bs0Q!#BO3Q!#A{<2=!#A0+2@fI!#AC1!#@t<!#:9GH!#8=7MQ2QQ2RfIQ2XO2S3;O3Q!#=i,I!#=i,2]Q!#;da!#9h8mQ2nQ!tG%p!tG1!#8OZ!#8C>!#8=8!#87&S3<!#8+pFfE!#5]62O5S3=!#7z=sQ3=!#7zNBf1!s[2!#7z6!}$$>!#US%PQ1AfEfD!#7w:sQ!#Z6?Q3>!#7t?C!#7t7C!#7tJS3?!wM&35!#46+2fB!#TjfFfE!wL$f1O=!#U~=5!u7&Ff0f4O3O2i2C3mo'!tp$Ci2D2s!s2%DS3@!#4gK=!#4g@=O4S3AO1S3!#LL%3C!#4gT=!#4g3=O3S3D!#4g~!#4g'M!#4g~!#4g2M!#4g%E!#4g0M!#4g~!#4g/E!#4g0M!#4g~!#4g<!#4dpJfI!#Ej9@O2S3F!#4n$G!#4n<3FQ3G!#4nNFf1!s[2!#4n6AO2S3H!#4n-IfH!#4n93F!#4nBH!#4n?G!#4n7G!#EdLf!tX%7f4fDO3g01i0S3IQ17f!wq%!wkg3Ff0f5!#4s?3O3S3J!#4v'8O3S3K!u$&C!#4l$!#4iKAO4S3L!#4l>!sH$MO1S3N!#4l%O!#4lTA!#4l3AO3S3P!#4l~!#4l'Q!#4l~!#4l2Q!#4l%Q!#4l0Q!#4l~!#4l/Q!#4l0Q!#BU~!#BU>R!#4opNfM!#4o9DO2S3S!#4o$T!#4o=SQ3T!#4oNJf1!s[2!#4o6EO2S3U!#4o-MfL!#4o:S!#4oBU!#4o?K!#4o7K!#B_LVO5!$$w&E2s!sC%E!wbeIfH!v+&?O2S3WfEf4!#zJ&iNS3X!t-&g01jZS3YQ12g01k7S3Z!tAAQ3FO5fJO3fFf5O4g01lES3[!s[/!#D?;Q3FfIO8!#6F=IO3S3\Q!#6:33RQ3VO5f0Q!u0+Q!u'$Q!t~D!u|%BO2O5fLO3fHf7O4Q!u$II!sd&CO2fLO8g01mSfJfDfMf0f;O5!vn$02LS3]fDO1!u@'dg01o:S3^Q!$-\2DO4S3_O1!#X;+dg020MS3`fJQ3_O2!s@$O2O2Q1GQ3]fE!s}-Q!sx6EO4S3a!sx0Q3`fKQ3a!ss+!w7>NO3S3b!#:W'=O3!#:TYF!#H?@FO4S3c!#eh%!#:KTF!#:K3F!#st<!#:HoV!#:H~!#:H2V!#:H%d!#:H0V!#:H~!#:H/d!#:H0V!#H6~!#H6~!#H6-SfR!#:E9IO2S3e!#:E$f!#:E=eQ3f!#:ENOf1!s[2!#:E6JO2S3g!#:E-RfQ!#:E:e!#:EBg!#:E?P!#:E7P!#H6O3]fG!#4;AHO4S3h!#4;3NQ3h!#4;,!sg>IO4S3i!sg4OQ3i!sg&!#4z=RO3S3j!#4z'AO3S3k!#4}YJ!#4}@JO4S3l!#4}[J!#4}3J!#4}~!#4},Z!#4}~!#4}2Z!#4}%m!#4}0Z!#4}~!#4}/m!#4}0Z!#4}~!#4}~!#4}-WfV!#4}9MO2S3n!#4}$o!#4}=nQ3o!#4}NSf1!s[2!#4}6NO2S3p!#4}-VfU!#4}:n!#4}Bp!#4}?T!#4}7T!#V5S!#427KO4!#4/3R!sL4LO4!#4@%f5Q3]fM!#5q+!#rq4N!#ub$3!#D^$@fS3q!sG6Gg00B9S3r!sB:CKS3s!sB:D^S3tQ1xg00E:S3u!sM4O2Q1G!s9$g003kS3vQ1<g0099!sN,O2S3wg00:GS3x!s=,g00;RS3y!sz1OO4O3S3zg00FH!s>-0O3S3{O3O1i2F1d!xf$F!ts%GVS3|g00H2S3}!tp4g00IAS3~Q2O!z#$TQ2VO1O1S40O2S41O2!y5&<Q3wQ!tG$<`!tG242O3g00KF!{1&!|K%f1O3S4!$Ow'G1i!td$G!y8'!#7i$!#9N;WO!#hp+F!#GG[OO4S4!#9K?!sH$5O1S46!#9NYO!#9N3O!#9N~!#9N,_!#9N~!#9N2_!#9N$47!#9N0_!#9N~!#9N-!tG%p!tG1!#9N~!#9N~!#9N&\f[!#9N9RO2S48f2O5S49!#9N<48Q49!#9NNXf1!s[2!#9N6SO2S4:!#9N-[fZ!#9N948!#9NA4:!#9N?Y!#9N7Y!#9NS!#8P4P!#8P+Q!#8K2QO4!s=$r!s=9s!s=9tQ1xQ!#872Q!#87-Q3v!#6'&!#7t,Q!#7o2RO4O3S4;Q!#7\$!#7W'Q3|Q!#7M2QO4Q!#7024;Q42O3Q4!$QV-!#6Z1!uk5R!uk9R!uk9R!uk?R!ukVS!uk%<!ukGR!uk7<!ukA!#9E=[!#9E,J!#9E[SO4S4=!#9E>!sH$>O1S4?!#9EYS!#9E3S!#9E~!#9E,c!#9E~!#9E2c!#9E%@!#9E0c!#9E~!#9E/@!#9E0c!#9E~!#9E~!#9E-`f_!#9E9VO2S4A!#9E$B!#9E=AQ4B!#9EN\f1!s[2!#9E6WO2S4C!#9E-_f^!#9E:A!#9EBC!#9E?]!#9E7]!#YlP!#661T!#668U!#668U!#66>U!#66UV!#66$D!#66FU!#666D!#66B!uR5V!uR9V!uR?V!uRVW!uR%E!uRGV!uR7E!uR?!#8`=_!#8`,N!#8`[WO4S4F!#8`>!sH$GO1S4H!#8`YW!#8`3W!#8`~!#8`,g!#8`~!#8`2g!#8`%I!#8`0g!#8`~!#8`/I!#8`0g!#8`~!#8`~!#8`-dfc!#8`9ZO2S4J!#8`$K!#8`=JQ4K!#8`N`f1!s[2!#8`6[O2S4L!#8`-cfb!#8`:J!#8`BL!#8`?a!#8`7a!#8`P!#5u1X!#5u8Y!#5u>Y!#5uUZO4S4MO3S4N!#5xFY!#5x6N!#5x>f5fQO1!#[q$_[S4OQ!#Mb%s!tW6PQ1u!w&,0Q4Pg00bRS4QO3S4R!s?+g00`5S4S!si6TQ1xO3S4U!uw&10!$fh3!sN$V!sN&WO1S4X!#:F+!to+4T!$jS'3Q4OQ4U!s?-!z8&!#}j'!td&21`S4Y!{D/MO3!t7$!t%/g022mS4Z!td6[!sS&!t7%[!t7/!wX$!uI'!#8V5ZO4!#ny$3O1!uo'oQ2f!sO4[O4S4\O1Q1vQ4\O1S4]O2Q2NQ2O!vI4!sR$^O2!$zE&!u=&4W!tq'Vg00^MS4_!uC6`!#rx'!yb$1xQ4`O2Q3|Q4`Q!#aI/UO1S4aO1S4bO2S4c!#>s'!{N$!#e|2Z!{N&!wr,!$iD2!tM$dQ2!zU$!x?+dg024:S4e!s<1Q2a!w9,dQ23O3S4f!y$-!uc$!|WC!vH$gO3g025M!s>,O2S4h!v\0Xg026[S4i!sF$!|W/!t-@\!#@V$j!|z$pB0!|q$!s}+g0275S4k!u}4!sB%8HS4l!yN$0!vu+f0O2S4mQ3|!%4h%!%'>$Y!$na%4nO2S4oO2i2H1c!t?$HS4p!$hu8!wY%!{L306hS4q!w`6r!|h-!w>&r!zx%!w7%f!~`-Z!w,6s!{~,S4t!{y's!sP6uQ!#3A$v!vJ,!yG%4!vH6!tO$!s$?!~~1u!#4['4v!u#-S!tU6w!#3s%x!}x,4^!s:&yO1S4z!t/7w!#4/1x!s?-!#4/7Q!#4&0g!#4&5Q4s!s:%4t!#3Y14]!#3CF\O4S4{!#3C%{O1S4|!#3C;\!y'%!#3@0y!uv,!#3;2!vI$}!#3;4}!#3;%}Q!~xC[!~xD!t2$~!~x3~Q!~s2~!~s0~!~s%50!wl-!u>$3wQ4jQ!~?2zQ!~:S]O4O3!~79Q!~23[!#>@$!~,%!}F<[!}F5Q!}A3[O4S51!}A451!}A-50Q!}A<\O4!zF,!sJ&!};3\O4S52!};$!}8B[!}8F!#N+=dO3S5!#N/+S!#N/K52!#Ms'4|!#MWY\!#MW3\!#MW~!#MW,l!#MW~!#MW2l!#MW$54!#MW0l!#MW~!#MW-!tG%p!tG1!#MW~!#MW~!#MW&ifh!#MW9_O2S55f2O5S56!#MW<55Q56!#MWNef1!s[2!#MW6`O2S57!#MW-hfg!#MW955!#MWA57!#MW?f!#MW7f!#MWO!#Jw;]O4S58!#Jw158Q4Q!s7/!#=M2]!#4=%!#Jd<!s~$9!#;z%S5:O!#=X5!s{2^O4S5;!#=l0!t^&;!#Io-5;!#=wG!#9=2^!}?%!#>03Z!tT6<!t>0<!#K/N^!#K/J_O4S5=!#>j$5=O1S5>!#>j;!sR$?!#>m3!wA9!u8$@!#Av$5A!u;'@!#?73!sN$B!#?735B!#?7$5B!#?7C^!#?7C!t2$C!#?715C!#?715C!#?7-5C!#?7%D!yK,!u>%!#>hB!vE$EO3!#?Z13vQ5AO1!#?_S`O4O3S5F!#?bI^!#?bG^!#?bE!vT$G!#?b4G!#?b-DQ!#?b;!u~$H!#I},5I!zo's!sP4!#?eF^!#?eG!~:>!t`$J!~:8J!|z0J!~:H!xS$!~%45H!s:%5I!}]25>!}GG`O4S5K!}G&KO1S5L!}G<`!#I35!t:&?!}0&M!s7,!}03!v+$N!}05N!}0&N!}0D_!}0D!t2$O!}03O!}03O!}00O!}0&P!xA,!u>%3wQ5F!|e6M!|eVa!#IFM_!|bH_!|bF!v-$Q!|b5Q!|b/P!|b=`!#IFE!yX$R!|_G_!|_D!#ID=hO3S5!w1$1Ff0fW!#IDLR!#ID'5LQ!#IDX`!#ID3`!#ID~!#ID,pQ!#ID~!#ID1p!#ID%T!#ID0p!#ID~!#ID/T!#ID0p!#ID~!#ID~!#ID-mfl!#ID9cO2S5U!#ID$V!#ID=UQ5V!#IDNif1!s[2!#ID6dO2S5W!#ID-lfk!#ID:U!#IDBW!#ID?j!#ID7j!#IDX!#<U2aO4S5X!#<U7X!#<U/X!#GiWb!#GiHbO4S5Y!t>0Y!#GiN!sf$ZO1S5[!#=NFcO4S5!#kx%5\O1S5!#kx<!sR$^!#GoI!tV$_!#=e%`!uA'_!#=e3!sN$a!#=e4a!#=e%a!#=eCb!#=eC!t2$b!#=e2b!#=e2b!#=e/b!#=e%cO!#=e+!u>$!#=9B!vE$d!#Go7`!#>0Ud!#Go$eQ42O3S5f!#>6Db!#>6G!vU$S5g!#>9A!vZ$h!#>94h!#>9-cQ!#>9;!v+$i!#Gu-j!z{'s!sP4!#><Fb!#><E!#Fv8d!}675i!#Fv%j!|j25!#i'GdO4S5kO1S5l!|Q$!s1$m!|Q<!sU$n!#F|:!#k~%5o!s7,!|=3!vm$p!|=5p!|=&p!|=Dc!|=D!t2$q!|=3q!|=3q!|=0q!|=&r!|=-o!{F&5e!{r6o!{rVeO4S5s!#G#Kc!{oHc!#G#E!v1$t!{l5t!{l/r!{l=d!#G#E!y2$u!{iGc!{iB!#F}=lO3S5!{I%Ff0f[!#F}Lu!#F}+mQ1xO2S5wO!#G$Sd!#G$3dO3S5x!#G'~!#G''t!#G'~!#G'2t!#G'%y!#G'0t!#G'~!#G'/y!#G'0t!#G'~!#G'~!#G'-qfp!#G'9gO2S5z!#G'${!#G'=zQ5{!#G'Nmf1!s[2!#G'6hO2S5|!#G'-pfo!#G':z!#G'B|!#G'?n!#G'7nO!$[{T!#;e0sO!#EuEfO4S5}!#Eu/}!#EuN!sf$~!#fcHgO4S60!#Er$60O1S61!#<G;!sR$2!#ErIfO4S6!uc%S64!sK&63!#<[3!sN$5!#<[365!#<[$65!#<[Cf!#<[C!t2$6!#<[166!#<[166!#<[-66!#<[$67!#8>&GQ!u>%!#</BgO4O3S68!#<~464!#<~Uh!su%9!#Er$6:!#=%Df!#=%Gf!#=%E!vW$;!#=%36;!#=%,67Q!#=%;!yH$!#n\,S6=!zu's!sP4!#=+Ff!#=+C!uD-6!#p4%6=!|B26!|%HhO4S6>O1S6?!|+$!s1$@!|+<!sU$A!|+:62!{p&B!s7,!{p3!vK$C!{p5C!{p&C!{pDg!{pD!t2$D!{p3D!{p3D!{p0D!{p&E!{p-B!zy&69!{M6B!{MVi!#eKMg!{GHg!{GF!v-$F!{G5F!{G/E!{G=h!#EJE!y/$G!{DGg!{D@!#EH=pO3S6H!s5$Ff0f_!#EHK6G!#EH'6@!#EH$6I!#EHTh!#EH3hO3S6J!#EH~!#EH'x!#EH~!#EH2x!#EH$6K!#EH0x!#EH~!#EH-!tG%p!tG1!#EH~!#EH~!#EH&uft!#EH9kO2S6Lf2O5S6M!#EH<6LQ6M!#EHNqf1!s[2!#EH6lO2S6N!#EH-tfs!#EH96L!#EHA6N!#EH?r!#EH7r!#eMYZ!#6[3S6O!#E$-6O!#E$Nj!$+bJkO4S6P!#D}%PO1S6Q!#;w;!sR$R!#D}IjO4S6S!#<3%T!u;'S!#<33!sN$U!#<34U!#<3%U!#<3Cj!#<3C!t2$V!#<32V!#<32V!#<3/V!#<3%WO!#<3+!u>$!#;_Bk!#D-$X!#<V5T!#<VUl!su%Y!#D}%Z!#<\Dj!#<\Gj!#<\E!vW$[!#<\4[!#<\-WQ!#<\;k!#<\Ek!#DwHj!#<YA!#D\-Q!{`GlO4S6\O1S6]!{c$!s1$^!{c<!sU$_!#D\:R!{O&`!s7,!{O3!|L$!#lB46!#lB%6!#lBDk!{OD!t2$!#lB26!#lB26!#lB/6!#lB%6!#lB,6!#lB&6Y!{+6!#kwVm!#D\Mk!z~Hk!z~F!v-$d!z~5d!z~/!#kn=l!z~F!y/$e!{%G!t\$f!{+<!#D]=tO3S6g!s5$Ff0fcO3S6h!#D`Je!#D`+^!#D`%i!#D`Tl!#D`3lO3S6j!#D`~!#D`'|!#D`~!#D`2|!#D`%k!#D`0|!#D`~!#D`/k!#D`0|!#D`~!#D`~!#D`-yfx!#D`9oO2S6l!#D`$m!#D`=lQ6m!#D`Nuf1!s[2!#D`6pO2S6n!#D`-xfw!#D`:l!#D`Bn!#D`?v!#D`7v!#D`O!#C{>m!#C{JnO4S6o!#C{%oO!#aw<!sO$p!#;;:p!#;;%q!s7,!#;;2!sg$r!#;;4r!#;;%r!#;;Cn!#;;C!t2$s!#;;2s!#;;2s!#;;/s!#;;%t!#;;,!u>$!#:gBo!#Bm$u!#;^5q!#;^Up!#;^Mn!#;^Gn!#;^E!vQ$v!#;^4v!#;^-tQ!#;^;o!#;^Eo!#C^Hn!#C^=g00T9S6w!%x~T6lO5fyO3fu!#y\$!u?%dQ3`fu!yy4oO4S6xO!%[O$S6y!sU$?fuQ6xfvO3S6z!s8$P!s6$fufuO4S6!&Q5%g028iS6|!sT$!si+}O2S6~O2S70O2f\Q6wQ6yQ70fR!s1$zQ6~flfoQ1e!#3^$!zA$6wQ6{Q6}g02::!t:&O3g02;Lfufofxf[ffO5O4!s$%g02=1S71!v$Afyfo!u'%fdO:fnfp!tC'n!tC$3tQ2og02>JS72g02>gS73O!&\a,!&_M5!zs$1S74O2fpfq!sw&!#6N$q!|^&!s~$!s%$!se5q!#4V$d!yL$`g00dlS75!sJ4!#>2$1xg00c^S76!sG4!#:V/0O2!u'-73O2g02@;S77!#AM8!zm3rO4S78!%6w>r!ul%9!tf$O2S7:!#AzRr!#Az3r!$F$~!$F$+p+01C!#Az~!#Az1!t>%2XO2S7!&RF0!s@$!#B$~!#B$-7!&RI0!tJ+!#B'~!#B'0S7<!#B-$!#IJ4z!#68%Ff0fi!#f~45!sX,!~BCp+01@f2f|f!#}z$:Q1GQ3!#?G%Gg00MiS7=fuf2O2Q4OQ!$dQ;2!#72&1Q!#SV-!#<_22O4S7>Q22!sP$!sM+7>Q23O3O1!|+%?!~h%S7@!#@Y-S7A!vH%!#E5o!ux%~!#E89uO2S7Bf2O5S7C!#E8<7BQ7C!#E8N{f1!s[2!#E86vO2S7D!#E8-~f}!#E897B!#E8A7D!#E8?|!#E87|!#E8JQ7:!}M$!'+O'!#6$7sO4S7E!#6$>!sH$FO1S7G!#6'%!'+~1!s~8uO4S7H!s~?!sH$IO1S7J!#R#$7K!',X05!|u5~!|u-m!|u5dQ1qf1!#7oRv!#7o3vO3S7L!#7r5!}{ODf2p+01A!{5%!~%5Q7=fy!}|$!|l'!x24>O5i2I2Eh!yn$I!&kb+!w98tO4S7M!w9?!sH$NO1S7O!#;>'P!%vV$!#<H%!vRKuO7S7QQ1}!wj5}O3S7R!wm+lO3O2S7S!wp/S7T!t9$!vmOCg02ANS7U!#;e$f2O3S7V!#32%!v}/Q7VO1S7W!w%&xQ7V!#6$$!#G#&g02AkS7X!so/!$P]$S7Z!#6&0!#6Q0Q7V!#6R'S7[!sw+!#6R2!sN$S7\!#6j3xO4S7]O3S7^!t3,!#H]1!t31_!#B`%!u5%!tm%!tH%7^!sf&!xu2!sf%4QO3S7`O!#L~'!sR%7Y!#JE+S7a!uc07\!#8S4\!#8S/b!#3s&!#3u6S7c!|1TC!|1%!x/2!|--x!|-BS7dg02BHS7e!z}&7Q!#<PIuf|f{O8Q7TQ7cg02CZ!s>-f]fYO6!uC&7S!{E,2f~O3S7!#6R$Ff1fmO3S7g!~oJy!~o-3f2O:S7h!$9a%7f4!sC$O3S7iQ3IQ17p+01B!tR$!t:$5fqO3S7j!t:HHf}p+01E!tF%1f6O:S7k!#:C&0122!s|&4fpO3S7l!tA$Ffq!ug$!t/S!t4%0O:S7!&vi$1f<f5f0O6i2J1H!s9$J!s7%!s2&1f0O2!&wU6!sF%!xX/O8!#G=0!#8k3!wBHQ!#32$!#742!#3,'y!#3,-!|v/!{p,!~'2yO4S7nO3S7oQ!}^?oQ!}>+!|P;Q1|!uHTE!|J%B!uL$!|M:z!#9UCf!#:v$0g02E=S7!#Kf%f1!tZQGf3!xv+C!tZ03!tZ+|f3!#7,0f!$6S%7qQ!#6r=f3!#5d,!$PM,!wT33O4S7s!s=4|O4S7tO3S7u!#6p;!t1-!x41!tg$!tC%7u!#6l8!sb$!#Xg$O!#6h-f2!#6g-v!uX07s!#6g4s!#6g'S7w!y;,O2S7x!y@1!y=RH!y=%!~g+!y=7}!#6dC!#=B&7x!tFM4!tF-2f1!tF+4!tF-4!y%2!$EH%7z!y%@4O4S7{!y++|!y+=!sP$}!s=4}O4S7~O3S80!y+=4!y+:!tj$!tC%80!y+:4O4S81!y/83!y/-8!#{107}!y/5}!#<p,!s$'!wJKIf5p+01F!#35$3f2!wJ+5!wJ+~f5!#PVA5O4S83!w4'84Q!#P\>!sS$5!u=485!u=4f0!u:HJf6p+01G!u?$f4f3!u:+7!u:'!#5X$7!ya26!ya%86!ya@7!#3d+87!y^=7O4S88!s=3!tG$O4S89O3S8:!ya=7!ya9!tj%!tF%8:!ya:!tI$;!ya86!ya/<!u^088!wJ58!#3j+8=!yd13]f8!vm/Bf8!vm27!vm&>!vm@8O4S8?!vp+@!vp=!sP$A!vp7BO4S8BO3S8C!vp=8!vp:!tm$!tF%8C!vp't!v\87!v\/D!v\1A!v\5A!{$4Q!}=JMf9!{0$!}I%7f6!{%+9!w:/Cf9!}@B9O4S8E!v|+FQ!}@?!sS$G!u>5G!}@73]f:!tZ/Ef;!xn2:!xn&H!xn@;!|]-I!xk=;O4S8J!xk7EO4S8KO3S8L!xk=;!xk:!tj$!tF%8L!xk's!sb5!x|7:!x|/M!x|1J!vd5J!|Z-N!y#0!v^$Ff<!v^2!$Sz$S8O!v^@<O4S8P!va+Q!va=!sP$R!va7FO4S8SO3S8T!va=<!va:!s+%!tF$8T!va:<!va:!$Vh,S8U!va1R!va5R!zG2Q!|]JQf!w%$N!|i%;f:!|]+=!{%/Gf=!|]B=O4S8V!w3+WQ!|]?!sS$X!u<5X!#:w7!tP$Hf>!xs2!%=~$S8Y!xs@?!|S-Z!xp=?O4S8[!xp7IO4S8\O3S8]!xp=?!xp:!tj$!tF%8]!xp:?!xp:>!xp/^!xp1[!vZ5[!xp36w!xpHTf@!xw$p+01Pf>f=!xp+@!xp/Jf@O2S8_!xs@@!w3-`!xp@@O4S8a!u<5a!~i-bO2S8cO2S8dO2f9Q6w!td'8df5Q6wQ8_Q8cf1!y,0!%Bq%8e!w;$`!xa,8a!xM7JO4S8fO3S8g!xM=@!xM:!t2-8g!xM:!u`$h!#\2$8i!xS3?!xS/jQ8b!t,'!w&<AO4S8k!w,+l!w,@!sS$m!w,5m!w,-n!|t$!t`+!%P[%8o!uL$l!v^-m!v^7KO4S8pO3S8q!v^=A!v^3!t<+A!t<&rQ!}{?B!yn-sQ!}{<BO4S8t!tt7LO4S8uO3S8v!tt=B!tt0!wK@C!t_-w!wH@CO4S8x!wH5x!wH-yO2S8z!$p5&fC!v2&{!v2@EO4S8|!tT+}!v5=!sP$~!v57OO4S90!%Zy-!v23E!v21!t_?F!v2,91!t\=FO4!tY7PO4S92!tY?!t-,!wcBG!tW-3!wc@GO4S94!wc494!wc,95!#CZ$!t;;H!t;-6!ul=IO4S97!uo7SO4S98!uo?I!uo-g02FOS99!t_=J!t_-:!ut@JO4S9;!ut5;!ut+f1O3i2K3_H!#b%$Ki2L2H!+-I$L!#bU51!#bU-i2M2_!#c5$M!sRCf0O!#7l&!#4#-8!$;F&3L!#;i7@!$6f,8n!#7@-r!s+$s!s+$!uO'!#7@2B!#<g9A!$7d-!#<d-t!}}5t!#<d,Q!}z%!sm'B!}}%9<!tS$w!y2,8x!xv7MO4S9=!$8B;CO4S9>!#9=$9?!u%,!#3+AD!x|+!zZ=DO4S9@!tb7NO4S9A!tb<!s_$B!tb&C!wE'!#49$!vA,~!vT5~!vT-S9D!#5P'!#NM$Q1GQ9!#}['!}E%!tj5QO4S9E!tj<!~9$F!tj&G!vL'!}Y?HO4S9H!t97RO4S9I!t9<!s_$J!t9&K!#4KA!~g$L!wZ-!}-,7!}A57!vG-f0Q!~/%!u59K!#6V8UO4S9M!u2<KO4S9N!u2&OO2Q!#3a>L!yc0!#3^;LO4S9P!uC5P!#3^/!#3W$!#3QH!#3KM!}5/!~z,y!~>/C!#BR,9Q!wJ1@!u,5@!u,+Q!zi1!t,+95g00i`S9R!yw&!sc,H!sv5H!u},0O3i2N2H!%GK$N!u]M!sD-21100011!sF31!sF5!$@l$i2O2H4!sR$Oi2P2H!wQ%P!tF+!s`%1!#7v4Q2H!#i;$Q!sRER2H!#im$R!sRC!s+$!#tM&6!#tAYGQ!$$Z&Q1k!$#r%3f2O4S9SO3S9Tp!#pa7Q9TO1S9U!t5$=f|Q9T!#Pt0Q!$$h&Q!sn%!&@z%9!#R>1!|71Q9T!#<s,X!}j<!sN$S9YQ7tO3S9Z!sw,!$$U2!sw-O!#KH-!tV%!t1%9Z!~B9!sc%!#;/5Q9V!{p/[!zx1Y!zx5Y!#TM3O!#vz3{Q7yO5e!s5$!yo%!&oy$2i2S1p!$=}%S!xt%12012:i2T1a!sP$TO!%1H$!%o#$dQ7Pg02FiS9\O3Q!#vM'uQ7TQ7d!$#6/7fQ7g!s/$h!xG%fy!#k['yfy!#7:AyO4S9]!#5167n!u|47n!#WK7!$#M27j!tM$k!t]&}!#q^,}!t]B}O4S9^!t]8!#<:47~!t]2S9_!$:,&!wZ&!$#v01GQ7mQ!sK%0121!#U~JGf|!|R,!|W%q!#V%'|!uU+|f|O2S9`!uX@|O4S9a!|Y&bO1S9c!u^1!#BH$S9d!ua0!#BK$S9e!#Hh$fO2S9gO2S9hO2f<!#Uv%|O1Q9hfdQ6wQ9`Q9gg02GI!s=%9Q9cQ9fQ1d!s%$!{n%dQ1!+$#$2Q!z#$4!$U1$df!s6%S9i!s6&1!s6&j!v~'S9kQ4OQ9!%Ux$df0!sG$O2!s},2f1!s}&S9l!$T[%9l!t1,3!tA%9i!sy'g02H!'3b$!'|0;U2b!x%%Ui2V2b!}0%V!uJ&9kpB112U!s+$Vf0!$:96!yv$mQ1uO2S9n!$:<9!sK$oO1S9!%kQ$S9qf8!v<-Q9n!u2%!s4&q!ur'!sG+!tH6~O!''g%!s`-!tM9~O4O1S9r!tJ$!sU%!yd;p+01@O4S9!&Bm$S9tO1S9u!#=@%!tV7!sX+v!t\/!+%p02x!tD+2yO1!x_'w!s7${O!$>;&2|!xL&x!xL'x!sH$~!sY'g02IQS9y!xBAW1y!x5$W!s+$;S9z!t^&9!+L}$W!s+$;S9{f0!uD7BO4S9|Q1uf1!vH/!s9$O3!#Mr%!#8k6!~#$O4S9}!&2519}Q4!&25>!s_&!#I#$!wa?!t+$~!wa%:0O1S:!#MC$!sZ?DO4S:!$-P%:3O1S:4fT!u7=!sU$5!u7$g00YFS:6!t,@EO4S:!#w&%:8O1S:9f2f0O1O2i2X1E!wK$X!#D}/Q:5!#GK$::!v1@!tY$!&40%:4!#<]0!u06E!$>\&:<!s}@!#Y}&Q:9!vYBFO4S:=!#93%f0!tI=GO4S:>!xSEHO4S:?!xVE!sN$!#as%:AO1S:B!us/!t$6I!yUGIO4S:!#^P%:DO1S:E!sV@JO4S:!%?Y$S:G!uy-!tO6KO4S:H!tRELO4S:I!sz&JO1S:Kf!#<K$X!s+$K!#I%5!~9&!sF$!#L-M!#IO/0!#IO+212I!s+$!sr%I!z[%!#6?<p!#59%:LO1S:M!#6E,9zQ!#3L$!sZ8BO4S:NO1S:OQ1x!#3T0!s9$O3O1Q:0fEf1O!$oq?!{t+!%4q%:PO1S:!%4q+:2O2O3S:Rg02J2S:S!$L=&O1!$nn$g02JW!s;,O2S:Tg02K7S:U!&^/%2WO1S:V!$oX$1xQ2OO2S:W!$oV%!s?-!&^a$:VO2S:X!#=U':Y!#7[%!sV%!sd%Zg00XNS:[g02K_S:\!s`%!#Qi%000i2Y2H!#F/$YQ:ZQ:[!t>'!t$+pB1!sC$!tv'1XO1S:]O2Q!tk,]!tk3]O2S:^!tk,_!tk&!t1%!tV&]!tV,!tP7^!tP840O2S:`!tK,40!tK+41!t@,a!s/'b!tC040!tC3S:c!tF0!sk,!tF%S:d!us,2VO1S:eO2S:f!uv-e!uv3!sH$g!t\,h!s/'i!uy1e!t\5j!u|1g!t\3kf1Q1eg02LCg02Li!x\'!wW$eS:lO1S:mQ:hf4Q!s3%nQ:af7!s3&oQ:_f:!s3$Q:Yp-0!s%8Q!#?$%0g02MJS:pg02MjS:qg02NVS:rg02OBS:s!sI%OkS:t!s1%PTS:uQ!s%-g02Q3S:vO1O1S:wO1S:xO1S:yO1S:zO2S:{Q!sn'QRS:|!s1%R;!}D$!{,$}Q!t+$Q:yO2S:~O3!sW%!s<'xO2S;!s4+uQ!t:$2S;1O3O3O3g02RdS;2O2g02SPS;3Q:q!#d?$1!s0$g02T0S;4Q10Q!s+$g02TNS;5Q10f!sp$6f3Q!s5%3O2S;7O4f3!sQ%!s=&2O2S;8f3g02TlS;9Q10O1!$q5%UJS;:!+Qt%2UhS;;g02VLS;<!s;'W7S;=g02WVS;>Q;>g02X6S;?g02XVS;@Q!sQ&Q;=Q!sG$Q!sB$Y:S;A!t}%YeS;B!s1%ZHS;C!vZ$S!+Vt,;DO2S;EQ!sA%1UO2S;F!v:$ZkS;Gg02[RS;H!si%\5S;I!wE+;J!s\'T!+W&,;KO2S;LO3!uZ$\XS;MO7Q1QQ;>O1Q;;!u&7Q!uA9Q!u<$Q;LQ;GQ!tG%1!xB$NO4Q!s}Fg02]8S;O!tAVF!tA$!t6'O6!t8F\S;P!sy9P!tOVNg02^@S;QQ;F!tT&g02^gS;R!s]7f5O6S;SO7Q!tSpQ;QQ;E!w4'!tI:6O6S;T!tI>!s]97O6S;U!s[R8O6!sXR9O6S;V!v5vL!v5B:O6S;W!sF=;O6S;XO7!s$,!y{,!sX9<O6S;YO8!s$%g02_K!sN,?O2S;Zg02_mf0f2Q1eQ1dQ2w!#TX&g02`_f0f2!%#L%dg02aK!|b%f1O3O4S;[i2Z4__ffpB212Zi2[8__varmap!s8$[i2\5__wit!s5$\i2]4__x!#TL$]i2^4__x!#Tf$^i2_4__x!#^]$_i2`4__p!sP%`i2a4__p!sP%ai2b4__p!sP%bi2c4__p!#f:$ci2d4__p!$uu$di2e4__p!$Zq$ei2f4__p7!s4$fi2g4__p!+`r$g!#:^C!#C\'!#Xd%2NQ2O!#7U$\O3Q7zQ7qg00X1S;]!#@2%1!%3H$tQ1x!#8=$^f6!#It%!s='4O2S;_f7!s=$f8Q1Gf9Q1Gf:!sL05O2S;`f;O2f<!#bC-f>!#=h'!s+512]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$!'^o$e!s+$f!s+$gf0Q;]!tT-9Q1VO1S;a!%622p!#}E%;b!%&e$;b!sS$T!s%<!+h4&!s$1S;!%6W&g02ajS;d!#Kc6!t7$e!#Q9$;d!#O$6!sH$f!#Q[%!%7K&!',=1!sN+g!#BM$;gQ:X!#QM&;d!#h72!sU&!tD'g02c=S;h!sJBdKS;i!sJBeZS;j!sJBflS;k!sJ=!uZ+!%-/1!uZ+l!uZ&l!uZ-!{2%75!sX9mQ1!%/R%Q;!&lo%1x!$yj&!%/'13!vQ&98!t]2!&A=>!t8+nO3S;o!to&oQ:^!to+!sm&g02h;S;p!sr-!s[%q!z'&q!%>H8!t0+rO2S;s!s}-!t$-iIS;t!t$4u!t]&u!t]'!#OQ'!'YU1!t2+vQ1b!#hN$tQ!sw0!um6TO4S;wO3!u,=!sH$xO!$|,,Q!#g+-;!'$X$S;yO1S;!+bB%g02jWS;{Q10!%<T$g02kcS;|!t+7!uK$2N!xS,!uN6TO!+d6%;!%~W'Q2O!xj1Q!tt$!%?:+g02loS;~!vC7!u3'!tp,!%>F2!tk+S<0!tn/;}!#P=&!z;4!tO3Q!',Z/|!',Z%Q4o!#lD%HS<1Q7XQ14!+rd+0]?S<2!|m83S<3!$-k%|!u0&<3O2!#Q[$;d!%>X2!x}'<4!#rj2!s$;!s~$rQ:g!sv%!%=}1!~D,;dQ;v!#o[%tQ72Q73O1!%:G5!tP+5O1S<6!|0%<6Q73!t<%tQ2fQ!sC%7Q;s!#Py%v!s9&8!tW&rQ<7Q<8f>f?f@fiO?i2h7__arithpB212hi2i7__sat13!s7$ii2j!s7&1!s7$ji2k6!s7$9!s6$ki2l!s6%7!s6$li2m!s6%6!s6$m!s<'n!s<%8!s6$n!sb'o!t'&!#[8$o!t1'p!s=&2!s7$p!tY'q4cstr!s4$qi2r2H5!s2$!,6'$LQ:1e!s6$!#\#3!#~|:!sR,O3!#~j$!$s,/!$s9<!#}jA!tH%i2s1bn0112s01!%7x$f0O1!tE-sQ15Q!+kD'7AQ7<!%4:s!$sz$!%1t62O5S<!'kF=7DQ<!'kFO|f1!s[2!%436wO2S<!'kF-p!$|s%!%469D!%46A<!'kI@}O!%466!s<$O!%46F!#|d%@Q!$&wIAf3f}f|!$n3/!#zu%7=fv!$t6&7rQ!$py&!%_S+3@Q1dQ!,3f,!,%h%!$ka$2!s1'!$$f$1Q1`!%L13!$mM%!sS'{!s3+!%@d8f4O2S<!$Y1+4S<<O3S<=!%Cs0!,2}<4O!,?N$!%D7Y!%7:$!%D7~!%D70G!%D7$<>!%D73G!%D7~!%D7-!tJ%p!tJ4!%D7~!%D70!#3is!$ve$!%A$9zO2S<?!#3s$@!#3s<<?Q<@!#3sM!|y%1!s^2!#3v6{O2S<A!#3v1!$50%!#3y8<?!#3yBA!#3y>p+01!,$d7!s?+O!%_IJ!#3wFC!$vf$@f~!$tO/6!#3z'yf6!$0OA6!$6|+<BQ1!$@9=6O4S<C!$0c3<C!$0c1!tS&!$u|'fz!$uy&87Q!$r^$!%mz=9O3!+Sy3S<D!#5s8!$p=$2!s1'!#5s=8!#5s/8!'tt+o!#5EJ8!#5E`K!#5E~!#5E5K!#5E%E!#5E3K!#5E~!#5E/E!#5E3K!#5E~!#5E~!#5E%Ip+01H!#5E9~O2S<!+p9$<!+p9=<FQ<G!#5EQEf1!s^2!#5E5!~i$O2S<H!#5H1Hp!%5A$!#5H8!+pEB<H!#5HBF!#5H:F!#5HO!$z6-f}f:!#4hA:!#4h,I!#4h?:O4S<!$vJ4<J!#4h/!tG&~!$yx&8IQ8N!#4Z?!$W$&Ff0f<O3S<!#4f3L!#4f9R!#4f+R!#4f?<!#4f0P!#C[<2s!#CQ-MO3!#5/J<!#5/`O!#5/~!#5/5O!#5/%N!#5/3O!#5/~!#5//N!#5/3O!#5/~!#5/~!#5/%Mp+01L!#5/8p+01CO2S<O!#52$P!#52=OQ<P!#52QIf1!s^2!#529DO2S<Q!#521Lp+01K!#52:O!#52BQ!#52BJ!#52:J!#CTP!%8;%!$~YB>!#5',R!#5'?>O4S<S!#5'4S!$^E-1!%1Y'?O!#gI'4g00YeS<T!sw1@O4Q!s:2!w<%4!v;,!+?34@O4!#bH6!s\3@!s\6@!s\7S<U!s_,D!#`c,O2S<VQ!#`c1!u'%2!tMC!%~N2@O4!#oV6!tM$W!s_%!$D3'!'+y2@O4S<XQ:;!y,&0Q<!'+q$!w#%!s^+8hQ:5O3Q8iO!#kc-6!tX5!#lQ5!u62!%tE2!s\$5!s\C!%uJ5!u3$Y!#bE$:!+e_+0Q1vQ!s>$:!$XI'!s$/!#;J=BO3Q!+c`4!#;;7m!#;;+m!#;;%S<Z!#;>8A!#;>0k!#;><3H!#;>-[O3S<\!#;AJA!#;A`T!#;A~!#;A5T!#;A%]!#;A3T!#;A~!#;A/]!#;A3T!#;A~!#;A~!#;A%!vy$Q!#;A<HO2S<^!#;A$_!#;A=^Q<_!#;AQNf1!s^2!#;A9IO2S<`!#;A1!%3M%!#;A9^!#;AB`!#;ABO!#;A:OO!&t>R!#9P3fB!#9d8F!#9d@CO4S<a!#9g6G!#9g@!s_$b!#9j6GO4S<c!sb+!#9Z5!sb$d!#9]6G!#9]@C!#9]8!t@$e!#9]A!tC$f!$%c6!tC&!#9q$f!#9q69>Q:>O3Q9?!#9q>C!#9q8G!#9q@C!#9q8G!#9qC!uG$gO1S<h!#u;9!v6$i!#:31gO1!s-$iO1S<j!#:;8!yD;D!#@&8H!tz13_!y,7HO4S<k!y,?D!#?a8H!y&AD!y&9!t=$l!y&BDO4S<mQ:?!xn,m!xn8B!$/i6!t1$nO3Q9C!y,?D!y,9H!y,AD!y,9H!y,D!uJ$o!#{?;!u'$p!y&2!&Cz%<pO1S<q!y&5!#@==FO!#Ta+EO3!#@FG~!#@F+~!#@F'r!#@F8E!#@F0|!#@F=U!#@F-sO3S<t!#@FJE!#@F`X!#@F~!#@F5X!#@F%u!#@F3X!#@F~!#@F/u!#@F3X!#@F~!#@F~!#@F%Vp+01U!#@F<LO2S<v!#@F$w!#@F=vQ<w!#@FQRf1!s^2!#@F9MO2S<x!#@F1Up+01T!#@F:v!#@FBx!#@FBS!#@F:S!#@FS!#9J4F!#9J8J!#?e@GO4S<y!#9^6KO4S<z!#9^>!sb${!#9a6K!#9a@G!#9a8!t@$|!#9aA!tC$}Q:H!#9a+}!#9a7F!#9a6!tg%9G!#9^>G!#9^8K!#9^@G!#9^8K!#9^C!uG$~O1S=0!#9a9KO4S=1!#9a1~!#9a$=1O1S=2!#9a6!#?,'h!xM7LO4S=3!xM?H!#?,8L!xJAH!xJ9!t=$4!xJBHO4S=5!#E16L!#E1,=5!x^8J!x^7!tE$6O3Q9K!xa?H!xa9L!xaAH!xa9L!xaD!u^$7!#?A;!u'$8!x^1!sU$1vQ=8O1S=9!x^3!#??=JO!#??+I!#??H!%?k$2!s1'!#??$=:!#??8I!#??/9L!#??=e!#??,=;O3S=<!#??JI!#??`\!#??~!#??5\!#??$==!#??3\!#??~!#??-!tJ%p!tJ4!#??~!#??~+01Zp+01Y!#??<PO2S=>f2O5S=?!#??<=>Q=?!#??QVf1!s^2!#??9QO2S=@!#??1Yp+01X!#??9=>!#??A=@!#??BW!#??:W!#??V!#>a1J!#j18N!#5=,!#945KO4S=A!#976O!#97@K!#978OO4S=B!#97A!tC$C!#976O!#97-C!#977N!#976!s^%9O!#94>K!#948O!#94@K!#948O!#94C!u[$DO1S=E!#979!vJ$F!#971D!#97%!$%1'O!#>j2!x46L!#>B8P!x1AL!x19PO4S=G!x1BLO4S=H!x17P!x1/H!x17!%9`2!sr$I!xE7!tY$J!su,I!%GA%!xS=L!xS9P!xSAL!xS9P!xSD!u1$K!#>a;!u6$L!xP2!+48%!s>%O!#>\@!,bm,M!#>SH!#x52MO4S=M!#>g'=M!#>g'N!#>g8M!#>g/!#yV2!su$O!#>{=n!#>{-PO3S=Q!#>{JM!#>{``!#>{~!#>{5`!#>{%R!#>{3`!#>{~!#>{/R!#>{3`!#>{~!#>{~!#>{%^p+01]!#>{<TO2S=!,vM$=!,vM==SQ=T!#>{QZf1!s^2!#>{9UO2S=U!#>{1]p+01\!#>{:!,vYB=U!#>{B[!#>{:[!#>{R!#975N!#978R!#97@OO4Q;b!#8xAOO4S=VQ;e!#7m+V!#8d644Q;f!sJ+44!#89C!tL$l!#7}>!sH$m!#7i145O1S=WQ<6!t;,6Q<8!#722!uk;P!#;|8!#|0%!v#>PO4S=X!#;y6T!#;y-X!#;yF!sr$Y!#;y6TO4S=Z!su,Y!vfDP!#;y8T!#;y@P!#;y8T!#;yC!u1$[!#;y;!u6$\!#;y1[!#;y%\!#;y0!#;w6!,ij+Q!#;wXQO4S=]!#;w+]!#;w'^!#;w8Q!#;w?!su$_!#;w<1=Q15fQO2!#;~-`O3S=a!#;~JQ!#;~`d!#;~~!#;~5d!#;~%b!#;~3d!#;~~!#;~/b!#;~3d!#;~~!#;~~!#;~%bp+01a!#;~<!w9$c!#;~$d!#;~=cQ=d!#;~Q^f1!s^2!#;~9YO2S=e!#;~1ap+01`!#;~:c!#;~Be!#;~B_!#;~:_!#S{U!#8[2R!#8[8V!#8[CSO4S=!$&}7W!#8[-!$&}74=!#8G6!s^/4=!#8DCS!#8D8W!#8D@S!#8D8W!#8D34>!#80;WO4S=g!#80,4?Q1vQ!s9%!#<p0!v]<TO4S=h!v]7X!v]/h!#<:F!sr$i!vq7XO4S=j!su,i!vtD!sr$k!vw7X!vwAT!vw9X!#<=C!t@$l!w3<!u9$m!#<=1l!#<=%m!w8/!#hj=V!sd&Ff0fU!#<DXUO4S=n!#<D+n!#<D'o!#<D8U!#<D?!su$p!#<DBU!#<D0qO3S=r!#<DJU!#<D`h!#<D~!#<D5h!#<D%s!#<D3h!#<D~!#<D/s!#<D3h!#<D~!#<D~!#<D%fp+01e!#<D<\O2S=t!#<D$u!#<D=tQ=u!#<DQbf1!s^2!#<D9]O2S=v!#<D1ep+01d!#<D:t!#<DBv!#<DBc!#<D:c!#<DO!#8/;VO4S=w!#8/6Z!#8/-w!#;f7!$#:7[!#;f-F!#7pCW!#;f8[!#7m@W!#7m8[!#;f4G!#7Y;[O4S=x!#;f-HQ1vQ!s9%!#;d7!#:p2XO4S=y!u{7\O4S=z!v^,y!u~D!sr${!v%7\!v%AX!v%9\!#:pC!t@$|!v=<!u9$}!#:p1|!#:p%!%0&'!#:n?Z!#:n,Y!#:nXYO4S=!$=/+=!$=/'>0!#:n8Y!#:n?YO4S>1!#:nBY!#:n-O3S>2!#:kJY!#:k`l!#:k~!#:k5!,61%>3!#:k3!,64~!,64/!tJ%p!tJ4!#:k~!#:k~+01jp+01i!#:k<`O2S>4f2O5S>5!#:k<>4Q>5!#:kQff1!s^2!#:k9aO2S>6!#:k1ip+01h!#:k9>4!#:kA>6!#:kBg!#:k:g!#:kYP!#6z6^O4S>7O3Q4R!#6o>[O4S>8!#6o6_!#6o@[!#6o8_!#9r4\!#6[;_O4S>9!#9r-]Q1vQ!s9%!#9p+!u09\!#;y8`!u,A\!u,9`!u,5{!u,<`O4S>:!u,/|!u,$:!u,'!#8[=^!#8[,]!#8[X]O4S>;!#8['>;!$|A?]!#8X/59!#8DB]!#8D0!#8AJ]!#8A_20!#8A~!#8A420!#8A%<!#8A220!#8A~!#8A/<!#8A2!tJ%!#8A~!#8A~+01np+01m!#8A<dO2S>=!#8A$>!#8A==Q>>!#8AQjf1!s^2!#8A9eO2S>?!#8A1mp+01l!#8A:=!#8AB?!#8ABk!#8A:kO!#aLT!#5_2^!#5_8b!#5_@_!#5_8c!#5_35=!#5_;cO4S>@!#5_,5>Q1vQ!s9%!#7d1!tM2`!tM9d!tM5!$-n<dO4S>A!tM/L!tM$!s9$!#7+?b!#7+,aO3O2S>B!#7/-S>C!#72HaO4S>D!#72+D!#72?a!#Hd?!sD/!#7C9a!#7CXa!#7C`4!#7C~!#7C54!#7C%!%Bk324!#7C~!#7C/!%Bk3!tJ%!#7C~!#7C~+02!u;$1!#7C<hO2S>!%Bn$>!%Bn=>FQ>!%BnRnf1!s^2!#7C9iO2S>!%Bn121p+020!#7C:!%BnB>!%BnCo!#7C:o!#7CV!~32b!#5>8f!#5>4!#GM<gO4S>I!#5>-!#GM$I!#5>&!sm/kO1S>J!sp:hO4S>K!sp/m!sp$!s9&!#6-;f!#6-,e!#F4XeO4S>L!#6$+L!#6$?e!#6$?e!#6$De!#6$Xe!#6$`8!#6$~!#6$58!#6$%M!#6$38!#6$~!#6$/M!#6$38!#6$~!#6$~!#6$%6p+025!#6$<lO2S>N!#6$$O!#6$=NQ>O!#6$P22f1!s^2!#6$9mO2S>P!#6$15p+024!#6$:N!#6$BP!#6$A23!#6$9!s?%!#6$Q2GQ5~!#5J;jO4S>QO1S>R!#4['61Q!&Pi8kO4O1O3g02n>!wg$fh!#eL'0g02o`S>!#l`1hO4Q>!#l]4lO4O3f_Q3]fiO!&ZB,!$o~2jO!-[[<!+Z$%!-8;2!s='s!s=9!&0q$u!sC4O2!-8;46X!-7mFjO!-7m46X!-I;@S>T!#G_7!,5?,k!#8N2S>U!#8Q8!+W;$2!s1'!#8=,!+Ro$!sB'R!#7s<6L!#|A,>V!#7oLk!#7o`>!#7o~!#7o5>!#7o%W!#7o3>!#7o~!#7o/W!#7o3>!#7o~!#7o~!#7o%<p+02;!#7o;2!{W$X!#7o$Y!#7o=XQ>Y!#7oQ8f1!s^2!#7o823O2S>Z!#7o1;p+02:!#7o:X!#7oBZ!#7oB9!#7o:9!#7oU!#5r2l!#5r=m!#5r8mO4S>[!#5u6m!#5u>mO!-G2TnO4O3S>\!#6@Fm!#6@5>\!#6@@!#H^$3!+N:4!un7n!#8b8n!uk?n!#8b9u!uHGn!#8b6u!uH?S>]!#8`7!,$W,o!#J0XoO4S>!0,d+>^!#J0?o!#J0?o!#J0>6l!#9;-_!#9;Lo!#9;`B!#9;~!#9;5B!#9;%`!#9;3B!#9;~!#9;/`!#9;3B!#9;~!#9;~!#9;%!x9$?!#9;<6O2S>a!#9;$b!#9;=aQ>b!#9;Q<f1!s^2!#9;97O2S>c!#9;1?p+02!0OI9Q>a!#9;Bc!#9;B=!#9;:=!#9;O!#6%2p!#6%8q!#6%8q!#6%>q!#8nUrO4S>dO3S>e!#6OFq!#8q6e!#8q@f1!'}/&!#}Z'7!-4j27!-4jB!tv$!$N/$S>g!%jA<!sN$!$Jx$S>iO1S>j!#:E+!tN+>f!'Dc,4OQ>g!s?-!z:&!#l@1!&QR/>!,aH7!'V,2!tZ$!'aW$!t,'k!t,/!w&$!u?'7!-6u&!uO'oQ2fQ7FO1Q7GO!+i3:sO4S>l!+i33>i!t?'h!$Rt3!td$m!#_0'!+h}&>m!&IR$>m!+h}Cr!+h}C!t2$!'=H$!w;-n!+h}1>n!+h}->!'=e$S>o!ww,!u>%!{&C!u{$pO!,jV2>j!+hxSt!#Ad$q!+h{IrO!+h{Fr!+h{E!vO$!-VA4>!-VA->o!zL-Z!uy6!-VA->!-VA&7E!'/>$>u!u@,!wz%4!uC6!t;$!s$?!u<0!+S$$!uP$>uQ!}r<!tk$!+k=$S>w!{Y,>l!s:&xO1S>y!t/6>v!}^2w!s?-!}^Gp!}^7>!-V,%>!-V,2!+Ty$!}:4NO1Q7O!}:<tO4S>z!}:5x!u],!}:3!v0${!}:5{!}:&{!}:Ds!}:D!t2$|!}:3|!}:3|!}:0|!}:&}!wS,!u>%3wQ>q!|o3y!|oTuO4!+riKs!|lHs!|lF!v%$~!|l5~!|l/!'k~,!|l3tO!+ri47M!$Hl%!|c@s!|cF!#nG=uO!#nG+t!#\w3?0!#K@HtO4S?1!#K@'?1!#K@?t!#K@/>zQ!#n9A!|S$!#K6'?!wR$!#K6Ht!#K6`!&OJ~!&OJ52!&OJ%?!$Fv32!&OJ~!&OJ/?!$Fv32!&OJ~!&OJ~!&OJ%2Ep+02D!#K6<;O2S?!$Fv$?!$Fv=?4Q?!$FvQ2Af1!s^2!#K69<O2S?!$Fv12Dp+02!&OP:?!$FvB?!$FvB2!&OP:2!&OPP!#=C+H!#HB2H!#HBAu!#4k%!#H<<uO4S?!'I6$!&@w-!#7/+!sx2vO4S?8!#=j0!sP%?8!#GN-?8!#=uG!#9T2v!}>%!#HfB!tT$9!t>09!#Hf;!'Rq5!sf$:O1S?;!#>n6!sU3wO4S?<O1Q1vQ?<O1S?=!#?2;!sR$>!,PMI!tV$!+04%?@!uA'!-L#4!sN$A!#?T3?A!#?T$?A!#?TCv!#?TC!t2$B!#?T1?B!#?T1?B!#?T-?B!#?T$?C!yQ,!u>%!#?,B!vE$DO!-5@5?@O1S?E!#@#SxO4S?FO3S?G!#@,Iv!#@,G!vX$S?HO!#@0@!v]$I!#@03?I!#@0,?CQ!#@0;!v/$!-T4,S?K!z~'s!sP6!'}[$S?M!#@MAv!#@MG!~O>!t<$N!~O8N!zw&!s7/!~R/S?P!~U:!xh$!~D4?!-W9%?K!}x2?=!}\G!xo$Q!}\&QO1S?R!}\<!sR$S!}\:?!+@]%?T!s7,!}H3!v5$!,Zo4?!,Zo%?!,ZoDw!}HD!t2$!,Zo2?!,Zo2?!,Zo/?!,Zo%?!,Zo,?!,Zo&?G!|}6TO1S?X!|}TyO4O3S?Y!|zJw!|zHw!#J%E!v4$Z!|w5Z!|w/!,ZL=!xi$!/42,S?\!sP&!|w3!sP$]!|w&^!|wBw!|wDS?_!#JG=yO!#JG+x!#JG4`!#JG87!%;P+7]!#J3?!uC$aQ!#J6+?SQ!#J6AxO!#J6/bO!#J6Kx!#J6`!&d;~!&d;52!&d;%?c!#J63!&d;~!&d;/!tJ%p!tJ4!#J6~!#J6~+02Ip+02H!#J6<?O2S?d!#J6$e!#J6=dQ?e!#J6QEf1!s^2!#J69@O2S?f!#J61Hp+02!&d>:?d!#J6Bf!#J6B!&d>:2F!#J6X!#=I2yO4S?g!#=I7g!#GZ/g!#HrWzO4S?hO!#HuE!sP$i!tA0i!#HuNz!,UAJ{O4S?j!#>9%jO1S?k!#>9;!sR$l!#HoI!u8$!&<3$S?n!u;'m!#>M3!sN$o!#>M4!'@4%?o!#>MCz!#>MC!t2$p!#>M2p!#>M2p!#>M/p!#>M%!,Kx&1GQ!u>%!#=vB!vE$r!#Ho7nO1S?s!#>pS|O4S?tO3S?u!#>sIz!#>sGz!#>sE!vZ$!,Ua4?!,Ua-?qQ!#>s;!v+$!/@/,S?!#gB&!#>s2{O!,UgGz!#>mC!}D:!wZ$!zN%y!ui0?!%0{$Q?x!|g2?k!|QG!wd$z!|Q&zO1S?{!|Q+9a!#GP:!#ln%?|!s7,!|%3!vY$!/A64?!/A6%?!/A6D{!|%D!t2$!/A62?!/A62?!/A6/?!/A6%@0!|%-|!{/&?!,^85?|!,^8U}O4S@1O3S@2!{[J{!{[H{!{[F{O4S@3!{[4@3!{[-@0!{[=|O4S@!#jV,S@!#<-$!{[5|!{[I{!{[BS@6!#GH5!,Aj,|!#G?3@7!#G?9t!#G?+t!#G??!u\$8!#G?,9a!#G?B|O2S@9!#GB,@:O!#GBK|!#GB`!&vN~!&vN52!&vN%@!,X/32!&vN~!&vN/@!,X/32!&vN~!&vN~!&vN%2Mp+02!&vN<2CO2S@<f2O5S@!1']=@<Q@=!#GBQIf1!s^2!#GB9DO2S@>!#GB1Lp+02!&vN:@<!#GBA@>!#GBB!&vN:2!&vNP1!#<#4@1!#F1F~O4S@?!#F1-@?!#F1;!+;Z$!#<H2:LO1Q:M!#<++s!#ECI!tJ$!+1m%@!/>?&@!/>?4!sN$!/>?4@!/>?%@!/>?D~!#<@C!t2$!/>?2@!/>?2@!/>?/@!/>?%@!/>?,@!/>?Fp!+00%@!/>B7@!/>BUp!,40%@FO3S@!#g7J~!#<iG~!#<iE!v]$H!#<i4!&0?-@!/>H<!v/+I!#<l-J!z5'v!#<[F~!#<[A!u60@!#hu$Q@JO2S@K!{L0!+4a$!#DnA!w7+L!#Dq$@LO1S@M!#ND:!sU+N!|&49!$4f&9s!%f:6!v5$O!{c5O!{c&O!{cC!sk&!{fA!t8+P!{i3P!{i3P!{i0!+_?$S@Q!w',!uG%3wQ@!#eU29u!{>WBO4O3S@R!{;I!u@&!{>E!v6+!{AA!v8+S!{D5S!{D/Q!{D@!xk$!/sy,S@!/t7&!%By5A!#E5G!u`+!{[<S@V!#eX<!vy%!#e['!tF%!#EE3W!#EE889!#EE'89!#EE>!ur+X!#EH,@N!#EHA!s\%2S@!,]=+!$x2L!sc%!#EK_S!#EK~!#EK5S!#EK%Z!#EK3S!#EK~!#EK/Z!#EK3S!#EK~!#EK~!#EK%Qp+02P!#EK<GO2S@[!#EK$\!#EK=[Q@\!#EKQMf1!s^2!#EK9HO2S@]!#EK1Pp+02O!#EK:[!#EKB]!#EKBN!#EK:N!#egYZ!#7[6S@^!#E-/^!#5T-_!#E11!$xF8CO4S@`!#dB+:R!#<%/:!#5p&9~!#<%6!sd$!-Mr4@!-Mr%@a!#<%FC!#<%F!t8$!-Mx2@!-Mx2@!-Mx/@!-Mx%@!-Mx,!uG%!#;ZE!':9$!#<L0:!#DdWE!#<L$d!#<LLC!#<LJC!#<LH!v[$e!#<L4e!#<L-!-NM<!v,&S@!$Wo,S@gQ::!#<,DC!#<,?!z_0:Q!#DDIEO4S@h!#DD%hO1S@i!#DD':7!#D,+S@j!{,'!ui':2Q<W!zn4<W!zn%<W!zn4<U!zZE!v:$k!zZ3k!zZ3k!zZ0k!zZ&l!zZ-3!yh&@d!z734!z7WF!z7%m!z7MD!z7KD!z7I!v8$n!z75n!z7/l!z7@!x[$o!z7/pQ:<!z7ED!z7>S@q!#C<@F!#C<0!''>3S@r!#C<9K!#C<+K!#C<B!uQ$s!#C<,!+c=$!#C<AEO2!#C9Y!''K`2W!#C9~!#C95W!#C9%t!#C93W!#C9~!#C9/t!#C93W!#C9~!#C9~!#C9%Up+02T!#C9<KO2S@u!#C9$v!#C9=uQ@v!#C9QQf1!s^2!#C99LO2S@w!#C91Tp+02S!#C9:u!#C9Bw!#C9BR!#C9:R!#C9O!#BNAFO4S@xO1S@y!#;46<iO1Q<j!#X3>GO4S@z!#a79@z!s|$S@{!s7,<e!#;74!+`-%<e!#;74c!#;7D!tQ$!$a=2@!$a=2@!$a=/@!$a=%@!$a=,!tt%!#:hEH!#Bk53vQ@{!#`VXI!#;_$~!#;_LG!#;_JG!#;_HGO4SA0!#;_3A0!#;_-!$at<!v2&!#;\+!sM&<n!#W|IG!#;d=!u2&:!#gV&:@Q<!-8i$A1!y\1!+Ha%<l!y\5k!y\EHO4SA2!y\2A2!y\2A2!y\/A2!y\%A3!tz,:!#g7&@~!#Am2B!y4WJ!y4$A4!y4MH!y4KH!y4I!v8$5!y45!'/G-A3!y4@IO!-[pC!sM'!yHIH!yH<SA6!#B+@J!#B+0!'-'3SA!#|a98\!#B++\!#B+BIO4SA!#|d-!+yO$!#B+8<`!#AzY!'--`2[!#Az~!#Az5[!#Az$A9!#Az3[!#Az~!#Az-!tJ%p!tJ4!#Az~!#Az~+02Yp+02X!#Az<OO2SA:f2O5SA;!#Az<A:QA;!#AzQUf1!s^2!#Az9PO2SA<!#Az1Xp+02W!#Az9A:!#AzAA<!#AzBV!#Az:V!#^5R:!#52&:F!#\g6JO4!#@c4|!#:,%|!#:,4z!#:,18!$@D28!$@D28!$@D/8!$@D%A!-'T%!#6z+!#C$5K!#6%%SA>Q!#9iHL!#@n8A>!#@nXM!#:`$?!#:`LK!#:`JK!#:`HKO4SA@!#:`4@!#:`-=Q!#:`>L!#:`5=6!#:LIK!#:L;!yI0=4!yI%=4!yI&SAA!yL,=3!yL3u!yL3u!yL3u!yL0u!yL&B!tJ,:J!x3&A?!#@<2K!xZWN!xZ%C!xZML!xZKL!xZILO4SAD!xZ5D!xZ/B!xZ@M!#@<HM!#@<KL!xn:SAE!#@:@N!#@:0!'/j3SAF!#@:89=!#@:'9=!#@:BMO4SAG!#@:,!#3L5!sJ$H!#@Q=x!#@QY!'/\`2_!#@Q~!#@Q5!1K6%AI!#@Q3!1K9~!1K9/AI!#@Q3_!#@Q~!#@Q~!#@Q%]p+02\!#@Q<SO2SA!1#<$A!1#<=AJQAK!#@QQYf1!s^2!#@Q9TO2SAL!#@Q1\p+02[!#@Q:!1#HBAL!#@QBZ!#@Q:Z!#@QO!#9Y'!#@K5NO4SAM!#9p$AM!#uyFO!#uy390!#:%190!#:%190!#:%-90!#:%%!-;I%Q!#@O>OO4SA!,CV$SAPQ!#:#HP!#@R9P!#@RXQ!#:v$Q!#:vLO!#:vJO!#:vH!u|$R!#:v4R!#:v-NQ!#:v>P!#@R6J!#:bIO!#:b9!y@@PO4O2SAS!yC1!#Y\29!#Y\29!#Y\/9!#Y\&T!yCFP!#Fl'U!xI&AQ!xu6U!xuY!1R~$AV!xuMP!xuKP!xuIPO4SAW!xu5W!xu/T!xu@Q!#@mHQ!#@mKP!y18SAX!#@k@R!#@k0!'4^3SAY!#@k9E!#@k+E!#@kBQO4SAZ!#@k@!sJ$[!#@k<=@!#@kY!'4I`2c!#@k~!#@k5!1R\%A\!#@k3!1R_~!1R_/!tJ%p!tJ4!#@k~!#@k~+02ap+02`!#@k<WO2SA]!#@k$^!#@k=]QA^!#@kQ]f1!s^2!#@k9!xe$_!#@k1`p+02_!#@k:]!#@kB_!#@kB^!#@k:^!#@kO!#9t;R!#@648!#9q28!#9q28!#9q/!-^9$SA!-{W,;!1+2&!#8{/;w!#?U3;z!#9YVU!#9Y$a!#9YLS!#9YJS!#9YHSO4SAb!#9Y4b!#9Y-`!#9Y?T!#?P6Z!#9E6<!#916!tp0!#qb5TO4SAc!#qb2c!#qb2c!#qb/c!x9&d!t2%SAe!u9,;x!#>s%f!wl&Aa!#>s5f!#>sX!1Xv$Ag!x@MT!x@2<0!w|E!v2$!0Os4A!'8R-Ad!w|@U!#>WHU!#>WKT!#>W5SAi!#>U@V!#>U0!'6o3SAj!#>U9!'`u+9M!#>UBUO4SAk!#>U@!sJ$l!#>U=U!#>UY!'6Z`2g!#>U~!#>U5!1XQ%Am!#>U3!1XT~!1XT/Am!#>U3g!#>U~!#>U~!#>U%ep+02d!#>U<[O2SA!27%$A!27%=AnQAo!#>UQaf1!s^2!#>U9\O2SAp!#>U1!u4$c!#>U:!275BAp!#>UBb!#>U:bO!$P|W!#975VO4SA!0Y=2A!0Y=2A!0Y=/A!0Y=$!#:@+!t+&!#3>4W!#Q:'rQ!#8qHX!#WT9r!#9hXY!#9h$s!#9hLW!#?&JW!#?&HWO4SA!0Z34At!#:+,!wd<WO!-W;$!#:K?X!#?I6j!#:7IW!#:75!xA@X!xA+u!wJ&As!wv-SA!/0x&Au!wyYZ!wy%w!wyMX!wyKX!wyIXO4SAx!wy5x!wyG!sc$y!#B@%z!x#@Y!#?LHY!#?LKX!x;4SA{!#?J@Z!#?J0!';K3SA|!#?J8!uq6YO4SA!,Cl+A}!#?aB!sW$~!#?a@YO4SB0!#?a=e!#?aY!';P`2k!#?a~!#?a5k!#?a$B1!#?a3k!#?a~!#?a-!tJ%p!tJ4!#?a~!#?a~+02ip+02h!#?a<_O2SB2f2O5SB3!#?a<B2QB3!#?aQef1!s^2!#?a9`O2SB4!#?a1hp+02!1Jn:B2!#?aAB4!#?aBf!#?a:!1JtP!#9=;ZO4SB!$A-$!#8fI[O4O3SB6!#>[4!t3<!1Xb'!#:#W]!t?%7!#:#L[!#:#J[!#:#H[O4SB8!#:#3B8!#:#F!sc$9!#:#$B:!#:#?!1\x6=z!#9kI!1\g4!w]C\!#?%&B;!w`Y^!w`%<!w`6SB=!wc:\!wcK\!wcI\O4SB>!wc5>!wcG\!#C_F]!#>^H]!#>^K\!wq2SB?!#>\@^!#>\0!'AL3SB@!#>\K]O4SB!,LU+BA!#>\B!sW$B!#>\@!sJ$!$J-==v!#>\Y!'Akao!#>\~!#>\5o!#>\%D!#>\3o!#>\~!#>\/D!#>\3o!#>\~!#>\~!#>\%mp+02l!#>\<cO2SBE!#>\$F!#>\=EQBF!#>\Qif1!s^2!#>\9dO2SBG!#>\1lp+02!1@-:BE!#>\BG!#>\Bj!#>\:!1@4P!#8s>^O4SBH!#=U]!1Z:$BI!#=UL_!#8pJ_!#8pH_O4SBJ!#8p4J!#8pF_!#8pF`!#8pH`!#8pK!1Q+2!vH:`O4SBK!vKI`!vKI!sy$L!vK5L!vKG`!vKGa!vKIa!vKL`!vK0SBM!#<;@b!#<;0a!#<;4N!#<;KaO4SBO!#<;+O!#<;B!sW$P!#<;@!sJ$Q!#<;<>6!#<;Y!'Fc`33!#<;~!#<;433!#<;%R!#<;233!#<;~!#<;/R!#<;2!tJ%!#<;~!#<;~+031p+030!#<;<gO2SB!+NN$B!+NN=BSQB!+NNQ2mf1!s^2!#<;9hO2SB!+NN130p+02!15>:B!+NNBB!+NNB2n!#<;:!15DP!#7M5b!#:oJc!#7JHcO4SBV!#7J4V!#7JFc!#7JFd!#7JHd!#7JK!1Dt0!v+Id!v+%SBW!v/CdO4SBX!v/5X!v/Gd!v/Ge!v/Ie!v/Ld!v/-SBY!#:Q@f!#:Q0!'J~3SBZ!#:QKeO4SB[!#:Q+[!#:QB!sW$\!#:Q@!'K5?>?!#:NY!'K1`37!#:N~!#:N57!#:N%!,ST337!#:N~!#:N/!,ST3!tJ%!#:N~!#:N~+035p+034!#:N<kO2SB!,ST$B!,ST=B^QB!,STQ31f1!s^2!#:N9lO2SB!,ST134p+033!#:N:!,STBB!,STB32!#:N9!s?%!#:NL!#7-CfO4O2SBa!#:7DgO4SB!$<W4Bb!#7-Fg!#7-Fh!#7-Hh!#7-K!19a-!uUChO4SBc!uU5c!sh&SBd!uX@h!uXGi!uXIi!uXLh!uX+SBe!#9^@j!#9^0!0T,3SBf!#9^KiO4SBg!#9^+g!#9^B!sW$h!#9^@i!#9^?H!#9^Yi!#9^`;!#9^~!#9^5;!#9^%i!#9^3;!#9^~!#9^/i!#9^3;!#9^~!#9^~!#9^%9p+038!#9^<oO2SBj!#9^$k!#9^=jQBk!#9^Q5f1!s^2!#9^830O2SBl!#9^18p+037!#9^:j!#9^Bl!#9^B6!#9^:6O!%dZX!#6W4jO4SBm!#6W4m!#9-Fk!#6TFl!#6THl!#6TKk!#6T'!tk@l!tkGm!tkIm!tk2SBn!tn=l!tn&SBo!#8B@n!#8B0!0[R8!#8?FmO4SBp!#8?+p!#8?Bm!#7s,!#8<7m!#8<?P!#8<Ym!#8<`?!#8<~!#8<5?!#8<%q!#8<3?!#8<~!#8</q!#8<3?!#8<~!#8<~!#8<%=p+03<!#8<;33O2SBr!#8<$s!#8<=rQBs!#8<Q9f1!s^2!#8<94O2SBt!#8<1<p+03;!#8<:r!#8<Bt!#8<B:!#8<::O!$37U!#3+4n!#5gFoO4SBu!#5jF!sP$v!#7ZI!sS$!&RS%!#4~C20O4SBx!#4~+x!#4~%SBy!#5%:20!#5%A!s{%!'5v+!0mk1!t_A1O4SB{!t_,{!#6_A21!t\C!sG,!0nG4!tZA3O4SB|!tZ,|!tZC!sW$}!t]A!sJ$~!t`0!#:X=25!#:X/24O3O2SC0!#Kw/C!1&/$hf1!#5s:!sa%!%kzY24O6SC2!#9F^F!#9F~!#9F5F!#9F$C!':133F!#9F~!#9F-C!':13!tJ%!#9FvSC!/1$$>SC5!#9L~dp+03Dp+03C!#9L<:O2SC6f2O5SC7!#9L<C6QC7!#9LQ@f1!s^2!#9L9;O2SC!5-i$SC9!#9O+Cp+03B!#9O9C6Q1RO3SC:!#9R<C8!#9RBA!#9R:A!#9RJSC;O5i2t4Ebl!/d[$t!0wq/!#4c@2O4SC<!#4c'C<!#4cB!sW$=!#4c@!sJ$!'{S$O2SC?!0xS%p!#F-3!'#h+4!#4}74!#4}03!#4}$@!#4}0A!zrt!xf%!zr=9O2SC!1+T$C!1+T=CBQCC!zrR?f1!s^2!zr1C!'Av13B!yC$!zb;!1+SBC!'AvB3@!z_;@!z_K!wb&C!0ZN'7f2!#:J0!xZ,!#3z~!vZ$!z9+!#c:+4O5SCDf3f2!#4%<D!#4%S3!s^2!x5'!#3f55!x&2!#3X@!#=B58!#=B/!x=64!#3v:4!#3vB!#F6%!0y7$27O3!/xe'28!xG$!x/$!tT&!x/lHp+03G!}7=>O2SC!#3O,?4!x<1Ff1f6!x<:EQC!$@@,SCG!x?HDf1!sa2!#9B9?O2SC!+Jk$SCI!xZ,Gp+03F!}^3SCJ!}a'!$@I$SCK!xk>H!ui-6!ui1!1si$SCM!}~:E!}~;!s?$O2SCN!~%5!tw%!#XA$!xW$!xt0F!xt&F!xerC!t#$:!#6U&!whK!s[$!wk:!wP5p+02<!}/3!wB$!va1p+02;!vd:!sB+!vg/!#5g7Cg0314SCO!tO03=!u&%!t|&!u<'!~v$29!v|$p!%8j&!w@$0p+01cp+01_Q!/h//:Tg032XSCPQ1x!+?I53>O4SCQ!006'!%OO$!s7$1<Q10g033:SCR!s<'SCSQCQ!#`Y&3tQC!4Y8%!sT$QCSQ!#s#'!s[%!tA6?!%6X$0Q:`Q:bQ:cQ:dQ:mQ:a!/N[/:pQ:qQ:r!/`^%;0!/a@&33WSCT!s1%4@SCU!sW$!{Z&2SCV!/`|&wO2SCWO3SCX!sk'1!sB'vO2SCYO3SCZO3SC[O3Q;2O2!tD,C[!s7%!/aH'O!/aJ'Q!/aE,!s+'7f3Q!/`i'f2!s2-1!s2,Q!/`z%!/\0;34aSC\!/WLOS!/WOA!/`+&!v<']Q;G!s<'VO2SC^!/Wj%SC_!/Z^=!t2?C^Q;Q!/^h+!sSB]!/_=07SC`!/aSb!uD%:O2SCaQ;GQ!uJ+!s},!ta@a!u6$B!tm'!/bD$9!vQ+bO3SCc!vE+dO8O8Q;ZQ;[pB212Z!s+$!s2%\!~4$]!s+$^!s+$_!s+$`!{A0!|z$f!#ZI%f1f2O3SCe!|b'!1,y$!|a&f!&QE$SCfO2SCg!s=,f3O3SCh!sV%2o!5ZD+O2SC!005'!#4u,!/V95f0!~O&!}\6DO4SCjO2QCjf!+Kc62AO4!/-@$HO!/Cy$hi2u!/Cs$!/B}$ui2v!s6%4!s6$v!s<'w2z!/E<$w!s+$P!s+$q!#4g55ESCkQ1x!+NT8!#4j$lO1SCm!#4o2m!#4o,5gSCn!s<'SCoQ!#nJ+3tQCm!#4o/oQCm!#4o&n!tI=?O4O1!#4tUCW!s/'T!s+$VQ;1O3SCpQ!#4;$qO3SCr!#491!#5W'Cr!#4U&!#4D=8f!s1+!#3~$f3Q;7O4SCs!#40CQ!#4'Q!/i5B36DSCt!}W&2TO2SCu!#3+Ha!#3+/SCvO7SCw!#5\Z!~u&!tJ'SCx!/eB0!#3{U!#4v$!uE,!#3pFg036kSCy!ta&!#3_$zQ;QQC]!ti+{!#3eh!{p%f2!#38'!&<>$SC|O2SC}!#4/-!1Jl$C~O!sS,2f3O3Q3tQ2Ff!1c[,SD0f3!#3bLt!|L:DO4O1SD!5FU%D!+Yl92AO4O1f!#3l%J!#3l&!#3L$!#3X-!#3R4O@!#EQj!#Br$!#Mi+:O2SD2!#Bf+!#Jk8!#Il'=O2SD3QD2!#P6-P!%P~53=O4!#Cn1O4!wW%!#Gjo?4!u<$!t/%!#Lw:?4!t}D>!t}%E!u&'2:!%S6&!t{gI!u$$QCLp!+Q5'!t{:HQCL!#T2QE!s{$!sa2!#Nt9@O2SD!%#o1!vi&p+02=!#YT8H!#YTAD4!#T[5!yA$5!#T^?p+02<!#K:'F!#K:3<!#K:'F!#Td<!wefJ!wj$QD!u-$!+W}$!{nBAO2SD!$CL,>O!{xEA!yy%!w40!yy&!t5;BO2SD7Q?d!t'DB!t'%I!t0'2>O4!z|kMp+03!'96<3CO2SD!#ZN,?f!#Ta/D9p!+GV'!vu9D8QD9!{\RI!s{$!sa2!{\:DO2SD!/ZI13Lp+03Kp!#7>$!{\6D!4FrBD:!{\6!y/$;!{\D@!{\+J!{\4@!{\+J!{\=!v`3:QD;!y;DE!y;%!up0g037NSD<p+03Pp+03Op!#V5&C!#T_-M!s`'2B!s`$p+03=f!+&A%pB012P!s+$!0aY+!#p~$1!0AJ7R!sL61!sL'212T!/cG_!#jQ%!sZ&!'2A$dQC?!0U>'!$td'!#yi$3O1SD!zX$!s?,!&XR$!/4<-!#{/$!0g7$!$uM=24O4SD!3Jk&SD?p+01dQD?f!0Cu,!t:0!#nm5!sj$!0hb4D!0hb,!shB5O4SD!1Ax4D!1Ax&!u9@6O4SDB!u9+C!$x7/!t:57O4SDD!t:4!sP68O4SDE!tQ'!tN<9!$9x&DFg00S]SDGQ!$'^72:O4SDH!}9$!#rhI;O4SDI!#rh'DI!#rh'SDJ!5l:%xO2SDKO!#rV:!si$!-XD'9\!$z;%:f7Q1xf:O6!t[L!u5$!%`9+D!%`901!2_}$SDN!tY<!sg$O!tY/Q!vJ%DL!v3O<O4SDP!tV$SDQ!tY$P!tY$SDRO2SDSO1Q!tT$!v4$!uh-!009%!uh1DJ!sS&N!tb/dQDQ!$,>7f0!td:=O4SDT!tV&U!v4$!s~1!tS$sf0Q9\g0394SDV!t,&DQ!0\'1DT!z^&!#6J$!s?-!0t`'!tg&`!sR&!t1'!sU$9y!sO&2f4O4!xP89\QDR!ts6!us'U!us8Q9\f0!uQAQ!uL,U!0^Q2!vS5>O4SDW!|q&!uc4T!}2/!uc%!sR$!uc4!w=%!uc?9\!uc=2w!sW$dp-0f0Q:[Q;]!/sH%!$&^$0i2x1!0mC$xg00Xj!u}%6Q;]Q:6Q;]f0O!/v3$J!s+$t!s+5i2y2E!#6Q$yQ3vQDFO1ei2z3Hf!#hZ$zi2{3Hf!#wJ${!#9/100!0T3KQD=Q!24a-C2QC5QC1!s5$!#|}&!/chE!#Jv$7p+03Ap!$'=$!0t?$<Q15!#xy$7!$Gh'!#yP-9SDXQC;Q!1pm%5QC2!t>HAp!#jn%3>p+03=O8QC1QDXg039O!sG7p+01jO!uL'C0!#@D&!#zg%!-@s&F!$6B+!tUGEp!#lO%!#}Z'f2O:!#vo08!#vo-9!#vo19!t7JIp!#I5%!#n3$E!1q$$!#r<:8!#r<-9Q!1q$H!t24p+02;f0!0to%C!v6$!#@JI0!#AP7!#@J&8Q15g03;!z7%E!tkHBp!,3m%3?!xC$O8!ys&0!wv&SDYQC4!$+vs!#S<$!$2462O5SDZ!$+i=8QDZ!#IpQAf1!s^2!#Im9<O2SD[!#Im1!#W7$!$+v:!#IjC[!$+vB!+Gn:3!+GnKSD\QDY!zZ$!{e$!$Q%$C!xvN!#3o2O8!$?I[!6,k2!$?I~!t>%2XO2SD!$u_4H!$?I~!$?I-D!$u_4H!$?IrSD!#cu$;O5!}Dt!#`q&!zy33!}D%!$u?=D3QD!$u?RCf1!s^2!$7/1E!}72!#7B%!}79D3!$7/BE!}7CD!}7;D!}7KO5i2|3g0!5iU$|!26T,EQ!68;D!#;p$7!|qM!+\G~!+\G53!+\G%D!,$W33!+\G~!+\G/D!,$W33!+\Gy!#6-GCp!,Jv%3!$`5$!2-k%!#CbNF!2-Y$!$:I&1!2-Y/g03<JSDa!#?P$7VO!$x}&7ZQ7aO2SDbQ!#T}$7aO1SDc!z}$!,gr3!1:I'f3O!2%d&!{2%SDdQDc!#I],!0qh&SDe!#U?;!su,4O!2'f,Df!#ou-!|4'!$@?8!#4hq!~y%!#<c62O5SDg!#4h=[QDg!#4hQBf1!s^2!#4h0D3!#4h1!#@u$!#4h:!'UpBD3!#4hBC!#4h:!5y-Kg03=h!{87p+01!17t$0!#aO69O4Q!#V+'3^f0O!5<W$!s|$:p+02]!s]6!#[m$hp+01[O6!$$~2!$#/4Q1!$#/?CZ!#~L3!$3h>!#~K%4!0ml%4O2SDiO4SDj!$3u2!sV37O4SDk!#~{D!$3OH;KO1SDlO2SDm!#}{/!#|}BCx!$2D`!$1V$uQCbO3!#|b/!$2DN!s[+!0do$!#}>Li2}4__x!$Xp$}!xI07zQChQ3tQ2of!#vx+2f3O2Q3tf3f4!#|a3!#|g<}f!#a-7;O4SDnQCQQ73!$1D6;O4f;p!2<I%2<O7!#|[,vi2~!$1?$!$1,$~!s<%!#|Y%!#=P1!+2@4!#8\EG!#8\%!#K3%!#8\0Q!#8W$:!#8W'!#8L$!#7i2!1UB&SDoQ!#7:FQD^!#77s!$J~9C!%cw$Dp!#O?=EQDp!#77Q!$JZ%!s^-9Q1GQCJQ!$Ic@!#6V+!$Hj6!$mz8!xK$!6=G4!xKGJf3p!$Ko+1!2A^4!xN%=f3!#=~+qQ7v!#kz'7vO1SDq!#={8!2:P'!u>%QDq!#kp?>O4SD!++H&SDsQ84!yA9SDt!yD0!#Ed:I!#Ed~!#Ed5!6<&%D!/YF33!6<,~!6<,/D!/YF33!6<0_SDv!}@tK!z8$!#?;4!$g8$D!/Xb=D6QD!/XbQ3Gf1!s^2!#AQ17!#AQ1!$%x$!#AQ:6!#AQB7!#AQBH!#AQ:H!#YLLx!wX&Dt!~HKKf!$'8,!2F}6!~H%>f!&^Y+7zQ82!~H+82O1SDy!~H:5!~H2y!~H@?O4SDz!~H+{Q<B!~H7!#:P+!0Y<+`f!$[>+!+DW<5O2SD|!$$I+SD}O3SD~!~}0!1>P%!s<+!1ND85O4SE0O1SE!$:r%!}p_FQ2GQE0O!2{H/!~&6!%Jb6f5O4O2SE2!sm$NQ83!10v$E!$J=-E4!#4:%!6;U%E5O!6Z,4E4Q!6`Z:!#3>$!#3D,!6<--1`QE1QE3O!-Sf01!6`W,!2H9$2!s1'!$H<$!6`;=5Q2aQ2bO8!vu'5f5!#4\/000Q2dO5!w=e!xG2!u,$5Q1`Q2f!wY&xO!6_o7E3QE!vz$6!wr5hQE2QE6Q2iQE2Q1xQE1O3O3!vf%f!$vg-100SE7O4SE8!xmXQE7O4O!xk%fQ!sk1SE9Q!xX99!xX42oQE!tN/E7!xa8!#9#Z!#8|sOp+03N!$6p<EO2SE!'KL$E!'KL=E:QE!'KLQ3Kf1!s^2!#kd9FO2SE!'KL13N!vj$!#9>9E!'KLBE!'KLB3L!#9>:LO!%3iN!#93FMf6p!#;`+!2RR5!#93$!2RR$!#93$86Q8<!#93+<O1SE=!#9398!#930E=!#93?BO4SE!$3Z'E?Q8F!#938!2PT-!to%!2PT$!to&>Q8D!to,DO1SE@!to:9!to2@!to@CO4SEA!to+BQ<I!to5!#:z+!0^C+`f8!#:zE9O2SE!1wf+4SEDO3SEE!#:z/!$f9%!s<+39!#6?d37!#:VX9!#:V$F!#:V&E!#:V%G!#4o-H!#:V%!6A?%EI!#4|6H!#:V;9!#4s2Q!#:V038QEG!#:V>G!#:V+G!#:VE9!#:V'!6a;/!#:L~!#:L+!wO%!#:L:GQ38O2SEJ!#:L7FQEJQ2iQEFQ1xQ38O3O3!v\%f9!#:L2KO4SEL!#:LYK!#:L-!sk0SEMQ!xN9M!#:L638!#:L-K!xW8!#:L~!#:LOSp+03R!#:L<IO2SE!-78$E!-78=ENQE!-78Q3Of1!s^2!#:L9JO2SE!-7813!}3%!#:L:!-78BE!-78B3P!#:L:!62?S:!#7x-!2[^$!#7x%HQ8M!#7x+MO1SEQ!#7x9<!#7x1Q!#7x?FO4SER!#7x'SQ8W!#7x6!tc'!2Yc$!tc&OQ8U!tc,UO1SET!tc:=!tc2T!tc@GO4SEU!tc&Q<R!t`3!#9X,!0c5'`f<!#9X?3!72z-EVO3SEW!#9N/U!#9N%!s<'3C!#9NeA!#9NX=!#9N$X!#9N&V!#9N%Y!#3q-Z!#9N%U!#9N%[!#3~6Z!#9N;=!#3u2U!#9N1BQEY!#9N>X!#9N+X!#9NE=!#9N+D!#9N~!#9N8!7,e>EYQ3BO2SE\!#9N7XQE\Q2iQEXQ1xQ3!7,[$!v\$f=!#9N2]O4SE^!#9NY]!#9N-!sk0SE_Q!xN9_!#9N7!7,P-E]!xW8!#9N~!#9NOWp+03V!#9N<MO2SE`!#9N$a!#9N=`QEa!#9NQSf1!s^2!#9N9NO2SEb!#9N1V!vj$!#9N:`!#9NBb!#9NBT!#9N:!66hP!#7_$!2dO$!t7&!0R:4?!0R:72!#f[%!s\%!-9\4?O!09P62IO4SEc!s_0@!s_6@!t=@!/bQ5?!/bQ7!s\,!$qp:!t_%d!-LV7f!${Z&3t!#tO2!t>$!#tc5I!$oI$!#;a+4OQ8eQ8!4_Y+8jO1SEe!#;R9A!#;R1e!#;R?KO4SEf!#=7'gQ8s!#;U<!}O+3!1Ko$Ff0f@O!%kv9`!2S#,2Q<\!#;T/Y!#6+$!s<+3O!#;TeM!#;TXA!#;T$h!#;T&k!#;T%i!#5w-j!#;T%Y!#;T%k!#6+6j!#;T;A!#5{2Y!#;T1NQEi!#;T7<Z!#;<>A!#;<+P!#;<~!#;<8M!#;<>iQ!#5-$l!#;<7hQElQ2iQEhQ1xQ3NO3O3!vD%fA!#;<2mO4SEn!#;<Ym!#;<-!sk0SEoQ!x69o!#;<7N!#;<-m!x?8!#;<~!#;<O[p+03Z!#;<<QO2SEp!#;<$q!#;<=pQEq!#;<QWf1!s^2!#;<9RO2SEr!#;<1Z!vj$!#;<:p!#;<Br!#;<BX!#;<:X!#;<L!sH%!$Vz%!#;34A!#;38K!#;3@B!#;38LO4SEs!#;3>B!#;38!s_$t!#;6>B!#;68!s_$u!#;9A!sK$vO1SEw!#;<6B!#;<<B!#;<8L!#;<2!uc%!0iQ72MO4SEx!v3/!0i@72M!#>/1!0i%6!sK,!uc<!t=$yO1SEzQ<h!uM9C!uM9M!uM,Q!#=a%{Q9Q!#=a'9QO1SE{!#=a9E!#=a1{!#=a?OO4SE|!#=a'}Q91!#=aE1!%a7$f!2cS&Ff0fD!#=j<D!#=j-t!#=j/]!#=j%t!#:u+!#xd5EO4SE~O1SF!/7w%!#xdd~!#>6XEO4O2SF1!#>6&|!#>6$F!%7A-F3!#>6%]!#>6$F4!#8~5F3!#>6;E!#8u2]!#>60F0QF2!#>68r!#>6>E!#xL4E!#xL~!#xL:~!#>@=F2QF0O2SF5!#>@6F1QF5Q2iQF1Q1xQF0O3O3!vN%fE!#>@1F6O4SF!#jcXQF6!#>@,!sk1SF8Q!x@98!#>@6F!%L/,QF6!xI8!#>@~!#>@O_p+03^!#>@<UO2SF9f2O5SF:!#>@<F9QF:!#>@Q[f1!s^2!#>@9VO2SF;!#>@1^!vj$!#>@9F9!#>@AF;!#>@B\!#>@:\!#>@Y!#=b4E!#=b8OO4SF<!#=b>F!#=b8PO4SF=!#=b>F!#=b8!s_$>!#:}A!sK$?O1SF@Q2GQ3c!#=Q:F!#;&8P!#;&0!#=#%!0fZ62Q!#=#1!0fC6!sK,!u$<QO4SFAO1Q=0!tx9G!tx9Q!tx'Q!&S/,f!-G#$!s3,!#:~%3SFB!#=>'FBO1SFC!#=>9I!#=>0FC!#=>?SO4SF!+@K%1SFEQ9:!#SyF\!#=5'H!#=5<!&PP+2Q=<!#=5/!,U:$!s<,!#=58IO4SFFO1SFG!#=5iFF!#=5XI!#=5$H!#=5%9L!#=5%I!#7f-J!#=5%a!#=5%K!#7s6J!#=5;I!#7j2a!#=51GQFI!#=57=:!#=5>I!#=54I!#=5~!#=59!wA%!#=5:IQFGO2SFL!#=57HQFLQ2iQFHQ1xQFGO3O3!vN%fI!#=52MO4SFN!#=5YM!#=5-!sk0SFOQ!x@9O!#=57!$%M,QFM!xI8!#=5~!#=5Ocp+03b!#=5<YO2SFP!#=5$Q!#=5=PQFQ!#=5Q_f1!s^2!#=59ZO2SFR!#=51b!vj$!#=5:P!#=5BR!#=5B`!#=5:`!#=5[3i!#:&6SO4SFS!#<C>J!#<C8TO4SFT!#:AA!sK$U!#g:$3l!#<@:J!#:F8T!#:F-!tj%!0cY72U!#;qCUO4SFVO1SFWQ=E!tT9K!tT9UO4!#;r3K!#;r-K!#;r-X!#;r+XO1SFY!#;r9M!#;r1Y!#;r?WO4SFZ!#;r'[!sS<!6{s$x!%9e+!#RSG!33a&Ff0fL!#<D<L!#<D-Q!#<D/e!#<D%Q!#<D?MO4SF\O1SF]!#<Dj\!#<DXM!#<D$^!#<D%=O!#<D%_!#6u-`!#<D%e!#<D%a!#7&6`!#<D;!#6y3e!#<D1]QF_!#<D8N!#<D>M!#<D4M!#<D~!#<D:\!#<D>_QF]O2SFb!#<D7^QFbQ2iQF^Q1xQF]O3O3!vN%fM!#<D2cO4SFd!#<DYc!#<D-!sk0SFeQ!x@9e!#<D7]!#<D-c!xI8!#<D~!#<DOgp+03f!#<D<!w`$f!#<D$!$xW=FfQF!$xWRcf1!s^2!#<D9^O2SFh!#<D1f!vj$!#<D:f!#<DBh!#<DBd!#<D:d!#<DX!#;t5M!#;t8WO4SFi!#:DAXO4SFjO1SFk!#gu6N!#gu<N!#:Z8X!#:Z+!tC<YO4SFlO1SFmQ=W!t,9O!t,9!6YX&!#;_+!5&r-fO!#;_-n!#;_+nO1SFo!#;_9Q!#;_1o!#;_?[O4SFp!#;_'!$lN<!6|L$!#;_RQ!#;_,P!#;_<P!#;_-a!#;_/i!#;_%a!#;_?QO4SFrO1SFs!#;_j!st$t!#;bVQ!#;b$u!#;b&_!#;b%v!#6;-w!#;b%i!#;b%x!#6H6w!#;b;Q!#6?2i!#;b1sQFv!#;b8^!#;b>Q!#;b4Q!#;b~!#;b:r!#;b>vQFsO2SFy!#;b7uQFyQ2iQFuQ1xQFsO3O3!vN%fQ!#;b2zO4SF{!#;bYz!#;b-!sk0SF|Q!x@9|!#;b7s!#;b-z!xI8!#;b~!#;bOkp+03j!#;b<aO2SF}!#;b$~!#;b=}QF~!#;bQgf1!s^2!#;b9bO2SG0!#;b1j!vj$!#;b:}!#;bAG0!#;bBh!#;b:h!#;bU!#9d;[O4O1SG1QFt!#9a8R!#9a8\!#9a3R!#9a-!+gf,SG!#;8&vQG2O1SG!sK&Q=k!#9P-G!336?2^O4SG!#9%&!sP,=p!#9<;!tj-S!tj/!,v-,SG5!tj,5O1SG!%`^$!#;M4U!#;M0G!3;S?2_O4SG!-qC&SG8!#;M<V!#;M9!#;K=U!#;K,T!#;K<T!#;K-r!#;K/!&:e%!s<+!#;K8UO4SG9O1SG:!#;KiG9!#P+XUO4O2SG;!#;H&p!#;H$G!5ZX+2SG=!#;H%m!#;H$G>!#6-5G=!#;H;U!#5}2m!#;H0G:QG<!#;H8o!#;H>U!#;H4U!#;H~!#;H9!wA%!#;H9G<QG:O2SG?!#;H6G;QG?Q2iQG;Q1xQG:O3O3!vN%fU!#;H1G@O4SG!$TnXQG@!#;H,!sk1SGBQ!x@9B!#;H6G!#x2+2QG@!xI8!#;H~!#;HOop+03n!#;H<eO2SGCf2O5SGD!#;H<GCQG!&bARkf1!s^2!#;H9fO2SG!%WT2n!vj$!#;H9GC!#;HB!%WTCl!#;H:lO!$O1N!#8T'U!#8T-!+YI+!&IV&!#7I%f!'`P,O1SGF!#9`&{!#8O/F!#8O?!6,w'!#:I,>1!#889!tJ-W!tJ1!#zU&!#:+2Y!#:+1G!t[@cO4SG!'xz&SGIQ4X!tQ/!#9a=Y!#9a,X!#9a<!'`q+2Q>2!#9a-4!#3{%!s<+!#9a8YO4SGJO1SGK!#9ajJ!#9aXY!#9a$L!#9a%>1!#9a%M!#4:-N!#9a$41!#9a%O!#4G6N!#9a;Y!#4>141!#9a1KQGM!#9a7>0!#9a>Y!#9a4Y!#9a~!#9a:J!#9a>MQGKO2SGP!#9a7LQGPQ2iQGLQ1xQGKO3O3!vN%fY!#9a2QO4SGR!#9aYQ!#9a-!sk0SGSQ!x@9S!#9a7K!#9a-Q!xI8!#9a~!#9aN43p+042!#9a<iO2SGT!#9a$U!#9a=TQGU!#9aQof1!s^2!#9a9jO2SGV!#9a04!vj%!#9a:T!#9aBV!#9aA40!#9a9!s?%!#9aK!#7n'!4t4,O!&72&>8!#7Z-!sQ+Z!sQ0!#7n>!5yS'1Q5!$0j/g03?PSGW!x:$!$7[1\O4SGX!$7^6f!$7u73iO4SGYfFp+02O!&-^%0QGXQGYO3Q!t3&!$8/1]O4SGZ!#zm6g!$8I73jO4SG[fCp+02L!t3,ZQG[O3g03?nf]!#9K+g03@PSG!/'e%!s@-3Q1`!sO/O2Q1`f!8~M+2Q1dQ!s^+_!s^/!#;:&!0L^&!':$<fbO!/%u-G]O3SG^!#;+/!#M7%!s<+1`Q!6MQ$!#:he5Z!#59B5g!#:L%5!#aQ%G!#v5-G!#v5%4:!#:L%!#ps6G!#v5<b!#5%2:!#:L05[QG!#v58!$uH$5!0/r+5b!$uHEb!#:d4b!#:d~!#:d9!w=%!#:d:_Q5[O2SG!#vM75gQGbQ2iQ5gQ1xQ5[O3O3!vf%fb!#:d2cO4SG!#vMYG!#vM-!sk1SGeQ!xX9!#vM75[!#:d-c!xa8!#:d~!#:dO<p+04!0/C<42O2SG!#vM$G!#vM=GfQG!#vMQ48f1!s^2!#:d843O2SG!#vM14;!vj$!#:d:!#vMBG!#vMB4!0/C:4!0/CKSGiO5!'=Q%0f`!#^h-j!'<'+G]Q>CQGi!xE&>!,]<'7f2fc!#JR'!0\\%!xci=!xh$!v36!#7T2f!#7T-O5SGk!'6U<GhQG!'g<Q49f3!s^2!xq:4O2SG!'g<1!zz&!'6m3!xq&h!xqCl!ud,5z!u]/!y,5!'6n'4:!y,1!'6n'!s?%!y,5!&>}+fe!&>z&ff!x[$!&>w$!0Rt$!xFi!v4$@!~'=7O2SGm!xS3jO2SGn!xV1o!'6o<GmQG!,$J,SGp!xYH=f1!sa2!xY:8O2SGq!xY$SGr!x\,@p+04?!~O;m!w{$SGs!x_>qQ>VO5SG!18X$SGu!~Y:>!~Y;>!~Y;!t^%!&C@-!x\+Fff!#7Um!xP&Gofh!#71&!wFLh!wF:!w'6j!w'2!vu%!vO2i!vO;i!vOE012CQCO!tA,p+046f!$|>'p!#4T'fgffp+03Zfbf^f<f;!%~>3!'5z:47O4SGv!'$11!s7$1<Q10!'5@%GvO2SGwQGv!#]T'tQGv!#EH%!#Gr$!1<a&!'5u=48!#q|$!'$#B1!&#|6!3p=&!'$,+:~O3SGx!'#j,ZO3O3SGy!'5H3Gy!&$\1SGzO!'5KA5!'5K0!&$H/5!&$x%5O2SG{O4SG|!&$n-!sR2DiO4SG}!sx/SG~!'%$sUQC_O7Q!'3zc!'3:%!3p[&;KO1SH0O2SH1!&&,I!&'4H2TO1SH!w]$!&'1$SH3!'#O$H4!t0`H1!'6$8!'55$!'$RU}i304__x5pB013!#4u$`SH5!zt6!'5V$5QCeO2QCg!&&E$1f4O2Q8!#Q-%f6f5O3SH6Q3tf4Q2o!9j-+O2SH7!#6++!s+6!&&v7pB1!te$1!te$8!'5R=4=O4SH9O2!&'O53:O4SH:!s\63:O4QH9!'6'4fpO4SH;f5fMfzp+02AO:!&'d,k!s+$!3Rx&312z7pB2131i322H!s2%!&[a$!'5y3Q!'5t=47O4O1SH<!#4f1!s7$!#4f%n!s7'SH!/`S%!#4f&H<!#4f-H=QH<!#4f&!'5l<48!'5lJ!#4k8~!#4T,qO3O3SH>!'5a7:{QH>!'5a5SH?!#4]7G}f2Q!#4+0!#4R+7O4SH@O4SHA!#3rY!'4F=UQ!'3q$SHB!}d`Dm!'3+0HC!suC!~}b!&8&$!'60+HD!#3$+{!#3$Z!~x1E!~x9!'4J$5Q!'4>$SHF!~`$f!s2$GQ86Q!~r$Q2F!&6j-SHHf5!~rcI!$0c=4=!|]%!5a+$QH:!sM93:O4O1QHJQ74f4f5fN!~Q%C!~Q=!~K%!~E/!'4lk!#AJ%!#Hn%iO2SHKfgff!#H_8!#G`'6O2QH!,{Q/!&|L646O4!#B=-O!'4]n!#Ew'nfhfg!#J_<n!ttD7!tt%>!ty$fh!$59&!trgB!tw$QGtfifh!tr:qQGt!#R'Q>fi!s^2!#LP99O2SH!-#;$SHM!#HK+!vZ%fk!#LP8!9T%%H!,x='!#LP4HL!#OB+6!/se+4SHO!#R46j!#I7'?!#I70j!#I7'?!#R4<!wOfC!wT$Q6Nfjfi!{CB:O2!{v&mO!'42C4:!yT%!vp,!yT&!t+;;!t++n!t+F;!t+%!y^%!0c0$!zXiFp+04E!#To<<O2SHPQ>_O5SHQfmfl!vT9HPQH!$lbQ4Bfm!s^2!z}:=O2SH!$lb$SHS!z},Ep+04Dfo!z}8H!$le$SHT!z}>R!z}-n!#Z0@n!zz+!&QD1n!zz+C!zz=!vM3R!t>$!xdB!'Aq$!u]-QD<p+04Ip+04Hp+04?fr!#Qw-!x<%fpfop+046!'3K~!'3Kfi332ErpB0133f0!#v>$GjO1fWQ3]fbO!0zg=cO!0ks<!71k%!0Z$2!s='s!s=9tQ!0Z$5!75A&!s9$!#x,%!74=$!0YZEcO!0YZ-5f!0kB?!$1<353Q!6Le4!#td,<!#tP:5!$3M+!#rI+5w!#q#a>!0-S+!$0_MdO4O2SHU!#u9&n!#u9$HV!#Bo-W!#u9%<!#u9$HX!#o_5HW!#u9;d!#oV2<!#u91mQHVO!#u9<20!u&4SHY!#uM'HY!#uMEd!#uM'!747/!#uC~!#uC%5l!#u>;HVQ5mO2SHZ!#u>6HUQHZQ2iQHUQ1xQ5mO3O3!vk%fd!#u>1H[O4SH!$r<XQH[!#u>,!sk1SH]Q!x]9]!#u>7!6LM+2QH[!xf8!#u>L!#u0s!#Dh$!#le5f2O5SH!-&S=GlQH!-&SQ4:f1!s^2!#<+95O2SH!-&S1!#HZ&!#iR9!6ObBH!-&SB4;!#iH:;O!$0aN!#8K8e!#8K=f!#8K8f!#8K8f!#8K>f!#8K868!#8KFfO!0zP58Q42O!0|rRg!uH9g!uH9g!uH?g!uH:9!uHGg!uH06:!8gpN!7d^,g!$Dx9!#:t$@!#:t;|!#:t56I!#6Xd6>!#5,W!#P/$SH`!#:y%6A!#:y%a!#55-b!#:y%@!#:y%c!#5B6b!#:y;h!#592@!#:y06@QHa!#:yMhO4SHd!#:y+d!#:yEh!#:y'!7%h/!#:y~!#:y%6?!#:y<aQ6@O2SHe!#:y7`QHeQ2iQH`Q1xQ6@O3O3!vk%fh!#:y2fO4SHg!#:yYf!#:y-!sk0SHhQ!x]9h!#:y66@!#:y-f!xf8!#:y~!#:yA!#Wg%!#{#4!#:y$i!#:y=qQHi!#:yQ>f1!s^2!#:y&!#Wc5!#:a2!#WU@!#:VB?!#:V:?!#:VO!#7j2iO4Q>T!#7m6k!#7m8k!#7m>k!#7m9Y!#7mFk!#7m0Z!8f{C!1Fe'!#7H$D!#7H1HO!#75+i!#75e!%8RYl!#75$j!#75&!$AC%Hk!}I/l!#75%D!#75%m!}V7l!#75;l!}M3D!#751^QHk!#75MlO4SH!2H=+Hn!#75El!#75+j!#75~!#755]!#75<kQ6^O2SHo!#757jQHoQ2iQHjQ1xQ6^O3O3!vk%fl!#752pO4SHq!#75Yp!#75-!sk0SHrQ!x]9r!#757^!#75-p!xf8!#75~!#75A!#`D9H!%Mr$H!+j:=HPQH!+j:Q4Bf1!s^2!#75'!#_s4!#753!#_e?!#75B!'1o:4C!#75O>[Q>]!'1[&!4W`&!$e,2oO4SHt!#54%!4]I9Q10QC|!t$$:!sv'x!s+$<!t&,DK!sf>xO!'2Z%Q1e!se%O2QHtfDf=!wW$!1jg2!td$ug03A3!s?2f1O5!$SC'Hu!t%$g03BJ!sN1pf0O5!sL';Q74O3!#7p%!&zo%1!+if,!s?%!#ti$!+hL0!s@%L!s@-!#8n&!0z\&!$SJ77B!#I,57K!#4Ud7I!#8vXu!#8v$v!#8v%?7!#8v%w!#32-x!#8v%!&o]%Hy!#3?6x!#8v;u!#362!&o]17JQHw!#8vMuO4SHz!#8v+z!#8vEu!$SO4u!$SO~!$SO9!wm%!#9,:wQ7JO2SH{!#9,7vQH{Q2iQHvQ1xQ7JO3O3!vz%fu!#9,2|O4SH}!#9,Y|!#9,-!sk0SH~Q!xl9~!#9,67!#dS-H|!xu8!#9,~!#9,AOp+04!&oc<4EO2SI0f2O5SI1!#9:<I0QI1!#9:QKf1!s^2!#]D9FO2SI2!#rJ$I!#]G,N!v_$!#]G9I0!#rJ$I4!#9c<I2!#9cB!&oi:4!&oiMi342EcpB1134!+i{'!#6:$!$u3$SI5!+h[1?2!xT,!7:V,sO3O2SI6!#Xy0!y$r!vt%!y$=DO2SI!:wd$I8!y$>7QI8!y$RJf1!s^2!y$1I!%;y14M!wQ$!xp;7!#c9AI!%;yB4K!xm;!:$jK!wb&I6!t0'7f2!17a,1f!&9q&!~&}I0Q?bO5SI9!$XF<I0QI9!}vT3!s^2!wt'!}[6!$X-2!}MA!$U42yO!+grJ!}h34!}hC!$X&,w!$X&'!'4l$!$X&%x!whmSp+04!&l'<4IO2SI:Q@:O5SI;!$We<I:QI!'#R,SI<!wxHOf1!sa2!#6p9JO2SI=!#6p%>!x;,Rp+04!&l23SI?!}%'!'#[$SI@!xL>=!xL3}!xL1SI!9EH$SIB!}M:!&lY:!s?%O2SICO!$X,F!x_'Ffx!#6?m!xS&I;fz!#5s&!wfLz!wf:!wK6|!|`3!w:$!vR2{!vR;{!vR3O!$X,>!tA%p+04Hf!8$B'p!#3y'fyfxp+03lftfpfNfM!$X,LIO4SID!$JE1!s7$1!$JE$R!s7'SIEQID!$JE,I!#\e&!sO$I!6OL%2!$X,>J!$X,;QH5Q!$NV@OO4SIFO!$NV7LO4SIG!$NV6LO4QIF!+][71CO4f5f_p!4Lt%2S!$C-N!$NMOIO4O1SIH!w-3HO!$NM0IHO2SI!13_-3tQIH!w-0IQIH!$NMEJ!$NM=QHEQ!$Fo@O!u#%!$Fo%IG!$Fo9LO4O1QIJQ2GQ@`!+T^$f`!vo+U!$Fw~!$Fw<!|<%Q<Afyfx!$>PAHO2Q<A!#<h-!$7]7H!$7]$!|}'!$Fmp!#4_%@9fzfy!#9g;@9!ttDI!tt%P!ty$!0tf+!trgT!tw$QIAf{fz!tr:=QIA!#@RQPf{!s^2!#;X9KO2SIK!#EU1!vW%f}!#EU8!2X:BIK!#;O+<F!#@n@|!#7n'Q!#7n0|!#7n'QO!$Fd~U!wK$Q<Ff|f{!{:BLO2Q<H!yDDL!yD%!vc,O!$F]@MO2SILQ@Y!t$DM!t$%!yJ%!0ZZ&!u|gXp+04W!#CF<NO2SIM!#@n1p+01B!#@q2Np!4v=$!{1:MQIN!{1RT!sx$!sa2!{4:OO2SIO!{42Wp+04V!t|%!{78M!{7CO!{7-O!{7@p+01A!{:+U!{:0!sB+]!sB+O!$G#FIO!tD$!y2BP!y2%!uc0!$G&%!tZ$Zp!#@y%1E!#@w-X!s['!6&5$Bp+04H!+SX~!+SXj!&t1%dQI5!+Cz$1!$^,$!wR%dQ2!+@h$!5}U&tf1f!w3+SIPQ3tf0f1!#>=%!sU$!6%e,IQ!sO%QIQQ3tf2!+kf+g03C!+9A$!5|=9!tr$!5|8%!tb&IP!z-$!5|5%f0p!#W/$!5oG%tQ1x!s8$O2fJfDf|O2Q?Ef=f!yB$!,ww,?L!1Ws'?M!s+$OQ?!9Qh,?PQ?_!s3'!s\,]!s\,^!v='!15X4xO4SI!7t\%IS!%B<+!1A&$3SITO1SIU!t<,!t/+I!/Qy-4OQIS!s?-!zs&3!#=m'!tK%!1'e/FO!1LH6!9R`%?\!#C6%!t_+!'8\&!s6&!1'b8yO4SIVO1SIWQ1vQ!s1%XO!0n_']!04N3I!1L%'!8#r4!v;$Y!#Di&!#E=+Y!/YZ$IY!0n=Cx!#8T&!uW+!1E^$3!s70!/${07]!/${-!1F'$3SIZ!wJ,I!1Km'!7w52IU!-QaC?hO!1nTJx!#9`$!-&H@!uZ%!x52!,p:1!vh%!7~w4I!7~w-I!6i`,!,_B1fyO!,n$C!sJ$!,_65!1IA$3!#6g&!s$7!#rG,!1J\'`QI!4IT%!#mScIVO!#q~WyO4O2SI\!#q~%9]!#q~$I!&7@,SI^!#q~%!'O,%I_!#l85I^!#q~;y!#l/2!'O,1IXQI]O!#q~<7!$'b+7!$'bFy!#qj4y!#qj~!#qj6IW!#qe;I]QI!ve$`!#qe6I\QI`Q2iQI\!~f$XO3O3!va%fy!#qe1IaO4SIb!xhXQIa!#qe,!sk1SIcQ!xS9c!#qe6I!8vF+2QIa!x\8!#qe>!#kUs!#N[%!#BJ3!'b/$I!3``=I:QI!3``Q!#aX'!3``1I?Q!#`a@!#jg+!#_a6!%jd?!#4F3zO4SIe!1nO1I!8+P$Q!#=/;!1A,&Q?sO!#<k4!sT3{O4SI!27O1!t7&!'7K$!s4-!#=22?yQ@6!t0D|O4SI!1MA7I!1MA/I!1MAH?t!#><6@!uj&@5!#><2{!#><69oO1SIhQ9p!#=x+!8|%49!4,Q$0Q9!5jz3!uL%i!#=x4i!#=x%i!#=xC|!#=x,9d!#=\,t!#=m2t!#=m$9e!x>,!ti%3wQ@2!0{w2c!-hBRf~O4!#=pK|!#=pG|!#=pE!v`$j!#=p4j!#=p,9!/TO,!#=p2}!#=p59m!#=_6@8!#=_A!#=]+!1@z'9q!#9>d9o!#=UX}!#=U$k!#=U&^!#=U%l!#7s-m!#=U%!'S4%In!#8$6m!#=U;}!#7w2!'S419pQIl!#=U>!3O`+7~!#=UE}!#=U4}!#=U~!#=U7h!#=U<l!~j$SI!$BC7IkQIoQ2iQIkQ1xQ9pO3O3!va%f}!#=U2pO4SI!$BCYI!$BC-!sk1SIrQ!xS9!$BC79p!#=U-p!x\8!#=U~!#=U3!#Vf$!#;x4!8TQ$I!$B5=ILQI!$B5RSf1!s^2!$%w1M!#[:1V!v4$!$%w:!8TPBIM!$%wB!'R[:4!'R[P!#<T;~O4SIt!#<T7t!#<T/t!#<TG@!9PT-@KQ@V!sS?!#T?7@!:&/$Q@U!#=%1@!1;37:NO1SIuQ:!2D2;!#]:%SIv!#=@3!t#&!1{t%Iw!s7,!0-l5AO4SIx!#=Q4x!#=Q%x!0/#FA!#TN3!14N$3!s70!0B&19!0B&/!/:A%I!2Hb,!u0%3wQ@R!/>+4Iw!/#6XCO4SIz!#=xJ!uS&Q1!-h?FAO!-kEG!w8${!#>%4{!#>%,Iy!z%$_!sB&9|!#=`7X!#=`?!#=^,!19;'`!6O/%!#T=e:!&zPX!zv&O2SI|!#=i%Iv!#=i%}!#8/-~!#=i%!'UI%J0!#8<6~!#=i:!t5%!#861!'UL1:OQI}!#=l=8B!'iz+B!#=lD!tA$!#=o3!tW%!#=r~!#=r6u!#=r<}Q:OO2SJ1!#=r7|QJ1Q2iQI!~d$:OO3O3!vj+!s/$!#=x1J2O4SJ3!#=xXJ2!#=x,!sk1SJ4Q!xb8J4!#=x6:!#lQ+2QJ2!xh8!#=x~!#=x3!#mL$!#rr<QO2SJ!9tE$J!9tE=J5QJ6!#>,QWf1!s^2!#rN9RO2SJ!+I}1!#oP$!'UY:J5!#>:AJ!+I}B4!'UY:4XO!$}FT!#<h/Iz!#<h7!#Th%@g!#6Y$@jQ@qO!#TV2@!,dq$Q@p!#=62i!#=66@xO1SJ8Q@y!#=6':=!#<w3:!,'B$0Q:7!#<i6EO4SJ9!#<i3J9!#<i$J9!#<iFE!#<i4K!#<i2K!#<i2K!#<i/K!#<i$J!9vz,!u0%3wQ@m!0Wm29!#<dVG!#S[L!uK&Q!#<aGE!#<aH!w0$!90N4J!90N-J!/R{@FO!-Y[GF!#j\8!11~$!#=A9!#=?,!&X8,!1#$$!#=?e@x!#=?[FO4O2SJ<!#=?%:=!#=?$J=!#7N->!#=?%!'TR%J?!#7[6>!#=?>F!#7U2!'TU1@yQJ=!#=?>S!#=?+S!#=?HF!#=?7F!#=?~!#=?6J8!#=?;J=Q@yO2SJ@!#=?6J<QJ@Q2iQJ<Q1xQ@y!#=?&F!#=?&F!#=?2AO4SJB!#=?YA!#=?-!sk0SJCQ!xb9C!#=?6@y!#=?-A!xh8!#=?~!#=?3_p+04!'TX<4UO2SJ!68p$JE!#=?=DQJE!#=?Q[f1!s^2!#=?9VO2SJF!#=?1^!vN$!#=?:!68yBJF!#=?B!'TX:4\!#TSY!#6S4GO4SJ!'Og-QJ!'Dt+!&X>1Q<q!#<x6!$CE41IO4SJHO1Q1vQJHO1SJI!#=<+C!#=<0A1QA!#k|'!t9+JI!t9JJO4SJJO1SJK!t<$!s1$!9~L+:F!#>R4!$P6$0Q:C!#>R6!u2$M!#>R4!0\>%J!0\>GI!#>R4\!#>R2\!#>R2\!#>R/!8>n$SJ!0\>,!u0%3wQA4!#>R2E!#>RVK!#>RPI!#>RJI!#>RH!w0$O!#>R4O!#>R-!0[F@J!#>RHJ!#>R8A!#kO<!#>P+!1/b+`QJL!#>PiJJ!#>P[J!#>P$P!#>P&F!#>P%Q!#8_-R!#>P%!'Um%JS!#8l6R!#>P>J!#8f2!'Up1JLQJQ!#>P>f!#>P+f!#>PHJ!#>P7J!#>P~!#>P7K!#>P<QQJLO2SJT!#>P7PQJTQ2iQJPQ1xQJL!#>P&J!#>P&!9D51SJUO4SJ!$/|XQJU!#>P-!sk0SJWQ!xb9W!#>P6JL!#>P-U!xh8!#>P~!#>P3cp+04!'Us<4YO2SJ!3QK$J!3QK=JXQJ!3QKQ4_f1!s^2!#>P9ZO2SJ!3QK14b!vN$!#>P:!3QKBJ!3QKB4!'Us:4`!#>PO!#<U'=2!#<U6=8O1Q=9!#<3+I!#<34!2$$&:IQ=!12I'AAQAEO!#U02!0|S$3SJ[!s7,!#<g5MO4SJ\!#<g4\!#<g%\!#<gFM!#<g3!0~v$3!s70!0Xo1=!0Xo/=!#<g%]!#8X&GQ!u0%3wQAC!#i~4J[!#i~XO!#<lPM!#<lJM!#<lH!w5$^!#<l4^!#<l-]Q!#<l>N!#<lHN!#<l9G!#<l9!#<j,!1+:'!7;l:NO4SJ_O1SJ`!#=1j_!#=1[N!#=1$a!#=1%!#s65NO4!#=E%b!#7T-c!#=E%!'Vn%Jd!#7a6c!#=E>N!#7[2!'Vq1J`QJb!#=E=9!/~O+9A!#=EHN!#=E7N!%3?~!%3?9!wy%!#=J:bQJ`O2SJ!%UU7JaQJeQ2iQJaQ1xQJ`!#=J&N!#=J&N!#=J2fO4SJ!%U[YJ!%U[-!sk1SJhQ!xg9!%U[7J`!#=J-f!xm8!#=J~!#=J3gp+04!'Vy<4]O2SJi!#=J$j!#=J=iQJj!#=JQcf1!s^2!#=J9^O2SJk!#=J1f!vN$!#=J:i!#=JBk!#=JB!'Vy:4d!#TtR!1+Y$10QAOQ=!2CT4=G!#;p$=G!#;p,ASQA!6|}+!sQ'!#<m5QO4SJ!1[w%Jl!#<ZFQ!#<Z4E!#<Z2E!#<Z2E!#<Z/!-,[$SJm!#8H&!#9d&!0zZ$3SJ!2bX&AV!#<h5n!#<hE;n!#<TNQ!#<TJQ!#<TH!vt$o!#<T4!-UF-JmQ!#<T>R!#<THR!#<T9Z!#<T7!#<R,Y!#<RBRO4SJpO1SJq!#<Rjp!#<R[R!#<R$r!#<R<R!#<R'!'QT,SJt!#<R%!'W^%Ju!#6i6t!#<R>R!#6c2!'Wa1JqQJs!#<R>!-4^+9I!#<RHR!#<R7R!#<R~!#<R:p!#<R>sQJqO2SJv!#<R7rQJvQ2iQJrQ1xQJq!#<R&R!#<R&R!#<R2wO4SJ!#pDXQJw!#<R-!sk0SJyQ!xg9y!#<R7q!#<R-w!xm8!#<R~!#<R3kp+04!'Wi<4aO2SJ!:3]$J!:3]=JzQJ{!#<RQgf1!s^2!#<R9bO2SJ|!#<R1j!vN$!#<R:!:3iBJ|!#<RB!'Wi:4h!#<RO!#;f'!7>b$|Q;b!#;OFT!#;O&AeQAi!sUDU!#;~4M!#;~2M!#;~2M!#;~/M!#;~%}!#;~3!2pm%J~!#;R%Ag!#;~5~!#QhXW!#QhPU!#<:JU!#<:HUO4SK!1w:4K!1w:-J!1w:@V!#<:HV!#<:9k!#<:5!#<8,j!#<8BVO4SK1O1SK2!#<8iK1!#<8[VO4O2SK3!#<8<V!#<8&K!&W{-K5!#<8%!'XN%K6!#6O5K5!#<8>V!#6I2!'XQ1K2QK4!#<8=!0u?$2!s1'!#<8FV!#<87V!#<8~!#<89!wy%!#<89K4QK2O2SK7!#<86K3QK7Q2iQK3Q1xQK2!#<8&V!#<8&V!#<81K8O4SK!'^LXQK8!#<8,!sk1SK:Q!xg9:!#<86K!9PR-K8!xm8!#<8~!#<83op+04!'XY<4eO2SK;f2O5SK<!#<8<K;QK<!#<8Qkf1!s^2!#<89fO2SK=!#<81n!vN$!#<89K;!#<8AK=!#<8B!'XY:4!'XYP!#;C;W!#;C3Ay!#;C1Ay!1$D2y!#;C$A!;IT,AvQA{!s3'!sP,}!sr3}!sr3}!1%8/!8~R$SK>!#<72!0tY$3SK?Q!#<7%w!#<74K?!#<78B6!#;lLY!#;lJY!#;lHYO4SK!1r84K!1r8-K>!#;l?Z!#;lHZ!#;l9~!#;l3!#;j,|!#;jBZO4SKAO1SKB!#;jjA!#;j[Z!#;j$C!#;j%B5!#;V%D!#5`-E!#;V$5!'ZC%KF!#5m6E!#;V>Z!#5g15!'ZF1KBQKDO!%rcK!ve+!,P%+KG!#;mHZ!#;m7Z!#;m~!#;m:!,=i>KDQKBO2SKH!#;m7CQKHQ2iQKCQ1xQKB!#;m&Z!#;m&Z!#;m2IO4SK!$&sXQKI!#;m-!sk0SKKQ!x~9K!#;m7!,=o-KI!y+8!#;m~!#;m253p+05!'Ze<4iO2SK!$ii$K!:?<=KLQKM!#;mQof1!s^2!#;m9jO2SKN!#;m05!vN%!#;m:!$ivBKN!#;mA5!'Ze:50O!$<IWB!$eD2B!$eD2B!$eD%B!$OK,B;!#9g&7!#:;1B=QB?!#:p1!86F%KO!s['<!#:p5O!#P%X_!#P%P]!#;;J]!#;;H]O4SKP!#;;4P!#;;,!u|&!-pI$!#;F?^!#;F5>7!#;26!0u,$3!#;06!0vP+!#;0:^O4SKQO1SKR!#;0jQ!#;0[^!#;0$S!#;0&H!#;0%T!#4{-U!#;0%5!#;0%V!#506U!#;0>^!#5&25!#;01RQKT!#;0P!ve$W!#;0+W!#;0H^!#;07^!#;0~!#;0:Q!#;0>TQKRO2SKX!#;07SQKXQ2iQK!tJ$KR!#;0&^!#;0&^!#;02YO4SKZ!#;0YY!#;0-!sk0SK[Q!x~9[!#;07R!#;0-Y!y+8!#;0~!#;037p+056!#;0<mO2SK\!#;0$]!#;0=\QK]!#;0P53f1!s^2!#;09nO2SK^!#;016!vN$!#;0:\!#;0B^!#;0B4!#;0:4O!$flT!#\S5!0tX&!#:3&I!17~M!0qo'!#:RWb!#:R=BKQBM!#<-&!tQ+BQ!t=^c!#;iPa!#;iJa!#;iHaO4SK_!#;i4_!#;i4O!#;iDb!#P1Hb!#P18BP!#;}/!#;{,N!#;{BbO4SK`O1SKa!#;{j`!#;{[!;9L$Kb!#dq<b!#dq'c!#6&-d!#<7%9!#<7%e!#676d!#<7>!'p;259!#<71aQKc!#<7P!vy$!$N5+K!$N5Ib!#<77!'pX~!'pX:!x8%!#<7:cQKaO2SKg!#<77bQKgQ2iQKbQ1xQKa!#<7&b!#<7&!'p^2KhO4SKi!#<7Yh!#<7-!sk0SKjQ!x~9j!#<77!&lr,QKh!y+8!#<7~!#<73;p+05:!#<7;5!uY$k!#<7$l!#<7=kQKl!#<7Q7f1!s^2!#<7852O2SKm!#<71:!vN$!#<7:k!#<7Bm!#<7B8!#<7:8O!$N:W!#3t5c!#;V_e!#:?P!:CF%BWQBY!#;p&!sM6e!#:fJe!#:fHeO4SK!3,I4Kn!#:f4[!#:fDf!#:fHf!#:f9\!#:f,!#:d,Z!#:dBfO4SKoO1SKp!#:dj!%MsCB!$Jv=f!#:E'!$-q,SKr!#:E%=!#:E%s!#4E6r!#:E>!$E/25=!#:E1pQKq!#:EP!vZ$!3k2+Kt!#:EHf!#:E7f!#:E~!#:E:o!#:E>qQKpO2SKu!#:E6BaQKuQ2iQBaQ1xQKp!#:E&f!#:E&f!#:E2vO4SKw!#:EYv!#:E-!sk0SKxQ!x~9x!#:E7!%N>-Kv!y+8!#:E~!#:E3?p+05>!#:E<5O2SKy!#:E$z!#:E=yQKz!#:EQ;f1!s^2!#:E96O2SK{!#:E1>!vN$!#:E:y!#:EB{!#:EB<!#:E:<!#c`P!#8X4g!#8XJh!#8X+BdQBe!#9T'!s`Di!#9:HiO4SK|!#9:4|!#9:4g!#9:Dj!#9:Hj!#9:9!23U&!#98/f!#98/>QO1SK}!#8yf>R!~gV!u5&O2SK~!#9;<j!#9;&L!0#O-L1!#9;%A!#9;$L2!#3;5L1!#9;>j!#352A!#9;1}QL0!#9;PjO4SL3!#9;'L3!#9;Hj!#9;7j!#9;~!#9;9>!#ak>L0QK}O2SL4!#LZ7~QL4Q2iQK~Q1xQK}!#9;&j!#9;&!:sC1SL5O4SL6!#9;XL5!#9;,!sk1SL7Q!x~97!#9;7!%P,,QL5!y+8!#9;~!#9;3Cp+05!0Li<59O2SL!/F~$L!8E2=L8QL!&^cQ5?f1!s^2!#9;9:O2SL!/im15B!vN$!#9;9L!/F~BL:!#9;B!0Lv:5@!#9;P!#8?Ck!#8?HlO4SL!%D,4L!%D,-BnQBoO2O2g03D:p+05D!+=9$!$HY&!#4u$!'1F%L<!$IX$L<Q4nO2O2fo!'6-2p!0h|%1G!sj,!#J,8oO4SL=O1SL>!s|&>Q:g!#;=&!tO,fQ!sL%?!+{H$L?!%aP<!sy$@O2SLA!sn1!8S],!ss%B!ss&B!8SF&!8bQ%a!sz9CO1!sH'@!sH7O1!u&0L@!uH&@!uH4!8e98!t3$D!tb&DQ!8d\'Q!8dW8!t@+;dQBv!tK2!8d=5!t,$E!tb&E!8d=0Bu!sq+!8c|5!t8/!8cw5!sE0j!sEAk!vWF!5~m5!u2$F!u2&F!8cmFoO4Q1!',[&L!0gP%1!8cjB!#;v5!tn5!8c~B!t{$GO3SLH!u$&H!8c~5Q!8cy/!sV%I!xk&IQ!zz0!sY,t!sY4J!t1&J!8cR3LC!8c;L!62w%!|b%Bz!#4U-Q!#lu-L!$;R%!%%+&!8`|-!8bi4!s|$2O2Q!8bi@!0rY$bO2SL!'zD'!8bi4B!3O?1!8bd5!xb$!tf4!#6:4!tf%SLL!ti/LKQ!8bd;!tJ3!#7D$!8bI2!6~46!:}2$LM!yx%!8bD'LM!8bD,BwO!8b,I!s$,!'Tl51!0d>+0!#86%!1,o%!5Ra;!#ZC920O4SLNO1SL!%jPjL!%jPCL!+r-&Bz!#Gr%!>]N-L!/0>%5!/N|%LR!#Ar6Q!#Gr=20!#Al2G!#Gr0LOQLPO!#Gr6By!#GC@20!#GC620!#GC~!#GC9!w-%!#GC:PQL!vx$S!#GC6LLQLSQ2iQLLQ1xQL!%iv&!vW%!s/$!#GC2TO4SLUO!#GCXT!#GC-!sk0SLVQ!xO9V!#GC6L!%iv-LT!xU8!#GC~!#GC3Ip+05!4d{<5?O2SLW!#GC$X!#GC=WQLX!#GCQEf1!s^2!#GC9@O2SLY!#GC1H!vN$!#GC:W!#GCBY!#GCB!4d{:5!4d{P!#E&@21O4O1SLZ!#;`%Z!#E#9!s`62O4SL[O1SL\!#<x%\!#;Z%C>O2SL]O!#E#;!s\$^!s\&^!#E#B!t8%_O!#E#<22!#?^3C!#GI%C>!#E#H!t3%`!tb&`!#E#B!t@,!9&U7!t_6!#E;4!tA%!4$r%La!9&RB!tA0!#EO4!sE1i!sEAj!sEAk!uFF!#EO4!uF%!$o9%Lb!#EOE22!#EO/b!#EOIC<O!#E;O!tg%cO3SLd!tl&d!#E;D!sV$e!y#&eQ!{60!#E;9!sY$f!t1&f!#E;4_!#E;M3O4SLgO3SLh!#EA&~O2SLi!#ED9C>!#EDO3!#EDH!tT$j!#EG%k!#EG=~!#EGB!xZ%!#EGF!ti4Lk!#ED=~!#EDY!{9$3SLl!#ED2l!#ED,C=!#EDV!#69C!vt$mO1SLn!yv&nQLiO!#6-;!sQ$o!sQ&o!#6-0Lj!#5o>3!}n4B~!z^%B~!#5oI!t{$p!tK&p!#5oC3!#5o@3!#5oF!tA$q!|V&q!#5oC3!#5o@3!#5o@3!#5o@3!#5o@3!#5oF!uF$!;Lb%Lr!#5oF3!#5o/r!#5oIB|!#5o>!#3T$!9-f%Ls!#5XD!sV$!,XU%Lt!z`1!sY+Lh!sw&h!#5F4j!#5FM4!#S[,D>O!#S[1D=!#5,H4!#5,H4!#SK'u!#5&<D>!#5&C3!#5&J!tf$SLv!#5,/u!#5,<!tJ3!#5,L3!#5,$w!#5,2w!#SK-}!#5,R!#SI+CA!#RoB4O4SLxO1SL!&$$jL!%6bCL!'^<&D>!#Ro%z!#M9-{!#Ro%!54~%L|!#MF6{!#Ro>4!#M@2K!#Ro1yQLzO!#sc<!0Mw$2!s1'!#sLE24!#S/74!#S/~!#S/:!wF$!#S/:zQLyO2SL}!#S/7vQL}Q2iQLvQ1xQL!&#f&!vo%!s/$!#S/2~O4SM0O!#S/X~!#S/,!sk1SM1Q!xg8M1!#S/7!&#f-L~!xm8!#S/~!#S/3Mp+05!0^X<5CO2SM!2gb$M!2gb=M2QM!2gbQ5If1!s^2!#S/9DO2SM!0fq15L!vN$!#S/9M!2gbBM!2gbB5!4ph:5J!#S/X!#C:85O4O1SM5!#;U$M5!#pb;!sP$!#63%!#CS5!t%66!t%%!9E8%M6!#RoC6O4SM7!#?}'Dh!#>51D!4p?%DB!#CjI!sw$8!tN&8!#CjC6!#Cj@6!#CjF!tA$!&?h%M9!#CjC6!#Cj@6!#Cj@6!#Cj@6!#Cj@6!#CjF!uF$:!uF&:!#CjF6!#Cj-M:!#q+[!tn6!#RoB!t{$;O3SM!#z>%M<!#D=C!sV%=!y;&=!#C1&B!{R0!sa,t!sa4!#Z0%M>!#DW3M7!#DWM7O4SM?O3SM@!}:=!sK$AO2SMB!#Dw1C!#DwH7!#DwH!t6$C!#Dz$MD!#Dz<MA!#DzC6!#DzJ!ti4MD!#Dw<!tG3!#DwL6O4O3SME!#Dw1ME!9Tb?!zK%O2!s$OQ!#5~I!+}+$MF!zA&F!#5~0M!$#Y>!sb%!z`0M!5gJ%MA!#5{I!xZ$G!tK&G!#5{C7!#5{@7!#5{F!tA$!#{_%MH!#5{C7!#5{@7!#5{@7!#5{@7!#5{@7!#5{F!uF$I!uF&I!#5{F7!#5{/I!#5{IDD!#5g>!#3D$!#~K%MJ!#5PD!sV$K!xh&KQMBO!#5H5M!$-A%M@!#564!$#DN8!#Rg,!#5058O4SMLO!$#[:MA!#a=O8!#5=H8!#S6&MM!#5:=L!#5:C7!#5:J!tf$SMN!#5=/M!#5==L!#5=Z7!#5=$O!#5=2O!#5=@7!#5=R!$#k@8O!$#k-!0er,!$#kI!y+$PO1SMQ!#SziMPO!#N@AMN!#Sz%M!-kz%M!$Ik,SMS!#Sz%!5A^%MT!#N96S!#Sz>!%N?25O!#Sz0MQQMRO!#Sz=!3n,+DE!#SzH8!#Sz78!#Sz~!#Sz9!wF%!#Sz9MRQMQO2SMU!#Sz6MNQMUQ2iQMNQ1xQMQ!#Sz&8!#Sz&8!#Sz1MVO4SMWO!#SzWMV!#Sz-!sk0SMXQ!xg9X!#Sz6M!&Cd,QMV!xm8!#Sz~!#Sz3Qp+05!5#?<5GO2SMY!#Sz$!0hH=MYQM!0hHQ5Mf1!s^2!#Sz9HO2SM!0hH15P!vN$!#Sz:Y!#SzB!0hHB5!5#?:5N!#SzU!#C|@9!#C|$!$#K%M\!#R|C:O4SM]O!#D;=:!#@:3D!5;l%DO!#D;I!t3$!$$Q%M^!#D;C:!#D;@:!#D;F!tA$_!#?K%_!#D;C:!#D;@:!#D;@:!#D;@:!#D;@:!#D;F!uF$!>+P%M`!#D;F:!#D;/`!#D;JMO!#D;=!#B`5!tg$aO3SM!$$[%Mb!#DRD!sV$c!y#&c!#R|&O!#>;&!#DZ0!#R|0!sa$!$$$%Md!#Dl4]!#DlM;O4SMeO3SMf!tR'LO2SMg!#Re1e!#DNH;!#DNH!tD$h!#DQ%i!#DQ<D!#DQD:!#DQJ!ti4Mi!#p^=!#DN[:!#DN$j!#DN2j!#DN,DH!#D:R!zW$Mh!#4S>;!#4S4L!#4S%L!#4SI!w]$k!zR&k!#4SC;!#4S@;!#4SF!tA$!&6^%Ml!#4SC;!#4S@;!#4S@;!#4S@;!#4S@;!#4SF!uF$!6a6%Mm!#4SF;!#4S/m!#4SJI!#4S>!~0%n!tU&n!#4<D!sV$!$+`%MoQM!yE/!sY+M!$3q%M!$3q4!~'%!#3zI<!#Qh@<O4SMpO!#}h2o!#40H<!#40H<!#QX'q!#QX=p!#4,C;!#4,J!tf$SMr!#40/q!#QX=p!#40Z;!#40$s!#402s!#40-n!#40N!#QB@<!#QB0;!#QBR!x^$tO1SMu!#QBjtO!#QBB!&;p&M!-Wr%M!-l<-M!-l<%5!5MU%Mx!#KY6w!#QB><!#KS2S!#QB1uQM!-l?8DS!#Q&A<!#Q&7<!#Q&~!#Q&:!w-$!#Q&:vQMuO2SM!-lE7MrQMyQ2iQMrQ1xQMu!#Q&&<!#Q&&<!#Q&2zO4SM!-lKYM!-lK-!sk1SM|Q!xO9!-lK7Mu!#Q&-z!xU8!#Q&~!#Q&3Up+05!550<5KO2SM!-l/$M!-l/=M}QM!-l/Q5Qf1!s^2!#Q&9LO2SN!+W415T!vN$!#Q&:!-l/BN!+W4B5!550:5!550P!#PC8=!#A2-!#Bk4>!#Bk4!$<~%Dr!#BkI>O4SN1!#=%$N1!#BkC>!#Bk@>!#BkF!tA$2!tv%N2!#BkC>!#Bk@>!#Bk@>!#Bk@>!#Bk@>!#BkF!uF$3!uF&3!#BkF>!#Bk-N3!#BkJWO!#Bk=!#A85!tg$4O3SN!=KM%N5!#C&C!sV%!$'{%N6!#Nl&!=`:,1!#P@:!sa%7!t9&7!:RxE!v#%!#CXK?O4SN8O3SN9!tf'zO2SN:!#CJ1s!#CJH?!#CJH!tD$;!#CM$N<!#PT=!$n\C!ue%!#CMF!ti4N<!#PT=!$nYZ!{E$3SN=!#CJ1N=!#m|@!{|$O2!s$KQ!#4n;?!#4n4z!#4n%z!#4nI!wd$>!zm&>!#4nC?!#4n@?!#4nF!tA$?!{M&?!#4nC?!#4n@?!#4n@?!#4n@?!#4n@?!#4nF!uF$!#xu%N@!#4nF?!#4n/@!$2B\!tn5!#5&/!~K%!$%H%NA!#4kD!sV$!%'Z%NBQN:O!#4c5N!$7F%N9!#4Q3!~F%!#4=I@!#Po@@O4SNCO!#Po2{!#4KH@!#4KH@!#Po&N!$1]=NC!#4HC?!#4HJ!tf$SNE!#4K/!$1`=!tJ3!#4KL?!#4K$F!#4K2F!#4K@?!#4KN!#Q%@@!#Q%0?!#Q%R!xp$GO1SNH!#Q%iNGO!#K_ANE!#Q%%NC!#Q%$N!/hA-N!/hA%5!5[E%N!/c#6NJ!#Q%>!-|U25W!#Q%0NHQN!/hD8!%D~:!vF%!7v9+NL!#{\H@!#QX7@!#QX~!#QX9!w]%!#QX9NIQNHO2SNM!#QX6NEQNMQ2iQNEQ1xQNH!#QX&@!#QX&@!#QX1NNO4SNOO!#QXWNN!#QX,!sk1SNPQ!x~9P!#QX6N!+\:+2QNN!y+8!#QX~!#QX3Yp+05!5Df<5!{s$Qf2O5SNR!#QX<NQQNR!#QXQUf1!s^2!#QX9PO2SNS!#QX1X!vN$!#QX9NQ!#QXBS!#QXB!5Df:5V!#QXS!#CI4A!#=X3E!$G8%E!$zBJBO4SNT!#=K%T!#CICB!#CI@B!#CIF!tA$!6wb%NU!#CICB!#CI@B!#CI@B!#CI@B!#CI@B!#CIF!uF$!;HB%NV!#CIFB!#CI/V!#CI\B!#CI@!#An5!t{$WO3SNX!u$&X!#C`D!sV$Y!y;&Y!#BT%E!&V8-!#QM;!sa$!%+9%NZ!#QMFB!#QMOCO4SN[O3SN!%+Y&EAO2SN]!#D$0E?!#D$HC!#D$H!tD$^!#D'%_!#D'<E!$NbDB!#D'J!ti4N_!#D$<E!$Nb[!6A$$N`!#D$2`!#D$@B!#D$P!#4a-!#K%%E!$MKJ!wC$a!zL&a!#4aCC!#4a@C!#4aF!tA$!$+$%Nb!#4aCC!#4a@C!#4a@C!#4a@C!#4a@C!#4aF!uF$c!uF&c!#4aFC!#4a/c!#4a\C!#4a@!~&%!$-x%N!%/zD!sV%!%/z%NeQN!%/z7N!'Ly%N\!#Q+4^!#3tMD!#Q+@DO4SNfO!#Q+1EB!#4&HD!#4&HD!#Q+'g!#Q+=f!#4#CC!#4#J!tf$SNh!#4&/g!#Q+=f!#4&ZC!#4&$i!#4&2i!#4&@C!#4&L!#Q&@D!#Q&0C!#Q&R!xn$jO1SNk!#Q&jjO!#Q&B!0gd&Nf!#Q&%!+P+-N!+P+%5!5jM%N!+JW6Nm!#Q&>D!#J|2[!#Q&1kQN!+P/>!~b6!vF$o!#Q&+o!#Q&HD!#Q&7D!#Q&~!#Q&:!w]$!#Q&:lQNkO2SNp!#Q&7hQNpQ2iQNhQ1xQNk!#Q&&D!#Q&&!@f#1SNqO4SNrO!#Q&Xq!#Q&-!sk0SNsQ!x~9s!#Q&7!,rC,QNq!y+8!#Q&~!#Q&3]p+05!5U?<5SO2SN!93W$N!93W=NtQN!93WQ5Yf1!s^2!#Q&9TO2SN!93W15\!vN$!#Q&:!93WBN!93WB5!5U?:5Z!$z\Y!#;04EO4SNw!#<C%w!#C?IFO4SNx!#=A%x!#C?CF!#C?@F!#C?F!tA$y!tv&y!#C?CF!#C?@F!#C?@F!#C?@F!#C?@F!#C?F!uF$!#q]%Nz!#C?FF!#C?/z!#C?\FO!#PzR!t{${O3SN!5tn%N|!#CVD!sV$}!y;&}!#O:&R!#=U&!#Pz>!sa$!%Dz%N~!#PzFF!#PzOG!#D+,EUO2SO0!#Cp1S!#CpHG!#CpHG!#Cp&!#7\+!#Pq5U!#CpCF!#CpJ!tf&S!ti/!tB$!#Pt:U!#CpZ!6N?$O3!#Cp1O3!#Cp@F!#CpLp+01I!%zw5!vt%!yZ-!#CQ8HO4SO4O1SO!$'E%O5!%\v9!sL%!$';%O6!#J<<!sy$7O2SO8!sn1!$]C,!ss%9!ss&9!$]/C!sz$:!#5}+@!sH7!}m2O!$+T%O7!#7^I!t3$;!tb&;!#7^CH!#7^@H!#7^F!tA$!%+w%O<!#7^CH!#7^@H!#7^@H!#7^@H!#7^@H!#7^F!uF$=!uF&=!#7^FH!#7^-O=!#7^\H!#7^S!t{$>O3SO!$&G%O?!#7^C!sV%@!y;&@Q!{J0!#7V8!sY%!#[D%OA!#7V3O:!#7BMI!#TH@IO4SOBO2SOCO!${+8O!<:w%ODO!${/II!#7l5Ec!#7X%E!#7X<OB!#7XCH!#7XJ!tR&SOF!#7X,E!#7X<!tJ3!#7XLH!#7X$G!#7X2G!#7X@HO!%12SO!,^W&OFQOCO3!%mHDJ!#65$!%-T%OH!%mHLKO4SOIO1SOJ!zy&J!#=w&fO2SOKO!#7P;!s\$L!s\&L!#7PC!t8$M!#7P>K!}_4E!$YD%Ef!#7PI!t3$N!tb&N!#7PCK!#7P@K!#7PF!tA$!$oQ%OO!#7PCK!#7P@K!#7P@K!#7P@K!#7P@K!#7PF!uF$P!uF&P!#7PFK!#7P/P!#7P\K!#7PS!t{$QO3SOR!u$&R!#7PD!sV$S!y;&SQ!{J0!#7P9!sY$T!t1&T!#7P4M!#7PMLO4SOUO3SOV!#7V<!sK$WO2SOX!#H11g!#7CHL!#7C6s!#7C%Y!#7C=W!#7CCK!#7CJ!tR4OY!#7@=W!#7@ZK!#7@$Z!#7@2Z!#7@@K!#7@X!#6Q0EvO1SO[!yc&[QOXO!#6/7Ew!sI%Ew!#6#0Es!}g+Et!{c2O!6t&%OW!#5TI!yK$!$}k%O\!#5TCL!#5T@L!#5TF!tA$]!tv&]!#5TCL!#5T@L!#5T@L!#5T@L!#5T@L!#5TF!uF$^!uF&^!#5TFL!#5T/^!#5T\L!#5T@!#39$!%$:%O_!#5=D!sV$!&%t%O`!zX1!yz,!$'>%OV!#5'3!#34$!#5'IM!#EU@MO4SOaO2SOb!#EU:!6&S%!#ERIM!#556x!#55%c!#55=a!#55CL!#55J!0l?$OdO2SOe!#5;,c!#5;=a!#5;GEuO3SOf!#5#2f!#5#@L!#5#T!wC'eQOb!#E?0!#D]8NO4SOgO1SO!1Gs%Oh!xc=!sS$!=?`-!#5h/!%3`8OO4SOjO1SO!$|R%Ok!#6/0F<!#4b+@!se7!|R2E!#_a%E|!#6CI!tP$l!tK&l!#6CCO!#6C@O!#6CF!tA$!${W%Om!#6CCO!#6C@O!#6C@O!#6C@O!#6C@O!#6CF!uF$!$|H%On!#6CFO!#6C/n!#6C\O!#6C@!#4h5!t{$oO3SO!?DJ%Op!#6ZD!sV$!<6_%O!<6_&E|!{R0!sa,t!sa4!$i_%Or!#6t3F<!#6tMPO4SOsO3SOt!}==!sK$uO2SOv!#Dy1}!#6jHP!#f+H!t6$w!#7%%x!#7%=u!#7%CO!#7%J!ti4Ox!#6{=u!#E8ZO!#E8$y!#772y!#77@OO!%_^eF!#\B%F@!#5_0Ow!}^+F=!{Z2O!<=8%Ou!#5KI!x&$z!{6&z!#5KCP!#5K@P!#5KF!tA$!8ax%O{!#5KCP!#5K@P!#5K@P!#5K@P!#5K@P!#5KF!uF$!#9c%O|!#5KFP!#5K/|!#5K\P!#5K@!#3$$!7za%O}!#54D!sV$~!x|&~QOvO!#5+5Ot!sw&t!#Rm4w!#4rMQ!#Dh@QO4SP0O2SP1!#Dh:u!#DhOQ!#4|HQ!#t&&P2!#4y<P0!#4yCP!#4yJ!tf&SP3!ti,P2!#4|<!tJ3!#4|9F>O3SP4!#4h1P4!#4h@P!#4hR!uZ&P3QP1!#Dw,!#Cs@RO4SP5O1SP!#sD%P!%|VDSO4SP!%|V+FS!{`2FD!zU%FD!#5QI!sw$!%|V%P!%|VDS!#5Q@S!#5QF!tA$!$l6%P!%|VDS!#5Q@S!#5Q@S!#5Q@S!#5Q@!<SKF!uF%!%|V%P!%|VGS!#5Q-P!%|V]!tI$;!#5T>!#3y5!s[$<O3SP!#t@%P=!#5kC!sV%!$wR%P>!#4_%FDO2SP!'p=+!sd/t!sd4!$tU%P!%nL4P!%|\NTO4SPAO3SPB!#66<!sK$CO2SPD!#660FE!#5~H!<ReH!t6%E!#6%%F!#6%=!$q}D!<RcJ!ti5PF!#5~=!$qz[!<R@$P!#rP2P!#rPAS!#6:T!{D$PE!#3_+@!uj8!{L1P!?Js%PC!#5@I!wq$H!{$&H!#5@CT!#5@@T!#5@F!tA$!%yS%PI!#5@CT!#5@@T!#5@@T!#5@@T!#5@@T!#5@F!uF$!%zD%PJ!#5@FT!#5@/J!#5@\!tI$K!#5@>!~r%!%W7%PL!#5%D!sV$M!y#&MQPDO!#4v5P!&9o%PB!#4d4E!#4dMU!#Cn@UO4SPNO2SPO!#Cn9PC!#CnOU!#4nHU!#Cn'P!#4k=N!#4kCT!#4kJ!0~#$PQO2SPR!#4q,P!#4q=N!#CqHTO3SPS!#4]2S!#4]@T!#4]P!wS'RQPOO3!%CB;V!#3C-!#4|4W!|{4F!$iZ%FZ!#4|IWO4SP!$q/%P!$q/DW!#4|@W!#4|F!tA$!$q/%P!$q/DW!#4|@W!#4|@W!#4|@W!#4|@W!#4|F!uF$!#lo%P!$q/GW!#4|/!$q/]!tn5!#C;B!t{$WO3SP!$q/%P!$q/D!sV%!$q/%P!$q/&F!-HV,1!#C8;!sa$!zS&P!$q/G!v;$!#5fKXO4SP[O3SP\!#5l<!sK$]O2SP^!#CL1[!#5\HX!#5\H!t6$_!#5_%`!#5_=]!#5_CW!#5_J!ti$SPa!#CO/`!#5\=]!#5\HiO3SPb!#5\2b!#5\@WO!%C\iX!{?4P!#{e%P]!#50I!wS$!%te%Pc!#50CX!#50@X!#50F!tA$!$mK%Pd!#50CX!#50@X!#50@X!#50@X!#50@X!#50F!uF$!7bh%Pe!#50FX!#50/e!#50\X!#50@!~Q%!$:6%Pf!#4qD!sV$!0IJ$QPgQP!sV/!yz,!$qV%P!$qV4P!&z@NY!#C'@YO4SPhO2SP!&zQ:P]!#C'OY!#4MHY!#C''j!#4J=h!#4JCX!#4JJ!1/I$PkO2SPl!#4M,j!#4M=h!#PvZX!#Pv$m!#4a2m!#4a@X!#4aN!we'lQPi!#C='!#4l4Z!z{4F!#ul%Fp!#4lI[O4SP!&{J%Pn!#4lC[!#4l@[!#4lF!tA$!8n<%Po!#4lC[!#4l@[!#4l@[!#4l@[!#4l@[!#4lF!uF$!w>&Pp!#4lF[!#4l/p!#4l\[!#4l@!#395!t{$qO3SP!#zs%Pr!#5'D!sV$s!y;&s!#Bv&p!zj'!#Bv>!sa$!#n:%Pt!#BvF[!#BvO\O4SPuO3SPv!#5_<!sK$wO2SPx!#Bv1q!#5OH\!#5OH!t6$y!#5R%z!#5R=w!#5RC[!#5RJ!ti$SP{!#Bv/z!#5O=w!#5OZ!6SV$P|!#5O2|!#5O@[O!%5AZP!$q$%P!$q$J!wF$!$jk%P}!#4{C\!#4{@\!#4{F!tA$!$kK%P~!#4{C\!#4{@\!#4{@\!#4{@\!#4{@\!#4{F\O4SQ0!uF%Q0!#4{F\!#4{-Q0!#4{\\!#4{@!~D$Q1!ti&1!#4dD!sV$2!x|%Q2QPxO!#4\5Pv!x&&v!#Bi4y!#46M]!#Bi@]O4SQ3O2SQ4!#Bi:w!#BiO]!#4@H]!#Bi&Q5!#4=<Q3!#4=C\!#4=J!tf$SQ6O2SQ7!tl,Q5!#4@<!tM3!#4@L\O4O3SQ8!#4@1Q8!#4@@\!#4@L!uk&Q7QQ4!$Ah0G4!yO%G4!#4KI_O4SQ!$oQ%Q9!#4KC_!#4K@_!#4KF!tA$!#x8%Q:!#4KC_!#4K@_!#4K@_!#4K@_!#4K@_!#4KF!uF$;!uF&;!#4KF_!#4K/;!#4K\_O!#BHR!t{$<O3SQ!#zU%Q!#zUD!sV%!#zU%Q!#zU&G!@FO,1!#BH:!sa%!$o$%Q?!#BHF_!#BHO`O4SQ@O3SQA!#5><!sK$BO2SQ!$n71G8!#5-H`!#5-H!t6$D!#51%!$n;=Q!$n;D_!#51J!ti&SQ!$n;,Q!$n;=Q!$n;[_!#5-$!#zi2Q!#ziA_!#5-N!#4[@!v~$!#ys%Q!#ysD`!#4[@`!#4[F!tA$!#ys%Q!#ysD`!#4[@`!#4[@`!#4[@`!#4[@`!#4[F!uF$!#ys%Q!#ysG`!#4[/!#ys]`!#4[@!}|%K!ti&K!#4DD!sV$!$rZ%QLQQCO!#4<5Q!$zy%Q!$zy4!}`%!#3nIa!#B$@aO4SQMO2SQN!#B$9QB!#B$Oa!#3xHa!#B$'O!#3u=M!#3uC`!#3uJ!tf$SQPO2SQQ!#3x,O!#3x=M!#3xZ!6d&$QR!#3x2R!#3x@`!#3xJ!wa'QQQN!#A~,!#4'8bO4SQ!$qh%QS!#4'Cc!#4'@c!#4'FcO4SQ!$rP%QT!#4'Cc!#4'@c!#4'@c!#4'@c!#4'@c!#4'F!uF$!#{B%QU!#4'Fc!#4'/U!#4'\cO!#A`R!t{$VO3SQ!$oi%QW!#4BD!sV$X!y;&X!#A`&H!z,'!#A`>!sa$!/DA%QY!#A`Fc!#A`OdO4SQZO3SQ[!#4v<!sK$\O2SQ!%kB1GI!#4fHd!#4fH!t6$!%kB%Q!%kB=Q\!#4iCc!#4iJ!0j@$Q`O2SQa!#4i,!%kH=!tM3!#4iLc!#4i$!#y92Q!#y9Ac!#4iL!#4#:d!#4#@d!#4#F!we$!%h%%Qc!#4#Cd!#4#@d!#4#@d!#4#@d!#4#@d!#4#F!uF$!#z9%Qd!#4#Fd!#4#/d!#4#\d!#4#@!}H%!#y\%Qe!#3hD!sV$f!#3h%fQQ!%jI7Q[!sw&[!#A+4!%jINe!#A+@eO4SQgO2SQh!#A+:\!#A+Oe!#3DHe!#A+'!&sZ=Qg!#3ACd!#3AJ!tf$SQjO2SQk!#3A,!&s`=!tM3!#3AL!A8S$Q!'sG2Ql!#3A@d!#3AH!w_'kQQh!#wk&!#3L5f!#3L@g!#3LFgO4SQ!$sY%Q!$sYDg!#3L@g!#3L@g!#3L@g!#3L@g!#3LF!uF$!$sY%Q!$sYGg!#3L/!$sY]gO!#@MR!t{$oO3SQ!#xS%Q!$sYD!sV%!$sY%Q!>':<!t'%!&W8F!sx%!'rz%Qs!#@dFg!#@dOhO4SQtO3SQu!t}=!sK$vO2SQw!#4V:r!#4VOh!#4VH!tF$!%+?%Qy!#4Y=v!#4YCg!#4YJ!0p;$Qz!tl/Qy!#4V=v!#4VZ!A$-$Q{!#4V2{!#4V@g!#4VJ!#4&:h!#4&F!wA$!$op%Q|!#4&Ch!#4&@h!#4&@h!#4&@h!#4&@h!#4&F!uF$!$pM%Q}!#4&Fh!#4&/}!#4&\h!#4&@!}4%!#yc%Q~!#3kDtO3SR0!#3k$R0QQwO!#@P6!$y4%Q!>7F4!|`%!~~Ji!#@P@iO4SR1O2SR!'RW:Qv!~xPi!~xIi!#@P&R3!~u=R1!~uDh!~uK!tf&SR4!ti,R3!~u=!tJ3!~uM!A3-$R5!~u2R5!~uAh!~uG!ub&R4QR2!$98'!#3$4j!#3$FkO4SR6!y|%R6!#3$Ck!#3$@k!#3$@k!#3$@k!#3$@k!#3$F!uF$!%g<%R7!#3$Fk!#3$-R7!#3$\k!#@+S!t{$8O3SR!$t1%R9!#3?C!sV%:!#3?%:!~3=!t'$;!yH'!#@+=!sx%!%hp%R<!#@+Fk!#@+OlO4SR=O3SR>!t}=!sK$?O2SR@!#429R;!#42Ol!#42H!tF$A!#45%B!#45=?!#45Ck!#45J!ti4RB!#42=?!#42Z!@{2$RC!#422C!#42@k!#42H!#3^@!vu$!$~?%RD!#3^Cl!#3^@l!#3^@l!#3^@l!#3^@l!#3^F!uF$!+n1%RE!#3^Fl!#3^/E!#3^\l!#3^@!|h%!+mh%RF!#3GD!sV$!'px%RGQR@O!#3$5R!&Y4%R!'yF4!|<%!~ZJm!#?`@mO4SRHO2SRI!~T;?!~TPm!~TIm!#?`'J!~Q>H!~QDl!~QK!tf&SRK!~T-J!~T>H!~T[!A,i$RL!~T3L!~TAl!~TE!wX'KQRI!$6/0!~_6nO4SR!/-n%RM!~_Do!~_A!+w^@2!+w^@2!+w^@2!+w^F2oO4SR!B0@%RN!~_G!+w^/RN!~_]!+w^S!t{%OO3SR!%lm%RP!~vE!sV$Q!~v&Q!}j=!t'$!&44F!sx%S!tP&S!#??Fo!#??N30O4SRTO3SRU!t}<!sK%VO2SRW!#3i:R!#3iN3!+xYH!tF%X!#3l%!%km=RV!#3lC!+x\J!ti5R!%km=!tG3!#3iL!+xY$R!%km2R!%kmAo!#3iF!#3#9!uQ$!#3#<!sE1i!sEAj!sEAk!sE=!#3#=!x^%!#n0%R[!#3#E30!#3#/[!#3#[!tn6!#>`0!|1$!$hf%R\!~hE!sV$]!~h&]QRWO!#>`6!$$Q%RU!#>`4X!}{N1!#>`?31O4SR^O2SR_!}u;V!}uP1!}uI1!#>`'!$w'=R^!}rC!xS%!}rG!tf&SR!#}+,R!$w'=!tJ3!}uL!yE$3SR!#}+2R!#}+@!y|%O!}s@!wV%aQR_!#pc'!~$5!+p8@3!+aG@3!+aG@3!+aG@3!+aGF33O4SR!#~6%R!&g9F3!+aG/R!&g9\!tn6!#>%A!t{%dO3SR!#|,%R!#|,D!sV%!#|,%Rf!}3=!t'$g!xL'!#>%>!sx$!+bK%Rh!#>%E!vR%!#3+K4O4SRiO3SRj!t}=!sK$kO2SRl!#32:g!#32O!+c7H!tF%m!#35%n!#35=k!#35C!+c:J!ti5Rn!#32=k!#32Z!+c7$Ro!#322o!#32@3!#32D!~^;4!~^A4!~^A4!~^A4!~^G!x=$!#x~%R!$rSF34!~^0!$rS\!tn6!#=`0!{h$!+q2%Rq!~GE!sV$r!~G&rQRlO!#=`6j!sw&j!#=`4m!}ZN5!#=`@5O4SRsO2SRt!}T;k!}TP5!}TI!E%,&SR!+me=Rs!}QD4!}QK!tf&SRv!}T-!+me=!tJ3!}TM4!}T%!+me2Rw!}TA4!}TA!wT'vQRt!#=^&!}_6!+Zt@3!+Kw@3!+Kw@3!+KwF37O4SRx!z{&x!}_G!+Kw/Rx!}_]7!#=?S!t{$yO3SR!&c;%Rz!}vE!sV${!}v&{!|j=!t'$!%zSF!sx%!#|1%R}!#=?F7!#=?O8O4SR~O3SS0!t}=8O4SS1O2SS!#yg:R|!~iP!+M@H!tF%3!~l%S4!~l=S!#yjC3!+MCJ!ti5S4!~i=S!#ygZ!7pp$SS!#yg2S!#yg@3!+M@AQ!~=<8!~=A8!~=A8!~=G!wt$!#z:%S6!~=G8!~=/S6!~=]8!#<vA!{G$!#y]%S7!}~E!sV$!%nY%S8QS!}_8S!$}2%S0!}M4!zs%!}9J9!#<v@9O4SS9O2SS:!}3:S1!}3P9!}3I9!#<v&S;!}0>9!}0D8!}0K!tf&SS<!}3-;!}3>9!}3[8!}3%!'hO2S!'hO@!y|%O!}1<!wR%<QS:!#<t'!}>5!+D9@3!+6d@3!+6dF3;O4SS!#rn%S>!}>G!+6d/S>!}>];!#<US!t{$?O3SS!%qZ%S@!}UD!sV%A!}U&!$uY<!t'%!+pbF!sx%!%lE%SC!#<UF;!#<UO<O4SSDO3SSE!t}=!sK$FO2SSG!~H;!$jnO3!+8=H!tF%H!~K&I!~K>F!~KD!+8@J!ti5SI!~H>F!~H[!+8=$SJ!~H3J!~HA;!~HA!}t;<!}tA<!}tG!wS$!$ro%SK!}tG<!}t0K!}t]<!}tA!z~%!%oL%S!%oLD!sV%!%oL%SMQSGO!#<46!$'+%SE!#<44H!|pN=!#<4@=O4SSNO2SS!%oL:SF!|jP=!|jI=!#<4'!%oL=S!%oLC!xS%!|gG!tf&SS!$tW,S!%oI=SN!|j[<!|j%!$tW2S!$tW@!y|%!|h;!wP%QQS!%oI'!|u6!+/d@3!'ytF3?O4SS!#{2%SS!|uG!'yt/SS!|u]?!#;kS!t{$TO3SS!#q{%SU!}4E!sV$V!}4&!&i#<!t'%!;Y~,!#;k<!sx$!%lr%SX!#;kF?!#;kO@O4SSYO3SSZ!t}=!sK$[O2SS\!~#;!&]#O3!'{9H!tF%]!~&&^!~&>[!~&D!'{<J!ti5S^!~#>[!~#[!'{9$S_!~#3_!~#A!'{9=!}S=@!}SG!w2$!+cS%S!+cSF3@!}S0`!}S]@!#;JA!z]$!,gM%Sa!}<E!sV$!?mT%SbQS\!|u7S!%uD%S!%uD4S!+c6M3A!#;J@AO4SScO2SSd!|I;[!|IPA!|IIA!#;J'e!|F>c!|FD@!|FK!tf&SSf!|I-e!|I>c!|I[@!|I%g!|I3g!|IA@!|I;!wN'fQSd!#;H'!|T5!'qTF3CO4SS!#x2%Sh!|TG!'cq/Sh!|T]C!#;%S!t{$iO3SS!#oD%Sj!|kE!sV$!&h=%Sk!{_=!t'$!:js,!#;%<!sx$!$qt%Sm!#;%FC!#;%ODO4SSnO3SSo!t}=!sK$pO2SSq!}^;l!}^P!'e6H!tF%r!}a&s!}a>!+a0C3!'e9J!ti5Ss!}^>!+a,Z!zO$3SSt!}^3t!}^A!'e6;!}2C!vi$!$fL%Su!}2GD!}20u!}2]D!#:`A!z<$!%^i%Sv!|sE!sV$!'%;%SwQSq!|T7S!%rc%So!#:`4r!|-NE!#:`@EO4SSxO2SSy!|$;p!|$PE!|$IE!#:`'!%ly=Sx!{}DD!{}K!tf&SS{!|$-!%ly=!tJ3!|$MD!|$%!%ly2S!%ly@!y|%O!#:^;{QSy!$PB0!|36FO4SS!#u2%S!$r=F3G!|3/!sx6!:cI%!|GYG!#:SSGO4SS~O3ST!#ly%T0!|^E!sV$!+]Q%T1!{R=GO4ST!#3u0!#:S9!sx$!+Zh%T3!#:SFG!#:SOHO4ST4O3ST!,_O<!sK%6O2ST7!}Q:T2!}QPH!}QI!tF$8!}T%T9!}T=T6!}TDG!}TK!ti4T9!}Q=!tG3!}QMG!}Q$T:!}Q2T:!}QAG!}Q;!|g>H!|gBH!|g_!'T6A!yq%!%g2%T;!|PD!sV%<!|P&<QT7!|17T!']T%T5!{w4!yE%!{cJ!'Se@3IO4ST=O2ST>!{];6!{]PI!{]II!#:0&T?!{Z>=!{ZD!'SvJ!tf'ST@!{]-?!{]>=!{][!'Sv$TA!{]3A!{]A!'Sv7!wJ'@QT>!#:-$!{h;J!{hBJ!{h_!'LNS3KO4STBO3ST!#tD%TC!|#E!sV$!-_-%TD!zs=!t'$!C,#,!#9Q;!sx%!$n'%TF!#9QFK!#9QOLO4STGO3STH!t}=!sK$IO2STJ!|r;E!|rPL!|rI!tF$K!|u&L!|u>I!|uD!'MPJ!ti5TL!|r>I!|r[!'MP$T!-Z<2TM!|rA!'MP7!{]=!'FWA!xg%!$k'%TN!{FE!sV$O!{F&OQTJ!{#7T!'^K%TH!#8G4K!zYN!'FW@3MO4STPO2STQ!zS;I!zSPM!zSIM!#8G'R!zP>P!zPD!'FkJ!tf'STS!zS-R!zS>P!zS[L!zS%T!zS3T!zS-IG!z?3!w4'SQTQ!#^q&!zJ6N!#7%SOO4STUO3ST!&_P%TV!zaE!sV$!5$g%TW!yU=!t'$XO!#7%E!sx$!%ci%T!%ciF3O!#7%OPO4STZO3ST!%ci<!sK%\O2ST]!{T;X!{TP!'?AH!tF%!%cy%T!%cy=T!%cyC3!'?AJ!ti5T!%cs=T!%csZ3!'?A$T!+P=2T!+P=@3!'?A5!{<=!xF%!#nm%T!#nmD!sV%!#nm%TbQT!%^g7T!$o]%T!%^g4T!%^gM3!'8O@3QO4STcO2ST!#nm:T!%^gO3!'8OH3!'8O'T!#nm=T!#nmD!'8OJ!tf'ST!#nm,T!#nm=T!#nm[P!z2%!#nm2T!#nmA!'8c3!wF'fQTd!#[,0!#6SB!:`J$T!#nU%Th!zQD!sj6SO4STiO3STj!zh&!$gK=!sS$kO!#6gE!sx$!,S4%Tl!#6gFS!#6gOTO4STmO3STn!t}=!sK$oO2STp!{[;!$^tP!'2+H!tF%q!{^&r!{^>o!{^D!'2+J!ti5Tr!{[>o!{[[!'2+$T!,Nq2Ts!{[A!'2+3!zb=!xD%!-Sc%TtQTp!z+7T!%d4%Tn!#654q!y^N!'&n@3UO4STuO2STv!yX;o!yXP!'&nH3!'&n'Tw!yU>!'UYC3!'&nJ!tf'STx!yX-w!yX>!'U\Z!zg$3ST!'U\2T!'U\@3!''#1!wD'xQTv!#630!#5GB!:Wb$T!'TU%Tz!xk=V!v2%!#5AA!t16W!t1%!'TE%T{!#5UF!&{}O3!&jK$T|!u3=XO4ST}O!$aZ:!sX6!:Dp'!{1J!&|CH!tW%~!{4%U0!{4>}!{4D!&|CJ!ti5U0!{1>}!{1[!xV%U1!{12U1!{1A!&|T1!#513!%g[%T|!#514~!y:N!&tt@3YO4SU2O2SU3!#51:}!x~P!&ttH3!&tt'U!$gk=U2!x{D!&ttJ!tf'SU5!x~-!$gn=!tJ3!x~M!}L%U6!x~36!x~A!&tq/!uJ&U5QU3!#5/&!#4#K!:N1$U!$e3%U!,MVF3Z!#4#O[!ykA[O4SU8!#3|;U8!yhP!&m5H3\!yh+!#ta=!t{6\O4SU:!z#D!&mIJ!t}5U!#tx=!tG3!y|M!&mF$U;!y|3;!y|A!&mF/!w\1:!w\P!&dQH3!&dQ'U<!w\P]O4SU!#pzD!&dhJ!t}'SU>!w_-!,Ri=U!#pz[!&de$U?!w_3?!w_A!&de,!wW'!%f&&!tZ%!/yk@3^!#=NQ_!x-I!&]\%2!x'P!:0_%!x$@!&[_J3!&]JH3`!tw'!xA<!tw6`!tw3!xUM!&\4$U@!xU3@!xUA!&\4,!v7:!&QyJ3!&Sa%SUA!v:Ca!v:WaO4SU!&_KZ!vx$3SU!%ip2U!%ip@3!&RQ'!{j'!$ma&!tX%f0!vP7b!vPKc!yaIc!vMWc!ya]!&H2$UD!vJ3D!vJA!&H2'f1Q6w!~{@dO4SU!#ww'!/`1'!ur6!sP$FQ1bO3SU!$-\&!&<F43!9zV&SUHO2p+02]Q99QUGQUH!%bZ$!%Gn%!w]G!&N&6!tR%!wI>UEO2!8AW'!u?6eO!7je'!tODf!tO5f0!xqU!D2`%pB!8B+&b!%Yj$6!tTI!&Dc7b!tUU!018%f0i353O23pB2135!s+%i364_H!+v^$3!2y7$!2{'$!B1R+!8<<3i374_H2!s4$37!sTE84_H19!sT$!FxV%n21!sT<94_H18!sT$9!t&E:4_H17!sT$:!sTE;4_H1!u\%;!sTE<4_H1!4gH$<!sTE=4_H14!sT$=!sTE>4_H1!y0$3>!sTE?4_H12!sT$?!sTE@4_H1!x@%@!sTEA4_H1!x:%A!sTEB3_H!x9%B!sSEC3_H!x8%C!sSED3_H!x7%D!sSEE3_H!x6%E!sSEF3_H!x5%F!sSEG3_!B;N$!Fg'%!sS@H3_!B;o$3H!sSEI3_!B;p$3I!sSEJ3_!B;q$3J!sSC!s+$K!sLHM!sL?212!1f<&O2QO0!0ht$O!1{]&O7QO;O3Q3|Q2NQOBQ2OO2Q:gO2fh!sI'!%%1$Q:6!sL&!#4;42J!0#t%!s`$p+01C!A}:%3K2B!xA%K!Au^'!sy$!&i%5!$>/$!7zr?fQ:iQ:jQ:k!Ap>&bO2SUI!Ap>,!,Fq%1!2Rh$!#=?$SUJ!s/'K!Ap>0b!An`3UL!Ap>0!sk+pB1!sF$MQ:mQUJQ:nQ:hQ:o!8|^A:|!s+$}Q;0!AlH+!s:'CWO3QCYO3!7|vNCs!91`/3!7|i6!4my/3Q;8!sO1!7|xE!91caD!AxV$UNQCtg03EZSUO!sG$JQ1SQ4!E`v$!90O&!4{NcGQUN!4{;f!4z1$!8~3+UP!7}pH;H!tX'JO3SUQQCtQ!uf/!;|a$SUR!7~9Y!s+$!8|Q01Gf3Q3|f2!1F3&ChQ7z!}Y%f3!}D-!z{'!s+/!90Z@!}R6UO4SUSO2QUS!#E{54^O4QPNfqf;p+02_!7~:/i!s+$j!3N<8!AMO&!s+$p!sV-q!#3;+!8U:9!#4a%7!ua,Q1`Q1vQEdO!,@x%1!9eH-`QO!,pe$!GYM4vQEv!sZ&!9bgD!6G,,p+02!6G09!5O_<!,CUIE!/BY,!,Ar6Od!,Gk%Oa!,Gk$U!0r\-U!0r\&!?eE%U!0l\6U!0r\>2!6Eo25!>yB%!,Jn,EyO1SUWQU!0rdP2MO4SU!7EI+UX!,GsHM!,Gs7!6FT~!6FT:EyO!,Gs<UTQUWO2SUY!,Gs6OdQUYQ2iQOdQ1xQUW!,Gs&M!,Gs&!6FZ2UZO4SU[O!,GsWU!Efv$!,Gs$!sk1SU\Q!y-9\!,Gs6UW!tN-UZ!y48!u001!s41!,Gssfp+05!?TL<5\O2SU]f2O5SU!4Xr=U]QU!4XrQ5bf1!s^2!,Gs9]O2SU!4Xr15e!vN$!,Gs9U!;\GBU!4XrB5!?TL:5!?TLMi3L3Eh1pB113L!GJ{/vQO!4'B&SU`!3zR$30Q31f0!y:$xf1O3SUa!#Cr%!s9$O3SUb!9dU5!}IRO!1w0Xp!+dH$!{m&NQOi!#60%!0lU-U!0lU&!1}-$!{}7!0lR>2!,zp3eO!9fx8!<-S02MO3O2SUe!#990!|9rg!|>$!ya7!|+$!Fkx=U_QUf!|+Rcf1!s^2!|+:^O2SUg!|+2!~5%!|+;_!|+Cg!|+C!1wI:5!1wIK!wb&U!31W'!8k4%O!xH+!xW,!x-ih!x3$!uc6!|YYP6!|TZ!1qG$U!,`N&!#Op5!1qG'U!7IH-U!7IH%5!1qG%U!7D86Uj!|n?!1qG25iO4O5SUl!4$^<UgQU!0nURdf3!s^2!zz:_O2SU!0nU2!|v%!5Y~9Ug!zzCm!#@;jp!+N1%Un!#6/[S!#6/,FD!#H3$!x?-o!x?&j!#6+;o!x<?S!x<3j!4'YA5e!}m14!}m+e!}m9!$hA%!8t\%Q!8t\-R!}w$!4'_$!yq%!}_llp+05k!#?z<bO2SUp!xUoVO4SU!36+0Ur!xXP!/4#+!~08!t/$s!xo4!1|Q%5!1g?$O3SUu!xr5!1|Q>2!/4H3m!~0%v!4-q<UpQU!<ng,SUw!~3Hhf1!sa2!~3:cO2SU!@s7$SUy!~6,k!za$!#:2:!7M?$SUz!~9>x!xboWO4SU!-fm0U|!xbPW!~</Z!xK4}!xK&n!xK+~!xK5}!xK?W!xK3n!~?+SV0!#=19i!#=1:i!#=1:1!#`G&!8~g/Q!8~g-R!#A~m!~=&Uvp+02T!#Aj&!zDK!s[$!zG:!z+5!}2&!z/0!yy%!v^1p+02U!va:!sB+!vdA0!9q}$F=SV!x'$!6/t'!y8&PN!y83V!yS$F!#Oy,SV3Q2JQPQQV2!yT&!?l6%V4O3SV5p+02J!#f]KUIQUKQULQ!#eFC!s%/!#dm%!#dk=!5a-'7!5`j%6O2SV6O4f7!#dv,7!5T'0{!sC3!#dv+f!t37Di!st9!#ef%!tI'7O2SV7!sl$!sI68!B'^$!#f#Z!#c5?NQ;QQCa!#cm&V8Q;V!#diE!BPR8CvO6SV9!sdZ!#guE2SQH2!yz%:!BRc,m!z8+;!u?+<O6SV=!tYD!s=9!s_F!u:]UO2SV>!5d2'V?!u$&@O6SVA!tG+V9O8O8SV!5YcC!sZ-!sH9g03G_SVC!sB6!yI5g03HCSVD!ye8VD!uo8VD!5\=7VD!v-8VD!#m90WO2SVE!9wq+2S!BHZ$VFO2SVGO4SVH!#l?$!st@!si/!BYx%UO1O1O2O4SVI!#mw%O6!slAUN!w_,J!#nS&!sX:!x$&O7g03Hc!sI7O5SVKO6SVL!#nKY!tR&SVM!sgC!5`^9VA!~v<!{$P!wI&O6!s^S!w?&6O7O7SVN!{E2!s$/!5_hXi3M4__x!#yQ$Mi3N4__x!$#O$!C;b$`SVO!#8u;1GQ4mf7O2QCfQ!BR8+<Q10!8Er,3!sA39!sA=!;c[$SVP!s?+SVQQVQ!#=T'000QV!87M$!9N\2f7!8H~$`f7f9O2!9Oq%!Clh$2SVR!sB%!G-G'9\O3Q8O!$7F'f!$M>$SVS!tJ-!<L1+f9f:!uA6f;!s;-!s~$VT!t{/!s+J!5brA3M!s+$N!#sg$SVU!#sj$Q!/|@$SVVp+02_!#sX6iO4SVWQ23Q22!#mY5!sF%X!#Kv5!s@%YQQBfJp!@}+&np!:3-&fp+02gp+02jp+04ZO@!#tY$i3O!BBX%9pB213Oi3P!s7&!5o#$Pi3Q!s7&!$5|$Qi3R!s7&4!s7$R!s='S!s=&6!s7$S!se'T!s=&8!s7$T!t5%!#uC$!#AMh!#A54!#?4$!#?%+!#>jXCtQCb!#|M&!#|z@bQCtQ!#{,+7!~<;Q!$@Q$!%=%+!$'<%!#EM%!+1D$f!$->$!#y=_!#EGk!#3S<!9%P4!6$I'!Bq&'uQ:zO1SVZO1SV[O2SV\O3SV]Q:{!$+%%SV^!sn&!s/>!t1;VZO2SV_O3SV`Q;1!sy+a!sy=a!s/3!t&+V]Q:~!si+b!sN'!s/>a!u#E:~!:+_,0O3SVc!t1+d!s\'!s/=!:+r/X!s`+e!t54!$0$&!wA0!s%$V[O1O1SVfO1SVgO1SVhO2SVi!$0d'!tn&!:<;'!Br|&O2SVj!w/'gO2SVk!$1+0SVl!t~'l!t_<!s[$!t7/!sz,fO2!sw3m!sw'm!t$3!s/?m!sAX!t$k!x5F!ww+!s/,!s\G!uN~!uNF!snP!s\>!uiP!vkP!t^Y!v+}!t$Y!yV~!yV~!yV~!yV~!yV~!yV~!yVn!#;W=!#;8O!#<PF^!s/j!#=dN!#=N[!63S,!s$~!s$~!s$~!s$~!s$S!#ciF8QV6O4f8!#bi,8!#c_2!sC2!#c_D!st8!#c<%8Q!#cU%8!t_75Q10f8O2SVn!tE;f8!#c~bV8Q;W!#cQE!#Lx[!#]D'VF!#DI$o!#M0'X!9IxE!6<-9v!$KjF!t9+!t6E!#eeD!#csD!#bbD!6K@:!uA?!#fA%!$N,'V<!uDF!#crBQ!#_QD!#_2D!#]=,!#j\FyQ10QUQ!:L2$Vp!$NX/!#]{h!#]s$!#]k$i3U4__x!$^w$U!#]y$!s+$!#QRB!#^&$!8~O%3|Q1xf8O2!BPm&7!+pK%f2f!3nY$7z!#[q+8M!s2-U!s2->!#\X,qQVq!#[[-!#]-+!Erf$SVr!s6,!#^}&SVsO2QVT!#^N8:!8oT$`f:!C28%1Q1`f!:|H,f9!#^K0YQ!8nA$!C3k/!tB%f=!#^;4<f>!#^;2!$ZK$2FQ2Nf;!#uC1!$Rb9!#^i}3!Cek$!C4G%!#^r%HQ4cO2QVVQQH!#^u$!#^^'VXQ!#^0%!Ck@$A!#^759!#^<7E!#YX+!#\z$3P!s+$Qp!#]h,p!#]],p!#]R3SVt!#]Ui1!#wg56!#8V+!}J@BQ10QVp!}D&uQ;G!$YK%;JQCaO3SVv!#7N'!}B?!|A$<Q1!3Ke$!x~$0!x~2!s0-2NQ2Of0O2SVwO3!xS%f0QQB!B{3%!#]Q~!#]QLQ!#]E@:~Q!:ll+!$awA!#>#%2Q;7!#>a,G|f5!#>`+!6]V,!#z_^U!#;YA]!#zb/!6\\g2SQ;DO1SVxO2SVy!9_I9!t,9!$`y-!tOVVy!zq$LO!$bde!CQb%3IG!vG$aO2SVz!9ak'!t26!#ACUVz!#;K+C]!},&{!#gKGV{!x$2!#;nf2`SV|!#;N6Gf5!4t?$!#87$!6SG/oQ72!$>H$!~0'!CEb&3tQ72f5O1Q2Ff!$Fl,SV!,$%%V}f5!#8iG!6S|DV~!2oj$!,q0@`O4O1SW0O2QVW!sJ94iO4!sf;5!'mt$W0Q73fVp+02>!#8U'2p+04kO;!#4ae!5bY$PRQ!#6E&f!'2|&Us!%%++!#8~l!#5#7CXQCY!#5#3SW1!#5&ACs!:zK0SW2!9mG_!:l1%!#9}']!$nq'SW3!~@C!6]T,W3!|&QSW4!{g-!wL/f1O2!CNV$!#C|%!s=&3O2SW!ISo'!zz;SW6f0QVWQQBQQFfH!yW$O5!yMf!%-r%h!$8M%:pQ10QV4Q;3!wQ%3SW7O3O2g03IjSW8!sN&W7Q!#?cn!s%%!y=-!xnc]Q;GQ!#?_+!x`M!#6>@u!9q}3!y2M!y/31QVw!y$%!#5g$!#A%$2!#A%;!:ocD!y9&FQQB!y9n!5mi,!yC%V5O2QPOO3eg03KKSW9!y'+fYg03LnSW:Q!1sX$!y`,Q6w!#Ib%V!,+&%V4Q4nO2!#BKr!$?09!#3r%!#B4;8!;/a0O4SW;!#XX]!C^@84O6SW<!#@aOV!#=5P`SW=!#<{,GQ4m!E-&$q!wD%f2!y\B`SW>!#Lf$2Rp+06!<4\%W?!ws%VWQW?fb!#4/l!xl~qO1Q!x3\W<!#9YCCt!$@_%4nO2!#9V'@!xMPW@!xMSA!xM/f!CP^$!xM$|f2!tX$!xMCB!31o'W?!x@vO4g03MO!~_%O2SWCO6O5O=Q3]g03N0SWDp!$Kp/V2QV3QV5O5O1g03OKSWE!$Nq+p+05!tk$!6U7'QUtQUrQUup+05i!$N^+p+02Sp+05!7Py$!<-Z%p+01hp+01V!#:Mr!s%%GzQ!:/_D!#Nb&G{!%1B0!:/d1!7,JF!#McE!Cc^$;D!$%y%WFQ;G!#Il+!#LO_WFQ;QQDm!#NY~!#NY+!6xW%!:0:Q!#M6$cO!#aM0!#LOXSWG!x_3!#=T$4f0!5Af$5f3O2QV!3f2%f5f4!5@<$HHQ!7+X\SWHf0!8%]6aO4!$<b6j!8&37!s=:5mO4!#LY9aO4SWIO1SWJp+01`!#Kt'kp+041O9!~}e!5]ON5c!#N9$K!5]O1!s7$!#?y$!5\r$WKO2SW!<bZ-3tQW!'<F&!sO$WLQWK!$Y;$!5]O>5!+hm%Q10!#[<k!7+H,!7'nD!7'3D!7&^f!7&1,!|[F!#V]'!#V+gWM!vB7F!#Uw/HHQ2F!765-!|X[!#;;&N!5bM=5o!y}%!?A8&!|n5l!|@;4!#U3%O!|_:cO4SWPO1SWQf:!%;j$Ap!<tY%45!5b~-!#fq$!|:&o!|XE3Ri3V2z!$Ei$Vi3W2H!s2%W!|v%OD!$diq!$is$!#=S$!#<z4O5O2SWR!#<w+!$lu;W!/{z/!5TS65bO4!#=r1!%Y1%!uHjm!uM$!uH0!$d>'QU}QU|QU~!uH%!x4$!>_S$!uH:xQWS!uHDc!uH%j!uM'2!3aT'!uFgn!uK$!$tj<dO2SWT!$o-XF!/Y@-!$ng5P!2c6&P!5H>%W!7qH+2SWV!$gx%!=%$%WW!$yg5WV!$nN>X!$nN2oO4O5SWX!zG$!vj%!w`8WTQW!2$aR!$l&$!sa2!$sy9eO2SW!2$d$SWZ!$ls+!yt%!u1%!$s|6W!7se$SW!E^+'!$s|4WY!wtZ!6o6,SW\!ww8!56`&Ph!ww&!5M7-W!5M7%6!AHf%W_O3SW`!wz5^!wz?!32H260!;5t;W!$og'k!$og3W!$og'k!$~i<!|Nfo!|S$!~n0!+D=+W^QW\QW`!uA&2W!y9$!z19!y2+fO2SWa!sx0!1-G'!$}G<ZO4SWb!$qh2Wc!$yF<!sX$!7ko0We!$y6?!3RJ$WfQW!49E%6!3R/%WgO3O5O!72XC5f!#4z$!{M0!#4z%!v,;gO2SWh!v,0[!v,2Fp!un4iQ2FQG!%/,/!uO>!6xb$Wi!uL&2!${G%!uIHg!uI%n!uN'!-%{$!#7Cg6!{f$!A>+<5hO2SWj!%#Kn!,l9%!vT,!~c6{!~c'w!w=4k!v`&3!%2?:Wk!~Z?\!~Z33!#7V$!yA$Z!v{%!#7V8jQW!%7[Rn!|h%!sa1!#7V9iO2SW!%7^$SWn!#7V'61p+060!vW&!#7V6!<Rz$SWo!#7V=!%7go]!x/1SW!/qS5JQQ6!x2&Q3!x24q!x2&4!%+5&Wr!x55q!x5?!9n-264!#7i;[!#7i'o!#7i3[!#7i'o!#7i<!xw3m!#30/!#:='QWqQWpQWr!~2Hj!~2$!xL1!5rH$65!uF$p+05k!t2&_!#4<1G7!vq4s!wv=_O4SW!0wJ/SWu!#4[?_!#7+$vQWs!wp&6!#7+%wO3O5!wO-!#3F%p!>Ic'p+05b!5t%>1!%T'$!5r{8!5t%'!%wX%!5t%3i3X4HrfupB213X!5t7j213L!t-$!s@$3!E[r$dQU`!$8V$9zQ9{QUaQ3vQUbO1!%P}&gO1QUcO!%`^31vQOjO1Q2NQE!9P^$!%`k8FA!sK%P0!sK0!%`s>RO!%Nc/Q!%`s<!%^4LRO4SW!<JA+W!<JA'W!2NkB!48$72!48$~!48$:P5O!%^7=iQ1v!sI$SWzO2SW!6Yu7UhQW{Q2iQUhQ1xQWzO!%^?%!480&2!4802W|O4SW!6Y{YW!6Y{-!sk1SW~Q!%KP7W!6Y{7W!%eh-W!6Y{25!4805!%Tvs!%8h$!#?+<aO2SX!6Y_$X!6Y_=X0QX1!#<RQgf1!s^2!#<O0U!={n1!#RD%!%Aj9X0!%LzB!={nB5!47m:5!47mMi3Y3Ec2pB113Y!%]|1F?!#3<$Ou!#3<%SX!IA-&!~@;QO4SX!2zG+X!2zG'!#4g-Wy!#4R1!st$P!?>j+P!?>j&!#4UDU!#4U0TO3O2SX4!#4X0!#4P2f1!#3uAU!#3u7!8aV:!{Ir!#Wl9W!8Iv$X!@`0=WTQX!@`0Q5jf1!s^2!{<'!#Tz4!{14!#Ti@!z~C!AnB:5!AnBKSX6O5i3Z3Eok!{%$Z!{%,!yk%!Az4+P!Az4&SX7!FDh/!x0$!x~AT!x~'SX8Q2d!zH8T!zH1S!zH%9!zH/SX!FY1$!sd&g03PkSX;!yI&!I\3P2O2O5!wa$O3!%G&-!%Fp&!y<$6!t4%R7SX<!}b4WQ2af2!y=%!5lW2!2M;&3!&Bn&O1Q2bQ1Q!s6,O3SX!2AD$3Q<VO1SX>g03SNSX?!sr13O4Q1Q!sJ&@!$7I&!xA%SXA!xD/SX!Ao[$9SXC!|ft!#ct&!%QO3!|f%!8fA=UxQX!8fAQ5if1!s^2!#8|0WT!#8|1!#h,$!%Sh:x!#8|AWT!||C!=]S:5!=]SKSXE!;T>+X8Q!zxTAL!zq%j!zq+R!zq+RO1O4QX:QXCg03T[!x^J!Jf$~!Jf$6p!#dK&!~q&!u>7f\OG!zy&X9!#3++2!#9:%SX!8i1$F!#3>'SXG!vkV_!vk%n!vk+V!tS+VO1f3f2O6!%a:0WO3SXH!%a=+X!tt$!%a=+XO3SXI!tYVp!tY$62O3SXJ!t\&Z!t\+ZO1f1f6O6!{?'!%WT2!tf$K!%WW+X!vY$!tT+!sy9!s,$!#NH'Cg03Ul!u-Sn!u-%1O3SXLp!?4y'g00TT!FrL,!sB/!#^O%<Q1dQ3`!s>$!-]k6[O4SXMO!#Af&GQ1?!sR%XM!w{+GQ1P!s6'p!#_X/!t+$6|!sX'O!IkP+!#eR$TO3O!;YiN!#QJ<8Q15!%z5+27QXBQX!FPN&XAQ1!zXV1!zXB2!;j[$GQ!#:35XQ2af3!#:383O4Q!#9i$X>Q!#9\24O4Q!#9T0!#9-j!#j4&!#nY4<<O5SXN!%q6<WYQX!6Q7Q5kf3!s^2!#9/1a!#9/1!yR%!%q%9W!1qZBWaQD}!%n7@!4Fc1!%n7+l!#]a;!yJTD|!}A%0!yJ+X!yJ+XO1f4!y''!IvrY6O2SXO!~M+f5!Jm~$3W>SXP!t@&Y!t@+YO!J=b%!zb8\Q2af7!zb97!zb?8!zb{63p+062!#ee7nO5SXQf7!%mh:WmQX!7xnQ5of7!s^2!#h:9jO2SX!7xn%X!7?y+!#`[%f9!zr9!8N?%X!7@/=XRQED!zu78!zu'60!zu18!xL'!s?%!#A#61!9<C%!yyTl!yo%3O3!w-$4Q!yj+\!yj+\O1f8!t{29!t{'2!I=519!s]+!s?&!zG8`Q2af;!zG9;!zG?<!zG|7!#fB$!#Z>;mO2SXUQ<MO5SXVf;f!<=k9XUQXV!zTQ63f;!s^2!zT:nO2SXW!#6E066p+065f!<=e8X!H@'BXWQEV!zN7!<=B'64!xQ1!<=?'!s?%!zN>!sr+!<bJ'2_!sr:2`!yE>cQ2af>!yE9>!yE??!yE8!t06dQ2af?!t09?!t0?@!t02!zMk;p+06!3wE<61O2SXX!#gO+3!6mW,SXYO5SXZf?f!<<r9XXQX!20^Q67f?!s^2!zc962O2SX!20^16:p+069f!<<l8X!5FpBX[Q<[!zc7!<<I'6!3w]1!<<F'68!#>&<!xv5fQ2a!D<K$!xv5B!xv?C!xv6!sg3C!sg?D!sg0!y]k?p+06!3j]<65O2SX\!y]-!9KR+4O5SX]fCfB!yZ:\QX!4;IQ6;fC!s^2!yZ:6O2SX!4;I$SX_!y],>p+06=fE!y]9!4;L$SX`!y`>^Q<s!y`7D!y`+!3jx1D!y`+<!y`<!xX3E!xX?G!xX14i!wX$!s/1X>QX!4`K'5fJg03XMSX!&u\0f0g03Y\SXb!s=1!2kU3!#Tp$o!#oY%!un$!%2I'1!4dV,f1Q4e!#a5$c!%3i0!0L99!,P=$!#OF%i3[4msg'pB013[O2i3\4err!s6%\O2i3]5have!s7%]!{IkCp+06!3`k<69O2SXd!#vQ1fHO!6w70XefGfF!{P:dQX!@~fQ6?fG!s^2!{P::O2SX!@~f$SXg!{P,Bp+06AfI!{P9!@~i$SXh!{P>fQ=;!{P7H!{P+!3a51H!{P+!3a59f5!zfBLQ!za4Q!z\I31!z\/!z=I31!z=/!z5'!z,'!tv?M!tvX3p+032!tv6!$wz&3!tv:2!tv=!{lkGp+06F!{l==O2SXi!{l3L!{l3jfKfJ!{l:iQX!5H@Q6CfK!s^2!{l:>O2SX!5H@16Fp+06EfM!{i9!5H@BXkQ=P!{f7L!{f+!<#d1L!{f+D!#88;!ye8O!yeX5p+034!ye5!$b%+!ye:4O4SXl!yh5!th6P!thF2!th46p+035!#8}7!?J~$SXm!s6+4eO3SXn!Dn9%!8ix'!u2:5!{q5!{ikKp+06J!{i=AO2SXo!{i3P!{i3pfOfN!{i:oQX!;jFQ6GfO!s^2!{i:BO2SXq!{i2Jp+06IfQ!{i9o!{iCqQ=`!{i7P!{i+!;`:1P!{i+H!#G]<!yv-R!yvF!6CM3f!=nH$!yv84!#?u-4!#?u%!{|$!0zL%f8!yp:7!yp/!tp,S!tp41!tp4!5433f!=rC$!tp85!tp/5!tp-!s8%!A[B$SXr!s6,!t}88!t},!{gkOp+06!7eb<6EO2SXs!{g3T!{g3tfSfR!{g:sQX!8aHQ6Kf!s^3!{g:FO2SXu!{g2Np+06MfU!{g9!J}OBXuQ=q!{g7T!{g+!7[61T!{g+!7[6@5fU!yo43!yo4!4%U3f;p+03:!yo+3IQ15!so44!so4!:dV3f!=f^$!so%SXvQ15!#a5U>!#a5$RO3fV!Isp$!#L711!#s<$!{D+;!{c/;!#JL'wQ!;/c$!s>%?Q1vQC!#:?%SXx!{HmUp+06!28%<6KO2SXy!{H-_!{A1zfYfX!{A:yQX!4=xQ6QfY!s^2!{A:LO2SX!4=x16Tp+06Sf[!{A1SX|!{D'!4={$SX}!{G>{Q<<!{G7Z!{G+!28D1!#z%'!s?%O2SX~!#`O8i3^4Hmo3pB113^i3_3H!s3&!$r3$9!#o9YQXv!$1y%6QO3fUfT!z75!{y45!{y4!;fw3f!=qb$!|j&!zv1:!zv/:!#7[,8!:MV%f>!#7N9=!#7N0XwQXx!{5~!xC$y!$I72!v+38!v+4<!v+4@p+03?!v+&!#810Y0!{n@Y0!{nY!s^-!{n$X|Q!zzB!u]B9!u]4!9{u3fAp+03@!u]7!{{%!{D5!9q8-!5}i-f=!y--9<!s;&B!y-:A!y-'!ss,?!#GB$Y1!s6+4eO3SY!sI-@!s9&!tA'@!sY&4O2f1QY4!%ND%2aQ1!JptZ!vd4>!vd40!vd4!<Bk$O5SY!vg&!}V%[O3f_f^!}VF?!#L_E!<0S$O5SY!:wz$4Q4OQXnQXm!wi$13^!#3d,xSY7!uxk=!tk3Q2a!tl4!<Cw$O5SY8!uy/ZO3f^f]!uyF>!t47!vn&4Q9!ADZ$!xJ$4e!z2'!tW$!z@$e!s4%!%Sp&3^!s+$_fAf0f8f7O!Ew~$!<yF$Y!#>w$0Q4eQ!vD~!t,$!v'l4e!v'-9!uu&4e!v'/4e!v'/4e!v'G!'=y/1!'=y'4OQY2QY!9f&$Zkp+03CfDf@!#An$8f1f0f6O8Q3]!u14<!{14@!yC4!<>&$!#3|%1Q!$'eVD:!vr+p!<jM'!$6c33B!$6c53DO4SY9!$6c23BQY9p+06!E2$%1P!s6'p+06V!sH$!$6c0!sX$!$6c/!#:yj[!uQ$!#C0<QO2SY:!#8OB!#4i4B!y['!#:p1;f_f^!#:p8Y:QY!;{_Q6Wf_!s^2!#C`9RO2SY!;{_16Zp+06Yfa!#K{7Y!;{_BY<!v5C!#6k4CQ!#6R%!8$vA`!#DE'!6kd1`!#DE'!6kd:+03=!{LUE<!{L%\!{L%!|F&!{L4E!{L7GO4SY=!{L4EQY=!|G&!{L'=!w<,p!+~9&!{L-EQ!sm+O!#Uu/!tM'F!tM7HO4SY>!tM4FQY>!{H$!tM,>!{X,!sH$!tM2FQ!sm+!|qo_p+06!6]f<6UO2SY?!ybCB!yb4F!#5D3!<%M$!#Dy8@fcfb!}/:?QY!EceQ6[fc!s^2!}/:VO2SY!Ech16^p+06]fe!}/9!EchBYA!vKCC!vK4G!vK4Kp+03J!#Eg<!}E/d!}E+!6_j1d!}E+\!#W,?!{#'H!{#7!8$<$!z|1I!sO7KO4SYB!v_$!{;,B!vo,p!+tk&!{;-IQYB!{;3!t0$J!t07LO4SYC!zt$!t0,C!{+,!t}&!t00JQYC!t0+!|Ckcp+06!6OY<6YO2SYD!xvCF!xv4!2E_3f!<54$!|C9E!9E_<YDQY!6h,Q6_fg!s^2!|C:ZO2SY!6h,16bp+06afi!|C9!6h,BYF!vKCG!vK4!5W{3f!<:b$!|CIh!|C+!6Q]1h!|C+`!|C=!zb$L!zb7N!$~n$a!z_+!sJ6OO4SYG!vT,p!+lL&!zv-MQYG!zv1!sq8PO4SYH!zR,!tQ&!sq0NQYH!}y/!{gfgp+06!6Av<6]O2SYI!xBCJ!xB4!:>\3fRp+03Q!{g9Jfkfj!{g:IQYJ!{gRcfk!s^2!{g:^O2SY!8&e16fp+06efm!{g9I!{gCK!vKCK!vK4!;5n3f!y%$R!{gIl!{g+!'KW1l!{g+d!{g=!zK8R!{b%e!sb$p!+d7,!zH'Q!s\7S!#9W'g03\Q!so$fn!sP7TO4SYL!z>$fbfaf9f5O8!uK'dQ3`fnQYL!#:L/!s8$!sX$!wr%!s3&!t3&!%O6,!sh'o!tG7UO4SY!$\}0foQYMp+06h!t#&!s3%!uG$fo!%Mmm6lp+06!'CY<6bO2SYN!yUCO!yU4!3Tc3f!;|+$!|z9Ofpfo!|z:NQYO!|zRhfp!s^2!|z:cO2SY!<6D16kp+06jfr!|z9!<6DBYP!vKCP!vK4T!vK4Xp+03W!|zIq!|z+!'?H1q!|z+i!#C$Cfq!zY7W!#B}1fr!sL7XO4SYQ!vY$!zm&Q!vf'3V!BuE+1?fs!se7YO4SYR!zK$!se&R!zX'3W!Bi=&!{Rf70p+06o!{R=fO2SYS!x,CS!x,4!6m`3f[p+03Z!{R9Tftfs!{R:SQY!?>GQ6lft!s^2!{R:gO2SY!?>G16op+06nfv!{R9!?>GBYU!vKCT!vK4!3Zs3f\p+03[!{RIu!{R+m!{R1u!{R+m!#B7=!H`$4!tJ%4!u}$!v7&!sG5\!sG%o!xD$fvO4Q!HagV!v@9V!v@4!<:g3f!;]^$!v@%SYV!#cq%73O3fw!BY?&!~#+w!u83QYVO4SYW!~$&SY!GBg$?fwQYW!{~$O3SYY!s;$P!s9'!uf$fwO4SYZ!#<T'!sX$!sm+[O2SY\O2SY]O2fQQ6wQYXQY]!Gha$YYQY\!+Bt$YZQY[g03^5!v{7]O4SY^!tC,!wX$fwf:f0O7g03_H!s8&QY^fkf9!Hb}+!<XEF73QYV!uH/fvO:!8Ta$74!sF$p+06j!w]4W!w]4!5f{3f!;dF$!w]'!%H,'p+07!s'$0fxfwp+06Nf0!#WG$1p+030!8UQK6kO4SY`!%rx1!s7$1<Q1!8UQ&Y`O2SYaQY!J^\'3tQY`!%rx-Y!8-p+!8UQ;6l!#7P$!%rsY!8UuC77O4SYbO!%n<664O4SYc!td7!s@$dQYbf!9}l7k!=&7%3Hp+045p+05;!%n2`!s+$Vp!%m~,!%wvN6kO4O1SYe!w|3eO!%wv0YeO2SYf!%wv0Ye!w|0fQYe!w|'!%wv<6l!%wva!8VkC77!uK%!@E3%Yc!tW:4!sM%hQYg!sH93!v<$!%s,%3I!wy+=!wys!8WQk!#3+%!#7d%Y_O2SYifxfw!#=Y8!#<]'jO2QY!9Ba/!#9Q66!%Tp$!#36'!%rbo75!u6$!#9o9X!#583!+%O3f`p+03_!#=1&SYj!8ZMD6kO2QYj!uoDk!uo%2!ut$!8:6$!umk6!ur$!#Cn<lO2SYk!#@IBY!v>4!9^\3fap+03`!#Cn8l!8[q<YkQY!%a<Q72fz!s^2!#Cn9mO2SY!'qq1!xx&!8j/3!#Cn%!5aHBYm!vKCZ!vK4!%pJ3f!;`}$!yc,!9rXA!8k^'7!Clw1!8k^'73!#Cq<!y]f7!yb$QYn!8_6<!w;+nO2!v8:[!v84!<R#3f!;f@$!y],!|IBn!|I%!xB,!|I&!tk;o!tk<\!tk4!:br3fdp+03c!tkLo!tk%!}:%!81A$!~4i:p+079!~4<70O2SYo!zgC]!uh4!$054ep+03d!~49pf~f}!~4:oQY!$SAQ76f~!s^2!~4971O2SY!$SA179p+078p!7w-$!~77!$SDBYq!vNC^!vN4!9^v3!:N6$e!~7,r!~7@p+01!$u&'77!~:0!sB+]!sB+!~=9!wA3qQYr!zYC72!zY%!vT0!%jL$7=p+07!s0$3!uy4`!uy4!+5A3fhp+03g!uy%!#I~-:!t?'!H^Q%p+06j!8^RI1!%=o3!8^RCi3`4Hrd!+cu$`i3a4Hmv!$3f$ai3b4Hon!s4%b!t>Ci3c3He!sS%c!tEEd4Ho!=zE$3di3e4Hmv!s4%e!t7Ef4Hon!sT%f!sTEg3He!sS%g!vRHM!sL=i3h4Hrf!vL%hi3i3He'!s3$ii3j2Hh!t5$ji3k2He!s2$k!tAG!$7q'Vf0fMf@!$7q'!t}G!+bn2!sL$12;!sL1x!sLCi3l1!u5%l!sQB!''H$^!w?Em4Her!:+e$m!sTEn3E2!$u\$ni3o3E1!s3%o!v_H_!sLC!viH!8fb/29!=zq$3!#Wt&X7!%qM$!I6{/!%aG,TO3Q2dQ!%Zt0!sb$!>$j%WO3QX4O2SY!H1~$!%X5&Y!=K^$9SYuQXE!Gqe'!sz$QX:QYu!%PN/XFQXG!t%+p+!AW`%X!#63+7f3p+02!@oa+!%P{&!#5c%!%O\3XI!sv0\!s'$O3SY!K,&'!%]m%ZO3SY!85i$Ff6p+02Y!#6o-i3p2s!~a%pQ!%O&31GQ!sw-p!&%/&!@Y402YO3SYxO2O2i3q3mo!su%qQ6w!to,[!s'$!ug-p!%NP&!sd$!=EE$!tG%p!%R$%YzO!G@M$!sg%!HHt$YyQYz!s<$!sh%!sI&!s`%O2O!F~FL!%Mn73!+Yl$pO6Q!F}u-YtQ28!%Mn+Y!:h$'5!w~%!x80!x%$!x8,!%i]&O!2zf,3@Q<=!%^_r!&0p:W!?Y|$Y!7%Y=WjQY!7%YQ5nf1!s^2!#@e&!&,k4!%hG4!&,Z?!%^IB!DGF:5!DGFKSY|!6C-'5!%Y3$Z!$cN&!z+$!~p$!x@'6!sF&SY!2$L$!%Ye%!zx$~!xF/<DQ2?!xFt!%@h$!#G<;5lO2SZ!%v2$Z!%v2=Z0QZ!%v2Q62f1!s^2!#F:0X!#n'25p+06!D>/:Z!%v2BX!@,LB6!D>/:6!D>/KSZ2!;_g&!#7k$!xV,!xD'!xS&4!~9&!#N9$Y}QY~!xY0!&$69p+02]!#Jr/3QZ2!z,+7f8p!#7S$!#7y+]Q!%`W'9!se%!%v563JQ!Fhp2!tR?!DZ91SZ!=uSs!%@]%!#Y|<0O2SZ!CVX$Z!%uN=Z4QZ!%uNQ66f1!s^2!zX2X!%3S$Z6!z[,9p+068!z[;!CVN$SZ7!z^>X!z^C7!z^;7!z^M8!z^/3p!y/&!yL0F!yL&F!%|L@a!#=?+f2O!&1x2Z3Q!t:%013q!+]25B!?68,!t,8`!#>F0_O3O2SZ!%v1/!z1t!x2%!#5c<oO2SZ!8m+$Z!=P5=Z:QZ!$STR5f1!s^2!z11Z!5$@$SZ<!z1,8!xj$!z1;!9ON%Z=!z1=Z!5$FB6!?n/:6!?n/K!wh&Z!#5a,2!yU1!x],!#3?~!v`$!z<+G!#Z4/Z>!%e}<Z4QZ>!#3FS3!s^2!x;'!#385!%er2!#3&@!#725!D[C0!x=64!#3H:4!#3HB!%s%0c!#9M-d!#9M+!tT$d!x/m!%KH$!#8H<4O2SZ!$Td,BU!x<1@!+RA<Z?QZ!$Sv,SZA!x?H:f1!sa2!#8_1\!}T&B!xM,=p+06!:H::Z!$So$SZC!x[>\!x[6i!#b/1Z!$KC$SZE!}x:!:Ha:6!:Ha;!#@L'!%w-/c!#8l-d!#6sm!x\&Z@p+02f!#6R&!w_K!s[$!wb:!wT5p!0DK$!|~1!wI$!v^1p+02g!va:!sB+!vdA0!9Z9'!tJ,63!sc$!#`o,!#4[%p!A<a'p+05Wp+!AR>%\p+!>|{&!$'{9Yd!#~f2dO!$'d1dO2SZFQYdO!#~f,d!#~f-ZF!$'dE5!$'d~+06@O4SZG!$'d75=O4SZH!&|V6=O4QZG!$'a84!$'a%2Qp!>Z1%4D!$'a~!$'a,Yh!w]3hO!$'E1hO2SZ!9Zf1Yh!w]0IQYhO!$'ED5!$'E~!wb'O1SZ!11#%ZH!&x29!4@/$ZJQ2GQXl!$'-'2R!wF+F!$'-~!$'-_!}\&QBS!}C,!#w[A3O2SZKQB!&tIC63!$=W$!~K-!$'/o!#6B&BUp!'cM&e!#;F;BU!t}D4!t}%;!u&'2f!$OYn!%d_%ZDp!'eE&!$`v9X\QZ!&;aQ!u&$2g!sa2!#8_&!%cm4p!0Wu$!#8_/!%cbA!#=&4jO2SZL!#tcB2!$_{+<!#9G3!$_~+!%d0<!wBg@!wG$QZL!tC$!vJ$!{KB7O2QB^!yID!;%}$!vt1O!$#=@8O2QB`!t$D8!t$%?!t,'2j!#~Rk!%c_:!%cR3p+02m!#BX2Mp!'6s%2!$`59XdQZ!7<ZQ!u]$2k!sa2!z~+!%cC3!tg%!z~2!%c8@!uP5nO2SZN!z~D!$_:+@!z~4!$_=+@O!#|cJXfQZN!xmD!;%:$!ue1!&h1%!%]S$p!#B;%30!#B6-C!s['2np!'2&%63!9[S~!9[Sff9!s`-9!slMf6!t@Q!#nH+!s:$!#u1'!Gmk83!'95$s!sJ$!%CR$dQX!HL41WzQUi!HKm0!s9$O3O1fw!DUX$!%74$oQ2fQ!,%q$v!s-$O2QP?O3!&d2%FUO!,J>82fQFVO!,I~-d!sC0!+wY$!,JCGXO!#\J/!KNJ5!&fdwf1!&fV6WUQ1vQFjO1SZOO2SZ!<%\7PaQZPQ2iQPaQ1xQZ!66K'XO!&fV%X!&fV1ZQO4SZ!<%bYZ!<%b-!sk1SZSQ!'3%7Z!<%b7Z!$d3+2QZ!<%b25o!,K}$!#`Wq!#rx$!#r\4h!#`J$!@ub=WhQZ!$^AQ5mf1!s^2!#Ut0Wj!#o/10!up$!#Uq9W!;g7BWj!#trB!@uU:5!@uUMi3r2EnpB113r!&f:-2fQ!,/7$xO2SZU!$es$!,E8&2f!{/&V!,E@&Z!L5m&Z!HwX%ZXQ:!BcK@!#p4,0!}d&!}U~!}U$!}M7]!}M$lO1SZYO2SZ!;&,7PkQZZ!}M$k!}M$Y!}M'YO5O5SZ[O4SZ!;%xYZ[!}:/!;%x0Z]QW!9Y$6Z!;%x7Z!=t|-Z^QZ!;%{26!6Nm$Y|O5!+`an!+68?!'tG3V`!+^X,Z_!sE&!s/>!+`>5{O3SZ`!'u7+SZa!sn=a!s/3!tY/;0!si+!+IH&!s/?!t5=!+S\5!s/4!u@,WQCp!tG+c!sE4!+d&7uQVhO1SZdO1SZ!Hw:$Zf!HVg1ZeO2SZg!s4'dO2SZhO!+^Q'Zi!u,'i!tB<ZgO3SZj!s=&ZhQVi!sg-k!sg'k!sp3!s/?!sSY!t1k!v~'!wiG!s/G!ww5V\QZ`!vB+!+S\&!s/+!sN,_QGx!sN+m!sN3!s/?m!s/4!s\P!t1k!vj~!vj,V!vj,n!sN'n!sN4_!w:/o!sN'o!sW3!s/?!sSY!t1k!vj|!xw~!xw+!z&~!z&~!z&%!ui~!uib!t1P!v>O!#;^>!#;?O!#<WF_!s/j!#=kN!#=Ua!v>~!v>~!v>~!v>2!|nP!#7J'Zf!s/'jQ!#?n/p!sY'p!sY4g!#?w3hO3!#?k0q!sd3!s/?q!s/4!s\P!t1k!#4{|!ui~!uia!t1P!v>~!v>=!u`~!u`=!t1Y!yV~!yV~!yV~!yV~!yV~!yV~!yVm!#;S~!#;SP!+vG~!+vG~!+vG~!+vG~!+vGY!s$~!s$~!s$~!s$~!s$W!+{/F9!+:^,9!+;;19QV6O4!s?/!s+/5Q10f9O2SZr!sl3!sx<1!+{+%!sz;!s+$Vnf4!sv=!t|>!+=9'!+I}/!+dwG!+=&G!+zU%Zs!-E@0Zt!+;j_!+kF$Zs!,Z',W!t6%uO3!+XT/!sG%4aO2SZv!+X_'!tKD!,^wUZ!+lt,ZvQ;J!-Ih+6!t>~!I4]K!,eQ]Z!+o3+X!,${{;QQZ!@K2+Y!wkzv!vS2SZw!t6w!{f+!,g0%ZxQ;GQ!,fx+ZyO6SZz!tID!s=9!s_F!u&9H4O6SZ{!sd+ZwO8O8!ssC!,&VV!ug%!,&V+Zy!x?E!tg-!sH:!,gEIQ!,g@~!,g@'!,j=$VEO4SZ|!zu&!sVFGO4SZ}!z=%!,fhC!,1u+xO1O!<Pb+Z~!sg&!se;!<Q'%O7QVK!~yF!x99!t4&!y6ZZ{!,fTh!v{&!,fTS!w''6!I<UF=O6S[0O8!s$=!,/{d!s+$Ui3s4__x!-hO$!%$8$!,0%&B012b!#xxG!&b8&Q2of9f8O!+jx&7O2!#~j%0f9Q2Nf8!'g4$!,,k,8H!,/u+[!&>E$t!@7|$2f!K{J&!s7$<O2f?O2S[2QVr!sZ-3QVs!s5-!-zE%f=!$;6'!t;-X!s_/5Q8o!s5+!s+/S[6!&R6%8^O2Q[!$&<'!,0w0<!tn%`f<f!54H$1Q1`f!HgD+`!JR]$2!,0w'o!&MK-1x!tg/!$&?%0f>f?O!,1%3>f@O!,1%0fI!u,5!s+h!,0vS3s!sJ$!I>E/!I>#$3|!'%%9dO4S[7O1S[!I,7$S[9Q3|QQ\!s4&:Q2fQ!sG%;Q[8QQ\p!'9x$!+J34mO4S[<!,i_<!sF$=!,i_6!s@$>f;f@fAfFfNfbp!GOo%!FJ:$8p+02=p!+xt%!$D6$np+04^O!@5y$!,2U_O2!s4$!I,j$!$=J$!&id$dQZU!'}f-ZWQ3vQZXO1Q!-,4$YQZ!={X$fQFl!$,J/[?QW\!+?D%[?QW_O3S[@p+02N!+_]iVOQVUf0Q[:!wW%!w@+[=Q[>QQ\fN!vc6!v^4@!v^e!,hg{:pQ:qg03`eS[A!$'$&!<j4&;0!,bF&[A!s<$rQCZQ;!$6d%!,2\I4!s6&Dk!#M:-!-mU;4!+o}$!s\+j!s\1!#M/bBQ!#DM/0!y`%BQCa!#L$72S!sJ+C!#L,L!tP@!t/$[CQ;JO3!,of/!#IO|[B!#IO'T!t6\V8Q;U!+eUP!,MM\!?nz$!@la%[D!u5+!sa?[D!,sU1!#>{`!,GX><!y2$of2f0O2QW5!-zr&f!-z7,Q1GQ;_!,3%&;^f8!+f2%!$dq&H!/L{%H!4m}&!#:K\!,D',[9Q3tQ[;QQ]O2S[EQQ\Q[;Q[<Q[8f@fKf^!+q-$n!,1xg!$<K~!$<K0!-<[M!#[K$!#Yp8!s+-Zr!<w5/!#ZS9!,X&<!#\vA7!#[z0!#[91!s6'2QVn!#[9J!-;<[Zt!#WE~!#6$%VO2S[F!#WPeV8!#V~H!#X6\s!tt'[0!#X6x[!IiB2S[G!#ScC!-?/|!,X`,[GO!#VqE!,Y9~!,Y9[z!vl'!#P0~!,X}%!#P$[C|!#L;+[5!#O4+9O2!?G|&;^f=O2Q[2Q[3Q[4Q[6!sP$!#N16;!?Fs$`f;f=!#N1+!AU$&QVR!#N&'eQ4OQ[!$SG'0f=!,W]/!s;+?O!,Wr9f!=sO,!#:%E!s+M!#Mxj[9Q[EQ[:!#M8-!#H_1[;f;fFfN!#;&%!#HgCH!#;H+!,Wv[[H!,'ju!,ES4!A3l6Dj!#G6iCaQC]!#F~:!y%&3S[I!#F#IV@!~6J!tK%zQCc!tK%!t0+!~,W!v_0!#C$'!;D7$;\!#Z5'!8m%+!$f;$D0QC!D`R'f4O2S[J!,FYB!{&%f0Q[<QQ\Q[8Q[;f@!#B4$!A0D-!#B4~!#B4CQV|Q!,P;5!#Vf$KO2!|K$!%%,64!L#;$!%%p8!2#;$[KQ73fZp+!@wT%!|^$6p+04o!,P#nl!x9+!,P#'Wb!,P#sW4QW6!x;+QafL!x8%!,KqpkQ[?Q!,Kq$W_!,Kq,[LO3O2QW8!sI&[LQ!#3Yj!,`[G!$Pr%c!$?s&W!#UI%O!,`qH!#4A/5!=2S$2QH@!=2Z7G~!#4_l[C!#4_1ZxO3S[M!#TRf!,NI$!srM!#TG\C!#GV'!#SaE!,OYJ!#6V+!@C@2!#Aad!/C^2!#6l23O2Q[!H@T'!,V1'5!#j7$GQ;`f7!#Rf$!,PP$H!6&G,!=3Xb!#>c$!#77%<QQaQ[;f@fL!#RO&:!~/e!,Pg3[@O2QPiO3eQW9!}y+f]Q!,P]'!~L,!,P]+W!4wM%W_!,P]mQW=Q!,Lv0!BGt%[N!t4%[<Q[Nff!#54l!u,jAQ!,IV,[N!txvO4Q!,II,!+|]'Z^Q!#gk$[@O5O1!/8A^W!:1:5JQWf!+aA&!+{v0[OQWg!$oU5[!>uT71v!sf2p+02!/@a26!%\#/YwQYxO2S[!%+D$!%[gz!+5a;f2O5S[!>u4=WmQ[!+5`T1!s^2!%2g'!+5E4!$z'2!+57@!%[>B0!%PD:0O!%[>P[!F+4'!%[>%!NUl+!%y9&!wck4!wh$!uc6!$y]jp!>Jq%[!%&sX!se&!$xa'!sm1S[!7?3%65!+~R:[S!|<:!sp1!t6%!|<25O4O5S[T!%^#<XRQ[!&a3R0f3!s^2!&9585kO2S[!%r-2!|\%!+E39XR!%%}A[U!#4eVu!#4e7v!#4e&!+yW0[VQWw!wO7V!#4e:t!wO3_!wO36!%`2B1O!%`291O!%`2E]!%`2-^!%`21^!|{m!%hJ$!|{5W!|{obO4S[!7BK0[X!|~Pb!|~/!sp2Y!|~&9!,'F&[Z!xX5Y!}%;!ss2[!t<%!x[29!}+%\!%bo<XWQ[!EB-,S[]!}/H4f1!sa2!%mE1!8c,$S[^!|},!+Au$!+s9:!8Bk$S[_!}$=Z:!xKYWQ!#6+Yc!x+-W!7Nj/S[!>-`%6:!#6+;`!}[;P!}[3!>%226:!w~%!Fs<$S[b!#;l95!#;l:5O!%e2O]!%e2-^!#@>m!}\&[\p+02`!#@&&!yzK!s[$!y}:!yo5!|}&!yr0!yd%!v^1p+02a!va:!sB+!vdA012CQWE!tJ0!+]x$a!xR'!<a^/S[c!y\'!s>2d!z^$!<Z^,S[eQ2JQQPQ[!/Vq%68!~~+f!v5'!%fG$_!wu$p!7MZ%2Zf7p!->N&3p+01a!#JOjGQ!,bJ:l!,bJ755!,b38!s=968!,bJ;lO4O1p+01kp!F7:%36p+04<!,bD~!,bD7nO4O1S[g!%e,1[g!%e,1[gO2S[h!%e,0[g!%e,-[hQ[g!%e,/WO!%dl^WMQ!,]Q?6:!u2%!>y=%!wu67!wG;5!2AW$[i!wf:n!&iD,2Lp+!BmX$4@!%e<s!,]?j!+Tr'=Q!,>z'aQ[cQ[dQ[eQ[fO5O2S[j!|m,!#;}9UQ[!&fbC5m!%V:$!}h-!%eMp!#A;&!uC-bQ[[Q[YQ[XQ[Z!uC%!|J$!DEE$!#>B<k!uCD!&_\$!,AN+2`!%ekn!&-y%[ap!B7_&`!&-[;[!@1tQ!u&$2a!sa2!%wL'!&-P3p!#>9$!#9@/!&-E@!#?~X[!>T5,S[!@o77Q`!sO$;!sO/mQ[NO3S[n!#?Y4m!#?Y6[!@JZ,S[op+02!=Q326;!%_\;bO!&0Z8!sB+]p!&0]<!%g\i!&/x&!{N-dQ[oQ[mQ[lQ[n!u<&2b!xV$!{K:X!sf0e!#=?%!#5'5eO4S[!:VU1!#I7$!s;0S[q!#JX%!sS3JQQjQ[!,Mu&<!,VcM61!|s%!zF0O!%i=7X[!uF0f!uF=fO4S[r!uF7!6A40[!,L+&!sS3!#GH=!%qO$[!,Kg&=!ubO!&bm$!~X&p!3ba&!%vKo!}`4K!#P,ngO4S[!7G]C!vZ<g!#P&-!#UO1u!vo&>!#J|;u!#P#:!#UY3g!~K3>!#J|$vp!%y_AZKQ[!ENwQ!%yT%!sa2!#P&1!H'V1!&,q$!%v7$!&3s8K!#Z%AZ?!xEohO4S[!9LP0[x!#7C7z!x+'!sT2y!x+&?!#I0'z!x/5y!x/;!ss2{!tb%!x22?!#7W;f!#7W':!#7W3f!#7W':O!%p5JZ?!#3o/hQ[{Q[yQ[xQ[z!~FH5!~F%!xT0!%pP%!%x]$p+066!t,&j!#4v<jO4S[|!#4v6!s;0S[}!#4v&|!#4vK!Gf9$[!/c`%6A!#4v'!sf'p!&7&0p!%~y%5m!,Y\|!,YNmX!s+$!$Zl/!%pz9!sJ%si3t3Hn!#I6$t!s+$Y!sc-Y!sc:!sJ%s!s2$!,Zi/!sV:L!t;'u3Hcp!s9$ui3v3Hol!s3$v!sd$Ji3w2G!us$3w!us+1!us>K!sLHM!sLCi3x2G!&f/$x!sREy2G2!sR$y!sREz2G!0Nh$z!sR?2!sR${2Hb!v+${!sX$Di3|3B!0U^%|!t9E}3B!0U]%}!v4G!0R{3!sL9F!sLHG!sLHH!u;E~2B!/Tm$~!sxH!xnDi402B5pB0140!sxHI!sLHJ!z\~!z\0!y0$413HszpB2141!%o7<fv!#uG'0fuO!6f?;?!4SA&!%oBb?:!#AHB?!?y?&??!-#D$[!7X[+2S\0!#7'$4N!$&+$\1!#A55\!+:>3!sh'f!9b024N!0E00?;Q[~O!0E$<?!;x8+?!;x8Efv!,X^'!Lsc/!,eH~!,eH+!w3%!,eH9[~Q?;O2S\!wL6hQ?HQ\2Q2iQ?HQ1xQ?;O3O3!v\%fv!%}b1\3O4S\4!#FiWQ\3!#Fg,!sk1S\5Q!xN95!#AT6?!#Rf,Q\3!xW8!0DS~!0DS2!<t5%!#Ef3I!8`q$\!;wr=I2Q\!;wrRLf1!s^2!#{484GO2S\!;wr2!<x#%!#q58I!8`qB\!;wrCM!#nK9!s?%O!%~3GepB2134!#>y,4!#>y9!sJ%si423Eu!s9$42i433Es2!s3$!$EI$Mi445Hgok!t0$44!#8fD54Her!sT%5!sTE63Hm!sS%6!#7UB!uD$3f0O1n10212s12301021112x1112Bp!#As'23i474Efd!uO%7i483Em!s3%8i494Hsz!tE%9i4:3Hs!s3%!0o4+!#DH9i4;3H!uT&;!sSE<2E6!sR$<i4=2E!#;v$=!s^E>2E4!sR$>!sRE?2E!wq$4?!sRE@2E!u2%@!w`EA2E!yr$4A!sRC!srEB4Hr!'7C$4B!sTEC4Hrd!sT%C!sTED3mo!sS%Di4E2!x8&EO!Fgr7!AW3FQ9Tp!AW45!L$%$!AW0%!L$+$!+XK$9WQ9[!#nh%vQ9[O1S\!4fH&!1{v1!L%Q54f3O4!An;1Q\8QDs!1#2;!sl65f4!sl-!?W~4!#374QDvQDx!K~^&!#N;$!0vo+0!K~Y2!sF$TO!|/%!#M]%O7!w%-!B6xQ!B4131!B6x28!#BH'!#59-9f0O1QC4QD\!u2'|O:i4F4Hsz0!~>$F!s<$t!K/F9t!#5M&G4Ha!P|]$4GpB!0xa/!&Ao>?!sLH!|nD!sL$A!sLHB!sLHC!sLHD!sLH!#L0~!#L0Yp!#Jb~!#Jb]!sL%i4H4Her!yd%!#NLD4I3Hm!sS%I!t/Ci4J3Eu!{@%!wd&i4K3Ep!sf%K!zMHF!sLHG!sLH!wq~!wq[i4L4Efd!v0%L!sTEM3E!wE&M!xtii4N4Hsz!#;v$Ni4O4Hlr!s4%O!vsCi4P4Hr!BG;$4P!sTEQ4Hrd!sT%!'NrH!#6=%!#7\%>O:i4R2Hr!yh$Ri4S3Hlo!s3$Si4T4Hrd!z'%Tp!x6$i4U2A!#@G$U!xB~!xB4pB!#\OG4V2A!v'%V!wkC!tF%i4W4Hgok!sZ$W!t-EX3Her!sS$X!yBkY3Hrd!sy$Yi4Z3Hf!s3%Z!xjE[3Hrf!sS$[!sS?212Ti4\3H!u]&\i4]2Ho!s2$]!t4C!#dWNi4^3mo!wF%!$^}$!#BV/36!#V3&iQ2wO1QEEQ3!85x-001Q3?!#K|%2@!wn-!ARb$dQ2v!'M;%!$WO8f7O2S\!G&j-\:!#Z_4?O!P};eCfBQE!CMJ%O2S\;!tv$!|k&S\!Q'/qDf!CVx5g!#Rs$!F~P=1gQ\!Q'/O@f1!s[2!#Rp02!'a$-fCfBf3O4S\>!#R`51!0^~B2q!#R`>f!CVO7!s<%O2S\?!#R]DS\@!wI&\;!xn,2!QXomg!Q''&!xQf!QA`62!'d=,2q!&h</\A!$Th<2qQ\!=M+NfAf3!s[2!xe'!QAR/!$TG2!QAD@Q<M!$R7<!QAE2!$R4$!QAE:!$R1+!Jra$IQ17f!#3]$!w=cHfG!#3B%>O2S\B!PzP&!x@fIf!9ki43!$Rn,3W!x@1C!$O|<3WQ\!M_NOEf1!s[2!~#13!+W8-fHf!9kZ:3!9kZB3FQXY!}}>!9kX7fF!$L~C2!wFeGfFQ3>fCf4O=g03aQS\D!x^$\BfEfD!-zH+!$He@mQ!0=BF!%6~E!0='+!0<T9!$lo$!#eh'!0<?/!B5T$!B5`/S\Ef0O9!#=>-i4_2!LlA$4!'c:A4_!#6/-!#==-\<!#==+9\O!150,\!G@#2!#lU%rQ1`Q8;!M^R>!3`g%!%^$%!si%!M^DJ7O!Map27!#he1!N5Zz!BO`~!BO`2f!:#_%\FO!B0w-f!BOZ~!BOZ/!tG%p!tG1!#ll>!#C@0!s422!D+5R!s<$!QW44\@!#Zw&@!#Za9!#DV$s!#wX=<!#>/f@f?QX!AdL%!#?T0S\G!|@,1cO1g03c3S\H!{@;Q1EQ<<O7g03d>S\I!sN=!|t51!|t?4!|t/!s~?!}1K4O!BBL1qf0Q!uO?5f1O7S\J!xn0!Qo'%!xn&9!sgB4O7!~;>!vtA27O7S\KQ!vrD!~s%!vAB!#30A!tYB>O7S\L!#3S+!=ti%!s9,C!shB!#3hs!:GF%\!I$~0fDO!xU$!#3h&!zNJ2_Q2cQ\!>`[215Q\!Lr[$9!xXB!#4ns!I&%0!uM%!#4nu!#<_$>O9!#4n7!s<2Q!#OmoAf!?]{4\!A3o$\N!#Om<\9Q\!-=pNf=f1!s[2!#{_1!?bp-f@f!?]4:\!A3YB1!DK$?f!?]#7f>!#{FJS\OO5!DW},\GQ1I!#5JC?Q<;O8Q!sb$!sn$!-`/$!#:U$!#XX$!L6}$0!1]z$!R-92!/;1+!R-92!u\$!vb+!-9`%\PQ1?f8Q1Af9!%G^,!vc$!R-$?7!t9-f:O8!#Xc6R!#XY-Q!#;`4:!#;`f>f=Q1R!#XY+R!#;c0S!{jq?f!-%R5R!{j%!''N=1RQ\!QA%O;f1!s[2!{j'\P!{_&>f!:l[:1!%$;$S\U!{b>!%0C?f!:l[7f!:lXKS\V!w;&\!P=j'7f2f;!x`g!wJ$R!#XKm@f!Hm95RQ\QO5S\W!#X8<1RQ\!1$d+6S\X!xGE<f3!s^2!xG4?f>!#X;3!x9/\!${c%\Y!x$0!#X%%=!#X%7=!#X%C=!#X%'>!x%$!#c%f1R!#WwmDfCQ\W!#WL+!w4G@!|U&!w48!#ao1!w%%\YQ!#`l61!#UpmBfAQ1Rf>f4O=Q\D!vH'@f?!#Uk,!#Sd4p!#S^`S!#9tF=Q1RO8Q\V!#9t=i4`1on10114`!$4a&001f3f2!tk$4!s_=a2s!tu%!%ej$Si4b1!#mY$bi4c1C!s1$ci4d1Y!s1$d!sM$Hg03eJ!w;6!vw'!wC?!y$2!-d5~!-d59!#Zz&Eeo").
Qed.


(* ------------------------------------------------------------------------- *)
(* The rows as MApiS states them with their size premises                    *)
(* ------------------------------------------------------------------------- *)

Lemma gzread_row : gzread_s dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                     d_end i_init2 i_inflate i_reset i_end gfuel.
Proof. exact gzread_m. Qed.

Lemma gzfread_row : gzfread_s dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                      d_end i_init2 i_inflate i_reset i_end gfuel.
Proof. exact gzfread_m. Qed.

Lemma gzgets_row : gzgets_s dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset d_params
                     d_end i_init2 i_inflate i_reset i_end gfuel.
Proof. exact gzgets_m. Qed.

(* ------------------------------------------------------------------------- *)
(* gzseek                                                                    *)
(* ------------------------------------------------------------------------- *)

(** obound counts a pending seek's zeros: a new skip of [j] zeros costs at most what the call's [k]
    and the old skip pay for ([obound_skp] with [wcost k = DW * k + 9 * FK]). *)
Hypothesis OB_SEEK2 : forall (g : G) k j, 0 <= k -> 0 <= j <= k + (if g_seek g =? 0 then 0 else g_skip g) ->
  obound (set_skip j (set_seek 1 g)) <= obound g + wcost k.

(** The record's projections over its setters, on the goal only. *)
Local Ltac prj :=
  cbn [g_self g_x g_mode g_fd g_path g_size g_want g_in g_out g_direct g_how g_start g_eof g_past
       g_level g_strategy g_reset g_skip g_seek g_err g_msg g_strm g_junk g_again x_have x_next x_pos s_src s_ain s_nout
       s_aout s_z
       set_x set_mode set_fd set_size set_want set_in set_out set_direct set_how set_start set_eof set_past
       set_level set_strategy set_reset set_skip set_seek set_err set_msg set_strm set_have set_xnext set_pos set_src
       set_ain set_nout set_aout set_z set_inb set_outb set_skip14 set_junk set_again PRead.pr_upd].

Lemma upd0 : forall g : G, PRead.pr_upd g 0 = g.
Proof.
  intros g. unfold PRead.pr_upd. rewrite !Z.add_0_r, Z.sub_0_r.
  destruct g as [s [h n p] ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ?]. reflexivity.
Qed.

(** gzseek stores the skip with [set_skip14] (the ghost seek follows it). *)
Lemma hblk_skip14 : forall (g : G) j, hblk (Some (set_skip14 j g)) = hblk (Some g).
Proof. intros g j. rewrite !hblk_eq. reflexivity. Qed.

Lemma used_skip14 : forall (g : G) j, gz_used (set_skip14 j g) = x_pos (g_x g) + j.
Proof.
  intros g j. unfold gz_used. change (x_pos (g_x (set_skip14 j g))) with (x_pos (g_x g)).
  change (g_seek (set_skip14 j g)) with (if j =? 0 then 0 else 1). change (g_skip (set_skip14 j g)) with j.
  destruct (Z.eqb_spec j 0) as [E|E]; cbn [Z.eqb]; lia.
Qed.

Lemma rfacts_skip14 : forall (g : G) j, rfacts g -> 0 <= j < 2 ^ 63 -> rfacts (set_skip14 j g).
Proof.
  intros g j (Hm & Her & Hok & Hsrc & Hio & Hz) Hj.
  split; [exact Hm|]. split; [exact Her|].
  split.
  { unfold gz_ok in *.
    destruct Hok as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                     H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26).
    refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
           (conj H12 (conj H13 (conj H14 (conj H15 (conj _ (conj _ (conj H18 (conj H19 (conj H20 (conj H21
           (conj H22 (conj H23 (conj H24 (conj H25 H26))))))))))))))))))))))))).
    - change (0 <= j < 2 ^ 63). exact Hj.
    - reflexivity. }
  split; [exact Hsrc|]. split; [exact Hio| exact Hz].
Qed.

(** A read handle with a skip stored, at [h_own]. *)
Lemma rd_skip14_own : forall Y C (g : G) j s mo, h_own Y C (Some g) s mo -> g_mode g = GZ_READ -> 0 <= j < 2 ^ 63 ->
  h_own Y C (Some (set_skip14 j g)) s mo.
Proof.
  intros Y C g j s mo (Ho & Hok) Hm Hj. destruct (rfacts_of_h_ok s g C Hok Hm) as (Hrf & Hfd & Hrd).
  apply (h_own_rd Y C g _ s mo (rfacts_skip14 g j Hrf Hj) eq_refl Hfd);
    [rewrite hblk_skip14; exact Ho| exact Hrd| exact (offb_of_h_ok s g C Hok Hm)].
Qed.

(** [OB_SEEK2] for 1.4's store: a skip of 0 clears the seek ([ob_unseek]). *)
Lemma ob_skip14 : forall (g : G) k j, 0 <= k -> 0 <= j <= k + (if g_seek g =? 0 then 0 else g_skip g) ->
  obound (set_skip14 j g) <= obound g + wcost k.
Proof.
  intros g k j Hk Hj. unfold set_skip14.
  destruct (Z.eqb_spec j 0) as [E|E].
  - subst j. pose proof (OB_SEEK2 g k 0 Hk Hj) as H1.
    pose proof (ob_unseek _ _ OBL (set_skip 0 (set_seek 1 g)) ltac:(cbn; lia)) as H2.
    change (obound (set_seek 0 (set_skip 0 (set_seek 1 g))) <= obound g + wcost k). lia.
  - change (obound (set_skip j (set_seek 1 g)) <= obound g + wcost k). exact (OB_SEEK2 g k j Hk Hj).
Qed.

(** The row's post, the handle changed only in x and its pending seek, the ghost as it was. *)
Lemma row_post4 : forall Y C (g g' : G) k p s0 s mo (r : Z),
  h_own Y C (Some g') s mo -> gz_step (Some g) (Some g') k -> w_grow obound wcost s0 s (Some g) (Some g') k ->
  gmove (g_fd g) p s0 s ->
  h_own Y C (hd1 (Some g) (Some g', r)) s mo /\ gz_step (Some g) (hd1 (Some g) (Some g', r)) k
  /\ w_grow obound wcost s0 s (Some g) (hd1 (Some g) (Some g', r)) k
  /\ (forall g0, Some g = Some g0 -> gmove (g_fd g0) p s0 s)
  /\ (Some g = None -> hd1 (Some g) (Some g', r) = None /\ gs_fds s = gs_fds s0 /\ gs_fs s = gs_fs s0).
Proof.
  intros Y C g g' k p s0 s mo r H1 H2 H3 H4. split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
  split; [intros g0 E; injection E as <-; exact H4| intros E; discriminate E].
Qed.

(** zlib 1.4: [ml_h_ok_xs] with the seek law, junk and again. *)
Lemma seek_post14 : forall Y C (g g' : G) k p s0 mo, 0 <= k ->
  own_g (hblk (Some g) ++ Y) s0 mo -> h_ok dsinv obound s0 (Some g) C -> MLib.ml_rel g g' ->
  0 <= x_have (g_x g') < 2 ^ 31 -> 0 <= x_next (g_x g') <= 2 * g_size g -> - POS_MAX <= x_pos (g_x g') <= POS_MAX ->
  g_seek g' = (if g_skip g' =? 0 then 0 else 1) -> 0 <= g_skip g' < 2 ^ 63 ->
  (g_mode g = GZ_READ -> x_have (g_x g') <> 0 -> x_next (g_x g') + x_have (g_x g') = 2 * g_size g) ->
  (g_mode g = GZ_WRITE -> x_next (g_x g') = x_next (g_x g) /\ 0 <= x_pos (g_x g') /\ obound g' <= obound g + wcost k) ->
  g_junk g' = g_junk g -> g_again g' = g_again g ->
  gz_used g' <= Z.max 0 (gz_used g) + k -> Z.min 0 (x_pos (g_x g)) - 1 <= x_pos (g_x g') ->
  w_cap obound wcost s0 (Some g) k C ->
  h_own Y C (Some g') s0 mo /\ gz_step (Some g) (Some g') k /\ w_grow obound wcost s0 s0 (Some g) (Some g') k
  /\ gmove (g_fd g) p s0 s0.
Proof.
  intros Y C g g' k p s0 mo Hk Ho Hok R Hh Hn Hp Hse Hsk HRd HWr Hj Hag Hu Hlo Hcap.
  pose proof R as (_ & Em & Efd & _).
  split.
  { split; [rewrite (MLib.ml_rel_blk dblocks iblocks g g' R); exact Ho|].
    refine (MLib.ml_h_ok_xs dsinv obound s0 g g' C Hok R Hh Hn Hp Hse Hsk HRd _ Hj Hag).
    intros Hw. destruct (HWr Hw) as (W1 & W2 & W3). split; [exact W1|]. split; [exact W2|].
    pose proof (Hcap g eq_refl Hw). lia. }
  split.
  { split; [intros E; discriminate E|]. intros g0 g1 E1 E2. injection E1 as <-. injection E2 as <-.
    split; [exact Em|]. split; [exact Efd|]. split; assumption. }
  split; [| apply gmove_refl].
  intros g0 g1 E1 E2 Hw. injection E1 as <-. injection E2 as <-. rewrite Efd.
  destruct (HWr Hw) as (_ & _ & W3). lia.
Qed.

(** gzseek forward on a write handle: the offset becomes a pending skip of zeros. *)
Lemma seek_wskip_post14 : forall Y C (g : G) k j p s0 mo, 0 <= k -> g_mode g = GZ_WRITE ->
  own_g (hblk (Some g) ++ Y) s0 mo -> h_ok dsinv obound s0 (Some g) C -> w_cap obound wcost s0 (Some g) k C ->
  0 <= j <= k + (if g_seek g =? 0 then 0 else g_skip g) -> j < 2 ^ 63 -> x_pos (g_x g) + j <= Z.max 0 (gz_used g) + k ->
  h_own Y C (Some (set_skip14 j g)) s0 mo /\ gz_step (Some g) (Some (set_skip14 j g)) k
  /\ w_grow obound wcost s0 s0 (Some g) (Some (set_skip14 j g)) k /\ gmove (g_fd g) p s0 s0.
Proof.
  intros Y C g k j p s0 mo Hk Hw Ho Hok Hcap Hj Hj63 Hu.
  destruct (h_ok_Some _ _ _ _ _ Hok) as (_ & _ & _ & _ & Hgok & Hz & _).
  pose proof Hgok as (G1 & G2 & G3 & _).
  apply (seek_post14 Y C g _ k p s0 mo Hk Ho Hok); try exact Hcap.
  - unfold MLib.ml_rel. prj. repeat split.
  - exact G1.
  - exact G2.
  - exact G3.
  - reflexivity.
  - change (0 <= j < 2 ^ 63). lia.
  - intros Hr. rewrite Hw in Hr. discriminate Hr.
  - intros _. split; [reflexivity|]. split; [exact (proj1 (proj2 (proj2 (proj2 (proj2 Hz)))) Hw)|].
    exact (ob_skip14 g k j Hk Hj).
  - reflexivity.
  - reflexivity.
  - rewrite used_skip14. exact Hu.
  - change (Z.min 0 (x_pos (g_x g)) - 1 <= x_pos (g_x g)). lia.
Qed.

(** gzseek forward on a read handle: [n] bytes skipped out of [out], then the rest ([j]) stored as the skip. *)
Lemma seek_rfwd_post14 : forall Y C (g : G) k n j p s0 mo, 0 <= k -> g_mode g = GZ_READ ->
  own_g (hblk (Some g) ++ Y) s0 mo -> h_ok dsinv obound s0 (Some g) C -> w_cap obound wcost s0 (Some g) k C ->
  0 <= n <= x_have (g_x g) -> 0 <= j < 2 ^ 63 -> x_pos (g_x g) + n + j <= Z.max 0 (gz_used g) + k ->
  x_pos (g_x g) + n <= POS_MAX ->
  h_own Y C (Some (set_skip14 j (PRead.pr_upd g n))) s0 mo
  /\ gz_step (Some g) (Some (set_skip14 j (PRead.pr_upd g n))) k
  /\ w_grow obound wcost s0 s0 (Some g) (Some (set_skip14 j (PRead.pr_upd g n))) k /\ gmove (g_fd g) p s0 s0.
Proof.
  ltac2:(KReplay.run1z (kr_t_MRead ()) [] "#'ihp%1p%2p%3p%4p%5p%6p%7p%8p'2g00\_S10g00j:S11O1g004^S12g0000g001>S13p,2DSp,2ISO3S14Q12!s%%g00kFg00l6g013Pg00D^S15g006JS16f5O2g004DS17!sT%>IS18Q!sw/f7O4g00?WS19O3g01iNp,4CE__g01jZQ11g01k7!sW,p,7dblocksp,7i!s0%g00QCS1:Q14f8O2O5f:O3f3f2O4g01lE!sd/5dsinvp,5ISI__p,6oboundf4Q!sf%9O2f:O8g0115!s^/!sN&p,5wcostf5!sV&:O2f9f;O8g00=nS1;Q15Q16f9O2S1<Q15f9g00hRS1=g00gGS1>!uw1;O4O1O2O2Q1;Q1<g00GVS1?!s]$IAS1@g00I^S1Ag00J<S1Bg008TS1CO1O1S1DQ!s@%aS1EQ!s%0!sG$O1S1FO1S1GO1S1HO1S1IO2S1J!t@%5g01f;S1KQ1Kg00f:S1LQ!tp3=O4O1f;!v7$2!sO$33:S1MQ16g02o`S1N!sW52f<!t1&Q1KQ!s|6>!s|$<O2g02>gS1OO2g03f\!wsG:f?f@f5O9Q1;g00CKS1P!t+1?O4!sB$3goS1Q!sB90@fS1R!sB:_[S1SQ!zw$Q!zr3?O4S1TQ19O3!sH'Tg03iBS1UO3!x8$g00B9S1V!td:jRS1W!u`=f?O5g03k`S1X!zC6!uv%O6O2!s$,!yT$!u{2@!t=$Q!uv3!s='R!s=9!ul;@O4S1Y!ul0YQ!ug+Q!ub3!su'!u]?@O5Q!uX9;f@fA!uX/!vV$14FS1Z!#3#%!s]/!~r5!yS=CfB!}r%g03m0S1[!zV2g03nBS1\!s=1Af?O5O5O2S1]f<f;O=!t`%:IS1^!sQ0!~w&AO2S1_Q1]f@O6!sR%;]S1`!ud6!#3['<f<Q!sZ'9g01<kS1ag00[3S1b!t^2O4f=f<f<O4!v?%f0!xn4B!xn9C!xn9C!xnBCO4S1c!xn0c!xn>C!xnFC!xn<>fCfD!xn2!u?4D!u?9D!u?BDO4S1d!u?0d!u?>D!u?FD!u?<?fDfE!u?,!sp$!{$cGfF!y{%Q!z{3BQ!zv3EfC!zv'ef@f?!zv$Q!zq9EO2S1fQ1efD!zq$Q!zlA@f@Q!sU'9Q1aQ!zb3EO4fAf@f@!zb/!x22F!x29G!x2BGO4S1g!x20g!x2>G!x2FG!x2<BfGfH!x22!t~2H!t~BHO4S1h!t~0h!t~>H!t~FH!t~<CfHfI!t~'!z0hKfJ!z0:F!z04IfG!z0'ifDfC!z0?IO2S1jQ1ifH!z0GDfDQ!sU'!z08IO4fEfDfD!z0/!wq2J!wqBKO4S1k!wq0k!wq>K!wqFK!wq<FfKfL!wq0!te;LO4S1l!te0l!te>L!teFL!te<GfLfM!te%!yVhOfN!yV:J!yV4MfK!yV'mfHfG!yV?MO2S1nQ1mfL!yVGHfHQ!sU'!yV8MO4fIfHfH!yV/!wX;NO4S1o!wX0o!wX>O!wXFO!wX<JfOfP!wX-!t'2P!t'FP!t'<KfPfQO6!x[jSfR!x[:N!x[4QfO!x['pfLfK!x[?QO2S1qQ1pfP!x[GLfLQ!sU'!x[8QO4fMfLfL!x[/!vv2R!vvFS!vv<NfSfT!vv+!sj?T!sj<OfTfU!uf&!w`cWfV!w`:R!w`4UfS!w`'rfPfO!w`?UO2S1sQ1rfT!w`GPfPQ!sU'!w`8UO4fQfPfP!w`/!v]?V!v]<RfWfXO6f5!xI4X!xI&!#T`%Q1=!#QZ3YO4S1tO1S1uO2Q1?Q1uQ1@Q1DQ1AQ!#SY$vO2S1w!}M+!ss&g01bUS1xQ!sd%yO!#Rg$yg01[CS1zQ1Dg005<S1{!t@6|O2S1}!sz0g02>JS1~Q1OO1Q1L!t#%20!t#%20Q1O!sV&g02ajS21!#4]3YO4S22O1Q1;Q21!w:4YO4!sB%!v/,|!uk&|Q!uX4AQ1B!s%'!#W0$23O1S24O1S25g00^MS26!tO67!u$&7!sj1!s%5H!#We$!s$1S28!tW'21g00`5S29!u>:!sG$aES2:!u_Bg00H2S2;!t|6<!ux%2<Q!#Y$&!s~%22mS2=!tG>2c=S2>!sG?dKS2?!sG?eZS2@!sG?flS2A!uREc^S2B!uR6C!uR&C!uR-17!#`7$dlS2D!sZ4g01D=S2E!sJ$1C`S2F!se$6O2!yF$A!xz$n010!s#$20000O3!t~'1KLS2G!t~D21`S2H!sJ,g00;RS2I!u86JO3S2K!u=&K!}P-!yX$24!yH%LO1S2MO2S2N!}]52h;S2O!t#,Q!s{%P!zd&PQ!}>1!s^,iIS2Q!s^4R!t[&RQ!t;%g003kS2!#?$&22Q19O3O1!t'$!se0!uV2ZO4O3Q1z!uH${!sB4S2TO2O2pB1000!zU&!#@5'|Q16!t3%!x<%2jWS2U!w{%XhS2VQ13g02kcS2W!tD5!ud$zQ!xT$Q2F!#3M3ZO4Q19O2S2X!x`'Q1D!xc1Q!tm$3!tm%!#4B$loS2Y!x24!v6'U!s+$!tg%1Z6S2Z!tgCX!xZ'!z04!tK68HS2[!v:$!x8%?Q16f!vV$?f0!#47/2L!#3s'2S2\O2i201cpB0120S2]g02AkS2^Q13Q10Q12O1g00]?S2_!{?53S2`!{e%1?!uY'`O2Q2MO2!{x%O8S2a!{x6O2!s$Q!t2$!#>[b\f[!#>[9W!#>[3ZfX!#>[%2bfUfT!#>[>ZO2S2cQ2bfY!#>[FUfUQ!sU'!#>[7ZO4fVfUfU!#>[-!#=[=[O4O1S2d!}Q&d!#:k46Q1x!s]4\O4S2eO1S2f!~k&f!}F:!sP$gO2S2h!t#2!#=E+!sp%i!sp&i!#=E+Q!#=@5!sw$j!#=@;\!#=@32g!uS&g!uS425Q!#<v2!t,$k!tY&kQ!#<A-Q!#<<2!t:+21Q!#<72!tV6;!t86l!tj&l!#<2/Q!#<,2!t80>!sB>?!sB>@!sB>A!u4DB!u46m!u4&m!#;l2Q!#;g2\O4!#64+2m!#;]HQ!#;X2!te6!#;S,!#8v3!tr$nO3S2o!tw&oQ!#;-4Q!#;%0!sV$p!xo&pQ!zu1!sY+Q!sY4q!t1&q!t1'!#:w+j!#:wJ]O4S2rO3S2s!|]:!sH$tO2S2u!#;$92g!#;$/!#95-Q!#:q2]!#:qE!t@$v!#:t%w!#:t=t!#9O/Q!#:o2\!#:o6Q!#:j2!t`5w!#:j=!tA3[!sX$]Q!#9z/Q!#9u2\!#9u$x!#9u2x!#9u+Q!#9p2\!#9p[!#6D=!vy$yO1S2z!z-&zQ2uO!#5};!sQ${!sQ&{!#5}02v!#5i;]!|D5t!zk&t!#5iF!tu$|!tE&|!#5i@]!#5i=]!#5iC!t8$}!tj&}!#5i@]!#5i=]!#5i=]!#5i=]!#5i=]!#5iC!u4$~!u4&~!#5iC]!#5i/~!#5iY]!#5iArO3S3!#CT$Q30!#5UD!sV$1!x[%31!zM2!sY+s!u\&s!#5C4v!#5CJ^!#I<=^O4S3!|R$!#5:8t!#5:L^!#5:E^!#I,&33!#57<!t^$!#57=]!#57G!t]433!#57<!tA4!#57H]O4O3S34!#57134!#57=]!#57T!t'$!#H#b`f_!#H#9[!#H#3^f\!#H#%35fYfX!#H#>^O2S36Q35f]!#H#FYfYQ!sU'!#H#7^O4fZfYfY!#H#7!#8&4_O4O1S3!#Zp%37!{O:_!su'!|n-!#]^,!s{2`!s{%8!s{&8!#GP@`O4S39!#8e;`!#3@3!tk3!sg$:!#3B%:!#8yF!sX$;!tm&;!#8y@`!#8y=`!#8yC!t8$!#\p%3<!#8y@`!#8y=`!#8y=`!#8y=`!#8y=`!#8yC!u4$=!u4&=!#8yC`!#8y-3=!#8yY`!#8yAI!tr6>O3S3?!tw&?!#95C!sV%@!xo&@!{[&3:!{J1!sa+Q!sa4A!t9&A!#9O339!#9OJaO4S3BO3S3C!}+:!sH$DO2S3E!#9X93:!#9XLa!#9XE!t@$F!#9[%G!#9[=D!#9[@`!#9[G!t`43G!#9[=D!#9[W`!#9[$H!#9[2H!#9[=`!#9[Y!#5nBa!#5n$I!z6&I!#5n03F!#5Z;a!{y43D!z@&D!#5FF!xE$J!tE&J!#5F@a!#5F=a!#5FC!t8$!#fM%3K!#5F@a!#5F=a!#5F=a!#5F=a!#5F=a!#5FC!u4$L!u4&L!#5FCa!#5F/L!#5FYa!#5F@!#3%$M!tc&M!#52D!sV$N!x[&NQ3EO!#5&53!#mP%3C!#4p4F!#4pJb!#GA=bO4S3!{E$!#4g8D!#4gLb!#4gEb!#GA'P!#4d=O!#4d@a!#4dG!t]43P!#4d=O!#4dWa!#4d$Q!#4d2Q!#4d=a!#4dR!t%$!#G?bdfc!#G?9_!#G?3bf`!#G?&Rf]f\!#G?>bO2S3SQ3Rfa!#G?F]f]Q!sU'!#G?7bO4f^f]f]!#G?4!#7W<c!#7W$T!|[&T!#FG@dO4S3U!#7k;d!~F4!|B3!sg$V!}O&V!#8#F!sX$W!tm&W!#8#@d!#8#=d!#8#C!t8$X!tj&X!#8#@d!#8#=d!#8#=d!#8#=d!#8#=d!#8#C!u4$Y!u4&Y!#8#Cd!#8#/Y!#8#Yd!#8#@!#6L2!tr$ZO3S3[!tw&[!#8;D!sV$\!xo&\!#FG&V!~?-!sa/Q!sa4]!t9&]!#8U4U!#8UJeO4S3^!#8X;!sE$_O!#8X;V!#8XLe!#8XEe!#8X'`!#8X=_!#8X@d!#8XG!t]$S3a!t`/3`!#8[=_!#8[Wd!#8[$b!#8[2b!#8[=d!#8[RfJf]!zl&!#]U':!x76cg01HTS3d!t\&!x2%cg00bRS3e!s</!#4/2!sf$f!x\$S3g!xp-_!s:&hO1S3i!t^%!tX03fg0086S3j!vu$O3Q1SQ3g!sD+!w6'O3O!~61!#B#/!za$6!tp&!u[+=!ts6k!sN&!t,%k!t,/!zz0!#zH5e!~S%!{8/1K!#Yp6fO4S3lO1Q1=Q3lO1S3m!y^%!|Q6!sR$n!yS11SQ3h!v`,!#8h2!u>$o!$E^'!$%g%Q3!#si%3o!$090F!$%e%3p!v`+!#:A$b!{Y6!v_1G!tG6qg01LYS3r!wq%!tt&qg024:S3s!s<31_nS3t!w8,qg01MeS3uO3S3v!y#,!ug$g0099!t?,O2S3wg00:GS3x!x]-!#4T2!vb$yO3g025M!se1z!vv/3ig026[S3{!sF$!ss%17Q3wQ!t-@g!}\%|g00<!#@9,f0O3S3}O3i211ipB0121!#5`&!$-W$75S3~!#4r5!~~'1!wU,f0O2Q2\O2!$-K%40Q3a!{71g006hS41!w[542Q!|N-!w/$42!zh%!v{%v!|G-=!v[54!#hC'O3S4!#5v':!sP65Q3eO3S46!u`,!sS%a!u^6!tO$!s$?!z,045Q!#4&&46Q!#3r;!tU$7!#3^$48!#3r,n!s:&9O1S4:!t/77!vE/SQ48!s?,!#3mGy!#3m64!s:&44!#;E2m!#33FgO4S4;!#33$4;O1!#30;gO4!#3,349!us,!#3,2!vF$<!#3,34!#c9%4<Q!~pCf!~pD!t2$=Q!~k14=Q!~f14=Q!~a-4=Q!~\$4>!wi,!u>%3wQ3|Q!}j14:Q!}eShO4O3Q3}O3!}J4Q!}E3f!}E/40!#>L9!v#$!xe31!v%6?!}>5?!}>-4>Q!}><gO4!zC,!sJ':!sJ53eO3!}2Bf!}2F!tW$!#P0bifh!#P09d!#P03gfe!#P0%4@fbfa!#P0>gO2S4AQ4@ff!#P0FbfbQ!sU'!#P07gO4fcfb!#U6&!$[>0!w'3hO4S4BQ!#A=04BQ!#A8@h!w:&!#?$,{!sH9!#CC&!|g1!su2iO4S4C!#4]0!tX&C!#@P-4C!#4hG!|13i!#Z}$!#AhB!tT$D!t>0D!#AhNi!#AhJjO4S4E!#5[%EO1S4F!#5^;!sR$G!#5a3!w;9!u8$H!#8g%I!u;'H!#6'3!sN$J!#6'4J!#6'%J!#6'Ci!#6'C!t2$K!#6'2K!#6'2K!#6'/K!#6'%L!yK,!u>%!#5\B!vE$MO3!#6N12SQ4IO1!#6SSkO4O3S4N!#6VIi!#6VGi!#6VE!vT$O!#6V4O!#6V-LQ!#6V;!u~$P!#@n-Q!sP':!sP4!#6\Fi!#6\J!~:;!t`$R!~:8R!|z0R!~:H!xS$!#?|4P!#?|%Q!}]24F!}GGkO4S4S!}G&S!#?|=k!#?|5!t7&G!},&T!s7,!},3!v%$U!},5U!},&U!},Dj!},D!t2$V!},3V!},3V!},0V!},&W!x>,!u>%3wQ4N!|b6T!|bVl!#@7Mj!|_Hj!|_F!v-$X!|_5X!|_/W!|_=k!#@7Ek!|YIj!|YD!tU$!#@5bmfl!#@59h!#@53kfi!#@5&Yfffe!#@5>kO2S4ZQ4Yfj!#@5FfffQ!sU'!#@57kO4fgff!#EE%!#@529!yS4S4[!#3L7[!#3L/[!#>`Wm!#>`HmO4S4\!t>0\!#>`Nm!#>`JnO4S4]!#4?%]O1S4^!#4B;!sR$_!#>`I!u8$`!#4Y%a!u;'`!#4Y3!sN$b!#4Y4b!#4Y%b!#4YCm!#4YC!t2$c!#4Y2c!#4Y2c!#4Y/c!#4Y%d!|@,!u>%!#4,B!vE$e!#>`7a!#4|Uo!#>`$f!#5#Im!#5#Gm!#5#E!vT$g!#5#4g!#5#-dQ!#5#;!u~$h!#>`-i!sP':!sP4!#5,Fm!#5,H!};5!wT$!#=a4h!#=a%i!|^24^!|HGoO4S4j!|H&j!#=a=o!#=a<!#fE%4k!s7,!|-3!vd$l!|-5!$[f%4l!|-Dn!|-D!t2$m!|-3m!|-3m!|-0m!|-&n!|--k!{7&4f!{c6k!{cVpO4S4o!#=dKn!{cHn!{cF!v1$p!{c5p!{c/n!{c=o!#=dEo!{]In!{]B!tS$!#=bbqfp!#=b9l!#=b3ofm!#=b&qfjfi!#=b>oO2S4rQ4qfn!#=bFjfjQ!sU'!#=b7oO4fkfj!#Bp%!#=b%!~P6o!#<TFqO4S4s!#<T/s!#<TNq!#<TJrO4S4t!#32%tO1S4u!#35;!sR$v!#<TI!u8$w!#3L%x!u;'w!#3L3!sN$y!#3L4y!#3L%y!#3LCq!#3LC!t2$z!#3L2z!#3L2z!#3L/z!#3L%{!#3L,!u>$!~xCr!#I[$!#3l3x!#3lUs!#<Q$|!#3lIq!#3lGq!#3lE!vQ$}!#3l4}!#3l-{Q!#3l;!yB$~!#<Q,5!{t+:!sP4!#3rFq!#3rF!uD+~!|I%5!$$/24u!{{GsO4S51!{{%51!#</=s!#</<v!{a%52!s7,!{a3rO4S53!{a45!s7$?Q53!{aDr!{aD!t2$4!{a254!{a254!{a/54!{a%55!vy,!u>%3wQ4|!{A552!{AVt!#RjMr!{>Hr!{>F!v-$6!{>456!{>-55!{>=s!#<+Es!{8Ir!{8@!tQ$!#<&buft!#<&9p!#<&3sfq!#<&%57fnfm!#<&>sO2S58Q57fr!#<&FnfnQ!sU'!#<&7sO4fofn!#A6%!#Rf2=!yO4S59!#;b-59!#;bNu!#;bJvO4S5:!~e&:O1S5;!~h<!sR$<!#;bIuO4S5=!#3#%>!u;'=!#3#3!sN$?!#3#4!$X'%5?!#3#Cu!#3#C!t2$@!#3#2@!#3#2@!#3#/@!#3#%A!#3#,>!~SGv!#;b85>!#3GUwO4O3S5B!#3JIu!#3JGu!#3JE!vQ$C!#3J4C!#3J-A!#3J<v!#3JEv!#3JHu!#3JC!{p+5;!{ZGwO4S5D!{Z&D!#;A=w!#;A;5<!{@&E!s7,!{@3!|=$F!{@5F!{@&F!{@Dv!{@D!t2$G!{@3G!{@3G!{@0G!{@&H!{@-E!zL&5B!zx6E!zxVx!#;AMv!zuHv!zuF!v-$I!zu5I!zu/H!zu=w!zuFw!zuIv!zu>!tO$!#;?byfx!#;?9t!#;?3wfu!#;?&Jfrfq!#;?>wO2S5KQ5Jfv!#;?FrfrQ!sU'!#;?7wO4fsfr!#@I%!#;?$!#:Z>x!#:ZJyO4S5L!}~&L!}~>!sO$M!~%;M!~%&N!s7,!~%3!sg$O!~%5O!~%&O!~%Dy!~%D!t2$P!~%3P!~%3P!~%0P!~%&Q!~%-N!}UGz!#:C9N!~IV{O4S5R!~LLy!~LHy!~LF!vQ$S!~L5S!~L/Q!~L=z!~LFz!~LIy!~L>g03oP!{P7zO4S5TO1S5UQ16O2g0400S5V!u>'U!zX&W!wa$W!{H$!sD+!sv6{!|H+S5X!sZ$XO1!zR-!|T8|O4S5YO1fzO2S5ZO2Q15Q5Z!|Y:|!#[@31=Q5Y!tE+[g02J2S5\p,5gfuelO1!tL%g02JW!s;,O2S5]g032XS5^!tk$!&/v1~O4S5_O2S5`!xo$!}&+_O!#P}&1M!s7'S5aQ5_!}V+5Q5_!vo$!vg'a!wb+S5b!s^&!t?2p+01@O4S5cO2S5d!%PS$K7S5e!u}$IO2S5f!tR&1DO2S5g!vu'I!~d%16Q1J!y='S5h!s/'i!sN'!s\$jg00XNS5kg02K_S5l!t,%f1!|I$000i222Ha!|U$2S5mQ5jQ5k!si'!t-+pB1!sF$nQ!to&!$LE$GO1O1S5oO2S5pQ!tq+5o!tq,@Q1D!s7$S5q!t|,r!s/'s!t?&!tg%5o!tg,!ta't!ta0!sk,!ta'u!ta'vO2S5v!tT,1v!tT,w!tI,w!s/'x!tI01v!tI5y!v+1w!tI3zf1g00VCS5{g02LCg02Li!wB'O2Q5geS5|O1S5}Q5wf4Q!s3%~Q5rf7!s3%60Q5h!yt$!&=G'2MJS61g02MjS62g02NVS63g02OBS64!sI%OkS65!s1%PTS66Q!s%-g02Q3S67!wb$68O1S69O1S6:!~/$!sh$Q!sc$Q69O2S6;!s:16Q!sa$2S6<!s9'7O2S6=O3S6>O3S6?O3g02RdS6@O2Q61Q62Q63!sl1:O2S6A!s:18O2S6BQ!sp%CO3Q6@O2g02SPS6DQ62O1O3O3Q10!s2$g02T0S6E!sa$!s+,g02TNS6FQ12f4O2S6Gf4g02TlS6HQ12O1O4f2Q!s2,1Q!sR%3O2S6IO4S6Jg02UJS6K!%VZ%2UhS6Lg02VLS6M!s;'W7S6Ng02WVS6OQ6Og02X6S6Pg02XVS6QQ!sQ&Q6NQ!sG$Q!sB$Y:S6R!tu%ZHS6SQ12Q2!tv$Tg02ZkS6Ug02\5S6V!x^$6O2S6WO4g02\XS6XO7g01>8S6YQ6OO1Q6L!t7:]\S6Z!sB7Q!tj9Q!te$Q6Wg02^@S6[Q!tk%1CO2S6\O4Q6XO7S6]!sfB\Q6[g02[RS6^!s7$!u>%DO2S6_!sz'!&@i%2S6`O3S6a!t+&O7Q!uNAQ!uIYQ!uD,B!tH+b!uI+c!sfBb!sf$T!ts6!t\[g02YeS6d!vP'bO3S6e!t/&!sfBe!t\$!vQ,O8S6fO8O8g02_K!s`,PO2S6gg02_mf0f2Q5{Q2Eg01fXS6h!#:&$2Eg02`_f0f2O2Q6hO3dg02aK!z8%f1O3O4S6ii234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x!$Y%$7i284__x!#Bu$8i294__x4!s4$9Q!#5<,!#;p$f!#qm,5!t`%2S6jQ15f1!#>O$!}m%k!#Fk/!s:%lQ15f3f5!sA0Q1Kf3!~u%m!#?@$6m!so&!#eO%!#8K%6n!#7p'!#7v&6!s+$7!s+$8!s+$9f0!#A,5p+01KO4S6oO1S6p!#@A2!sE&p+01IQ1xQ6oO1f=fZf~O7i2:7__arith!vi$:i2;7__sat10!s7$;i2<6!s7$8!s6$<i2=!s6%6!s6$=i2>!s6%5!s6$>!s<'?!s<%7!s6$?!sb'@!s<%9!s6$@!t0'A2z4!s2$Ai2B2H!s2%Bi2C4cstr!s4$Ci2D1E!w}$Df0O1Q2SQ5[O1f4!s4$!#AF%!#Cf7}O4S6q!#M<$6qO1S6rO!#M?:}!#HC%!#CE/5]Q!#C%$5cO2!#Bj0c!#BA+dQ5c!#B_-c!#B_/d!#B_'!#B\<AO4S6sO2S6t!sZ$fQ5iQ5mQ5nQ5pQ5sQ5tQ5uQ5vQ5xQ5yQ5zQ5}Q5wQ5~Q5rQ60Q5hp-0!{<0!#;R2AQ6>!#;-%!sB4;Q!#;J'Q!#;E'S6u!#;H+Q6JQ!#:D%!#6-;!#3Q?!#4-'TO3Q6U!#3\+!#7,Z]g02^gS6v!sE7f6O6S6w!t+/fO8O8Q6gQ6i!#3c$!#3W$!#3N$!#3F$!#3>$!#36$!#3-$i2E4__p!#3f$E!w%3!z:'f0f3!yo'f2!#Nz&6jf5O2Q!~=I!s+$Ef0Q15!{06p+01LO4S6xO1S6y!{%9!sK+z!z'%=Q6xO1Q6zp+01JQ6yf=f[!#Ib$!~0%:!}<%!}X%!}t%!~$/!}v/!}l/!}f%!}`%!}X'F1H!s1$F!}^,i2G1si2H1ei2I1nn200112G00021112H1112I!s[$G!#Nf25TO1fxO2S6!%[a%6{!}l:z!#NR&g040Pf}f|f{!#[Z3x!#[Z3{fyO5S6|O5S6}fzfwfvfuftfrfqg00T9S6~!xK$3g00YeS70!#P{3S71Q71!#8~%!xu%8!sK62Q72O3S7!sN/b!sN64Q74O3S7!#tI%g00\?!$xv,O2S76!$x{3!s`$7Q77O3S78!t0-{!sN69Q79O3S7:!#Uj,6!sN6;Q7;O3S7<!tX'424S7=Q13O1!$};3!sX$>Q7>O3S7?!t$&!sS+Z!sS6@Q7@O3S7!#j^-9!sN6BQ7BO3S7C!sN-:!sN6DQ7DO3S7E!sN-;!sN6FQ7FO3S7G!sN-=!sN6HQ7HO3S7I!sN-!#Vi4S7JQ7JO3S7K!sN-?!sN6LQ7LO3S7M!sN-@!sN6NQ7NO3S7O!sN-A!sN6PQ7PO3S7!#Zy-G!sN6RQ7RO3S7S!yg+OJQ76O1S7Tg03SNS7U!s]6VQ7VO3S7W!xi%3C!sG,O2S7XQ5RQ5!t#$YO2S7ZO2S7[O2S7\O2S7]O2S7^O2S7_O2S7`O2S7aO2S7bO2S7cO2S7dO2S7eO2S7fO2S7gO2S7hO2S7iO2Q5{Q13Q71O2Q6~Q73Q7i!s:$!|T$!s:%5Q7h!s:'4!s:&8Q7gQ5{Q76Q77!s:&:Q7f!sN'9!s:&<Q7e!s:';!s:&?Q7d!sb$!zs&7>!s?&AQ7c!s?0@!s?&CQ7b!sl'B!s:&EQ7a!s:'D!s:&GQ7`!s:'F!s:&IQ7_!s:'H!s:&KQ7^!s:'J!s:&MQ7]!s:'L!s:&OQ7\!s:'N!s:&QQ7[!s:'P!s:&SQ7Z!s:'R!s:&WQ7Y!uC$TQ7V!w/%!x:$O2O4!s$E!z%'3Q!#5_1Q6}O4!#5]@!sI&2O!#5X<!sI&!%`j&7Q!#5A4!sI&7!sl0{!sI79!sI/!#571!sI&;!t7,!#5,8!sN&>!sN5Z!sN7@!tA09!sI7B!sI0:!sI7D!sI0;!sI7F!sI0=!sI7H!sI0>!sI7J!sI0?!sI7L!sI0@!sI7N!sI0A!sI7P!sI0G!sI7R!w%,TQ!#4?1!sI&VO3!sF$X!#kB2!sF%5RO!$eO?!s$'eg044S!sd,f{!sf$e!#If9!#ei2|O4S7jO2S7k!#I}/7jO!#ei0!sK%lQ7j!#J0,7j!#J0-7l!#ei+7m!#J38!#KU$S7nQ!#J,d6u!#I;+!#]R$FQ12f!tM$of1!#]6+!#IWC!#HX9!#HP84O6!#Z]Bg036DS7pg03EZ!s9$_g01?=!#fK$3S7q!#ZKc!#YfH\!#Yfo36kS7rQ!#Yf,7s!#YfG7sQ7pQ!ul-!#KyO!#Ke-;f2!&:K%!%J7+5Q16f!s3$5f2f1!z>%t!sA+g01UnS7uf!#b~$7!#i$%7v!sj&!#L4?!#L$&6!#WK9IO4S7wO1S7xO2p+01GQ7xf\f|O!#V;$!#KQkf0!~047kQ7mQ!|Ya!#O`/!#SD+?!#S91!|w2!|m%!ur$y!|k[!yF>g03IG!y}%O2S7z!{1$!#bI&!}M;5O6S7{!|_F!#T|EbQ6`O3S7|!|S0S7}!#e1}`!uV+wO7S7~!}g`!vR%7|!sz'7}!}&%!#V#SEi2J4__p!#bY$J!yH3!|r&~f0O1f1O!|p$!s8$K!||%f1!}Z/4O2f6!s7,~f3O1Q1Kf4f5O2S8!&Ts%80f3!}N6!#Vb<E!s+$J!}`$!}9'!tU&LQ!}S$81Q1O!}V'!s3$fTfyf|!#V-r!#Eu%!&+Y+B!#=p5!%SO@2fn!#<=&!&M;$!$/~>!#Uh3y!#Uh3|fzO5O5!$0N-!#>X3`Q5bQ5!{a$!#3NWQ!#<~:!s+%!#<u$f2Q7o!#s2$!#=-Ig02]8S82!{eV!#:C'!#no'!'2#'2S83!#`8%W!#:-&6!~6}83!#;hG83!#=F:!uvW6\!uV0S84O6!~[K!x;&!zB&uf0!}z%6O3g00X1S85!}C%Q7t!sK%f!sD%Q!s?'!}h;f0!#kv$6pf=f~O!tI%:i2K!#kd%2!s7$K!|j-<!}0;i2L!s[&1!s7$L!sa%i2M2z!#l3$Mi2N2H!s2%N!}S&!|W+6r!{q&f5!#k1C~O4S86O1S87Q1=Q86!$9J=~!#k1?6sO!#k10!s7%!t`%tQ6s!#H#,6s!#H#-6t!#k1EB!$9D$!}ya1!#k$5g033W!s-%4@Q1!%MX+2Q6<O3Q6=!#k$3!~f9G!#~r-S88!#?&%!#kEi`!~3&!#{w$!#{l&23O2S89O3S8:!#k^3!t#Fe!#3R&`Q6bO!#3?%!sq+!#k>T!w-0!z6'!#y2&kO3!zJ-Kf1f2O2S8;Q7uf3f2!xn%zQ1Df!$KJ,!#k?:f0!#jf6MO4!#FH9MO4S8<O1p+0!{p%8<O1f=!#FFri2O2H!#w/$O!s+$D!v7$Fi2P2_H!s2$P!#;G,UO3g00S]S8=!v6$8!#Qu3!vg+f0!sU$i2Q1z!sn$Qf0Q19ftO6!vt'9!sH$Q!sr&!wS&p-0f0Q85g045`S8>!s6&!s-&5kQ85Q85i2R1pn0112R00031000!#=O&!sG%!sB/12R!s'$!sB$!s?$Q000300!sA,!tp$Hg00XjQ1Uf0O6!tQ$0YF!#VZ+!#4=4!#>/3{!#>/3~f|O5O5S8?O4S8@O1Q8!#\M&!#L6$LQ8@!#4s$5!$I0'Q8?O1Q1K!$Jh+~O1!$IE'}O!%du'f0O!#7N$Fi2S2Hw!s2$S!uC$S!#A4%!$Bp2{O4!#d1%!$AY4!sB$g01i0!{\'!%t/3Q6|O4!#pE$!sJ$5f0Q1KQ7lf{!#DT$012Q!#M2tQ!}_0!#52'!#501!#4s$!#V{,5O2f3!#5<+!#54he!#54%[!s7&89!$1z,!&t#&O2O!#?Q&S8A!#>}+A!#xkVT4__x!sF%T!v$31!'KP$K!#>X$!#4h$!$+7%1KQ8;f3O2Q80!$<v/!#xg:T!#>S$Hf:p+01F!#Ho&fzO!#=Q$!#Hhl!#;x1Q6}O4g046EQ6|fxO2O6!yZ3g035E!|@&5YO1S8B!#=W1!s7%7!#;b$5gS8C!s<'S8!&'b%!#=g&8B!#=g-8DQ8B!#=g%!s[%1LQ6q!}L%2!#H_d!#U/<!$%M$BQ6>O3S8E!$%l:8E!#=j3!#=l,!#UKCg034a!#Gon7p!#UW,84O7!so;7{!#G@Gb!#\x+!#V/C!#T9-!#K;H!$<\$!$PS%2!}p%!#T:'!#T3V!s+$!#T'4!zI,!#Hr$!#;L&!z7'f!#?5%!}`$!%@b'6lf5!}e%7uf!tv-!}|$!#SuUIQ6!&dr%1LQ6oO1S8F!{S$!sC%8Ff<f=f~O7!~0-L!}d-?!~&FLi2U2z!#?q$Ui2V2H!s2%V!s+$!#^g0pOHi2W3Hnx!s7$Wi2X3_H!$;4$Xi2Y2A!w-%Yf1f0O2n201!#=d%12!#=h%!sF$Fi2Z3_H!#9X$Z!sSE[3_H!$/v$[!sSE\3_H!s3%\!sSC!s+$P!sL=i2]1a!ua$]!sQ%i2^2G!uf%^!tXE_2G!uY%_!sRE`2G!uX%`!sR?!$/U'X!vY20!s~;a4Hgok!s4$a!sTC!w$2!sz<b3Her!s3$b!syH\!sLHP!uoB]i2c2Hp!sR$ci2d2Hu!s2$di2e2Hj!s2$ei2f2Hn!s2$fi2g4Hca!sX%gi2h3H!v$&hi2i2Ho!s2$ii2j2Hm!s2$ji2k2H!sJ%ki2l2m!sJ%li2m2s!t{%!sP%Ri2n1!tB%!t<%Ii2o1!s`%oi2p1g!s1$pi2q1C!s1$qi2r1Y!s1$ro").
Qed.

(** gzseek back on a read handle, after the rewind: the rewound handle [gr] with the offset stored as the skip. *)
Lemma seek_rback_post14 : forall Y C (g gr : G) k j p s0 s mo, 0 <= k -> g_mode g = GZ_READ ->
  h_own Y C (Some gr) s mo -> g_mode gr = g_mode g -> g_fd gr = g_fd g -> x_pos (g_x gr) = 0 ->
  0 <= j < 2 ^ 63 -> j <= Z.max 0 (gz_used g) + k -> gmove (g_fd g) p s0 s ->
  h_own Y C (Some (set_skip14 j gr)) s mo /\ gz_step (Some g) (Some (set_skip14 j gr)) k
  /\ w_grow obound wcost s0 s (Some g) (Some (set_skip14 j gr)) k /\ gmove (g_fd g) p s0 s.
Proof.
  intros Y C g gr k j p s0 s mo Hk Hm Ho Em Efd Ep Hj Hu Hmv.
  split; [apply rd_skip14_own; [exact Ho| rewrite Em; exact Hm| exact Hj]|].
  split; [| split; [intros g0 g1 E1 _ Hw; injection E1 as <-; rewrite Hm in Hw; discriminate Hw| exact Hmv]].
  split; [intros E; discriminate E|]. intros g0 g1 E1 E2. injection E1 as <-. injection E2 as <-.
  split; [exact Em|]. split; [exact Efd|].
  change (x_pos (g_x (set_skip14 j gr))) with (x_pos (g_x gr)). rewrite used_skip14, Ep. lia.
Qed.

(** A read handle as it was, after a failed rewind ([h_own] given). *)
Lemma seek_same_post : forall Y C (g : G) k p s0 s mo, 0 <= k -> g_mode g = GZ_READ ->
  h_own Y C (Some g) s mo -> gmove (g_fd g) p s0 s ->
  h_own Y C (Some g) s mo /\ gz_step (Some g) (Some g) k
  /\ w_grow obound wcost s0 s (Some g) (Some g) k /\ gmove (g_fd g) p s0 s.
Proof.
  intros Y C g k p s0 s mo Hk Hm Ho Hmv.
  split; [exact Ho|].
  split; [| split; [intros g0 g1 E1 _ Hw; injection E1 as <-; rewrite Hm in Hw; discriminate Hw| exact Hmv]].
  split; [intros E; discriminate E|]. intros g0 g1 E1 E2. injection E1 as <-. injection E2 as <-.
  split; [reflexivity|]. split; [reflexivity|]. lia.
Qed.

(** gzseek64 (gzseek), zlib 1.4 with PR #1361: the absolute position first (a pending skip counted only before the
    end of the file), refused on overflow or before the start; on a read handle forward by skipping what [out] holds
    and storing the rest as the skip, back by gzrewind then storing the offset as the skip; on a write handle forward
    as a skip of zeros.  A read handle is never COPY, so the raw-copy arm is dead. *)
Lemma gzseek_m : gzseek_s dblocks iblocks dsinv obound wcost strerror vsnprintf d_init2 d_deflate d_reset
                   d_params d_end i_init2 i_inflate i_reset i_end.
Proof.
  ltac2:(KReplay.run1z (kr_t_MRead ()) [] "#FFqp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp'2p'3p'4g004^S10Q10g00D^S11f1g02>gS12O2g00\_S13g00j:S14O1!sO%OJS15g0000g001>S16p,2DSp,2ISO3S17O1S18g00kFg00l6S19g00mES1:Q!sR/f2g033:S1;g006JS1<f7O2O5g00nYS1=!sP-3O3Q17g004DS1>Q18f5g00QCS1?Q17f0O2S1@O3g00ohS1Af4g00[3S1B!t?11O4S1Cf5O3pB1000i201gpB1120g0115S1D!sT,p,6oboundp,5wcostf3f5Q1;Q1<f:O2f6O8g02J2S1Ep,5gfuelO1Q11Q1<g02JW!s;,O2S1Fg032XS1GQ1<f<!v{$_[S1Hg00=nS1Ig00GVS1J!sE&Q1>Q10!t<&<O2S1Kf<O3O2Q1IQ11f<Q1!sL-KQ1!sC$O2!sX&=O2S1L!wu$2K7S1Mg00I^S1Ng00J<S1Og008TS1PO1O1S1QQ1NQ!s;$JaS1RQ!s%,!sG&SO1S1TO1S1UO1S1VO1S1WO2S1XQ!u%$Q1QO2S1Y!uu%Q1WO2!s?%g00IAS1ZQ1Q!s<$S1[O2!wC%S1\!s/']!s^'!sl$^g00XNS1_g02K_S1`!sc%f1O3pB0!w}$12HapB0121S1aQ1^Q1_!si'!t-+!xF$1S1bf1g00VCS1cg02LCg02Li!t<'O2Q1YeS1dO1S1eQ1\p-0Q!{x&2MJS1fg02MjS1gg02NVS1hg02OBS1i!sI$33WS1j!s1%4@S1k!|0%86S1l!v[%2S1mg02OkS1n!s|%PTS1og02Q3S1p!sH%qO3Q!sE$Q1pO2S1rO3S1sg02RdS1tO2Q1fQ1gQ1hQ!tF$!sR'o!s%$p!wi%uO2S1vQ1sO3Q1tO2g02SPS1wQ1gO1O!|O$3!s2$g02T0S1x!t\%TlS1yQ10O!~Y%TNS1zQ10f2O2S1{O4g02UJS1|!sI$g02UhS1}g02VLS1~!s;'W7S20g02WVS21Q21g02X6S22g034aS23Q!sQ&Q20Q!sG$Q22g02]\S24!sB:XVS25!sB:Y:S26!u5%\5S27!v'$<O2S28g036DS29g02ZHS2:!sA$!{-&2S2;!uG$\XS2<O7Q!t/9Q!t&$Q!sb&PO2S2=g02ZkS2>Q2;O4Q2<O7O7Q!u2<^gS2?!sB7f4O6S2@!tGB=Q2>Q28!t7&S2AO7O7g01>8S2BQ21O1!sgB8g02^@S2CQ2=!sl+DO8g02_K!s_,2O2S2Eg02_mf0f2Q1cg01D=S2Fg01fXS2GO2S2HQ1>Q2Fg02`_f!y-$Q2GO3dg02aK!w@%f1O3O4S2Ii224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!~$$5i264__x2!s4$6i274__p!sB%7!}L+Q1HQ1I!#3b$f1!#5X&f0!tQ$2Q1If!s9+Q1<O3S2J!~C%1!sW&S2K!~}-5!s+$6!s+$7f0Q11fB!ya$fBf4f5O4i287__arith!u&$8i296__sat5!s6$9i2:!s6%4!s6$:!s<';2z3!s2$;i2<2H!s2%<i2=4cstr!s4$=!#4a&;Q1<f;!tv%5Q17Q!#;o20Q1LO5Q!#;Y/1O3!sQ$>Q18f3Q1@O3Q1Af:Q1Cf;!#;#&!#:z$Q!#:u@9f3!tR&@O2f<O8g012BS2LQ19g00\?S2MQ18Q10O2S2N!s<$13PS2O!wQ$>Q19f1f!w3$Pg014FS2Qp,4CE__!tE/7dblocksp,7i!s0'5dsinvp,5ISI__!ti+f@f?f6f1f0O=O2i2>2mo!xw$>i2?1s!s1$?g047iS2Rg016eS2SQ19O1!vV0g017o!tX68strerrorp,9vsnprintfp,7d_init2p,9d_deflate!s<$resetp,8d_param!u-$_endp,7i!sY+i_in!sY'i!sY'5i_endO>S2Tf4fAf@O8Q!v`$Q!v[%!vGdAf@g019>S2U!si,Q10f7f2O5S2V!vc%Q1Ig01:IS2W!yp17Q2V!xk&DO2S2XO6!sR%;]S2Y!yL?=f1!sd%2XO9!xw$!zK'8!zK$g01<kS2ZQ1C!x=$3O4!zR1!sR$7Q2BQ17O1S2[O3!yf'8Q!uE38f3O5Q!sJ/3Q2Mg01>Zg01?=S2\Q1O!s%4!#@M$2]O1S2^!s2%_O1S2`O1O1g01?[O2O1S2ag01@SS2bf2O1Q2bf>O!|n$>g01AcS2cg01BQS2d!sF%d!sF%O2!#?R&O2!s$%!zc%!z^%i2@1r!s1$@O5i2A4Hcap!us$Ai2B3Hon!s3$Bi2C4Hlow!s4$Ci2D5Hroom!s5$Df7!~n6Q1@!wz&>O2!~v2Q!#G8$1O2S2e!#3%,!s>&3O2S2f!#34';Q1Cf<!#34O:Q2f!tL&AO2f=O8g01gXS2g!{=$!{C-!~x'=O3!{Oh!u9&6O2S2h!~{'S2i!w;/S2jQ2FQ!~l$Q2NO2S2kg0496S2l!{`14O4S2mg01E;S2n!sU%g01FHS2o!#5D$!t>&4O2S2pQ!#CW&4S2qO3S2r!t6$kg01D]S2sg01JoS2tg01C`S2ug01KLS2v!tC6wg01LYS2xO2Q2uQ!s6$MeS2y!yZ$1S2zQ!t+'Q2sQ2tQ2ufAg04:CS2{O2S2|!s8';SS2}!s]'~Q!tc-H6S30g01S2S31Q1<Q2FQ10Q2|Q1<g01f;S32g00f:S33g00gGS34!tz535O1S36!sc'sQ2ug02c=S37!sS4Q1<O2O!#Lm$0c^S38!sI4n010!s#$20!|C$!s61S39O2g04<cS3:fBg01UnS3;g04=@S3<Q39!|s%S3=!v?,31fBg02>JS3>Q39O1O2S3?!sF-0Q31Q36!#MF$31Q32Q3<Q36O2!s1$9fBO2S3@!t#%A!s_02ug00>IS3B!v86Cg00?WS3DO2S3E!sR%aES3F!sR4g04>RS3G!t1%Hg01FhS3IQ19g04?^S3J!#@j$O2S3K!zD$4@=S3LQ!#:r6Q2TQ1!t^5Q3;!s%$@!uP$g00hRS3MQ!x-%NO2Q2}O8S3OQ3KQ!t>'Q2kf0Q!tW$Q17!{e%^_S3P!tG;g03m0S3Q!#4;1<g01SOS3R!s>54AKS3S!sV6]OS3T!s>3f6O5!s$%Q2xQ2BQ13Q10O1O1S3UO8S3V!tv$!}c&Q!}^1g01T_S3!#:~0Q32!zz'ufDQ2{O2Q1<!xg$3Q!{W37O4S3XO1S3Y!{W/Q!{R37!{R/Q!{M37!{MCfEO2S3Zg04BZS3[!u{40O5S3\O5O2Q3ZO4S3]O3i2E2g!#9T$EO5!uy62h!#4O,3^O3i2F1zn200112@00021112F1012F!#:2&!xi&2M!vt$FO2S3_!s{$!#6>&3_O2S3`!|D$!yo%S3aQ2FQ3`Q2sQ3EO1S3b!t\&3_!t\$7Q2Ff4g02FiS3cO4S3dO3!t80!{O%eQ3_g04CiS3f!z-;f4O6S3gQ3e!sa+Q3`f0!t@61!wr%f0!u}+2!v%%hO3S3ii2G2x0i2H2g'!v3&G00012012H12@S3ji2I1x!v9$IS3kO5!w{01!u[7Q2GO4S3lO3!sR-100!sL$!vs&!|r%!#7r&f0O1!x'7e!x'/mO3S3n!uh,2k!w9$e!zI$!#]g4Q!#40$o!tg&10Q!{j6!{T6!t:$pO1S3q!{T&3:Q3MQ!s:%rQ3;Q3ZQ3qO2S3sO2Q3sQ3r!#7W2tO2g01\>S3u!tB3g01bUS3v!sw&wQ3tO2Q!~S33;Q3r!sA$f1!~Y&3;!t:$tO2O4!uK+f1Q3s!|h0100S3x!~l;Q!#4T1f0!t-$2S3y!~r0F!~rB9O4O1!~l@9!~l@9!~lDGO2O4S3zO3i2J2g3i2K4off3!ze&I!ze$112J12K!zR1i2L2ok!{50112E12L!{,%!{&0101!sd1!s4i!#L<pBfA!#Ip2!#Bc%7O2S3{f2O5S3|!#LB'Q!#L=1Q3{Q3|!#Et%EO2S3}O6!sN$!#L9?>f1!s`&3}!#L:0!tL&8O2S3~!#G\$!#L@$Af@!#L@8Q3{Q!#L9?Q3~!#L:22aQ!#K@+?!#K@%Q2cQ!#K6+?!#K6D!#7}$S40!wW&2i!#HS+2f>!#HSfBfAQ3{f2f1O=Q2LQ!#Ig95!u7&Of0f4O3O2i2M3mo'!tp$Mi2N2s!s2%NS41!#5s&!#Hm18O4!~:63~!#6$+O3S42Q!#GM0Q!#H?28O4S43Q!#H:&43Q!#H5&Q!sc4fE!~k$S44!s3&}!sP3!#D{$!#Gs'44!#3?<!tG$5O1S46!#3E?8!#3E?8!#GZC47O2Q3:fFQ3;Q3<Q47!y0%!u'-1fFQ3>Q47O1!s>0!uC$4!#G@24!#G@%47fFO2S48!st20!#9~68!#9~&49!sE$F!sE6G!so$!#>H$3KQ2NQ!#FaM8!#Fa'48!tq&MQ45!uH$2}O8!#FV?Q!#FQ<Q!#FL4Q!#FG4Q!#FB4Q!#F=5:!#F=-3UO8!#F,=Q!#F$>H!#:4A;O4S4:O1S4;!ys@;!ys@;!#::CIO2S4<Q!#Ed%4<O4O3!#E[=!#6'$:O2S4=!}^/!#E]G!#ER'!#EG$!xU'!#ED'49O!#Bd68Q3cO4!#E9'3eQ3_Q!#E%=8O6Q!#CeG8Q2G!u3$!#<2-!#CbB!#C>7!#BzB!#B^-r!{I$<!#BV$4>O2Q4>!#BV44?O2Q!#BQ4Q3wQ!sA%!#BD74?!#BD04>!s9$!#BD04>!#BD2!#7,6!#A{0J!zmB=!#A{C=!zg@=!zgDKO2!z#-!#Aj=!#Ad~!#Ad~!#Ad6FfE!#Ad9;O2S4@f2O5S4A!#Ad<4@Q4A!#Ad%!~I$B!#AdFBf1!s`&4B!#Ad7<O2S4C!#Ad-EfD!#Ad94@!#AdA4C!#Ad?C!#Ad7C!#AdJO5f!tX%9f4f!#i'$i0S4DQ19fA!wq$!wkg4@f0f5!#Ai?3O3S4E!#Al'8O3S4F!u$&M!#Ab$Q!#A_8<!#A_74C!#A_0GQ!#A_A<O4S4H!#A_+H!#A_,!sc3fI!#A_%I!s3&}!sP3!#A_2I!~{=!tG$JO1S4K!#3%?<!#3%?<!#A_DL!#A_$J!#A_&L!#A_&!u'+1fJQ3>Q4L!#A_$!uC14K!#A_2K!#A_%LfJO2S4M!st2!#A_7<!#A_'N!#A_6<!#A_c<!#A_+M!tq&MQ4J!#A_~!#A_T>!#A_jL!#9pA?O4S4OO1S4P!ys@?!ys@?!#9vCMO2S4Q!#A_'Q!#A_G>O2S4R!#A_c!xU&!#A_+N!#A_7<!#A_Q<!#A_J<!#A_~!#A_AQ!#A_%SO2Q4S!#A_5T!#A_<T!#A_<T!#A_1S!s9$!#A_1S!#A_TN!#66%U!zp=AO4S4VO1S4W!zp@A!zp@A!#5eDXfOO2S4Y!#An~!#AnjS4Z!#AqpJfI!#Aq9?O2S4[!#Aq$\!#Aq=[Q4\!#Aq%!~[$]!#AqFFf1!s`&4]!#Aq7@O2S4^!#Aq-IfH!#Aq:[!#AqB^!#Aq?G!#Aq7G!#\WL_O5!$G,&O2s!$6h$O!wbeEfDQ4=fAf4!$-6&iNS4`!s|&g01jZS4aQ14g01k7S4b!t7AQ4@O5fFO3fBf5O4g01lES4c!s[/!#^,;Q4@fEO8!#C>=EO3Q!#C/34ZQ4_O5f0Q!u,+Q!u$$Q!t{D!xu%=O2O5fHO3fDf7O4Q!t}IEQ4RfHO8g03f\!sWGFf?fIf0!zH$g00CKS4d!#;^5Ig03goS4e!sB90@fS4f!sB7Q1H!vG$0!#A=3?O4S4gQ3D!z@%10Q4gg03iBS4h!$<w%g00B9S4i!t_:jRS4j!u[=f?O5g03k`S4k!}H6!uq%O6!{E'O2!$M0$!uv3@!u>%!uq3!s='f!s=8!ul<@O4S4l!ul0lQ!ug+Q!ub3!t4'!u]?@O5Q!uX9Gf@fJ!uX/!{+>J!#f/,=O3!#K>GA!#K>7!z~%AO2!#KE0mQ!#KEAAO4S4n!#KE+n!#KE,!sc14U!#<8%}!sF3!#K;'4X!#Ia$O!#Ia&X!ux&!sQ,1fOQ3>Q4X!#Ia$!si14W!#Ia2WO2Q4Y!sj2!#IW7A!#IW'o!#IW6A!#IWcA!#IW+Y!tg%3MQ4V!#IW~!#IWTC!#IWjQ!#IWAD!#\ICD!#A_?D!#IQCRO2S4p!#IQ'p!#IQGC!{g3q!#IQW!xO&!#IQ+o!#IQ7A!#IQQA!#IQJA!#IQ~!#IQAp!#IQ%rO2Q4r!#IQ5s!#IQ<s!#IQ<s!#IQ1!s9%!#IQ1r!#IQTS!zgBF!zgDF!zg@F!zgDT!#d2~!#d2~!#d2^OfN!#I?9DO2S4t!#I?$u!#I?=tQ4u!#I?%!~I$v!#I?FKf1!s`&4v!#I?7EO2S4w!#I?-NfM!#I?:t!#I?Bw!#I??L!#I?7L!#d2O!#A/2B!#A/8C!#A/8C!#A/ACO4S4x!#A//x!#A/=C!#A/EC!#A/;JfCfM!#A//!u?6D!u?9D!u?BDO4S4y!u?0y!u?>D!u?FD!u?<KfDfN!u?,!#CF=N!#CF,AO3S4z!#CIGE!#ga8w!#:Y0{Q!#CBAEO4S4|!#CB+|!#CB,!sc3fR!#XQ%}!s3&}!sP3!#ga2}!#6R<!tG$~O1S50!#6X?E!#6X?E!#XzC51!#D~$!#9;$<Q51!wX&!u',1fSQ3>Q51!#D~$!uC150!#D~150!#ga$51fSO2S5!st3!#E07E!#E0&53!#E06E!#E0cE!#E0'52!tq&MQ4~!#E0~!#E0TG!#E0jU!#=GAH!#=GCH!ym@H!#=GCVO2S54!#E0&54!#E0GG!#E0155!#E0V!xO'!#E0'53!#E07E!#E0QE!#E0JE!#E0~!#E0@54!#E0$56O2Q56!#E0457!#E0;!sA%!#E0757!#E0056!s9$!#E0056!#E0TW!zgBJ!zgDJ!zg@J!zgDX!#E0~!#E0~!#E0^SfR!#E09HO2S58f2O5S59!#E0<58Q59!#E0%!~I$:!#E0FOf1!s`&5:!#E07IO2S5;!#E0-RfQ!#E0958!#E0A5;!#E0?P!#E07P!#E0P!#BX1F!#BX8G!#BXAGO4S5<!#BX-5<!#BX=G!#BXEG!#BX;NfGfQ!#BX,!t~6H!t~BHO4S5=!t~0=!t~>H!t~FH!t~<OfHfR!t~'!#DV=R!#DV,E!#`vII!#DS75;!#9|0>Q!#DSAIO4S5?!#DS'5?!#DS+!sc4fV!#DS$5@!s3&}!sP3!#DS15@!#5u<!tG$AO1S5B!#5{?I!#5{?I!#DSDC!#DS$W!#DS&C!wU&!u',1fWQ3>Q5CO1!s>0!#DS$B!#DS2B!#DS%CfWO2S5D!st2!#DS7I!#DS'E!#DS6I!#DScI!#DS+D!tq&MQ5A!#DS~!#DSTK!#DSjY!#<jAL!#<jCL!ym@L!#<jCZO2S5F!#DS'F!#DSGK!#DS0!#DPW!xL&!#DP+E!#DP7I!#DPQI!#DPJI!#DP~!#DPAF!#DP%GO2Q5G!#DP5H!#DP<H!#DP<H!#DP1G!s9$!#DP1G!#DPT[!zdBN!zdDN!zd@N!zdD\!#DP~!#DP~!#DP^WfV!#DP9LO2S5I!#DP$J!#DP=IQ5J!#DP%!~F$K!#DPFSf1!s`&5K!#DP7MO2S5L!#DP-VfU!#DP:I!#DPBL!#DP?T!#DP7T!#DPP!#B91J!#B9AKO4S5M!#B9/M!#B9=K!#B9EK!#B9;RfKfU!#B9'!te?LO4S5N!te0N!te>L!teFL!te<SfLfV!te%!#Cv=V!#Cv,I!#CvIM!#Cv8L!#Cv0OQ!#CvAMO4S5P!#Cv+P!#Cv,!sc3fZ!#Cv%Q!s3&}!sP3!#Cv2Q!#5C<!tG$RO1S5S!#5I?M!#5I?M!#CvDT!#Cv$[!#Cv&T!#Cv&!u'+1f[Q3>Q5T!#Cv$!uC15S!#Cv2S!#Cv%Tf[O2S5U!st2!#Cv7M!#Cv'V!#Cv6M!#CvcM!#Cv+U!tq&MQ5R!#Cv~!#CvTO!#Cvj]!#<8AP!#<8CP!ym@P!#<8C^O2S5W!#Cv'W!#CvGO!#Cve!xL&!#Cv+V!#Cv7M!#CvQM!#CvJM!#Cv~!#CvAW!#Cv%XO2Q5X!#Cv5Y!#Cv<Y!#Cv<Y!#Cv1X!s9$!#Cv1X!#CvT_!zdBR!zdDR!zd@R!zdD`!#Cv~!#Cv~!#Cv^[fZ!#Cv9PO2S5Z!#Cv$[!#Cv=ZQ5[!#Cv%!~F$\!#CvFWf1!s`&5\!#Cv7QO2S5]!#Cv-ZfY!#Cv:Z!#CvB]!#Cv?X!#Cv7X!$d^P!#Ax:NO4S5^!#Ax/^!#Ax=O!#AxEO!#Ax;VfOfY!#Ax%!t'6P!t'FP!t'<WfPfZO6!#B{?Z!#B{,M!#B{IQ!#B{8]!#B{0_Q!#B{AQO4S5`!#B{+`!#B{,!sc3f^!#B{%a!s3&}!sP3!#B{2a!#4H<!tG$bO1S5c!#4N?Q!#4N?Q!#B{Dd!#B{$_!#B{&d!#B{&!u'+1f_Q3>Q5d!#B{$!uC15c!#B{2c!#B{%df_O2S5e!st2!#B{7Q!#B{'f!#B{6Q!#B{cQ!#B{+e!tq&MQ5b!#B{~!#B{TS!#B{ja!#;=AT!#;=CT!ym@T!#;=CbO2S5g!#B{'g!#B{GS!#B{e!xL&!#B{+f!#B{7Q!#B{QQ!#B{JQ!#B{~!#B{Ag!#B{%hO2Q5h!#B{5i!#B{<i!#B{<i!#B{1h!s9$!#B{1h!#B{Tc!zdBV!zdDV!zd@V!zdDd!#B{~!#B{~!#B{^_f^!#B{9TO2S5j!#B{$k!#B{=jQ5k!#B{%!~F$l!#B{F[f1!s`&5l!#B{7UO2S5m!#B{-^f]!#B{:j!#B{Bm!#B{?\!#B{7\!#_sP!#A>1R!#A>ES!#A>;ZfSf]O6!#BA%!sj?T!sj<[fTf^O6!#B$=^!#B$,Q!#B$IU!#B$8m!#B$0nQ!#B$AUO4S5o!#B$+o!#B$,!sc3fb!#B$%p!s3&}!sP3!#B$2p!#3M<!tG$qO1S5r!#3S?U!#3S?U!#B$Ds!#B$$c!#B$&s!#B$&!u'+1fcQ3>Q5s!#B$$!uC15r!#B$2r!#B$%sfcO2S5t!st2!#B$7U!#B$'u!#B$6U!#B$cU!#B$+t!tq&MQ5q!#B$~!#B$TW!#B$je!#:BAX!#:BCX!ym@X!#:BCfO2S5v!#B$'v!#B$GW!#B$e!xL&!#B$+u!#B$7U!#B$QU!#B$JU!#B$~!#B$Av!#B$%wO2Q5w!#B$5x!#B$<x!#B$<x!#B$1!sT%!#B$1w!#B$Tg!#6,%y!zg=ZO4S5zO1S5{!zm@Z!zm@Z!#5\D|fhO2S5}!#B7~!#B7~!#B7\cfb!#B79XO2S5~f2O5S60!#B7=~Q6!&D8&fO2S61!#B7F_f1!s`&61!#B77YO2S62!#B7-bfa!#B7:~!#B7A62!#B7?`!#B77`!#B7P!#A4>V!#A4;^fWfaO6f5!#Bx3X!#{m%I!&7,%3M!|,4YO4S63O1S64O2Q1JQ64Q!&FJ%NQ1UO1S65O2S6!#^D'!ss,vQ!s_%7O2Q11Q67g01[CS68Q1Qg005<S69!t;6:O2S6;!su13>Q12O1Q33!sz&<!sz&<Q1!#|E&g02ajS6=!#>83!s|$>O1Q1IQ6=!#=N3YO4!sB%!u0+6:!ua&:Q!uN4NQ2^O1S6?g00^MS6@!t:6A!tk&A!&Jr$!s%=R!v`&BO1!s$5S6C!tJ'6=g00`5S6D!u1:6=!#@_3!uM4g00H2S6E!u#6F!uf&F!xI,6BO1S6GO2S6H!tU/22mS6I!tU>7!sB<g02dKS6J!sG?eZS6K!sG?flS6L!x/C!#7D2!u[$M!u[&MQ!uH,1>!&Kt$dlS6N!sZ4!#9>'Q6M!#EY$1<!xA$PO!#6-00!~R%6=!#IS3!wL621`S6O!sJ,g00;RS6P!u%6QO3S6R!u-&R!wc,2_O1S6SO2S6T!}-3g02h;S6!#4L-!sn%V!zT&VQ!|l1!s^,iIS6W!s^4X!tN&XQ!t;%g003kS6Y!#j~%6>Q3DO3O1!t'$!se0!uI2ZO4O3Q!~]$Q!~X3ZO4S6Z!#5`-!vo$!t3+:Q1<!t3%!wx%2jWS6[!s1$1XhS6\Q16g02kcS6]!tD52O2Q68!x=,!#3$2Z!#J:&6^!xN'Q1Q!xQ1Q!tm$!&8u%!#3u$loS6_!yL5!u%&[!s+$!tg%1Z6S6`!tgB6^!#6U&!yv4!tK68HS6aQ!#Jl$1!&J,&!vV$Jf0!#4#+!&=~$O1O2S6bO2i2P1cpB012PS6cg02AkS6dQ16!&-#&g00]?S6e!{,53S6f!#:z%J!uT'fO2Q6SO2!}R$1O8S6g!{f6!#:u&!s$K!#TV=c!#TV,V!#TVIZ!%2E=ZO!$cR06hQ!#T]A!zh$i!#T]'6i!#T]+!sc25y!#EY%}!sF3!#TS'5|!#Ry$h!#Ry&|!ux&!sQ,1fhQ3>Q5|O1!s>0!#Ry${!#Ry2{O2Q5}!sj2!yr$!#RS5Z!#RScZ!#RS+}!tK%3MQ5z!#RS~!#RST\!#RSjj!#RSA]O4S6jO1S6k!#Jj?!sN$l!#Jm=!sG$m!#Jp@fkO2S6n!#R_&6n!#R_G\O!#R_d!xX&!#R_'6^!#R_7Z!#R_QZ!#R_JZ!#R_~!#R_@6n!#R_$6oO2Q6o!#R_46p!#R_;!sA%!#R_76p!#R_06o!s9$!#R_06o!#R_Tl!zpB_O4S6q!#ZHA_!#RY?_!#ZHCm!#md~!#md~!#md^hfg!#RS9]O2S6r!#RS$s!#RS<6rQ6s!#RS%!~I$t!#RSFdf1!s`&6t!#RS7^O2S6u!#RS-gff!#RS96r!#RSBu!#RS?e!#RS7e!$1aP!#QS=[O4O1S6v!#Ex%vQ!#Q=8!s]3\O4S6wO1S6x!#G:%x!#Em9!sP$yO2S6zO!#QG;!sp${!sp&{!#QG+Q!#QB5!sw$|O!#QB:\!#QB4y!uS&y!uS46?Q!#Q52!t,$}!tY&}Q!#PP-Q!#PK2\!#PK=!tV6E!t86~!tj&~!#Mi,6=Q!#P-2\!#P-=!sB/!#P%2!sB0K!sB>L!u4C!#4b2\O4S7!#GS$Q70!#Ow2Q!#Or2\!#Or-70!#OrY!vs6!#Om,!#ME3!tr$1O3S72!tw&2Q!#OU4Q!#OP/!sV%3!xo%73Q!zu1!sY+W!sY4!#Z{%74!t1'!#N9+|!#OFJ]O4S75O3S76!|]:!sH$7O2S78!#OO:y!#OO/!#M\-Q!#O@2]!#O@E!t@$9!#OC$7:!#OC<77!#Mv/Q!#O>2\!#O>6Q!#O92!t`47:!#O9<!tA4a!t#$cQ!#NN/Q!#NI2\O4O3S7;!#NI17;!#NI+Q!#ND2\!#NDW!|O0vQ6jO1S7!#__%7<Q78O!#5i76k!#4-%k!#5a079!#5M;]!|$477!zO&7!#5MF!xT$=!th&=!#5M@]!#5M=]!#5MC!t8$>!tj&>!#5M@!t8/6l!#5<;]!#5<=]!#5<=!t{6m!tg%6m!#5$C]!#]t/m!#5$Y]!#5$@!~k%?!vL&?!#4lD!sV$@!x6&@!yx2!y1+6!sw&6!#4Z3!~H%!#4ZF^!#\z=^O4S7AO!#\z:77!#4QL^!#4QE^!#\k&7B!#4N=A!#4N@]!#4NG!t]47B!#4N=A!#4NW]!#4N$C!#4N2C!#4N=]!#4NT!#[j=g!#[j,Z!#[jI^!#[j76u!#[c/7DQ!#[cA!yQ$E!#[c'7E!#[c+!sc4fk!#z;$7F!s3&}!sP3!$1B17FQ!#O-;!tG$GO1S7H!#O1?^!#O1?^!#zdC7I!#]G$l!#]G%7I!wU&!u',1flQ3>Q7IO1!s>0!uC$7H!#]G17H!$1B$7IflO2S7J!st2!zb$!#]Q5^!#]Qc^!#]Q'7J!tU&MQ7G!#]Q~!#]QT`!#]Qjn!#U_AaO4O1S7!&9w@aO4S7L!yW>!sG$M!yZAfoO2S7N!#]N&7N!#]NG`O!#]Nc!xU'!#]N'7B!#]N7^!#]NQ^!#]NJ^!#]N~!#]N@7N!#]N$7OO2Q7O!#]N47P!#]N;!sA%!#]N77P!#]N07O!s9$!#]N07O!#]NTp!zmBc!zm%Q!zm@c!#5C?c!#]NCq!#]N~!#]N~!#]N^lfk!#]N9aO2S7Rf2O5S7S!#]N<7RQ7S!#]N%!~I$T!#]NFhf1!s`&7T!#]N7bO2S7U!#]N-kfj!#]N97R!#]NA7U!#]N?i!#]N7i!#]NYvQ6qO1S7!#|o%7V!#EN9_!#B|$O!#Mj5!{h6`!{h%W!s{&W!#\f@`O4S7XO!#N?:`!#I?49!sg6Y!#HH%Y!#NSF!sX$Z!tm&Z!#NS@`!#NS=`!#NSC!t8$[!tj&[!#NS@!t807!sB=!#Nd2`!#Nd=`!#Nd=!u45!#462!u4$\!u4&\!#NxC`!#\z/\!#NxY`!#Nx@!#ME2!tr$]O3S7^!tw&^!#O4D!sV$_!xo&_!{[&7Y!{J1!sa+W!sa4`!t9&`!#ON4X!#ONJaO4S7aO3S7b!}+:!sH$cO2S7d!#OW:Y!#OWLa!#OWE!t@$e!#OZ%f!#OZ=c!#OZ@`!#OZG!t`47f!#OZ=c!#OZW`!#M5$g!#OZ2g!#OZ=`!#OZU1!#5n27K!yu&K!#\Z1e!#5A;a!{`47c!z#&c!#5,F!x+$h!tE&h!#5,@a!#5,=a!#5,C!t8$i!tj&i!#5,@!t8/7L!#4t;a!#4t=a!#4t=!vS6!$;U%7M!#4`Ca!#4`/!$;PZa!#4`@!~C%j!tc&j!#4LD!sV$!#c1%7kQ7dO!#4D57b!sw&b!#424e!#42Jb!#\Z=bO4S7lO!#\Z;c!#4%Lb!#4%Eb!#\Z'm!#3~=l!#3~@a!#3~G!t]47m!#3~=l!#3~Wa!#3~$n!#3~2n!#3~=a!#3~R!#\X=kO3S7oQ!#\[&^!#\[Ib!#\[77U!#\[0pQ!#\[A!yR$q!#\[+q!#\[,!sc3fo!#\[%r!s3&}!sP3!#\[2rQ!#N;;!tG$sO1S7t!#N>?b!#N>?b!#\[Du!#\[$p!#\[&u!wX&!u',1fpQ3>Q7u!#\[$!uC17t!#\[2t!#\[%ufpO2S7v!st2!zc$!#\[5b!#\[cb!#\[+v!tU&MQ7s!#\[~!#\[Td!#\[jr!#TlAeO4!$39AeO4S7w!yT>!sG$x!yWAfsO2S7y!#\X'y!#\XGdO!#\Xd!xR&!#\X+m!#\X7b!#\XQb!#\XJb!#\X~!#\XAy!#\X%zO2Q7z!#\X5{!#\X<{!#\X<{!#\X1z!s9$!#\X1z!#\XTt!zjBg!zjDg!#5=?g!#\UCu!#\U~!#\U~!#\U^pfo!#\U9eO2S7|!#\U$}!#\U=|Q7}!#\U%!~F$~!#\UFlf1!s`&7~!#\U7fO2S80!#\U-ofn!#\U:|!#\UA80!#\U?m!#\U7m!#\UU!#L~'Q!#FO%Q!#[U@dO4S81O!#M::d!#H:49!sg6!t-$JQ82!#MNF!sX$!$3`%83!#MN@d!#MN=d!#MNC!t8$!$4?%84!#MN@!t807!sB=!#M_2d!#M_=d!#M_=!u45!#362!u4$5!u4&5!#MsCd!#Ms-85!#MsYd!#Ms@!#L@2!tr$6O3S8!$0u%87!#N/C!sV%8!xo&8!#L~%8!#H3&1!#N70!#Mg/!sa%9!t9&9!#NI381!#NIJeO4S8:O3S8;!#NO9!sH$<O2S8=!#NR982!#NRLe!#NRE!t@$>!#NU$8?!#NU<8<!#NU@d!#NUG!t`48?!#NU<!tA4!#NUHdO4O3S8@!#NU18@!#NU=d!#NUS!{0%8!$qO<e!{;48<!yZ&<!#4`F!w_$!$qB%8A!#4`@e!#4`=e!#4`C!t8$B!tj&B!#4`@!t8/7w!#4O;e!#4O=e!#4O=!t{57x!tg%7x!#4;Ce!#[0/x!#4;Ye!#4;@!}v%C!vL&C!#4#D!sV$D!x6&DQ8=O!#3w58;!sw&;!#3e4!$n`Kf!#[0=fO4S8EO!#[0:8<!#3\Lf!#3\Ef!#[0&8F!#3Y=E!#3Y@e!#3YG!t]48F!#3Y=E!#3YWe!#3Y$G!#3Y2G!#3Y=e!#3YP!#[-=o!$8`,b!#['If!#['780!#['/8HQ!#['A!yM$I!#[''8I!#['+!sc4fs!#['$8J!s3&}!sP3!#['18JQ!#Lf;!tG$KO1S8L!#Ll?f!#Ll?f!#['C8M!#['$t!#['%8M!wU&!u',1ftQ3>Q8MO1!s>0!uC$8L!#['18L!#['$8MftO2S8N!st2!z^$!#['5f!#['cf!#[''8N!tU&MQ8K!#['~!#['Th!#['jv!#S?AiO4!#S?AiO4S8O!yT>!sG$P!yWAfwO2S8!'Dg'8!'DgHhO!#['c!xR'!#[''8F!#['7f!#['Qf!#['Jf!#['~!#['@8!'Dd%8RO2Q8R!#['48S!#[';!sA%!#['78S!#['08R!s9$!#['08R!#['Tx!zjBk!zjDk!#5=?k!#['Cy!#['~!#['~!#['^tfs!#['9iO2S8Tf2O5S8U!#['<8TQ8U!#['%!~F$V!#['Fpf1!s`&8V!#['7jO2S8W!#['-sfr!#['98T!#['BW!#['?q!#['7q!#['O!#Z`5g!#I:,!#9~2h!#Gg49!sH4S8!%6W%8X!#L{F!sX$Y!#Gk%Y!#L{@h!#L{=h!#L{C!t8$Z!tj&Z!#L{@!t807!sB=!#M42h!#M4=h!#M4=!u45!~h3!u4$!$9B%8[!#MHCh!#Z]/[!#MHYh!#MH@!#Km2!tr$\O3S8]!tw&]!#M\D!sV$^!xo&^!#Z]&!'>U&1!#Z]>!sa$_!t9&_!#Mv33!z}5!#N/JiO4S8`O3S8a!#N59!sH$bO2S8c!#N8:X!#N8Li!#N8E!t@$d!#N;%e!#N;=b!#N;@h!#N;G!t`48e!#N;=b!#N;Wh!#Kr$!%<l28f!#N;=h!#N;Q!#4x8i!{?48!$0`%8b!#4dF!wR$g!zs&g!#4d@i!#4d=i!#4dC!t8$h!tj&h!#4d@!t8/8O!#4S;i!#4S=i!#4S=!vS6P!tg&P!#4?Ci!#4?/P!#4?Yi!#4?@!}i%!$:9%8i!#4'D!sV$j!x6&jQ8cO!#3{58a!sw&a!#Za4d!#3XJj!#Za=jO4S8kO!#Za;b!#3OLj!#3OEj!#Za'l!#3L=k!#3L@i!#3LG!t]48l!#3L=k!#3LWi!#3L$m!#3L2m!#3L=i!#3LN!#Z_=s!#Z_,f!#Z_Ij!#Z_8W!#Z_0!%v]C!yK$!%v]+8!%v],!sc4fw!#Z_%p!s3&}!sP3!#Z_2!%v]=!tG$qO1S8!%v]@j!#LH?j!#Z_D!%v]%x!#Z_&!%v]&!u',1fxQ3>Q8!$4^$!uC28!%v]28!%v]%8sfxO2S8t!st2!z\$!#Z_5j!#Z_cj!#Z_+t!tU&MQ8!%vA~!%vAUl!#Z_jz!#RsAmO4!#RsAmO4S8u!yT>!sG$v!yWAf!{X$w!#Z_'w!#Z_GlO!#Z_d!xR&!#Z_+l!#Z_7j!#Z_Qj!#Z_Jj!#Z_~!#Z_Aw!#Z_%xO2Q8x!#Z_5y!#Z_<y!#Z_<y!#Z_1x!s9$!#Z_1x!#Z_T|!zjBo!zjDo!#5=?o!#Z_C}!#Z_~!#Z_~!#Z_^xfw!#Z_9mO2S8z!#Z_${!#Z_=zQ8{!#Z_%!~F$|!#Z_Ftf1!s`&8|!#Z_7nO2S8}!#Z_-wfv!#Z_:z!#Z_B}!#Z_?u!#Z_7u!#Z_R!#9b2k!#GI4!#EE1lO4S8!%Fa%8~!#L]FlO4S90!#GM$90!#L]@l!#L]=l!#L]C!t8$1!tj%91!#L]@!t807!sB=!#Ln2l!#Ln=l!#Ln=!u45!~L3!u4$2!u4&2!#M&Cl!#M&-92!#M&Yl!#M&@!#KO2!tr$3O3S9!$:%%94!#M>C!sV%5!xo&5!#ZC&~!#Bo%1!#ZC=!sa%!%:y%96!#ZCCl!#ZCLmO4S97O3S98!#Mo9!sH$9O2S9:!#Mr:~!#MrLm!#MrE!t@$;!#Mu$9<!#Mu<99!#Mu@l!#MuG!t`49<!#Mu<!tA4!#MuHlO4O3S9=!#Mu19=!#Mu=l!#MuO!yR/9!$<<%99!#4FF!w4$>!zU&>!#4F@m!#4F=m!#4FC!t8$!%Cx%9?!#4F@!t8/8u!#45;m!#45=m!#45=!t{58!%[o%8v!#3yCm!#Y}/v!#3yYm!#3y@!}K%@!vL&@!#3eD!sV$!$:p%9AQ9:O!#3]598!sw&8!#3K3!}$%!#3:Fn!#Y}=nO4S9BO!#Y}:99!#31Ln!#31En!#Y}&9C!#3-=B!#3-@m!#3-G!t]49C!#3-=B!#3-Wm!#3-$D!#3-2D!#3-=m!#3-L!#Y{=w!#Y{,jO3S9E!#Y~Gn!#Y~8}!#Y~/9FQ!#Y~A!yL$G!#Y~'9G!#Y~+!sc4f{!#Y~$9H!s3&}!sP3!#Y~19HQ!#Ka;!tG$IO1S9J!#Kg?n!#Kg?n!#Y~C9K!#Y~$|!#Y~%9K!wX&!u',1f|Q3>Q9!$3Y$!uC29J!#Y~19J!#Y~$9Kf|O2S9L!st2!z]$!#Y~5n!#Y~cn!#Y~'9L!tU&MQ9I!#Y~~!#Y~Tp!#Y~j~!#R:AqO4!#R:AqO4S9M!yT>!sG$N!yWAp+01@O2S9O!#Z%&9O!#Z%GpO!#Z%c!xU'!#Z%'9C!#Z%7n!#Z%Qn!#Z%Jn!#Z%~!#Z%@9O!#Z%$9PO2Q9P!#Z%49Q!#Z%;!sA%!#Z%79Q!#Z%09P!s9$!#Z%09P!#Z%Sp+01A!zpBs!zpDs!#5C?s!#5CBp+01B!#Z/~!#Z/~!#Z/^|f{!#Z/9!yY$!%GD$9!%GD=9RQ9!%GD%!~O+!%GGGxf1!sc&9!%GG8rO2S9!%GG/{fz!#Z299!%GGB9!%GG@y!#Z27y!%GGX!#E62oO4S9V!#FC%V!#LNFpO4S9!%G0%9W!#LN@p!#LN=p!#LNC!t8$!$6w%9X!#LN@!t807!sB=!#L_2p!#L_=p!#L_=!u45!~63!u4$!%I;%9Y!#LsCp!#Yn/Y!#LsYp!#Ls@!#K@2!tr$ZO3S9!$7+%9[!#M/D!sV$\!xo&\!#K~9!t$$]!#Bs%1!#Z&>!su$!%Fh%9^!#Z&Cp!#Z&LqO4S9_O3S9`!tt:!sH$aO2S9b!#Mw:]!#MwLq!#MwE!t@$c!#Mz%d!#Mz=a!#Mz@p!#MzG!t`49d!#Mz=a!#MzWp!#KZ$e!#Mz2e!#Mz=p!#MzM!#4:>!vl$f!zI&f!#4:@q!#4:=q!#4:C!t8$g!zd&g!#4:@!t8/9M!#4%;q!#4%=q!#4%=!t{59N!tg&N!#3mCq!#3m/N!#3mYq!#3m@!}'%!$8/%9h!#3YD!sV$i!x6&iQ9bO!#3=59!%QZ%9!%QZ4!|`%!~rGr!#Yb=rO4S9jO!#Yb;a!~iMr!~iFr!#Yb'k!~f>j!~fAq!~fH!t]49k!~f>j!~fXq!~f%l!~f3l!~f>q!~fK!#Y`={!#Y`,n!$4]Ir!#Y]79!%DC09!+a|C!yG$!+a|+9!+a|,!sc4p+01@!#Y`%o!s6,}!sV3!#Yc2o!#K@<!tM$pO1S9q!#KF?r!#KF?r!#YcDrO2Q3:!#L{$!#Yf%r!w^&!u-,1!sF&>Q9r!#Yi$!uI19q!#Yi2q!#Yi%r!s`$O2S9s!sz2!zg$!#Yl5r!#Ylcr!#Yl+s!tX&MQ9p!#Yl~!#YlTt!#Ylip+01C!#Q}AuO!#Q}BuO4S9t!y`>!sG$u!ycAp+01DO2S9!'+;'9!'+;HtO!#Yod!xX&!#Yo+k!#Yo7r!#YoQr!#YoJr!#Yo~!#YoA!'+;%9wO2Q9!'+;59!'+;<9!'+;<9!'+;19!sT%!#Yo1w!#YoWE!zpBw!zpDw!#5O?w!#YoFF!#Yo~!#Yo~!#Yo]p+01A!#:>%!#Yu7uO2S9y!#Yu$z!#Yu=yQ9z!#Yu+!~U${!#YuF|f1!sc&9{!#Yu7vO2S9|!#Yu,!t|$f~!#Yx:y!#YxB|!#Yx?}!#Yx7}!#YxU!#L25sO4S9!&U]%9!&U]At!#L2=t!#L2CtO4S9!$5z%9!&U]A!t807!sB=!#LC2t!#LC=t!#LC=!u45!}e3tO4S:!&U]%:!&U]Dt!#LW-:!&U]Zt!#LW@!#J|2!tr$1O3S:2!tw&!&U]D!sV%!%H{%:!#Kb:!t$$4!#BS%1!#YF=!su%!%FR%:5!#YFCt!#YFLuO4S:6O3S:7!tt:!sH$8O2S:9!#M[9:4!#M[Lu!#M[E!t@$:!#M^$:;!#M^<:8!#M^@t!#M^G!t`4:;!#M^<!tA4!#M^HtO4O3S:<!#M^1:<!#M^=t!#M^K!#3^8u!#3^=u!#3^C!wJ$=!z0&=!#3^@!t8/9t!#3M;u!#3M=u!#3M=!t{59u!#5G%u!#39Cu!#Xj/u!#39Yu!#39@!|O%!&W<%:>!~}E!sV$?!~}&?Q:9O!~a6:!%P&%:7!~O4!|+%!~>Gv!#Xj=vO4S:@O!#Xj::8!~5Mv!~5Fv!#Xj&:A!~2>@!~2Au!~2H!t]4:A!~2>@!~2Xu!~2%B!~23B!~2>u!~2I!#Xh<!#uI$!#Xk+r!#XkIv!#Xk8|!#Xk/:CQ!#XkA!yH$D!#Xk':D!#Xk+!sc4p+01!-:M$S:E!s6,}!sV3!#Xk1:E!#J<<!tM$FO1S:G!#JB?v!#JB?v!#XkC:H!#Xk'E!#Xk%:H!wa&!u-,1!sF&>Q:HO1!sA0!uI$:G!#Xk1:G!#Xk$:H!s`$O2S:I!sz2!zh$!#Xk5v!#Xkcv!#Xk':I!tX&MQ:F!#Xk~!#XkTx!#XkmG!#PyAyO!#PyByO4S:J!y`>!sG$K!ycAp+01HO2S:L!#Xk&:L!#XkGxO!#Xkc!xX'!#Xk':A!#Xk7v!#XkQv!#XkJv!#Xk~!#Xk@:L!#Xk$:MO2Q:M!#Xk4:N!#Xk;!sA%!#Xk7:N!#Xk0:M!s9$!#Xk0:M!#XkWI!zpB{!zpD{!#5O?{!#XkFJ!#Xk~!#Xk~!#XkaE!#:>%!#Xk7yO2S:Of2O5S:P!#Xk<:OQ:P!#Xk+!~U$Q!#XkEp+01Af1!sf&:Q!#Xn7zO2S:R!#Xn1Dp+01C!#Xq9:O!#XqA:R!#Xq>p+01B!#Xt6!s?+O!$f}M!#Ke2w!#Ke=x!#KeCxO4S:S!#GF%S!#Ke@x!t8/7!sB=!#Kv2x!#Kv=x!#Kv=!u45!}?3!u4$T!u4&T!#L2Cx!#XE/T!#L2Yx!#L2@!#JW2!tr$UO3S:!$8X%:V!#LFD!sV$!$8V%:W!#K=9!t$$!%A-F!su%!$6,%:Y!#XECx!#XELyO4S:ZO3S:[!tt:!sH$\O2S:]!#M6:!%A-My!#M6E!t@$^!#M9%_!#M9=\!#M9@x!#M9G!t`4:_!#M9=\!#M9Wx!#Ju$`!#M92`!#M9=x!#M9I!#3@8y!#3@C!w+$!%;/%:a!#3@@y!~D-:J!#3/;y!#3/=y!#3/=!t{5:K!tg&K!~sDy!~s0K!~sZy!~sA!|1%!%D`%:b!~_E!sV$c!~_&cQ:]O!~C6:!$??%:[!#X#4^!}xKz!#X#=zO4S:dO!#X#;\!}oMz!}oFz!#X#'!%Kt=!t^$!}l>y!}lH!t]4:!%Kt=!tA4!}lIy!}l%!%Kt2:!%Kt>y!}lG!#W}@D!#W},v!#W}Iz!#W}7:!--O/S:gQ!#W}A!yF$h!#W}+h!#W},!sc3p+01!-LJ$S:i!s6,}!sV3!#W}2i!#IN<!tM$jO1S:!'\d@z!#IT?z!#W}Dl!#W}'I!#W}&l!wa&!u-,1!sF&>Q:l!#W}$!uI1:k!#W}2k!#W}%l!s`$O2S:m!sz2!zf$!#W}5z!#W}cz!#W}+m!tX&MQ:j!#W}~!#W}T|!#W}mK!#P3A}O!#P3B}O4S:n!y`>!sG$o!ycAp+01LO2S:!,nU':!,nUH|O!#W}d!xX&!#W}+e!#W}7z!#W}Qz!#W}Jz!#W}~!#W}A!,nR%:qO2Q:q!#W}5r!#W}<r!#W}<r!#W}1q!s9$!#W}1q!#W}WM!zpAp+01@!zsC!sK&!zs=!sG&!zsEN!#X-~!#X-~!#X-aI!#:G%!#X-7}O2S:s!#X-$t!#X-=sQ:t!#X-+!~^$u!#X-IEf1!sf&:u!#X-7~O2S:v!#X-1Hp+01G!#X-:s!#X-Bv!#X-BF!#X-:F!%sfS!#:y1{!#KPC|O4S:w!#G1%w!#KP@|O!#Wj<!sB/!#Ka2|!#Ka=|!#Ka=|O!#WjB!u4$!&@$%:!&@$D|!#Ku/!&@$Z|O!#WjO!tr$yO3S:z!tw&z!#L1D!sV${!#L1%{!#K$9!t$$!'~&&1!#Wj>!su$}!tM&}!#WjC|!#WjL}O4S:~O3S;0!tt:}O4S;1O2S;!#Ly;|!#LyL}!#LyE!t@$3!#L|$;4!#L|<;1!#L|@|!#L|G!t`4;4!#L|<!tA4!#L|H|O4O3S;5!#L|1;5!#L|=|!#L|G!~z?!vf$!%D{%;6!~zA}!#WL-n!~i<}!~i>}!~i>}!#WL4o!{5&o!~UD}!~U0o!~UZ}!#WLA!{k$!$/T%;!&XXD!sV%!&XX%;8Q;!}}8;!$?>%;0!}k4!{H%!}ZG~!#WL=~O4S;9O!}Q;;1!}QM~!}QF~!#WL&;!'je=;!%H}A}!}NH!t]4;!'je=;!%H}X}!}N%!'je2;!'je>}!}NE!#WJ@H!#WJ,z!#WJI~!#WJ8v!#WJ/;<Q!#WJA!yD$=!#WJ';=!#WJ+!sc4p+01!-b5$S;>!s6,}!sV3!#WJ1;>!#Hs;!tM%?O1S;@!#Hv>!ud$!#Ph<~!#WJC;A!#WJ'M!#WJ%;A!wa&!u-,1!sF&>Q;!,a,$!uI2;@!#WJ1;@!#WJ$;A!s`$O2S;B!sz2!zd$!#WJ5~!#WJc~!#WJ';B!tX&MQ;?!#WJ~!#WJSp+01A!#WMmO!#O[DB!#O[FBO4S;C!#O^@!sJ$D!yoAp+01PO2S;E!#WV&;E!#WVF!v6%!#WYc!xg'!#WY';:!#WY7~!#WYQ~!#WYJ~!#WY~!#WY@;E!#WY$;FO2Q;F!#WY4;G!#WY;!sA%!#WY7;G!#WY0;F!s9$!#WY0;F!#WYWQ!z|ED!z|GD!#WYBD!#WYFR!#WY~!#WY~!#WYaMp!#:V$!#WY6!~V%2S;Hf2O5S;I!#W\<;HQ;I!#W\+!~d$J!#W\IIf1!sf&;J!#W\6p+01CO2S;K!#W_1Lp+01K!#W_9;H!#W_A;K!#W_BJ!#W_:J!%=ZYE!zZ4@O4S;L!#G'%L!#KJ?p+01A!#WI<!sE3!#Ka1!sE4K!sEAL!sE=1!#WU9!sK&S;!'Ld%;!'LdC!sX&!~u+Q;!'LgY!tn9!#W^>!t{+NO3S;O!u$&O!#LFC!sV%P!#LF%P!#K=8!t'+Q!#B4%1!#Wd=!sx%!+b_%;R!#WdB!vR'!#M3Hp!#=Q&SO3S;T!t}=!sK$UO2S;V!#MB:Q!#MBK!sw&O!#MEA!tF+W!#MK%X!#MK=U!#MK?!v4'!#MNC!ti8;X!#MQ=U!#MQV!zO'3S;Y!#MT2Y!#MT<!{-+O2!s$?Q!#3#;B!}z-;C!~k?B!~kAB!~kAB!|{4;D!{$&D!~TGB!~T0D!~T]B!~TA!{^%!&Y_%;Z!~=E!sV$[!~=&[Q;VO!}v6;!$>V%;T!#W]4W!}PNC!#W`<!sE&S;\O!#Wc;U!}GPC!}GIC!#Wi']!}D>\!}DDB!}DK!tf4;]!}D>\!}D[B!}D%^!}D3^!}DAB!}DC!#Ws@L!#Ws,~!#WsH!wK'!#Gj4;K!#Wv0!,[FB!yZ+!,[I+;!,[I,!sf4p+01P!#Wy%a!s6,}!sV3!#Wy2a!#I;?!tP$bO1S;c!#IABC!#IABC!#X&Dd!#X&'Q!#X&&!,[[&!u7,1!sF&>Q;!,[^$!uR2;!,[^2;!,[^%;d!s`$O2S;e!sz2!zw$!#X&4!|b+!#X,^!sk+!#X0$e!t^&MQ;b!#X0~!#X0WE!#X0mS!#P2DF!#P2FFO4S;f!yrA!sJ$g!yuAp+01TO2S;h!#X0'h!#X0JEO!#X0d!xg&!#X0+]!#X06!yD$!#X3P!yw%!#X6H!t,%!#X9~!#X9@h!#X9%iO2Q;i!#X95j!#X9<j!#X9<j!#X91i!s9$!#X91i!#X9WU!{,EH!{,GHO4S;k!{,AH!#X<FV!#X<~!#X<~!#X<aQp!#:q$!#X<:FO2S;l!#X<$m!#X<=lQ;m!#X<+!~p$n!#X<IMf1!sf&;n!#X<:GO2S;o!#X<1Pp+01O!#X<:l!#X<Bo!#X<BN!#X<:N!$a}S!#K^4D!#W_@E!#W_@E!#Kr@E!#Kr@E!#W_FEO4S;p!#IM%p!#L1FE!#L1/p!#L1\E!#W_S!t{$qO3S;r!u$&r!#LHD!sV$s!#LH%s!#K<<!t'$t!#Ai%1!#W_>!sx$!%1]%;u!#W_FE!#W_OFO4S;vO3S;w!t}=!sK$xO2S;y!#M>:t!#M>OF!#M>H!tF$z!#MA%{!#MA=x!#MACE!#MAJ!ti4;{!#MA=x!#MAZE!#J}$|!#MA2|!#MA@E!#MAC!#W>%f!~J?F!~JAF!~JAF!#W>4!%lk%;g!~3GF!~30g!~3]F!#W>A!{=$!$9i%;}!}tE!sV$~!}t&~Q;yO!}U6;!$@8%;w!#W>4z!}/NG!#W>@GO4S<0O!#W>;x!|~PG!|~IG!#W>&<1!|{=!td$!|{AF!|{K!tf4<1!|{=!tG4!|{LF!|{$<2!|{2<2!|{AF!|{A!#W<@P!#W<+p+01C!#W?LG!#W?8o!#W?/<3Q!#W?D!y[$4!#W?'<4!#W?+!sf4p+01T!#W?$<5!s6,}!sV3!#W?1<5!#HA?!tP$6O1S<7!#HGBG!#W?BG!#W?C<8!#W?'U!#W?%<8!ws&!u7,1!sF&>Q<8O1!sA0!uR$<7!#W?1<7!#W?$<8!s`$O2S<9!sz2!zx$!#W?8G!#W?fG!#W?'<9!t^&MQ<6!#W?~!#W?WI!#W?mW!#O8DJ!#O8FJ!yoCJO4S<:!yrAp+01XO2S<;!#W<&<;!#W<JIO!#W<c!xd'!#W<'<1!#W<:G!#W<TG!#W<MG!#W<~!#W<@<;!#W<$<<O2Q<<!#W<4<=!#W<;!sA%!#W<7<=!#W<0<<!s9$!#W<0<<!#W<WY!{&EL!{&GL!{&CL!#W9FZ!#W9~!#W9~!#W9aUp!#:k$!#W9:JO2S<>f2O5S<?!#W9<<>Q<?!#W9+!~m$@!#W9IQf1!sf&<@!#W9:KO2S<A!#W91!}W$S!#W99<>!#W9A<A!#W9BR!#W9:R!#W9R;k!#K:>I!#K:@I!#K:@I!#V^FIO4S<!'z\%<B!#KQFI!#KQ-<B!#KQ\I!#V^S!t{$CO3S<!#}k%<D!#KhC!sV%E!#Kh$<E!#J\<!t'$F!#A0%1!#V^=!sx%G!tP&G!#V^FI!#V^OJO4S<HO3S<I!t}=!sK$!};$K!#L^9<F!#L^OJ!#L^H!tF$L!#La%M!#La=J!#LaCI!#LaJ!ti4<M!#La=J!#LaZI!#JD$N!#La2N!#La@I!#LaA!~=<J!~=AJ!~=AJ!|M4<!,yq%<:!}~GJ!}~0:!}~]J!}~A!{0%!$:$%<!$:$D!sV%!$:$%<PQ<KO!}H6<I!sw&I!}64!z\%!|zJK!#VQ@KO4S<QO!#VQ:<J!|qPK!|qIK!#VQ'R!|n>Q!|nDJ!|nK!tf4<R!|n>Q!|n[J!|n%S!|n3S!|nAJ!|n?!#VO@T!#VO0G!#VOLK!#VO7<A!#VO0TQ!#VOD!yY$U!#VO+U!#VO,!sf3p+01X!#VO%V!s6,}!sV3!#VO2V!#GT?!tP$WO1S<X!#GZBK!#GZBK!#VODY!#VO'Y!#VO&!+xF&!u7,1!sF&>Q<Y!#VO$!uR1<X!#VO2X!#VO%Y!s`$O2S<Z!sz2!zv$!#VO8K!#VOfK!#VO+Z!t^&MQ<W!#VO~!#VOWM!#VOm[!#NKDN!#NKFN!yoCNO4S<[!yrAp+01\O2S<\!#VO'\!#VOJMO!#VOd!xd&!#VO+R!#VO:K!#VOTK!#VOMK!#VO~!#VOA\!#VO%]O2Q<]!#VO5^!#VO<^!#VO<^!#VO1]!s9$!#VO1]!#VOW]!{&EP!{&GP!{&CP!#VOF^!#VO~!#VO~!#VOaYp!#:k$!#VO:NO2S<_!#VO$`!#VO=_Q<`!#VO+!~m$a!#VOIUf1!sf&<a!#VO:OO2S<b!#VO1Xp+01W!#VO:_!#VOBb!#VOBV!#VO:V!$-bS!#K,4L!#K,@M!#K,@M!#VDFMO4S<!,/p%<c!#KDFM!#KD/c!#KD\M!#VDS!t{$dO3S<e!u$&e!#K[D!sV$!&lH%<f!#JO<!t'$gO2O!#Kz5!#VD0!sx$!&hb%<h!#VDFM!#VDONO4S<iO3S<j!t}=!sK$kO2S<l!#LQ:g!#LQON!#LQH!tF$m!#LT%n!#LT=k!#LTCM!#LTJ!ti4<n!#LT=k!#LTZM!#J9$o!#LT2o!#LT@M!#LT?!}t<N!}tAN!#U{4!%d/%<[!}]GN!}]0[!}]]N!#U{A!zg$!$:F%<p!}FE!sV$q!}F&qQ<lO!}#6<!,7y%<j!#U{4m!|YNO!#U{@OO4S<rO!#U{;k!|PPO!|PIO!#U{'s!|M>r!|MDN!|MK!tf4<s!|M>r!|M[N!|M%t!|M3t!|MAN!|M=!#Uy@X!#Uy0K!#UyLO!#Uy8b!#Uy0uQ!#UyD!yW$v!#Uy+v!#Uy,!sf3p+01\!#Uy%w!s6,}!sV3!#Uy2w!#F~?!tP$xO1S<y!#G+BO!#G+BO!#UyDz!#Uy']!#Uy&z!ws&!u7,1!sF&>Q<!-IJ$!uR2<y!#Uy2y!#Uy%z!s`$O2S<{!sz2!zt$!#Uy8O!#UyfO!#Uy+{!t^&MQ<x!#Uy~!#UyWQ!#Uym_!#MuDR!#MuFR!yoCRO4S<|!yrAp+01`O2S<}!#Uy'}!#UyJQO!#Uyd!xd&!#Uy+s!#Uy:O!#UyTO!#UyMO!#Uy~!#UyA}!#Uy%~O2Q<~!#Uy4=0!#Uy;!sA%!#Uy7=0!#Uy1~!s9$!#Uy1~!#UyWa!{&ET!{&GT!{&CT!#UyFb!#Uy~!#Uy~!#Uya]p!#:k$!#Uy:RO2S=1f2O5S=2!#Uy<=1Q=2!#Uy+`O2S=3!#UyIYf1!sf&=3!#Uy:SO2S=4!#Uy1\p+01[!#Uy9=1!#UyA=4!#UyBZ!#Uy:Z!#UyS!#Jd4P!#Jd@Q!#UZFQO4S=!&lV%=5!#J{FQ!#J{-=5!#J{\Q!#UZS!t{$6O3S=!%ZY%=!%ZYD!sV%!%ZY%=8!#J-<!t'$!1v'%Q1!#UZ=!sx%!#}L%=:!#UZFQ!#UZORO4S=;O3S=<!t}=!sK$=O2S=>!#L09=9!#L0OR!#L0H!tF$?!#L3$=@!#L3<==!#L3CQ!#L3J!ti4=@!#L3<!tG4!#L3KQO4O3S=A!#L31=A!#L3@Q!#L3=!}S<R!#U94|!#RU%|!}<GR!#U9/|!}<]R!}<A!zF%!$8y%=B!|}E!sV$C!|}&CQ=>!|^7=<!sw&<!|L4!yr%!|8JS!#U9@SO4S=DO!#U9:==!|/PS!|/IS!#U9&=E!|+>D!|+DR!|+K!tf4=E!|+>D!|+[R!|+%F!|+3F!|+AR!|+;!#U7@\!#U70O!#U7LS!#U77=4!#U7/=!1OAB!yU+!1OD+=!1OD,!sf4p+01`!#U7$=I!s6,}!sV3!#U71=I!#F<?!tP$JO1S=K!#FBBS!#FBBS!#U7C=L!#U7'a!#U7%=!1OV&!u7,1!sF&>Q=!1OY$!uR2=!1OY2=!1OY%=L!s`$O2S=M!sz2!zr$!#U78S!#U7fS!#U7'=M!t^&MQ=J!#U7~!#U7WU!#U7mc!#M3DV!#M3FV!yoCVO4S=!'{0EdO2S=!'{0'=O!#U7JUO!#U7c!xd'!#U7'=E!#U7:S!#U7TS!#U7MS!#U7~!#U7@=!'{<%=PO2Q=!'{<5=!'{<<=!'{<<=!'{<1=P!s9$!#U70=!'{<Xe!{&EX!{&GX!{&CXO4S=R!{&Ef!#U:~!#U:~!#U:aap!#:n$!#U::VO2S=S!#U:$T!#U:=SQ=T!#U:+!~p$U!#U:I]f1!sf&=U!#U::WO2S=V!#U:1`p+01_!#U::S!#U:BV!#U:B^!#U::^!#U:S!#JF4T!#TsFUO4S=!2ll%=W!#J]FU!#Ts/W!#J]\U!#TsS!t{$XO3S=!&k-%=Y!#JtD!sV$!-DH%=Z!#Ih<!t'$[O2O!#K;5!#Ts0!sx$!-Az%=\!#TsFU!#TsOVO4S=]O3S=^!t}=!sK$_O2S=`!#Kj:[!#KjOV!#KjH!tF$a!#Km%b!#Km=_!#KmCU!#KmJ!ti4=b!#Km=_!#KmZU!#IV$c!#Km2c!#Km@U!#Km;!yY/=!'u9%=N!|sGV!|s0N!|s]V!#TRA!y}$d!ti&d!|\E!sV$e!|\&eQ=`!|=7=!+%D%=!+%D4!yQ%!{oJW!#TR@WO4S=fO!#TR;_!{fPW!{fIW!#TR'g!{c>f!{cDV!{cK!tf4=g!{c>f!{c[V!{c%h!{c3h!{cAV!{c9!#TP@`!#TP0S!#TPLW!#TP8V!#TP0iQ!#TPD!yS$j!#TP+j!#TP,!sf3p+01d!#TP%k!s6,}!sV3!#TP2k!#EU?!tP$lO1S=m!#E[BW!#E[BW!#TPDn!#TP'e!#TP&n!ws&!u7,1!sF&>Q=n!#TP$!uR1=m!#TP2m!#TP%n!s`$O2S=o!sz2!zp$!#TP8W!#TPfW!#TP+o!t^&MQ=l!#TP~!#TPWY!#TPmg!#LLDZO4O1S=p!yrCZ!yrCZO4S=q!yuAp+01hO2S=r!#TS'r!#TSJYO!#TSd!xg&!#TS+g!#TS:W!#TSTW!#TSMW!#TS~!#TSAr!#TS%sO2Q=!2[D5=t!#TS<!2[2<=!2[21=s!s9$!#TS1s!#TSWi!{,E\!{,%u!{,C\!{,C\O4S=v!{,Ej!#TV~!#TV~!#TVaep!#:t$!#TV:ZO2S=w!#TV$x!#TV=wQ=x!#TV+!~s$y!#TVIaf1!sf&=y!#TV:[O2S=z!#TV1!u7$c!#TV:w!#TVBz!#TVBb!#TV:b!&:_X=!&4T%=R!#J'F!/r;/!{@6Y!{a&!#J?WY!#T4SYO4S={O3S=!#ym%=|!#JVD!sV$!'xs%=}!#IJ<!t'$!,$QF!sx$>!&^5%>0!#T4FY!#T4OZ!#KC@ZO4S>1O!#KC;~!#KCOZ!#KCH!/rY'>2!#KC<>1!#KCCY!#KCJ!tf4>2!#KC<!tG4!#KCK!/qh$>3!#KC1>3!#KC@!/qf9p!$gc&ZQ1c!~`%!ye%!#F3$2Q!#AK+u!|~7Z!|^-!#A/4Q=yO2Q1!t6/[!t6'z!t6/!-GL%!vJ&O!#;#:[!u;%g04E;!sC4\fxO5!wq%g02o`S>!#;h7!uK$uQ=vO2O3!0gV;p+01]O4S>5!{m$!sK&>5Q4h!#54%F!#MI+!sb6^O4S>6!z?$Q2uQ>6Q4h!w8$1Q3cO3f}!sx'!sJ$3Q4D!tS$!s+$!t+1f0!{,&7!s3%!sn0pB012FS>8Q1cQ2FQ3cO2S>9!t`7_O4S>:f0O6i2Q1E!s`$Qf0!}++!tq%!tX'4hQ>8Q>9Q!sY%!sT,n20!xS+!s-$!s'$!u&'l!vc7!tx$S>;eQ>;Q4D!tv%!sU$!#RW>h!#RW0[!#RW8f0!#GU>_!#GU0S>!&edB!vG+!&eg+>!&eg+S>>Q>!&ej6!/kS$S>?!s6,!#RO&>!&ej9>?!#CQ?!tS$@O1S>A!#CTB_!#CTB!/l6CS>B!#RO'm!#RO%>B!#3#$!u7-1!sF&>Q>B!}[$!uR2>A!#RO1>A!#RO$>B!s`$O2S>C!sz20!w%$!+'Z%>D!#RZ9_!#RZf_!#RZ'>C!ti&MQ>@!#RZ~!#RZWa!#RZm!-ms%>E!z'@bO4S>FO1S>G!z'Cb!z'C!-mSD>Hp+020O2S>I!#R`&>I!#R`Ja!~1/S>J!#RcX!xp'!#Rc'>D!#Rc:_!#RcT_!#RcM_!#Rc~!#Rc@>I!#Rc$>KO2Q>K!#Rc4>L!#Rc;!sA%!#Rc7>L!#Rc0>K!s9$!#Rc0>K!#RcV21!{6&M!{6@dO4S>NO1S>O!{6Cd!{6Cd!{6EPp+022O2S>Q!#Rl~!#Rl~!#Rl_mp!#;9$!#Rl:bO2S>!+|o$>!+|o=>RQ>!+|o+!#3#$T!#RlIif1!sf&>T!#Rl:cO2S>U!#Rl1lp+01k!#Rl9>!+|{B>U!#RlBj!#Rl:j!#RlLi2R1b!s3$R!#@G?^O4S>V!#@G+V!#km+2F!#DO$f!vt$W!#C5%>>f0O3!sC$!#FO0!t'6aO4S>X!t',X!t'+!sj%!#CQ>k!#CQ0!/&l9f1!~a6>!'ZQ0>YQ!#B\->E!#;-+!#BO%S>ZQ!sL+!#BR'>!+1/'20!#@o&H!#@o&!sT+1!sF&>Q>!+1/$!so2>!+1/2>G!#:Z$!sm1!#QH:!/1Z'>[!#@v9b!#@vf!/$`+>I!tp%3MQ>F!#@v~!#@vWd!#@vl22!#dKDeO4S>\O1S>]!#8cBe!#8cB!sr$^!#8fB_p+023O2S>`!#@v'`!#@vJdO2S>a!#@y-bO3S>c!#@|W!xv&!#@|+[!#@|:b!#@|Tb!#@|M!/%5~!/%5A>`!#@|%dO2Q>d!#@|5e!#@|<e!#@|<e!#@|1d!s9$!#@|1d!#@|W4!{<Eg!$B6Fg!{6Cg!$pGE25O2S>f!#@p~!#@p\!#@br20!#9L%!#@b:eO2S>g!#@b$h!#@b=gQ>h!#@b+!~k$i!#@bIlf1!sf&>i!#@b:fO2S>jQ1@O3S>k!#@e+op+01!/%T:>gQ2[O3S>l!#@h=j!#@hBm!#@h:!/%]Mi2S4Eerr!tm$Sf1!#?nE`O4S>m!#?n+m!#Z<,nQ2GO3g02E=S>o!|n&>J!#?z7j!#?z0]O!wb$p!#?}0!#GOq!w\%!w25a!y^%q!y^>aQ>q!y^,2O2S>r!y^Jkf1!sf&>r!y^2>g!#G51n!x/$!yN;a!#G5Bg!yKCl!yK;l!yKK!wX&>p!x>,2p!#E:/!xM$!&q%%!~i~>g!#E|,g!#=?-sO5S>tf3f2!~s=tQ!~fN3!sY,!x-'!~K65!w{2!~=A!u3-j!u3/u!x/74!~T;4!~TC!399+!sK%!#h-$9!{o%19!wy&5p+01b!wym4p+023!#7d<iO2S>v!uy-!'N3,S>wO5S>xf1f6!x-:vQ>!#}M+27O2S>yO6S>z!x>G20f1!si&>!#}P;jO2S>{!#7~%|!xY+23!~\$!}V;v!#7~%}!xg>{!ul-{!ul/~!xg&S?0!}s921!}s:!s?%!}s7!tq%012?!xW&!xt$a!xt%2O!xd$!#=Km!xe&>x!w,%!#6J%!w]K!s'$!w`5!wE5!s'$!|{3!w:$!vY1!v9&!v\8!sB+!v_A012>g03aQS?1!tO,!y>,hO2S?2!u5'!~h%b!zY,6O2S?3!yg$g00T9S?4!2}MT?2O5!tJ$O3!t2,!2}OJ!sX$Q!tq%2O8p+01Zp!#z,%9f5!#t=$T1H!ua$T!s7%!s2&1f0O2!#su'101!#sv$!yh&T!#8i-!sZ&S!v}$FQ>nQ3cO3!#qY/!0/M%!s3+!#qV&2FQ!#X^+Z!#X^6>M!#b[+!s\&!#XADn!#?E0a!#XAD>sO3S?5Q!#W`2_!#W`'3!#W`&_!y5%Q!sT,!y3%Q3>Q>_O1!sA0!#W`$]!#W`2]!#QD$!sm1!#W`:e!#W`&?6!#W`9e!#W`fe!#W`+`!tp%3MQ>\!#W`~!#W`Wg!#W`m5!#iH$?7!#OM?h!#OMFh!#OMBh!#OMF6O2S?8!#WW&?8!#WWJgO2S?9!$E4b!xg'!#WQ'?6!#WQ:e!#WQTe!#WQMe!#WQ~!#WQ@?8!#WQ$?:O2Q?:!#WQ4?;!#WQ;!sA%!#WQ7?;!#WQ0?:!s9$!#WQ0?:!#WQW7!{,&<!{,@jO4S?=O1S?>!{3Cj!{3C!sr$?!{6E8!$E:~!$E:P!#WLs!#>M%!#Ck2?2f2O5S?@!#P_<?2Q?@Q?!%HHJof1!sY,!#PR1!+0i$S?A!#A^+2p+021!#E}9?2!#E>%B!#E}=!+0oB20!#Ec:0!#V}NU3Ewh!tl$U!#V|3!ss$!#>t,20!#m{+?CQ2GO3Q!#Vd+b!#>E7m!#>E0`O3O2S?D!#>H-S?E!y-t!wF%!y-59!y-%F!y->9Q?F!#Do+5O2S?G!y;Jnf1!sf&?G!y;2?2!#Vg02!#py$!y8;9!#VgA?2!#VgBo!#Vg:o!y5KS?H!w[&?D!xD,2p!#Cc/!%5|$!#Qol!~/<!#6z+?!$:1-5S?I!#Vg<?2Q?I!~CO3!sY,!x-'!~56!#Vg2!~#/>x!#V<=!}k34!}kC!#V</20!#V<,21Q!#V<0e!wKm7p+026!#V<<lO2S?J!wX-J!#SN,?KO5S?L!#V<<?JQ?L!|p,:O2S?MO6S?N!wkG23f1!si&?M!#V<:mO2S?O!#7=%P!x-,6!~1$!}'3S?Q!}-'J!#7@%R!}1>O!uo-O!uo/SO5S?!/6R$S?U!}N924!#7]:!s?$O2S?V!#VEJd!#VE-e!#6<m!xn&?L!w6%!#6$%!wfK!s'$!wi5!wN5!s'$!|Y3!w@$!v\1!v<&!v_8!sB+!vb/!#528Q!#V@$!tJ%!yB,kO2S?Wp!#X'-1e!z],9!$N9$mQ!#V8WW!#V8$6O!t&-!#V8M22Q!ti%5!#V8$!%ba$!#V8+!uO$!#V3bU!vk$FQ?C!#V3$>PQ10Q2F!wI'F!#IR'!1DQ&Ff1Q2GO3S?X!w/%S?Y!s?&0!s?&Z!sa,1!sa&S?[!sT%Q?[!sT&!4l\$S?!4wR%g04FRf0O1f!$M<-120!u8-R!ty$Y!yE$Rf0!#@8+3!#@8-3!#@8%S?]f2O2!uX']!#@C$2F!uU1!+NW$!t[%Q1HQ?\Q?X!y['S?^!s:$XQ?Z!sp+2tf2f1!sY&S?_!uO'_!$Rn%2Ff3!sB&`Q?\!sr'g04G4!t;%!uY9i2V2b!zn%Vi2W2b!3^w$W!u%&?^!un$V!s+$Wf0Q?7!#SL+}O2S?a!4l%$!tS&!sF$G!w|'Q?a!s4$O2!sG,!sd%6!#L'%b!sT/!sA+}!v9-!#5m%0p!#La&!sT$10f5Q1<O3S?cO2!sK3}!#;U%1Q?>f5O2Q11f5Q32Q?>Q??!}['!#;3&2FQ?<!t>&0!s%$!wn+u!wn0!tE$2!4}O$!wo%d!s;&!#]5$!s[+!wp/e!wp'e!sR&3f!$\5'g01g8!wdAX1m!wW$Xi2Y1n!s1$YS?f!tx&?d!w_$X!s+$YS?gf!uy$9Q2{!w]%!v3'9!vX$g02FOS?h!vN0:!sA$S?i!tn&!,Ia$S?jO2S?k!sQ3}O3S?!#oM$1!#Q%9mO4S?mO1S?nf!%gE$f8!wC$n!#Pc6!sT$oO2S?p!|N%qO2S?rQ?4Q?iQ?jf0!$X-%2{!uk$>!#32&0!$YS$!$'6CnO4O1S?sQ!#R]An!#R]BnO4S?t!#R]2S?!,oy1S?v!v`$i2Z1w!ww$Z!$Y9%2!$Nj$!u8,f0Q1<Q!sg3!sd$!#4%%1c!uk$<O2S?wQ2uQ2!-T=$g04GTQ2{O1O6!w`$f0O6Q?jeO4O3i2[2EwpB212[!s+$!#7'$[!$\%&!|y+7!|y-?fQ!yU-}!yU4}O3g00i`S?xQ?kQ!wh&lQ?q!wh,}!|L'1Q?sQ?v!$ad$?v!xl$sQ?tO2S?y!#;g'Z!wS=m!wS+S?z!#4:%!#XK-<!#3F%{!xi@o!xi%|!w4/!xG6oO4S?}!#W~@!uP,!t9820!t9%~!ua$~!t?&!y`:20O4S@0!y`4@1!vO%@1!sl&@!#?7%i2\4pos0!x;$\f0!v%0;!v%%@!{l'?s!vX$!u56c!|I,!vW+?|!sT6S@3O!5#_+@3O3S@4eQ@4Q!58'0FQ1G!#@D%?O2S@5Q!5$^,!s<&!{V&!#@m'!sO$!zr$?!#8g$IQ11!s5$!#jN$!sU%@6!{l$!~p$@7!sd,@O2S@!#d4$MQ1QQ6GO2S@9Q!56j'6!&y?%1<Q6H!#<@'@:!s/';!55u&`!se%!56E+!zQ$1S@<!56?/!sk,pB1!sF$=Q1XQ1]Q1aQ1b!tU'5O2S@>!tU-5!tU,6!tU,?!s/'@!tU15!tU5A!tU16!tU3BQ1eQ@?f4Q1dO1S@CQ1\f7!s3&DQ@:!5,;,!55L$Q1!55H$Q1x!s<${f1Q!55C%O4S@EQ!55,%Q1}!50]8!52?7!513BQ2C!53C&!4z`%2S@FO!51>$Q2@O7S@GQ!52$'!t2W=Q2Cg02YeS@H!s7'8O3S@I!t5+!sf?@IQ2CQ!sa+@FO3S@J!sa&O7O8Q2EQ2I!51|$!51p$!51g$!wq$5!s+$!#FW$!51O-IQ2Kf!z}$K!{J%f1Q32!~q$O2S@L!~I&L!s;$!sO%M!#N:-!51E6J!#3S6=O4S@!%G]$Q@N!#4M9=O4O1fTO4S@O!51p&]7__sat!uD&]i2^!s7&1!s7$^i2_!s7%19!s7$_i2`!s7&8!s7$`!s='a!s_&!#4O$a!se'b!s=&!vS%b!t5'c3z17!s3$ci2d3H!s3&d!s+$=i2e8heq_!#5F'e!s+$\!#4g%!#5=$?y!#55L?}!#554P!#55-PO3S@QeQ@Q!#553@5Q@7Q!#3w$@9Q@;Q@<Q!~`2@>Q@@Q@AQ!}I'Q!}B$Q!};B!|~E!{}gQ!{/+!{jBJ!sS0!{\[!{R-@M!{H&MQ!{?AQ!zP'!y6%!yS%!yp%!s+$`!s2-a!sD-b!sV-c!s+$!yX&!s+$!yL&n0112R01!#m\$!s:$R!#@0&n!yC&3c!yC'!s8'?z!y{$!,%nAS@R!uY&RQ!#F;$e!#Bi,qe!#wm$!#Bc6!$w8/1000!s'$!sL$U!sR'!s2,!#Lt22!#Lt$2J!#Lg12!#Lg->]!1sG$1f0Q32Q>]Q>^!#Lg+!$${'f1!$$z'!#~G$!s8$!sI$!$',-!sU+2!sU+5!sU&!#Ma'!$'M-!sV+4!sV+7!sV&4!sV/!$'V=23O!#l7/f!$'VE~O3S@S!s?%!$'$%8Q3>f5!#9l$TQ!sC,!to$?>!$'&1?>O2Q32f5!sa$O2S@!2{}$!s^/!$'68!/V_'@V!$'69j!$'6f!/Ml+@U!t|&MQ?=!$'6~!$'6W!/Moaf8p+02;O2S@!2z['@!2z[9?K!$%-X!v_'!$%-'@!2zA7!w<$!$%-Tj!$%-M!/L&~!/L&A@!2zJ%@XO2Q@!2zJ5@!2zJ<@!2zJ<@!2zJ1@X!s9$!$%-0@!2zJKf:!#@R$2S@Z!$#@30!$#@~!$#@-!#y&s!{K$7!#l^5f2O5S@!2xI=?OQ@[!#M++!|7$\!#szH24f1!sf&@\!#o5:nO2S@!2xR$S@^!#je+!#kn$!#y::!,bB$S@_!#7p&!#o24@]!$#LB5!#nm:5!$#LNf3Eov!tl$f!$#L'!#:3'3!#:3'6!#:3%!s~$O2S@`Q!$#K1w!#::72!#::0eO3O2S@a!#:=0!yDr!#uz9?J!yD%b!yD>JQ@bQ?M!y7J!#uF%!sY%!y7$?QQ!#tO@!xC,!#sS6!$Ug9@a!vt,2p!#>0/1!#>0%!|xr?T!#}P=OQ?TQ!|TN3!sY,!|T'!|96!#su2!|'A!#5N+@!2|s-!$U6>!|?34!|?C!#}x05!#}x-6Q!#}x0j!wHm!#4V$!#}x;21O2S@c!uv-c!#{/,@dO5S@e!#}x<@cQ@eQ@6O6S@f!x-H8f1!s\,!#5\82!~p$!$_V$S@h!xI,;p+02:!#5\9@c!#5\%i!xW>!$\w,@!$\w-@j!$U%&@kQ!#5v89!#5v:9O!$U%Oi!#}b-j!#4Vm!xX&@e!w,%!#4B%!w]K!s'$!w`5!wE5!s'$!|k3!w:$!vY1!v9&!v\8!sB+!v_A!#}b,!tJ%!y9,0O2S@l!u0+!$[P$!#=/+>O2S@mp!#|F$!#}eU@l!#}e$;!#}e$!$\W%!#}eM7Q!tl%:!#}e$bp!%+F$!#}eof!vn$FQ@`!#}G$!#N7$7Q3>f4!#K_$!#PX,@T!#P81!sS$:Q3>f7O1!#O~F6!#<j0i!#O~D?SO3S@!/v$0?n!#Oa2n!#K&$2O2Q@n!#OUBm!#OU'o!#OU9m!#OUfm!#OU+W!tp%3MQ?m!#OU~!#OUWo!#OUa;!|;+!,\2'@p!$Q}JoO2S@q!$Q}b!w#'!#Ou+o!#Ou:m!#OuTm!#OuMm!#Ou~!#OuA!,\A%@rO2Q@!4Km5@!4Km<@!4Km<@!4Km1@!s9%!#Ou1!4KmKf=p!#ri&t!#Ou~!#Ou2!#IIs!#9D%!#>]3!+P%$@!4I^=@lQ@uQ@m!#F+I7f1!sY,!#@|0@c!#@o%v!#<P+:p+029!#@o:!+Oj$S@w!#@o=c!#OMB8!#@U:8!#OMNg3Ebs!tl$g!#OM+1!u4$Q3>f6!#a-$x!#O;1?K!#9O75!#9O0h!#O;$y!#9R0!xpr!w0%!v^5q!xp%!-j\=@qQ@!-j\+!#Xk${!x}J6f1!sf&@!-j_2@l!$O]19!w[$!xz;q!$O]A@l!xwC7!xw;7O!%#FP@y!x>,2p!#>g/1!#Fo&!}n~!}n$!#IM,l!$OZ/@|!#Q0<@lQ@|!~&O3!sY,!#GF'!}t5!#Q03!}f-@e!#P`>8!#P`:8!#P`F8!#P`-9Q!#P`0m!wKm?p+02>!#P`<4O2S@}!wX-!/cl,S@~O5SA0!#P`=}QA!$-4,BO2SA1O6SA2!wkH;f1!si&A1!#Pm:5O2SA!6-%$SA4!x-,>p+02=!$OZ3A5!x''}!#7#$A6!}-=A3!uo,A3!uo-A7O5SA!4<7$SA9!}K:<!}K;!s?$O2SA:!#PvJl!#Pv-m!#69m!xn&A0!w6%!#5}%!wfK!s'$!wi5!wN5!s'$!|Y2!w@%!v\1!v<&!v_8!sB+!vb/!#Pv?!tJ%!yB,!w:$;p!#R\-1!+gA+2AO2SA!$a5$!#PvWA;!#Pv$>!#Pv$:!#KB&!#PvK:Q!tl%=!#Pv$!&/T$!#Pvqg!vn$FQ@x!$O?%!$H;031!$H;%!sC%1!$/|$!w&%SA=Q11f0f1O2SA>!sX,!$H8$3cO3SA!$6[%QA?Q11f2f!w:$@!s;%g03CZ!$H8@h1!#>i$h!s+$I!tm&A=!yJ$!$i$$I!$AV$;Q3>f8O1!$AZ$1!s4&!s@$O!#}1&!$<t%!#QV,s!#z9$9!yY%!yI$Q!#}:4!$<~%!s^-|O2Q@ZO!#}:9!$2M81O4O1SA!%r<2A!%r<$f!$<w&O!#}_G;!#B60!/A{3SABQ!#Tb3@jO3!#T3A22!#T3&AC!#T38!sH%GO2O2SAD!#T6\!sn%!#T6$t!vQ:2O4SAEO1SAF!#TU$AE!#TU~!#TUV24!#TUa@p+02CO2SAG!#TU&AG!#TU8@~!#T5YtQ!v_$!#T5'AC!#T5922!#T5S22!#T5L22!#T5~!#T5@AG!#T5$AHO2QAH!#T54AI!#T5;!sA%!#T57AI!#T50AH!s9$!#T50AH!#T5KBp+02EO2SAJ!#T5dSAK!#T8>!#N8s!{2$?!#Ao5f2O5SAL!#N8<A3QA!$l},!{v$!#vZJ<f1!sf&A!$lz:26O2SAN!#DF%O!#?v+!#A#$!#NH9A3!#CY%P!#DC=N!#NKB=!#C~:=!#NKJSAQO5i2i4Ene!6aB$i!#|o1?~!#:@2~!#`}$2O2SAR!#TZ1@d!#9J7:!#9J0m!#Ek$S!#9M-!yHt!#K79@}!yH%!&v\=@}QATQA1!y;J!#J[&T!#Ep'A5Q!#Id@!xG,!#Hh6!#S89ASQ!#S80;!#S80n!#Nkl!||&A8!#Re<A3QA8Q!|XN3!sY,!#I5'!|=5!#Re2!|/A!#ML,N!#|oJ=!#S5:=!#S5F=!#S5->Q!#S5/!$,>$!wHiDp+02C!#S5<9O2SAU!uv-!/]D-5SAV!#S2<AUQAV!#5g+GO2SAWO6SAX!x8H@f1!si&AW!#5j::O2SAY!#5j%Z!xS,!s'$B!#5j:U!#5j%[!xa>Y!ui-Y!xa4SA\Q!#6%8A!#6%:AO!#|vN21!#R~,22!#4]m!x_&AV!w&%!#R~&!wZJ!s'$!w]5!wB5!s'$!|r3!w7$!vY1!v9&!v\8!sB+!v_A!#R~,!tJ%!y6,8O2SA]!u0+!~Z$!'\b+2FO2p+02:!#R{X]!#R{$C!#R{$!t&%!#R{N?Q!ti%B!#R{$j!#bl$!#R{pi!vk$FQARQ3cO3g03?nSA^!#MM61O4SA_Q3DO2g03@PSA`!|'$0Q!s<%3Q2u!s1&2SAaO2QAC!t%$!sM'!sz63O4SAb!&Lg'2FQ30f!+x]925O4SAc!#{d'cO3f1!t%=4!#OL$3SAdp+01Z!$nD$!4Qp,Acg01HTSA!/xr&!s<+0bRSAf!s</!-y11!t\+!+/|$SAh!&Vb+!&W<4!sQ%i!sQ&jO1SAk!zZ%!t^1!$1H+3Q1HQAh!s?-!&Qe%3!s\+!t:%!&[[@25O4O3!tF$!t80!,@P4!tq%l!sQ&!tD%l!tD/Q!&Y=-!3/m4!si+mO1Q!&YY/32!3/e5p+026O4SAnO1Q3MQAnO1SAo!&Wy$!&Zx7!sU%p!&Wq01HQAj!t}'i!/Wi2!tb+q!u7'1!$m9%QAq!$jE$Aq!3\7,OQ1T!3Km%Ar!w-+1Q1<!#U165O4!x-2!%t14!tM%sQ2xO!&UV,Asg024:SAt!s<31_nSAu!wH,sQ2yO3SAv!yD,!uf$g0099!t8,O2SAwg00:GSAx!y#A!vd$yO3g025M!sh1z!vx/Akg026[SA{!sa%!sv$1>QAwQ!t1C7O4O3SA|g00<`!sA,f0O3SA}O3i2j1!6ac$j!#7Q&!3P\$75SA~!va7Q!&]L'1!&f++f0O2SB0Q6b!#81%PSB1!&^q;!wu%!{m1g006hSB2!w|8B3!}C/!wU$B!|X%!wN&v!}<-I!w-8B!-KC'O3SB!&[v%!#5-6!sS$6QAfO3SB7!v3,!t'%g!v19!$tT%!s$=!zZ0B6Q!#5=&B7Q!#5,>!t[$!%&j%B9!~R,Ap!s:&:O1SB;!t278!#4n0B9!s?-!#4nEAy!#4Z6B!ub%QB5!#431Ao!#3oI7O4SB<!#3o$B<O1!#3l>7!y=%!#3i/B:!uy,!#3i5!vO$=!#3i3B!/Vx%B=Q!#3TE6!#3TF!t8$>!#3T1B>Q!#3O0B>Q!#3J,B>!#3J$B?!wx,!uG%AwQA|Q!~U1B;Q!~PV8O4O3QA}!#`^%!~5/Q!~066!~0/!}j?6!}j5Q!}e6!v5$@!}e5@!}e-B?Q!}e?7O!}b-!yf'F!y`9A!}_$!}\E6!}\FQ!#X/'2GQ2uQBA!#@l/!4P3-F!w=7SBBQ!#@M0BBQ!#@HC!6L[%3!#@B?!sK'O1O!~I5!s{69O4SBC!~`1!ta&C!#?=-BC!#@[Z9!#@[K!tZ$D!tD0D!#@[Q!6\`$!#3gH:O4SBE!#3g%E!#3g@!sR$F!#3j3!wM<!uA$G!#6y%!vp+G!#476!sQ$I!#474!+uy%BI!#47F9!#47F!t8$J!#472J!#472J!#47/J!#47%K!yf,!uG%!#3hE:!#3h$!#4Z/6YQBHO1!#4_V;!#4_P9!#4_J9!#4_H!v]$L!#4_4L!#4_-KQ!#4_>:!#4_H!z+$M!#?@%N!#4bD9!#4bG!uQ+M!#?;+NQ!#3x>:!#3x3BF!#3d,Q!#5]1!u@6;O4SBO!#Ob7BO!tU%!%=c$AeQ10!sw2f0!s_/!xb$FSBPQ>9!t97<O4SBQ!&t:0!uT,BO!#6_D;!#6_F;!#6_/!t/-Q!t/E<!t/G<!t/-!w$F=!$PG,!#9s%!ym;>O4!trE?!trG?!tr/!x/&fQ!wa<@O4f1O6i2k2_!&+7$k!wj&!#XH00!#XH2!&yF81!sF'ki2l4Hho!%Fv$l!st+1!st3i2m1!%+;$mi2n2E!72x$n!y9$6YQAdO1Q>9!s;,i2o1en10212R!#zp,o1012Y!%+E$!s+$@!wg,Aa!wg:1!wg1!&z~K2!#;M%!#o[&oO!&z~:!$$w\3!$$w'32f>p!$2y%BR!$%'93O4SBSO1SBTO2SBUQ3MQBS!$%-~!$%-W5!$%-aAp+02DO2SBV!$%-&BV!$%-8A7!$%-XBRQBT!$%--2uQ!#_7$2!$%6:3!$%6T3!$%6M3!$%6~!$%6@BV!$%6$BWO2QBW!$%64BX!$%6;!sA%!$%67BX!$%60BW!s9$!$%60BW!$%6KCp!#h%$!$VBr!#zXs!z~$@!#~N62O5SBY!$$z=NQBY!#jf+!{j$Z!#wHI=f1!sf&BZ!#r6:7O2SB[!$PA1!#l1$!#r3:N!$PAAB[!$$tB>O!#qq9!7DuE!}|'!s-$RQ1!%;a0?!%aW-!+9;$SB\!#>T,!sK&!%;n+AFf!3\[$f=Q32QAF!%H162!'=~$!#?F'!#In&B!%>?%BR!2[%'!s3$3!#oa%Q>!#7Y7O2QA!$>@%f<!ti0@!u6/>!u6&]!u62A!sK/?!#O/+!td'AG!tW%AG!td-AG!td@!#e\$A!2>-%SB^!#@E&p!#zT$!t?,B!td&_!%H?/!%W1$E!%_tC28!&;]E2!6y<?!sG&!#4@0!%Bz3B`O!%IY&CQB`O3SBaeSBbQBa!%Wk<HO2SBc!yk'J!s<,!sp%!}>,!sO$!zq$HO!%Wk/!3Rq%!sU%Bd!#I{'SB!%r@,IO2SB!%fA$G!wV:<O4SBgO2SBh!t]/QBg!t[1!s7$SBiQBg!tW,QBg!tU0i!tU-j!xr==O4O2SBkQ1!%L[\!s%%Q1!s%8!7f4/g02QRSBl!s1%R;!sH$QO2SBm!7fO0!s%/uO1SBnO1SBoO1SBpO1SBqO1SBrO1SBsO2SBtO3SBu!7g@%!t,$Q!sx+BpO2SBvO3!7g_/BoO2SBw!s:'v!s\-rO3SBxO3O3SBy!7g\$tO2SBz!7hQ3j!s+$!u1-BsO1SB{O2SB|O3SB}!ta't!sY9BrO2SB~O3SC0!sQ'v!tP$O3SC1!s,%2Q!7iv7!sp'!us$C3QC1O3SC4!sS8Bv!s\'q!uV%C5!uM'C6!sS&!s/+!s\,|QC4!sN&!7kE;B{O1SC7O2SC8QC2!sU1BzQ!7kD,!s$/!%]-2!s+/!7kR%4Q!7kM$!t&$9O4f2!sG'!s=$6O2SC:f7!%]e+O4f1!sI05O2SC;f3!%^0,C<O4!%^2C3!%^Io9!%^I,O!7sX,C=O1SC>O2SC?!%T^G!sm%2]O2SC@Q2>Q!s^+O7SCA!to<!7kN89O6SCB!t@A!t5%!7kN+CC!7ld$!%WH%!v^i!tm9:O6SCD!7n^GR!7]~,CEO2SCFQ2>Q!%bO'!7nf;!%XmAFQ2C!us/G!vKBF!vK0!w\%H!vKD!sy>g03IGSCI!ub$=O2Q2C!uL,SCJ!t&DA!tL_!%dL%!tM&;O2Q!7sm%!'Tl&SCKO3SCL!%fl/CEO1SCMO2SCN!tx+O!tVg?QCFO3!t;$!7t0&SCP!t$D!z4P;O6SCQ!xVBN!tR2R!{yF!z#F!sw'!%a7C!%kY[!%`y'SCS!%aQF!uZ-T!%b'I!wq%@!wq$SCU!{r,8SCVO8!s$/!%bJFi2p4__x!#UJ$pi2q4__x!sH%qi2r4__x!sP%ri2s4__x!#bU$si2t4__x7!s4$t!s+$7i2u4__p!#Jx$ui2v4__p!t$%v!#@TB!7vp,6!#E:'3f6!#B^%f7!s9'!#GO$C!%3Y$!s]$f!#}`%f5f2!#C5+f2Q1<O2SCXQ?cO2O2SCY!$b5%2O1f3O2SCZQCWQ!'^x&f6O!'^w,SC[f9O!'_>%f;f9O2f7!tY%?Q11f;f!3|i%1f8!sO%!#JJ,32!s;%SC!16p%C\f!1\x%1QC\!sx%!tk$]O!$A;,!s+N!%fl0!7l`$q!s+$!'#&$!$~=$t!s+$7!s+$u!s+$vf0Q!3^t?!#HL$4SC^O1SC_O2SC`!#I'+VO2SCaQ11!#Fh6!s]$b!#GJ$CbQC_f<f:Q12!s_$fSf;f=fJf@f\f]p!,z^%2TOB!zR$8i2w!%o>%!7{&$!&&G$!%h\$!#cY$!%hz@wi2x3z!%pQ%xi2y3H!s3&y!s+$!%iB7012Q!s+$k!#exF!#Pb2!#RM+BTf!1gb$f>Q32QBT!#Mt63O4SCc!#RP/!#Q2,!ss,!wZ94O4O1SCdf!0W;$f?Q32QCd!t774!#S^&Q!#Q#3!t40B<O1SCefB!sx%B!sx$e!sx77!sx,!#OQ7BcQBeQ!#N;$BhQBjQ!#L^}0!#GP;C7!}p%f!#I82C8!#Kc'B|!s/&C!#Ku1qO2SCg!#Ir3vO3SCh!#JP%O3SCi!s,%j!#I,9!#LT'Cf!tB,!s:'B|!s:5CgO3SCk!tG1!v\$1l!#BU+O2!tY$Q!#MF$!#MJ'!tL3!uK+!u@+C!vD1BnO2SCl!#Kj%m!uK'n!#Kq%o!sw48!t~'}QCiO3SCp!tI4Cp!s7/!sj5B|QCn!s\5j!s7&!#L,c8O2SCqO4SCr!#L0'C:f8!#K~7!#Kt$!s1%9!sJ/SCsO4!#L%[!#J;=!#@x??!#G$/Q!#IuH!#FrD!#F8E!t|9!#ByB!%{E%!#?k$N!#J>+!#Ek$tO2O3SCu!#J5,!#C<]C?Q2>Q!st+!ujD!#G&C!#FJr<O6SCvQ!#Eu/!#Bb2!%~0M!';z$q!#BL$!#BD$!#B<$i2z4__x8!s4$z!#BJ$!#BB$!#B:H!#B=07O!#B=+7!#Af,!-Kc%!#B8%CYQCZQ1If<Q11f3QC\!#:T$!s_$;Q32f9f:O2SCwO3!#Ay+7!#Ay-f:O!#Av&=f:O2!&EM$IfAQ11f<f!0jq%1!so%!#Av/Cw!s`%Cwf;O2SCx!s5'Q32f<f=!#:'$!#AmU!#AsTz!#Ay7C`!t^$_fSO2SCyQCaQCb!#<$6HO4SCz!#AB<[!#AD1D!y2$!#@G$!#A9S!s+$x!s+$!#A'k!$#}/1!$#}&!wt0@t!we%@t!#j8,@t!#j8?2O4O2Q@!-SJ&!#ik4@!#ik-BT!#iRB3!#iR/Cc!#i>AC{!{2+>QC{O3SC|eQC|!#i;<CO2!#i82C!sj'QAM!s6%!#i'/C!#gT-AM!#gT'QBZ!}I$!#hs:7O4SC}!t=1Q!s7%!#hp,C}O2SC~QC}!#hp,C}!tB/C~!tB,!wO<8!$;X$!#C2v!#>D1!#g1,1rO3SD0O3SD1!#?`$D!#>X&D!#>P/!#>D8!#>>%!#>&';f6!#>5+6!#=i,D3!#c:54O2SD4!#c:-!#c7s!#8}88O6SD5!#_WGOQCtO1O2SD6Q2>Q!#[/'!#_O<!#bGB!so%!#^z/!#;SZ!tO:D!#WeEg03EZSD!$&#$!#^&$QO2SD8Q2\Q!,rf$SD9!#Xb&D:!#XbND6QCFO3!#?bh!#`$-D9O2QCK!#^X1!t,gN!#_W'!uk+!#]2+!sf>g036kSD;!uy';O3SD<Q29Q!vy%!vn%6B!vn%!8Se'D>!#?zk!#?fLHQ1If6!#Z@'4O3SD?O!#Zr%?!2i],f9Q!&@#$1[!#9;'MQ32f6!&:<&!#?N'Q1[!#?O/4!sB'f7!#\+$!,lm%!$7W$4f5O2SD@f6O2SDA!&PK0!#>\Z!#YK5!#[?$Np+02!{;$!#S^$!#6s6CO4SD!#8n&JQ1<QDCO2f:QDCf<!#UW9CO4!%@\$QfNf;f@fWfXO!#=k$!#>m}Q1JQBU!vQ$SDDeQDDg04H6Q32f?p!%O$%DEQCdO2g04HXSDFQ1JQ!s9&Q11QCdQDE!%-W$!s<&O3Q3!$%q$3QA!%k<%FQ!s_%BV!s<$nO1SD!$&O%DGQBVO!+et@2AO!$>C-24O3O2SD!$A{$!%AG&DI!$9[4f1!$9R/!$pw58O4SDJ!$9i?8!$9iT8!$9iM!7s'$SDKO3SDL!$9o~!$9o932f!tW$IO2!$9x$DMO2QD!0wY5D!0wY<D!0wY<D!0wY1DM!s9$O!$9x/D!0wYKfHp+02K!$9x^SDO!yK$ISDPO5!$9ps!vl$E!%,L<;O2SDQf2O5SDR!$9}<DQQDRQBf!$9pIBf1!sY,!$9p9<O2SDS!$9p1Ep+02!7pk:DQ!$9pADS!$9pBC!$9p:!7pqKSDTO5f1Q1JQAJQCeO!$Tv,!}s%3!s4,4h!%MrBB!#3T05!#3T$U!#3T-!$F-5!#3I;9O4SDV!#3I?9!#3IT9!#3I8!~o~!~o/Gp+02J!~o+WO2QD!$Ei5D!$Ei<D!$Ei<D!$Ei1DW!s9$!~o2!$EiLIp+02LO2SDY!$Eld!~lt!vi$F!|F7!~_$Z!~_>SQDZ!$:`+JO2SD[!~lJCf1!sf&D[!~l;=O2SD\!~l2!#4k$!~l;!,8nBD\!~lCD!~l;D!~lM!%3b$1!$Z9&!}3%!+U363cQ2sQ>7O1SD^!$^{&!+Tr%!~-&D!%1i$D!'[V$!~=6:O4SD`f0O6!s{02uQD`!~S&SDaO3g00S]SDbQ!$W~HE!#4308!#43$c!#43@!+T5'!#3f1<!#3fT<!#3f~!#3fCJp+02M!#3f'dO2QD!+,B5D!+,B<D!+,B<D!+,B1Dd!s9$!#3f1!+,BKfLp+02OO2SDf!#3fHSDg!#?]8h!#3l{!vo$I!#?Z<?O2SDi!#3y$j!#3y=iQD!&<9,MO2SDk!#3yIFf1!sf&Dk!#3y:@O2SD!%{t2Ip+02!7na:Di!#3yB!%{tCG!#3y:!7ngLDm!$R\&SDng02@;SDo!}S,!},M;O6SDp!}0$SDq!|}~!|},DY!|t&rO2QD!&3f5D!&3f<D!&3f<D!&3f1D!s9%!|t2!&3fLKp+02NO2SD!&3f]SD!#W[$ISDv!#6u7DO3SDw!#6x-7!#6x$x!#6x-SDyQ3_!sg'!$X=&2FQ6d!ws%f2O3SDz!%ok$D{!t3'7g02ANSD|!sL/}p!%s'$!~Ik!|=%!|b,>O2SD~!~2&2Z!$iX6>O4p!#=r+1O4SE!{T&!uQ,Dz!';C$E1!twwQD}O2SE!-%$,E0QA{!y?$!%7:'7Q!vX+3O3Q!8hg4!{W4!8hz$O5SE3O3SE4g03R7SE5!zo2!$jx3g04I<SE6!s>6JMSE!#n@0!${3&g04K]SE!#re0QAe!$kZ7!$l$5!$km7?!$km&!|X&2xf0O6SE9O2i2{2g!#3}${!#4J&!#4L5ISE:!#9Fs!x&&!#6k3!5~j$E;!#99=~QE;!#99+LO2SE<!#99IEf1!sf&E<!#991Di!#9+1Hp+02!0nY:D!5~lBDi!#9+B!0nY:2!0nYKSE=Q!#8t%eQ3_QDpQ3kQDyQ3e!wsx!|w&|!#6|%2O3SE>O2SE?!}+0!$f=,!#4~%!sS'!%9>,SEA!}I&E>!#3H$!#t6&!s^$E!%9V$SEB!}{<10!}{$!}O%CQE9!vA&!{1BDQE:g02BH!vV&Dp!vJ,Dw!vMh!yP%QD!80j%!tV1QDyQEDg04Ll!t86!st'!t@?!{>+!97J~!97J6p!#81'p!&-r&!%`y%1p+!&X{%;!+~V%D!0?e$!+C;&Dx!x,'!%iL%EO3SE!8J'&!se%O3SEF!sM,3!{r%3SEG!#F@nDi!%id$!%fq2GO3SEH!%ft+!y6$1!%ft+!zL$IQ!#>+0JO3SEJ!tmhNp+02M!#<d+CO2SEK!%f^$O!%c/;;O3SEL!%c2+<!#?x-!ul+!tu$M!tuoEK!s~$!{E/Q?4!tE,I!s'$O3SEN!tEhMp+02L!v<,BO2SEO!t8+<O=!z6$!tJ%O2SEP!%b4WEO!%b4$M!%b4$!t&&!%b4MIQ!td%LO!{t$!+:h$O4O4!%b4I0!%b4?8Q!8~e-!#UU$!#Du+!#OOo!#7z-!#Cz8?!#Cz$!#\m$!#Cz$Q!#8J%!#8&1!'IJ'!#7t1ECQ!#B$DQ!#A{4Q!#Av9Q!#Aqq@!#Aq9R!#9`@Q3j!#IS2!#I8,Q!#H~$@!#H~l!}A%QDl!#Hq?@!wu%!#@d%!wu$SO!#Hq'!#Hcl!t\&!#HX/S!xe14!xe~!xefA!xe8!#?DF!,F0$!}S%g!}Sw!#5]%2f!v{%SET!}V=B!x_%!~-%!x_%U!#Bz-f2!%GK17!#<a$BO3SEV!#Bk,!$]a$3SEW!#Bj4f4QE3O3!x?~!x?fC!}~:X!xB,SE!/;E%O2SEZ!~+1i!~+EC!~+m!#<O'!~+@CO4SE[!|~,!xN%\!~/w!t_'!~//\!~/~!~/uD!xn:]!#JPH^!xk&EZ!vqr2p!9,=$SE_!}}&!xA02O4SE`!}i0!%jV27!#D4$CO3SEa!xg%C!}\75!}\&!uh-SEb!yD&!#?-'4!#yT5f5!#nK$f!-Bp+2!&qF$!{|EG!{|mRp+02Q!#D-+GO2SEc!|1@GO4SE!sc$O!w:$!|1%e!|1w!tl&!|10e!|1~!|1uH!|1:f!#;=K!vfgP!wt$Q2hf4f3O=SEgQ!#:};F!#:}$!|Y%f5O4!|706!|74!yM$F!#Vd/f!'gv$SEh!|A68!#:w~!#:wiG!w|8!wy3!#3b&!{r/6!vN27!vN48!t/%!vN0!5p#$!vK69!vK&!yE2!#Ki51!#SC$f9!8\C5SEi!#4/59!#4/%8!#4/TK!#4/lVp+02U!#4/+KO2SEj!#4/?K!z`%!s2$R!#4+$k!#4+v!ti&!#4+/k!#4+~!#4+sL!{-H!#4%<!wE8I!wE%Qp+02Pf8O4SEl!{Z0:!{Z4;p!#X{$!{Z/:!{Z;<!#3#~!#3#iK!vwF!&NU%!}%/<!}%&;!}%1!#L:,PQ!#u8%f;O3O2SEm!~#/!}PEN!}PmYp+02X!}P,NO2SEn!}P@N!y1%!|G%!}P%o!}Pw!ti&!}P0o!}P~!}PuO!}P\!#G[&m!xi'9f2f=!#oX%O!9{S$!#{A7!zE,@!zE&?!zE1SEpO3SEq!&m&%!yo+!#x%%Q!sE%r!u5%!y}lZ!x?$!y},OO2SEs!&RX%!y}9OO4SEtp+02W!z,$f3O4SEu!z$,!uo%EqQ!#GQn!tw/QErO2!&TL+Eu!#{Y=!w>,A!w>&@!#<`3!#5H~!#5HhP!zoJ!#lk+f?!&T[&f@Q!#lb+f@!z^DD!vF&C!vF/SEvO4SEwO3SE!&u&$SEy!zd7!sH$zp+02SO3SE{!xnk^p+02]!zg,SO2SE|!&U?%!zg9SO4SE}p+02[!yX$!#5i$~!zg4!'62$SF0!tzwQEzO2SF1!&W9+E~!zmHE!wM&D!zm~!zm{T!zm8SF2!#TW,F!%~p'!#rd,N!zf&!z}+2Of@!#<`+!z1%!yktE|fB!#<F&!yG0BO4SF!$dV'IQ!y9tF1!tH&1IQF4Q!v2/012M!#C_/B!#C_3Cp+02R!#C_&B_!#CU5D!yD~!yDkS!yD:5!#56-!#4c/Ev!#;l0fD!sn%3SF6!y2wAO=Q!xv/!tT+!#;$n!t?&4t!t?&!y%%!xA5E!xA%F2O2SF7!|^,8!#8S'!sS+0!#7k,3QF6!#Ix-D!ye4E!}q%!#8n0!#43$E!#8Z/F9!wE2Fp+02U!v%m`p+02_!#8;+UO2SF:fDfC!#8;;UO4SF;!va$p+02\fDO4SF<!wz3F9!wzp!tw/fFO2!tq&1IQF<!x%6G!}D~!}DkVO!#?QHSF=!%FF&fF!yb-!$Ue$!tk'!$Uj$17!$[t$XO3SF>!yv61!yv1?!yv2Jp+02Y!w}m!s'$c!yv,YO2SF@fHfGO=SFA!yy:YO4SFBp+02a!xj$fHO4SFCO2SFD!y|2?!y|p!t}/fJO2!tw%!y|$C!y|6K!y|~!y|kZ!y|1SFE!#8E'F!z&7G!#>c,@!u^&Hp+02W!z1&!x6$XQ17!w8p!y&+H!zs5!{J,!zy/I!#GC$FJ!wV,1!ug%!x}le!tp$!z|,ZO2SFKfIfH!#5t;Z!#Uq$b!z{$fIO4SFL!#5q3I!#G-%M!twr2e!tj&1IQFL!zo62!zo~!zok[!#5mIi2|5Hown'pB112|!sE$H!vlhc!x0$!xe,XO2SFNfGfFO=SFOQ!+c2$!z7-p!#ZJ&YO3SFPQFDO2SFQ!#FI%!xT$FA!#3L:!yL$!#?P%!}H4Q?4QFJQFQQ>9!s2$PQFDQ1c!#6M+!s<$AQFCf0f?O4O!8p1+|fIf0fBO!#@H$TfGf!&sRK!%[6/f!&U9$SFRQF8!#@g1!#ca8F!y}~!y}kU!#5n2S!z$4Q!#<g0<!#<b+<Q1!$U45fJ!un~!unkY!un3T!un4SFUQ!#8V1!ub5I!ub~!ubkXO!#3Q@Q?xQ!#9a2<!#9\0V!#AW'F>!s+$O!#8G9XO4SFWp!#F%'fGO4SFX!#8J3V!#8J%YQ!#8Ji!#4\%5;!#4O&Z!tv$XQFUO2SF[O2SF\!#3-%YQF\Q2H!s2$ZQF[fB!s1$XQFUf>f0!#3E&i2}3Hr!%;7$}!#3>71!#3><!sD-!%MI/!#^I?C!#Eu%B!wD/O4SF]O3SF^!#f%:!sE%_p!#TL$!vpk!#LF$!#8N+RO2SF`fAf@!#>5;R!#>5$!#dj$fAO4SFa!xi4^!#F&o!tt/QF_O2!to&1IQFa!#^75Ez!#9[%5!#<:4e!',K_!#ql%!sZ&}i2~3Hmv!s3$~!yHC!s+$|!sLH!$KL&6!$K@y!$OJ-!$[&'!$l[+3f2O4SFbO3SFcO!#qI-!$@e/!$\a'Q!sQ%d!#UT2QF!}h$B!$\_0Fd!#<;9!tX64f3!#b},X!#p\@Q3iQE^O5!%XI$@!s+$H!w6%i301p!$m|$3!w;&12!&QL'mO:!$qu0!$~+1!#w@9?!{Hm!$Y$+!w2%E!1sY,!#vcl!$Q#&!x@/Q!#vc3!$N2BDh!$hqs!$L8%!$x^52O5SFe!t~,!$hq3lQF!&Ca,NO2SF!%;mJGf1!sf&F!%;m;AO2SF!,xB1!$I_&!$h~9!1NbBF!,xBB2H!$h~:H!$h~KFh!$M8&2FQ!:j'2!#:>+f!'fm&IQEVQ!#3dpEO!{3'UO2SFi!{6'?\!t=$T!s+$UQ!$J,,Fj!z#0!$|/vt!$|/$FkO2QFk!$|/4Fl!$|/;!sA%!#B\1!$|/$Fl!$|/0Fk!s9$!$|/0Fk!$|/K!v`$PO2SFm!%,}IFn!}Kt!$Ga&!z}2EK!}K%o!}K=EKQFo!}K,QO2SFp!}KJJf1!sf&Fp!}K;DO2SFq!}K2!z4%!}K:EK!}KCq!}KCK!}K;K!}KMr!wh&Fj!};03!};,a!x+rEK!:R~%E`O!#9H'?`!t:$_!s+$`Q!$Ke12NQ!:Rf+s!'T>$!&gR8f5O2SFs!#>5'4O3!}[6!%GQ4f5!'n8&Ft!}wA!%Xo3f5O4SFuO1SFv!~;-MQ!s:%w!%9K%Op!#FK&xQFvO2SFyO2QFyQFw!~O3z!~O:v!sy$Q!sF%!~T5Fw!sA$f5!~T-y!s9$!~T/5QFy!~TLQp+02TO2SF{O4O3SF|!~WE!~Tt!$Mw%!~T4c!~T%!6?+=EcQF}!~T,UO2SF~!~TJNf1!sf&F~!~T;HO2SG0!~T2!$?Z%!~T:c!~TBG0!~TCO!~T;O!~TLG1!/&='!~L$4!#nG15p!%4;$!x0k!$K>$QFq!$60?D!#O,$Lp+02Kf3O4SG2!#3$+!tx%5!tx26p!%F+&!txi!$Q;%!xP+EO2SG3!$QH$!u,:E!u,%!#8;%4O4SG4!#4j01!$Ln27O!%H,'!&DT$!w^$!&y&/Q2sf6!#5>73{!#54T7!#54%!#51@Y!#4m/3XO1SG!#3M${Q3YO2SG6O2QG6QG!%Hg00SG!9P`:v!sm$QG!9Pe9G5!sA$f7!#4a+G6!s9$!#4a-7QG!9PeKf!wZ$VO2SG8O4O3SG9!#4a~!#4a9Tp+02S!%Fo<IO2SG:f2O5SG!%4\=G:QG!%4\,WO2SG!%4\JPf1!sf&G<!#4n:JO2SG=!#4n1!$Qi%!#4n8G:!#4nB=!#4nBQ!#4n:Q!#4nJO5SG>!#gC$2Ff7Q!'':3!~}+:!w3%3SG?!xIrG:f8f7O=QElO2SG@!~N@;O3SGA!~Q+:!~Q3SGB!~T,1!~T84@!~T/SGC!~WI;!~WG!:dS'!~W%4:O1SGD!#@F%Up!#q;%GEQ4;O2SGFO2QGFQG!2_;1SG!2ZH:v!sy$QG!2ZM9GD!sA$f;!~c-F!s9$!~c/;QG!2ZMKfWp!#y#%GH!#Kt:SGI!~c~!vS$!}j$!~c=MO2SG!+wR$GK!~c>JQGK!~c,[O2SGL!~cJTf1!sf&GL!~c2En!'q2$GM!~Y,!$Kp+!~Y7!,mo%GN!~\=En!~\CU!~\;U!#@LLOO5SGP!#p1,L!~P,!%6}$!#>Ol!#5d$QG0f7!$Gj=H!#>B$!#>|$f7O4SG!;^:%IQG?QG@!~{,!~I-Q3cO1QGCQ!zI4GO!#C#$!uI$!$Zk%!$+/,L!x5$!zdpGJf<f;O=SGR!uZ:M!uZ%!~n$Tf<O4SGS!#5L??!#@t,>!#5I4T!u~2!%`MkYp+02\O2SGU!#YQ$GVO2QGV!#YQ4GW!#YQ;!sA%!#YQ7GW!#YQ0GV!s9$!#YQ0GV!#4[K[p+02^O2SGX!#8&$Y!#@@~!#@@9\p+02[!#4[<QO2SG!9+p$G!,3M=GZQG!,3M,_O2SG!,%wJXf1!sf&G!,3M2F`!#4[%]!#4[+!$KC%!+Rs2G^!#4^&!9+x$SG!,&>=F`!#4^BY!#4^:!s?$O2SG`!#4aFa!:Oq&!s7$E!w|k!#7W$!wl,LO2SGbf;f:!#4Y;L!}}%!#@U$f;O4SG!,oV%GRQGS!#4W,!}W3!z~5En!#KQSp!$eX$!#KTE!&3P7NO4SGdO1SGe!#@B/!s:%f!}E$UQGeO2SGgO2QGgQGf!~T3h!#@6;GdO1Q!sF%!#@65f!sA$!tU%!~\,g!s<$!~\-!sG$QGg!~_4!~7HGa!$|@k!$aC%Esf>f=!y#<PO4SGip!#8Y'f?O4!+<\+!xZ+GZ!xZ,SGj!#8=4BO3Q4zO2SGk!#870l!#4[s_p+02^!#4[<TO2SGm!#4[$n!#4[=mQGn!#4[+bO2SGo!#4[I[f1!sf&Go!#4[2:!#Mh1!$Qi$!#B5:m!#g-B:!#4RB\!#4R:!8vXKSG!%Wo&G!,wF'9f2fC!#=Y'!xN%!x-j!$Ov%!u`5!z,,F!$wG+4O5SGq!+>e<F:QG!-o~,cO2SG!-o~I2\f3!sf&Gr!#S+:VO2SGs!#9w%t!xE,!zD%!+?53!xs+!#9t$u!xH=Gs!|m-!#i&-!+?C?]!x\1!+?C+]!x\9!$ic,E!$ic'FQ!$ic,F!xHm!s'$c!xH5@!xH-@!xH1v!+?,<F@QGv!xH,gO2SGwO6SGx!xKH`f1!si&Gw!}Z3!2}%$SGy!x>,!$72$!#?74z!sZ'!;&i$SG{!}c>K!u_-K!u_1!7#6$SG}!}}:a!}};a!#?Q&~!~$5!#?:'!$g:+E!$g:'F!#6rm!xH&GvfH!#6N&!wMLH!wM5!w?6J!|W2!w-%!vM2I!vM;I!vM3!#5L7Mg04N?!tC,p!$Rm$!yx'fO2SH0p!$>F,!$`C$ZfNf8f7O<Q!$?+$!zj7NQFNQH0!#4#I_fG!sY,9Q!$?R-!$K4$!{r6F@QGw!t-J!w;&!sY%9QF!4fc'!xzg!$Qh%G|!$Qh+!t}4KQG|!vw,hO2SH!+RLJafI!sf&H!+v%;[O2SH!-P_$SH!#<Z,!ze%fK!#7;8!#|b$SH!8nW$!}x8H!-M},H2!#7;@J!zK+!/t_1J!zK+b!#7;;!wOgf!wT$QH2fJfI!wO9!vP+\O2SH5QH5!w\,jO2SH6!w\JcfKQ!sf%H6O9!#D{9\O4SH7!wO1!z8+!th;]O2SH8QH8!th,kO2SH9!thJdfLQ!sf%H9!th<]!#Lf$!zy%fL!'|;&!wLgip+02h!#Ee<^O2SH!#@j,H!#@j0H;fMfL!x+9H:QH!#lp,lO2SH!#lpJefM!sf&H!#lp;_O2SH!#lp$SH>!|U,hp+02gfO!|U8H!#@j%H?!|U>=!uf-=!|UAN!|U+f!|U1N!|U+f!|U=!vP3=!t>$!vP'mO2!vMJgf!#xF,`O2SH@QH@!sp,nO2!ys<`!ys%!vT,!ys&!tBChfP!tB,aO2SHAQHA!tB,o!tB>a!tB%!z;%!9Zm&!{5gmp+02!/Z%<2bO2SHB!xM-B!{51CfQfP!{5:BQHC!uU+30O2SHD!wfJifQ!sf&HD!{5;cO2SHE!{5&F!{5,lp+02kfS!{59B!{5&G!{5>E!uf-E!{5AR!{5+!/ZW1R!{5+j!{5=!u}CjfRQHE!tS$!ve'1!y<>d!y<%!uw,g04OfSHH!wF$p+02op!#5m&!$EL+33!#X6$!xy%fTf!$[+'f9f5f1f0O>i312H4pB013!-N`$<!$P~Bi322H2!sX$2!sRE32H!s~$33!$Po>212m!$R^h!#^8,l!#^8:Gj!#]}MQ!#]}\QO4SHIO1SHJ!#]}/!s:%K!#i_%\p!#7h&LQHJO2SHMO2QHMQH!#\C00SH!&cb:v!sy$QH!&cg9HK!sA$!ta%!#^1'HM!s<$!#^11QQH!&cmL^p!#5G&O!$D=HQGp!$Re&~!s+$|!xLCf=!$jQM8!$j}W!;zC&!$5?ss!#X<+G2!$f>56!$f>~!$f>i!3/u'O!$f>8O!#L_'!vh%5!vh+!%`H$G!%1L67!uo~!uokF!uoFQ!$-?/!uo$!-T@/!$-&o4=!$-&$SHP!v}$l!vw6;!vw~!vwkJ!vwDSHQO2Q!#~Z4!#~Hm1?Q17!'Xa$!#]M&GQ!vo6:!vo~!vokI!zhG1IQHPQHQ!$$Q82G!$$Q@!w@g!%c&%4Cf:f9!w9&c!w96>!w9~!w9kM!w9D!uU$S!uU6?!uU~!uUkN!uUB!#yU8!y[$!$:R5[!#H7,!#BV9!;Fc$!$:>AP!$:>0OO1SHR!#xz%4PO2SHSO2QHSQH!1+F1SHT!$:2<OO1QH!;X39HR!sA$f!&R_%!s9$S!s9$!$+U-?QHS!#xt`ZQ!%[j/>O!#;{6B!yO~!yOkQ!yOC!uM5C!uM~!uMkR!uM@!$5S=!#vx+0fB!$OI;!|H%4q!|&:x!#KFVfCO4SHUO1SHV!#KC0!s:$!:f=$2f]p!#Xu&XQHVO2SHYO2QHYQHW!|R3Z!#KC<UO1Q!sF%!|R6W!sA$!;Fj&!s9$Y!s9$!|R/CQHY!#K=K_p!#Wf&[!#K=I!$$Ir!#{A;f2O5SH!;^P=F:QH\Q!#zxM1!sY,!#q+'!#z]4!$#|2!#zO@!$#qB]!#tr:]!$#qJ!$rC&F!%9I/!&d\H!$<C$!~q5!%8,$1!9vb?G!}#-F!}#B55!}#9!:v~$!}#TGO4SH]O1SH^!}#1!s:$!:7I$2fap+02dO2SH`QH^O2SHaO2QHaQH_!}#3b!}#=]O1Q!sF%!}#6_!sA$!;2a&!s9$a!s9$!}#/GQHa!}#Lcp!#vT&c!}#~!}#?!#nF$!$#x5!}#%d!}#>@QHd!#vpN1!sY,!}#$GzQ!#~j@!|\,!#}q6!|$9!{w$H!{wJ3!{w&4DQ17!sZJ4O5O5SHe!};$H!|Z5EQ2xf6!|Z@!3f{-!20>3SHf!#D$C!#M{$2O2!#D/D!$WX22!#_\Xf2O4SHgO1SHh!};1!s:$i!};&fp+02iO2SHjQHhO2SHkO2QHkQHi!};3l!};=gO1QH!$|j9Hi!sA$f2!};-k!s9$!};/2QH!$|jLhp!#vP&!6[e$Hn!}>~!}>;!#u{9H!#;?%!$|j=H:QHoQ!#uMM1!sY,!#;?&!#u25!#;?2!#t|@!#;?Bf!#;?:f!$<2KHp!$I[+!%R3'E!wCh!%R3-QHeO2!%D]$!~;5TQ2xf5O6QA!/4J$0!s/1!#;>$!0m1'O2O1SHqQHq!#=B+9g03XMSHr!|m10g03Y\SHs!s=11!{i3f2!#I7~!#I7T]!#I70SH!6$q&!xw%!'H7%f1!+{y%!s3&AtO3O2SHuQ1HQEW!s>&2!,#x5QH!5d9$!%tA%i344msg'pB0134O2i354err!s6%5O2i365have!s7%!#7&,Hf!#5uG!#8RI7!ub%v!#6JXQHvO4SHwO1SHx!#6K0!s:$yQ3;QHjQHxO2SHzO2QHzQH!-|/1SH{!#6?<wO1Q!sF%!#6?5y!sA%Hv!#6@,z!s:$!#6@,QHvQH!8CW4!#5q8QHp!#<k$!{u1!{`2;Q!{[4Q!{V~!{Vy_!{V3|!{V/!{7H|!{7/!{/'!{#'!v_?<!v_X3!v_~!v_V`!v_3}!v_5C!v_'3!v_8}!v_=!#BS=!3R:,f!1uZ5!~{m;!uN%~!~{[~O4SI0O1SI1!~{0!s:%2!#BH%jp!$14$QI1O2SI3O2QI3QI!'zl2I4!#3+;I0O1Q!sF%!#3+4I2!sA%H~O!#3+'I3!s:$!#3+/~QI3!#BGKlp!$1&$SI5!#L\:!#B6s!$0|9HBf2O5SI6!#B6=BQI6Q!$0NM1!sY,!#B6'!$034!#B63!$/}?!#B6B!0cB:2j!#VOP!#3v6>!#3vW5!#3v~!#3vTb!#3v1I7!#3v4?c!#3v%5!#3v6I7!#3v6!vN6?!vNF!|{4f6!vN~!vNVc!vN38!vN/!#CW'2!#CW-2!#CW%Q1HQE!,_b%f6!vj88!vj5!#7Z=!33E,fS!#7Z~?!ub%9!#7ZYI9O4SI:O1SI!%'r0!s:%<!#7Z%n!$9D%QI;O2SI=O2QI=QI<!#7Z2>!#7Z<:O1Q!sF%!#7Z5<!sA%I9O!#7Z+=!s:$!#7Z-I9QI=!#7ZKp!$:M%!#7W~!#7W-31p+030!$AU<fO2SI?!#7d$!0&[=I?QI!$E4+34O2SIA!#7qImf1!sf&IA!$AA:gO2SIB!$hX0!$>/%!$hX9I?!$hXAIB!#8<Bn!#8<:n!#8<O!#4c-A!#4cE4!#4c38!#4c~!#4cTe!#4c2C!#4c74!#4c-4!#4c,?!,j&%f8!#4c7C!#4c-!vY,B!vY41!vY45!vY49!vY~!vYVf!vY3D!vY85!vY/5!vY-!s8%!2LN$SIE!s6+!vf7D!vf,!#8C=!2mg,fW!#8C~!y;$SIF!#8CZFO4SIGO1SIH!#8C0!s:$!5Sl$2frp+035O2QIHO2SIJO2QIJQII!#8C2K!#8C<GO1Q!sF%!#8C5I!sA%I!$;]%!s:$J!s:$!#8C/FQIJ!#8CKtp+037!#8C~!#8C15p+034!#8C<jO2SIL!#8C$M!#8C=LQIM!#8C+8O2SIN!#8CH31f1!sf&IN!#8C:kO2SIO!#8C14p+033!#8C:L!#8CBO!#8CA32!#8C9!s?%!#IYL>Q17fD!#4b33!#4b37!#4b3;!#4b~!#4bTh!#4b0!#4_'!#q}$!uW34!uW48!uW4<!uW~!uWVi!uW7SIPQ!&DGh!|}'!#if$E3O2fYfX!|a%!#7y':!#8@-:!#f1&IQQ1HQB]!s>&>!#866!vi~!viUk!ve2!04r&IR!#9{?]!#9{,\!#9{2SIS!#9~n2!xL%T!#9~ZTO4SIUO1SI!$3W0!s:%!$3W&wp+03:O2SIXQIVO2SIYO2QIYQI!$3W2I!$3W<IUO1QI!$3W9IW!sA%I!&dg%!s:$Y!s:$!#:%/TQI!$3YLyp+03<!#:%$SI[!#:+~!#:+':p+039!#:+<oO2SI\!#:+$]!#:+=\QI]!#:++=O2SI^!#:+I6f1!sf&I^!#:+930O2SI_!#:+19p+03!-xL:I\!#:+B_!#:+B!-xL:3!-xLKSI`!#wo5{!x$h!#<z$!#5/%!}4HQI!&tD$2fXfW!#5Y19!#5Y-9!#Fs,B\!s;&=!#5V~!#5Vgj!#5V8!#L6$IQQIR!#5\+!#5,o!#<v37!#<v3;!#<v3?!v[~!v[Vl!v[2!s$+SIa!#7TZaO4SIbO1SIc!#7T0!s:$dQ3;QIXQIcO2SIeO2QIeQId!#6'/1SIf!#7H<bO1Q!sF%!#7H5d!sA%I!1\n%!s:$e!s:$!#7H/aQIe!#7H11Q!#6{9I`!#E5$!|C'<!|C/<!#P83A!&<y$!s3'!|M~!|Mhn!xh2!|M&!~c$_!u<&B!u<~!u<io!u<7QFRf0QFR!&S~/!#7'f=p+03<!#7'O!#322=!#323A!#3230!w&~!w&U32!w&1SIg!s5-2faf`O=!yG&!-/E$SI!-yZ$|i371hpB0137SIi!wIh!t`$;!wI`<!wI4@!up6!wJ~!wJV1!wJ3!#;D-2f`f_O=Q?!,zJ$|fDf0f7!&`P'0O!-%M%fC!~-~!~-h30!u^3k!~1&!+KL%!#_b5jO4O1SIlQ!yx~!yxvIlQ!x3R!$yP'!,#<0B_!#5>s!uy~!uy-f0!ux91HQI!#vj&1!xa8g!#:L'!#RF<d!#RF,c!#eC}!up4>!up4B!up4!$7b~!$7bT33!}+1!s$,SIm!#D<ZmO4SInO1SIo!#D<0!s:$!9dj$2f~p+03AO2QIoO2SIqO2QIqQIp!#DE2r!#DE<nO1QI!61z9Ip!sA%Im!uF%!s:$q!s:$!#DE/mQI!61|21!#Tg:p+!78B$3C!#gm~!#gm1!t?$@!#Tg;36O2SI!6-i$I!6-i=IsQI!6-i+3DO2SI!6-iI3=f1!sf&Iu!#Tg:7O2SI!6-l13@p+03!,|r:I!6-lBI!0|{B3!,|r:3!,|rMi382HhpB1138!#Tj+3!#bsh;p+03:!#6M_;!#3[3?!#@B6I!#aK-2f_f^!#6N$1>!#8o&<O3SIw!s7,IlO3O2!#FK|!t2$!#D_,!yK$c!|[$!%:W333O4SIxO!,6J&!$Z@20O4QIxO3!0[Q&!sg54O4SIy!sg+1CQIyO3Q?!ug'Hh!#Nc$!s7+!#9T4f3O!-Ne&!#k=$g03nBSIz!sL14!#5',N!#4{$p+0!{W%EO2!>5j$I{O2QI{Q3!3-81SI|!v$%!#:]<i!#:],h!#e}4}!#:`5!&Og,f!1s-$!td'Dp+03FO2SI~!&O%$J0!u5,FwQJ0O2QJ0!&O84J1O2SJ!$\//5QJ0!#cjJp+01Fp+03HO2SJ3!#6+~!#6+/!tB$!+xy<3;O2SJ4f2O5SJ5!#6+<J4QJ!%W[+3IO2SJ!%W[I3Bf1!sf&J!/}':3<O2SJ7!#6+1Ep+03!+y-:J4!#6+AJ7!#6+B!+y-:3!+y-LJ8!+`E%!0ct&!~%67O4SJ9!w<$!&{n$GQ>7!-M?'J:!s`'DQJ:!+mQ%D_O2SJ;QJ9fmO6Q3Cf3O6!se,3EO3Q!+lw$!%:J$!|K=!1dM,f!/vS3SJ<!|K5f!&p7+Q!~I36!#@N/!#3526O4SJ=O1SJ>!}#,!x3$GO2SJ?Q33QJ=O!|W$@O2QJ@QJ>!|u3A!#@%$J@QJA!$f-06QJ@!|}OG!zh+B!|}~!|}1!tB$F!zJ7!|p$C!|p>7QJ!%TE,JO2SJ!$JuI3Cf1!sf&J!%TE:3=O2SJE!|p2!~|%!|p;7!|pC!$K@B3!+w2:3!+w2LJF!-=m'!#OB/!{X'J<!$ob:!#Jw3!#8V$J?f0O2SJG!{2,J>QJGO2QJG!zO6HO2!{n6J!+&O$2QJ?O4O3Q!tu+F!tulQ1<O2SJI!tv+f0QJIO2QJIf!0m=1SJJ!tt9J!tt<!,RQ33!-=>D3!-=>F3!-=>B3!-=>DJK!#@G&p+01DQJKO3SJLeQJL!,S%;3HO!,S%23!-=;4!#<n$M!s0%!'##&1!s5$Q!,Qr,J!,S6,J6!sg$!,S693<O4SJN!tJ1Q!s7%!tH,!s7$SJOQJN!tD,QJN!tB0O!tB,!s[%!t<6=!,S6_!t^$!0bT?!,L]C>Q!,In+8!,L]'!,IGFSJP!tN'!#EG$2!/`I%JQ!{W$Q!yL%3pB!,G&+SJRf0p+03Vp!5LZ$!s}$8i39!,wT$71pB2139i3:!s7%69!s7$:i3;!s7&7!s7$;i3<!s7&6!s7$<!s='=!s=&8!s7$=!se'>!t/&0!s7$>!t5'?3z65!s3$?i3@3H!s3&@i3A3z64!s3$Ai3B3H!s3&!,yV$!,FM'!up$I~Q3;QI!/MI$!#=a$10!~P$0!#=a57oQ!8Tw4!#3RKf!#F^,!/'^$f0Q1!$P]2JS!#3F57QJS!#3F&!'/W$!#;urHp+03G!#9O62O5SJ!/N;=JEQJ!3Eq+3KO2SJ!3EqI3Df1!sf&J!3Eq:3>O2SJ!3Eq1!#=t%!#;u:E!#;uB!3EqB3E!#;u:E!#TmL!#8,$g04QHSJWQ1<QJ?O2!,LM%!#9K%!,P<%!s?$!y,$!s1$SJXO3!s6'3O2SJYQ!,M/'JB!s`0B!#55+!2]_%f1!#BU%I!wV&!y{4!-mk$J!sM&!xi$JO2SJZ!t$&!#:/3J!#:/D=!#:/F=!#:/B!><&CSJ[O!#:/,IQJ[O3SJ\eSJ]QJ\!#:2<MO2SJ^!#:52M!#:54!sO$_!s0%!#:5/M!#8q/_!#8q'SJ!4Sg+3NO2SJ!/7&$!#:E:AO4SJbO2SJ!-R%/QJb!#:H2!sK$dQJb!#:H-b!tU0!-Qy,Je!#:K<BO4O2SJfQ!#:Nb!#:T7!,ej9zQ10f!z}$g!,eR-!,}K'D4!,eHG!#;NB9!,{},!,{Td!,ejDC=O2SJhQ2>!,e{&SO2SJiO!,`FMQ28Q2>!0ww,!,_sW!w[1J!#=O&Q!-:;$1O!1$F$J!$X}&4f5O3SJk!#36+32f3f!y0$l!/#Y&!s+2!,^B7f0Q3D!#Sg6!&]l$3[p+01Yf@p!5c6&DO!1#&$!#=p$!#>W%!s+$;p!#>A,p!#>6,p!#>',!s+$?!s+$@!s+$Ap!#=g3!v0$!#yN%!#5p$ZO2Q!~s9J^QJ`Q!}]%JcQJeQ!|$`!{t3!{G%!#COH!xv%!{#-!xp9QIwf!%x-$!va~!va,n200212R!#6w%!#x#+i3C2b!#Bg$C!s[$R!#9s1QJX!#:z$!#9h2!#B9%!#NK1!#Xt3l!#Xt,kO3O2SJ!+@^/SJn!#N}NJBf0!#B-58!,2i$O2Q!#W8$!#B,sIp+03H!#?_62O5SJ!%=v=JVQJ!';b+3LO2SJ!';bI3Ef1!sf&J!';b:3?O2SJ!';b1!#D+%!#B,:V!#B,B!';bB3!,0/:3!,0/LJr!#U,/7!?31$!#U++!y,RQ!#U%$s!xw$!xu+!t3+0!#A;5G!#A;D:!#A;F:!#A;B:!#A;Dt!#A;-FQJtO3SJueQJu!#A8<JO!#TD3J!#?/+D!s6%!#A$/J!#?Q/D!#Rs+JU!v}$!#@p:>O4SJv!t=1Q!s7%!#@m-vO2SJwQJv!#@m-v!tB0wQ!#T7D?!#T7`JPQ!#R9&Xp!3kX$p!#6g~!#Q3+J3!zJ$3!#Q31B!#5x@!1uW,flO3!#QEXf0f9!{_%Z!#5VwJp+03I!#3062O5SJ!3Ax=JqQJxQJ_!#5IIFf1!sY,!#5I9@O2SJy!&:f$Jz!#5L+!#7K$!#5L:!0MQ$SJ!%WZ=Jy!#5OB!,P^:3G!#PVR!&gk5!#558JBf8!#5&'SJ|QJnQJ!'Jw&J!+Oj/!ya,!#<g%!xk~0!vp$!#7@A2p+01Kp!#ND&}f<!u@%}O4O5SJ~!&c=<JqQJ~!yMO3!sY,!yM'!y26!&bm2!x|A!uVILp!#P6%K0f=!uV$K0!&c,A!y^34!y^C!&c,,o!&c,'pQ!&c,,p!x^mN!ww$!#zx<CO2SK1!v;IOp+03QO2SK2f@O5O2SK3QK2!xn$K4!&cc<K1QK4!#Am+!sh$5O6SK!x~IJf1!si&K5!#3M:DO2SK!#{`$SK8!yA,Mp+03!'VW:K!4R%$SK9!yO=K7!v:IPp+03RO2SK:fA!yO%:!v7%;!t3&<!#459!'WB:3!'WB;!u?%!&d8/o!&d8'p!#8xm!yS&K4fr!#8a&!wzLr!wz5!w_6t!w_2!wQ%!vJ2s!vJ;s!vJE!&d8%Qj!tC,p+03Bf!5_p+3PO2SK=!x7&N!s8+>p!#6-'fq!%6|$DfxfAf>f=f<!#E[5!6wSD3!6wSF3B!#E[BB!#E[CK?!#E[-NQK?O3SK@eSKAQK@!#E^<!{$$B!#Ea2RO!#_p3!sO$!x8$R!#En0R!#DR-KC!#^A+KD!sd,SO2SKEQ!#E~>FO4SKFO2SKG!#F%/KF!#F%1!sK%HQK!+zT+1QKF!tU0H!tU-I!#F+<GO4O2SKJQ!-GP`!tj$!#_vPD!-F@-Jgf4!-F6O!-u7P!-F686O6SKKQ!-Bl$!sI97O6SKL!#`X~!-[X$FQ2>QJh!#`B3!-Ei9!-w&E9Q!-AV'!#`^Z!s+$!-AG&!xU6IQ1If4Q11QJQ!-@k%f5O2QJjQJ!'#P$!#^8$lO2Q1JQJl!3_F%!#`hL!s+$!-?x%f!-r?$2p+01^p+03`O2SKMQ32f:f<O2O!#nB&KMO2SKN!#aJ9RO4SKO!sf$!sp'!#aK$Up+01IO!1b[$!#N+~!v7+K!8HF%K!;x\&eQ!#4Z8KBQKDQ!#3D$KGQKIQ!}ga!x51!}jE!-Q9&!}Y-f2!s2-!#jj23QC;!}|^!-PZB!-M3-2;QC@O3SKP!{S&SKQ!-L2aJi!#jj+2^O2SKR!t&+S!t$+KQ!-K6i!wU9If6!|g&32!0b;%K!3fU%>Q10f5f6O3Q11QKTQD@O2SKU!|_L!-Ie/!'fi$KN!sr$M!-^#&3DQKOf<f:!|76!|2~!|2'fbOC!#CXj!#A8$!#FH9K>f?!#IM$Vfqfp!#IC8!#HA'BO2SKWQKVQK=!#O@IIfqQ!sY+!&fF93!,Mg$!#BW'O!+dU,!#FRn3frfq!#Kv<3QK5O!#FjP!sY$!uL;C!uL%K!sW&!&xz,!uJfO!uO$QK;fsfr!uJ:7QK;QKC!uJJKfs!sY,!#N29EO2SKX!#h|1!v}%fu!#N/8!$@zBKX!#N+HQp!#Ds&YfB!zq%ZQKY!#TX8tO!#J]&!>R=1!s?$d!s?+O!#TX6!wegP!wj$QKZftfs!|dBFO2SK[!us@Rp+03T!&D]%2SK\!#G~+TO2SK]!xRJMfuQK[QK\QK]!zv<!,D-$!xE-!zv+!u8;GO2SK^!u8@!t$$UO2fD!u8%_!u8,UO2SK`!u8JNfvQK^QK_QK`!u8<G!u8%!|2%!8\A$!}-k!#Az$!#YS<HO2SKa!{9ITp+03VO2SKbfE!#V?$b!#V?$cfwfv!~4:aQKc!v[,!se$d!v[JOfw!sf&Kd!~A;IO2SKe!~A2!z>$Qfy!~A9!34dBKe!v-IUp+03WO2SKffF!y=%gQKf!~A9x!~A+P!~A1x!~A+P!~A=!vs3eQKg!vs,W!'&6J3Qfy!vY,JO2!uV@Vp+03X!&EZ%!0Su+3X!&{%<3J!{1%!wG,!{1&!tgCRfz!tg,K!tgBWp+03YO2fH!tg1Y!tg>!,HR$!{v&!8/G$!|pi!t[$V!|p=LO2SKh!yhIXp+03ZO2SKifI!|p%i!|p%jf{fz!|p:hQK!-A@+!se%!-A@I3Sf{!sf&K!-A@:3MO2SK!-A@13!y2$Uf}!|p9h!|pCl!v-IYp+03[O2SKmfJ!|p%nQKm!|p9|!|p+!>'n1|!|p+T!|p=!vHCTf|QKlQK!'Vb+3[!z,>!,E/$!vE-Q!''l$Zp+03!uM$O!uj:[p+03]O2SKofLO!$eB,]O2p!z-+f~f}QKo!'+0+p!'+&Mp!''|Gp!''v~!''v;!$&h-J|!$&3%eQJs!t%%212T!$Kf51<O5g04STf7O1O!$b|&JY!#{e$!#bX0!so-JI!s3-Fwf1O6QFvf2!t_/I}!$+IKJ!$2I45QJ!%3n$2QI!7lQ$J8O5eQFt!tH-!$~}66QI|!$}w;35O1!sF&!$}w43N!sA$!&PJ$!v5$U1SKpf4!s=$O6i3D3EghpB213Di3E3Egp!s3$Ei3F4Egfd!s4$Fi3G3Egm!s3$Gi3H2gr!s2$H!y/$!/7k$|fCf0f6f1O8i3I2E!s|%I!sH%i3J2He!s2$J!x}H|fEf0f@!%1W'!sZ&1!+\z>X!z_7!$f\$!sL-o!sLG37!sL=!$&0=KO!$&0+JO!&]C@!y`<!%[BG6O5O5SKqO!&T9TQKq!%-4YKqO4SKrO1SKsQ!$ld-!s:%!;7s$2fe!%eB$2SKuQKsO2SKvO2QKvQK!2Wz1SKw!{><KrO1Q!sF%!{>5Kt!sA%KqO!%-7'Kv!s:$!%-7-KqQKv!%[xKg!%mG%O!&^O~!&^O<!&R]$!#;f3H!>_W$K!$-g=H8QKxQ!'MmM1!sY,!#>#0H!'iY2!v2$!<rG:H!>_LBH!'iYCe!#yE92!<rMMei3K4Her5!}o$K!#3E%If0f<!#3E2!#3y?{!#3EG!+j[i!':87!sR;!+qw;i3L2HQ!un$L!v9/!&a<5!+rH?!+je$KyO3SKz!+r6:!sE%{p!-t;%!+^e+!s|%Kz!';yo!+lg/K{!+lJ1!+kX:!uK/!+kXPFnQFr!'?q&!vk%E!yM-!+kS0R!sF$mO:!w,,Dy!-ip/DqQDvO5QE=O5e!#|'&!#DJ32!+<v&O1SK|!#>E+!t,$n!%Jy+QDV!4Aw11!$~x,!-m<94h!t%$SK}O1O2Q!-l}/2GQDa!$~o-DnQ!-aR-!#5z$!-kw1;Q3cO4SK~O3SL0QDvQ!-\`/!wP$3_f2!s[0>Q!-lT%DcO2SL1!w;/SL!wJ%ISL3QE=!,hC+K~QDyQL3!t%&!-I_$EEQ!-IA'!th2?!th%L4QL4!zA%EG!#<w%2p+029!#3R$f0Q!-H\3!-HM'!sy2!7EF$SL5QL5O3SL6!s|$J!s|&6p!11G$O!$-a0?Q!-G^6!sb&M!sb&0!sb00!-Fd+!tP2B!tP&7QL7!uK&!$/i%!t'$p!-J^%L8O2Q1cQ3_QL7!,#9$ENQL8QEP!x}$!sT%O2!-D_k6!tw$!+ko&L2QDuQDm!wq&L1!xw,3!wT+!#AV$!wQ$F!#AY'1!w`+!|T,41!#@Q%2FQ2k!%8U$2!+jxqFm!+8M$L9O2QL9!+8M4L:!#?|9wQ!sA%!#H75r!sA$!+8M-L9!s9$!%-+-1QL9!#?uHFxO!-gu[QFr!&'?&3_f5!yj0!?Fp'4D!yG%!}v$!wg'!{<$JO3SL;!wj&5!zj&SL<!wm/Ei!wm01!wmx{!wm&=O2QL=!wm6>!wm=>!wm=>!wm2=!s9$!wm2!&E~4!+V-F!wT8G1!+82/!-UD,!v{$I!{v+4!~0&!#<C$L;QL<!w81!+6tAF!2$h/SL?!#J+Gp!+_H$SL@!'W{Z!sd$AO1SLB!x2-MQ!s:%C!x:$xQLBO2SLDO2QLDQLC!x:3E!#J#;LAO1Q!sF%!x?5LC!sA$p!-=#+!s<$D!s<$!xB-!sG$QLD!xE4!+i08SLF!#Id1!+dI&!x#$8p+02L!$FL&p+02MQ!$FO'!s6$AO!/756!@$7,<!#P+2SLG!xPDG0!#OSSp!+KL$!xJEC_!x'0C^O1SLHQ3;QG8QC_O2SLIO2SLJQLIQLH!x-3!&?+<C^O1QL!&?+9LH!sA$p!-8|+!s<$I!s<$SLLO4SLM!x40HQLIO4SLN!#6EFG!7D$$LO!}rESLP!#O9s!'LO%!#M,2E!>1K$LQ!#O9<EjQLQ!#`~'2YO2SLR!#OFIRf1!sf&LR!#OF1G!6LN$SLS!#OI+!+Nw%!#OI8E!>1P$SLTQ!#OL;G!6LTB2S!#OL:S!#OLJSLU!#6D/!-c6&!}@$@!$J,&!}0$Q2O!#Z@<p+02QO3SLV!}@+2O3SLW!#ZI1LPQ!t@%012>!$X?5E!2JS-LX!t68!7?{0!/dy$SLY!~S1Z!z3t!x>%!wl5=!z3%!+Nc>=QL!+Nc,XO2SL!+NcJQf1!sf&L!+Nc2Ej!#VS1!+K&%!z09G=!#VSAE!43DB2!7'+:2!7'+KSL]!w[&LYQ!#F>0Q!#F>0!+udm!#34;!z5-!4&m,O5SL^!$\u<EjQL^Q!#3;M3!sY,!x-'!#3,5!$\u2!~wA!#:Y,!6AT-!$\O>!#3324!#33B!$\O+!sK%!#=+,TQ!-p}0!+a6m!+MZ%!ws4!+CA,E!+CA/SL_!$[z<EsQL!$,,+2]O2SL`O6SLa!x'HVf1!si&L`!#wa92PO2SL!#8M&c!xF,!-9E$!#8M:!%ge$SLd!xT=L!xT-L!xT5SLe!}]:W!}];WO!$[QB!-t]/G!#8M-H!#6Hm!xR&L_!w&%!#64%!wZK!s'$!w]5!wB5!s'$!|e3!w7$!vY1!v9&!v\8!sB+!v_A0!1Xf+!-?,&n!t{+!~@$H!zD,\!#Bv$!-uKYn!-uK$Y!-uK$!t&%!-uKNU!ti&X!-uK$!0m@$!1XYl!#>a+LZ!#HF:LX!#H3MGO4SLf!#_X$Lg!#M]U!sg$hO1SLi!#M]0!s:$j!#pj%Rp!,3w%LkQLiO2SLlO2QLlQLj!#Ha2m!#Mi<hO1Q!sF%!#Ha5j!sA$p!-Ua+SLn!s?$l!s?$SLo!#Mo1GQLl!#ptKTp!,$@%Lp!#pwIL]O5ef9!xX-9!xdMf6!y8[!s-$I!#fa=L0!#fa-!#f=3!30N0!#k}1M5HbackpB013M!%89&CeQAJO2!#e_/DLQDPQDI!#e>C;Q!0}[$QD!y4$q!uC/SL!$Q-$ISLsQDT!#e>+DKQDIQLs!t%&D!,X@'!#@{%B!#@{0!&kc&!#c13!@Ea$SLtQLt!#CB+!/0=%!'cy+!sz$6!#eb'!#=M,D!#=M-E!#=M19!tE;@!tE&uQLuO3SL!1TP'!#HP%!'[B+!3Q1$!#f-5!#9>,8!#9>-!w1'!sz-p!/$#&!'\A,!s}0!#fI<?!tw&wQLw!v>-p!/4j&FO3SLx!s{%!tL$!um&SLy!#f[+w!#f[$LxQLy!/,o+F!sG%!s^&!#fe|rQDOQD!#G='q!zF,3!xc2!xT$C!yP16!#feA!/V:8Q!,U2&!#cP5>!{V'!#cP%w!#cP4GO3SLz!y`/:O3SL{!#cP~!#cP6DB!#cP%|O2QL|!#cP5}!#cP<}!#cP<}!#cP1|!s9$!#cP1|!#7@KPp+!-IO$L~!#hK]!#R,r!+5Q%!#EL2F!%16$M!>HN=FqQM!0|8,RO2SM!+ViJKf1!sf&M!+Vi2G3!#R,1!-mD%!#Gh8F!2W^BG3!#R,BL!#GN:!@$8KSM2!#hR?!#qJ+4p!#qJ'1IQLzQL{!#hR8!$419Fg!#c$WA!+AI\AO4SM3O1SM!&+b-MQ!s:%!|#$DfQM4O2SM6O2QM6QM!,E=2M!,E=<M3O1QM!,E=9M5!sA$p!/1V+!s<$6!s<$!#A[1AQM!,ECIDB!#AOIM2!#hb2I!#<5-JQ!#hb0>!#hb-!#h<-!x::G3!x:XEO4SM8!x=[!sd$9O1SM:!x=1!s:$;Q3;QL~QM:O2SM<O2QM<QM;!x=3=!x==9O1QM!7hm9M;!sA$p!+@3+!s<$<!s<$!x=2EQM!7hsILk!x=;SM!%xg01SM?!#6>s!vt$!$ZT4G0!#6>$!':$=G0QM!+X6,VO2SM!':$JOf1!sf&M!':$2G!$8r2!,Y~$!#aE:0!#6>B!$8rCP!#6>:P!#6>LB!#hL<=!#De->!#hLCNO3SMCQ!#h@3M?Q!t4%012>!&>S+!#w=$3!s4,!0'p9MCQ!#Ei,A!#sd2QM>!t,%!4'H$!ss$!}[%!&Tj'DQJ:QJ;!~17FO4SMD!$2]02uQM!/y=%M!&2YD!#k6+p!#Id$!tm1SMF!&2S7LMQ!#rG3!#r'8!#ku+RSMG!uJ$7!$MX2p!#Qb$m!&=s1MF!$NTKLL!%Sl%!,U[$!tC,0QLmQ10QJWQLHQLI!%p+'LIQLHO2Q11!s?+LJ!%oy$!&4\4p!-yX$SMHO1Q3;QLpQ33QMHO1SMIO2SM!;Ad%!t%%3;QGE!#6E9JO4SMKO1SMLO2SMMQ3MQ!s6%N!t[%MNQMM!st%!%pv$;QGH!ss:LO4SMOO1O2SMP!sp$OO1SM!5]F21!0XQ0!t$%!'[=&Xp!+qS%M!1Ux:MO4SMSO1SMTO2SMU!t7$!s6$V!#8-2!9}C%MWQM!8h]%!s3%U!}u%212Y!%ru%!tJ$Vp!-AL%!tG9KO4SMX!uU%Y!tD$XO1SMZO2QM!&#D$c!|=$UO!$|p&!s3$3SM[eQM[!%:y42!7RZ/!,9H'!%:`:2!7RAB2NO4SM\!u|1!%:c3M]!tn+YQM]O3SM^eSM_QM^!0Za<^O2SM`!%:`12^O!%:`2!sO%a!s0%!%:`-2^!%91-Ma!%91+MbQG\!sj$!0Zt:RO4SMcO2SMd!%:S/Mc!tN1!s7$SMeQMc!tJ,QMc!tH0e!tH-!Ai^%!tB7SO4O2SMgQ!%sEh!%/gJ;!%/gCD3!0Yu0SMh!%sV_!0RZ$C@O!0TIe2;!11?0Mi!su`KR!%sx,RQ2]!}2%j!t,+k!%:dB!13T\D<!t4+l!v_EC!v_,!0YmB!sU%!t,+!%<#_!%2D%Q!z%6JQ3;QJQf!{N$mf!{u$1f3!3o'%!~\$6f7O3SMn!#74/3;QJlf5O2SMo!#6/%of6!#6;'oQMo!#^Z-!s+0!%2mC!%vD:2^O4SMp!#;09!sC$qO1SMrQ33Q!s1%sp+02lfifBfVfH!%35~!%35$i3N5heq_n!sA$N!s;$!$'%$!%w$'MZQMYO2QMQ!wH$!#8[$V!#8[-VO3SMteQMtQ!#6n8M`Q!#5e'MdQMfQ!#40]!%<tH!#3Ea!0zs$!&<E%H!s+$F!0_;$MuQC@!&<S'SMv!0dbZDQD5!#4GD!~k]D!uXG!B6#'O7QMv!}lg!s+$!%=2:1!&[A$@Mf3O2SMw!#:l$2Kf7O2Q!}i1!sH%x!~=$!3a,$!~H%DA!}_]!s+$!4'#%MrQ66O2Q3DQMpQ!}/+QMr!2k5$2fHO!B5+$!%}?~!}+8n!%}K,1!3yo2!%}E+!vJ$B!vt&L!6&^%!s2$I!#>F$yeQMy!%h=K3;QMJf1!%|S4p!/c3%!$q2$Lp!/?[-!#O@,R!#m,0EO!x/$!1$&$!#LV'{!#U7s!,ZJ%!$<D52O5SM!AeK=GbQM!,<:,ZO2SM}!#U7ISf1!sf&M!AeQ2GJ!#U71!/@a%!#U79b!#U7BJ!#U7BT!#U7:!@&,KSM~!w[&Mz!xD,2!u_$O3SN!$^k$!#o2%FO3SN!-K0k!,r+9GJ!zmGUf5!zm9M!-6l%2QMRO4O5SN2!$89<GJQN2Q!,r[M3!sY,!xi'!,rM5!$891SN3Q!,rB@!uhFGgf6!uh9N!B#k%2QGU!$8qBU!$8q:!,s3%SN4O!$8t?UO3SN5!#eA+VQ!#zP0JO3SN6!y9k!,jb9GZ!vOFHMf9!vO9Qf!'vm$2SN7QHL!y<%8!$9Z<GZQN8QG\O6SN9!y?H!,k?%!s\%!sY$G^Q!,jU@!uHF3;QHX!#Ty9RO4O1SN:O2SN;f:!uo9R!Afn%2QHX!ul%<!$9`$N=Q!,k<61!#~l7IO3SN>!#a0+J!#7ym!x_&N8!vd%!#7e%!w<K!s'$!w?217Q!,oJ4p!-z9%!}[0?!wh&N=!|K/p!,nX$!s0,O!$920Y!|Q+!,n~&N@!#6u8g04VO!tR1PQMaf8!xJ&G!xJ;PO4SNAO1SNBO2SNCf8O2SND!ui+Wp!-Vn&R!-0n$Bp!2$_&L!#ZB/!#_a$!sq%EQNCO2QNCQNE!#YF1N!%jY'f8QNFO3SNGeSNHQNG!#[95^!#[9-HJ!#[9BQ!#[9BQO4SNI!#[9AN!&4d'f\QNJO3SNKeSNLQNK!#[9<aO2SNM!#[92aO!#[93!sO$N!s0%!#[9/a!#Yo-NN!#Yo+NOQGo!sj$!#[9:UO4SNPO2SNQ!#[9/NP!tN1!s7$SNRQNP!#[9,NP!tH0R!tH-S!#[9<VO4SNTO2SNUQ!#N2k!#[9CD4!%czK4QJg!%nxu!#LnG!1n-,SNVQKK!#NPD!%cP,NV!%m3]!%m&6QB0QA>!1-=&!{@$3f!$rc&1!'hC$2QA@!#Lo3!%lr=f0Q11fIQ3;QI5!#3c9aO4SNWO1SNXO!%cK%!#Wu5!sL$YQ3MQ!sR%ZfIfHfK!&O9~!&O9&213NQ!#4'$!~>9NMQ!}5+NQQNSQ!{Ua!1[sMBvQCmO3!1Vz1!1Vl>!{e06QCqO!|<ECs!%m3b!#al\!#du+CD!#a?BC@!#a?1!|^CD>!#Y8Y!1VWB!%oS/!1A;'>O1O2SN[QJi!1=pM!#Y}E!#eSE;Q!#dX$C@O3SN\!#hj'!sa?N\!%z07!1U[f!s+$!1US0!{_BIQ1IQMx!4rL&3QM!:[<$1JQM!:FL$SN]Q1If;!%po%32f9!#e>$!#?4+f9!#5#,Q3;QDAf7O2SN!6{u%N^!%{4>!#[1N!1Sv5!%qk$!tI%I5!u=$QI5!%qs%SN_!#6&$NZO2SN`f:Q3DQNYf<fIQNXp+02oflfHf]f^fKO>p!#5N~!#5N~!#5N<!xj=!#>1=D!21^+Cq!1ME-!#>+-!sE%9f5!#53,3!&-8e!1JDBKP!1b>,FQJhO3SNa!~XL!t&@Mj!1Mb/!#3&+!#4F?!#gv$J!~n';!tt'=O3Q@FO3O3Q2CQ!tr,!~Ku!~B@f8QK!#~'+7f8O!1_u&KT!#Kl%D@f2O2!#em%32f6!}w%b!#?~M!}^<f0QN_!}-+:!}''IQNX!}+$!|`$!#?T~!#?T~!#?T<!s%/!wc=!s%%!1r~:!1tB,!2AO3B~!sC+!1ry'!2>a'ClQ!2A4$!1ri?!1u?'!2@i'B~!sg'gQC5!scJ!sZ-!1Zf+!1uc&Nc!sf:C8Q!sB-!1r@0!#BJK7!&t:%:O2O4f:!sD'!s:$9O2f:!#4i/2QC;!#B`-rf3QC:O!1Z{sCv!#>AA[!#~o/C!'BN$Nd!#4r,!&<lO=O6SNe!tBH!2;O'NfO!2>D~!2>D->O6SNg!tmA!&vt$C!2>+aC!2>+0!tAG!1^,g!un9?O6!#9/AF!#z32!#FU+!=km$CFO3SNhQ2=!1]LN!ttP@!ttCNh!#<^+N[QJh!1_#j!2?[%=!#<[2!srW!tm&d!tm$Q!1_kO!vLPA!vLC!#|u%;!vAL!#V},!vcX!2?^9CTO!1y[1!#?[li3O4__x9pB013Oi3P5__x10!s5$P!#?x%B!1a2+i3Q4__p!,uZ$Qi3R4__p!%\L$Ri3S4__p!tE$3S!#<$THQ1If!39U%f9!1zK'f;QIE!#Kj$!sH$=Q!1b/%Q11f!#c1$!1b7+!2<\$!5x@$2f:f5O2!4us&!1z&&Q32f;f!BVP$f!CHm$!$31%C[!1b9,<!2=Z-EQ11f6!2=Z&!to$<!06[$1f!#l;$Cx!#M$=!s+A!#BfS3O!s+$P!#Br$!s+$!1bx%!s>$Q!s+$R!s+$Sf!2=W/NXO2QN_!#]I+IO2QN!<BR%!#e1$!$6A%>!#\w9i!#cm%!#dI$iO2f:flQNi!#DC&!si$Q12!#DB$;f=fHf^fufvp+01m!17{$mO!zw%!#DV~B213NOBQ!#o]i!#m$$!#rX9ND!#r&6Pf8!#ts&jp!#ls'!#to8LbQNjQM!8f2I!sq%W!s\,9Q2ZQ!-W7-!s'$O4SN!0Lo,!#r\n7!t9+K!#w8<7Q!-cNLp!#rw'!s\$!-'a:Q!-'a$!%,3/SNl!uYo!/Ve%N<!t7+!-9^9F`QN<!#nQ+`O2SN!4>}J!/j[$!si&N!4J+2E!</\1!w=&!s'$!#uj2n!sZ&F`!#xw%oQ!#zb;E|!#zbIO!#hY9SO4!#F]$pf;!#z_8S!-z1%2SNqQHO!$$|7p+02ZO1!s0,!#wW1!sB$!s0'!#wW$r!$%&5!x[g!0/@%Nqp!#x?&M!{6:m!vPA[!vP:T!vP'sf<!vP9Tf<!vP'tQ!-_2L!s'$QGmQ!s\%!|?;T!|?%!yW0SNu!|?+!{:3:!u]@32f`p!-9&$!uf:!7a_%SNvf=!uf9Uf=!uf'w!,`iM!s'$QF:Q!s\%!uf$!00d-p!-Gp%Nx!~im!0&k$!$-[4s!|UJ`!vC:!7\?%SNyf>!vC9V!BQE%2QH`!$+6$z!ua+!->f9GsQN!4QA,dO2SN!4QAJ!s~$]!si&N{!%A^:WO2SN!#4J2!,f\$!s'$!#4J2!76'$8!vO$[O3SN~!#4J<N!#4JI32f!%{d%2SO0!w#:W!w#&O1f?!w#9W!,tU%2SO2QO0!#4V;^!#4V'^!#4V3^!#4V'!7ty%!,/5%!#4V2!wo2N|QO!3pd,!u?$4!woJ!w-%QFN!z7Ac!v6:X!v6'5f@!v69Xf@!z7'0!|s&W!xT4SO!0=F%!t~D!s]$`QF@!xBC!ve$g!#3];!7A<%SO!B=^$!u/6YfA!$;j&w!u/&!05g,!s'$O4SO8!~zk!0,X&!$852K!{,IKu!u`:Z!u`'9fB!u`9ZfB!u`&Ku!~z$O:!u_+T!#@99KQO:Q!-\;L!s'$!s\,!~m'!-[{4!s'$!~U2O;Q!-[sJ!{'@j!v@:!7D{%SO<fC!v@9[!,v>%2SO=QHj!~;<b!~;+b!~;4b!~;+!-\}%SO>!~;7!vjC!t,%QH2QO!-Si,iO2SO?!zf%!-[B-!vn&SO@!&FG$!&4h%p+02]!vF;m!vF:!?`R%SOAfE!vF9]fEO5O5QH9p!{8+!s'+WQHm!&Fvg!&2&=!&Fv~!%=E-i3T2H!$^E$!5NS$YQLnQKpp!$v4&2!%Ld2!$v3JoQLn!$SA$k!$v4$]O5eQLg!&--=M8!&--:3c!+-$,!&--%K}O2Q!$z?/3cQ!$z4,3cQMGg00TT!t,&Lf!7LZ%1Q1<QC_!zs'SOB!sH,3DO3!}H&!3[jG!9Zd$OCQA!5mX$KF!{X&!#5p$!5vL+!~b$j!t@'Dg0394SOE!$~3+!3RU5GO4SO!036%!sK%OF!3`a6GO!27N$OGQ1IQOBQODO2SOHQOE!ud%g00E:!s]82SOI!s[$GQOHO2SOJQOE!sM$!uwJHO4!uo$FH!s>,f0O3SOKO3!#8w&Q2u!83k52!Alt&f1!wR'i3U1dpB113USOL!tg$IQOJO2SOMQOEg04X8!u>7!3`m$!s:$!u0+OCQ!tR$B013U!t/'!sy$LQOM!6,]$`!#qC&f1O4!y0&Li!3Vc'!$Cs&QCz!#Z|%!7_K9!zi$!$'$&M!t~$NQ11QMJQ32QG!'[d&!$'P$!so&!$D/5IO4SOO!$D/2O!$Gn&F!&<@+!%3W$U!3@I-S!$AP%!sH3!2nj%CyQ11f!%w]&C!8|0%!sU%!t{:!s/,OO!uvC!sD&!u49fR!tc0V!u,/T!u,7W!sH/!:ex$!v~-!>DK%MYQ32QLR!t~6!vz6KO4SOP!u=KP!u=7SOQ!$Ui%!ts$Y!ts/!;{i$QA^QM!?RH$SOR!44B+!s:%3Q2u!sE'O2SOS!ty:!9%k&SOTQ!450/!sQ5PO4SO!v?%SOV!vB,N;O2SOWQ11QN;Q32QNm!vE2f1!u}E!t?6RO4SOX!v<9Yf!#7q&NI!ta&Z!$MM5!8~A/N:!$MMB!8~$0!tJ5!$M61O!'ux'f]QO[O3SO\eSO]QO!'uu<2bO2SO!'uu22!'t@+Go!s6%!$M%/!'t9/G!4#N%!v#$_QGr!~q$G!wR$TO2SO!%&O/!s:$!vJ'UQNT!$L_-T!s~/NU!s~-a!$L_<W!#7s$bQ!$5]q!$%F1!$%=&!2xa+gO3SOcQD1O3SOdO!$%>2Od!$%33!2tAGC;!$MW:!sO06QC:!$6Q2SOe!$$yp!'3#B!3>{$!3:N+Of!#}q<CGQCCO7SOgO7SOh!#um`?!$$}0O!%'%`!5zl%!35a'Oj!$DOC!t?E!3=/`Nd!vx$!'6y'?O3SOk!$9o3!w19!%'sH!37o'!+8T,O7O8SOl!#yKm7!2ZtF3!D-W'Q11!+vw$!2sN&SOmQ?c!#tJ%!~H$nQ11f5QJlO2SOo!sh&!3p5$SOp!s6&:Q32f7f9O2SOqO!$EW0Nbf8O2SOrO2SOsQ11QOrQ32!,R=$!#?[%!#F+$t!#wJ=!#wPN!$y{%1<p!,7w%Ou!#4y6bO4SOv!#9s6!s@$w!2Zy;bO4O1SOx!t,$fmf=f@fJfZfDfu!2[$-!'BF|!#<_:1!DB`&!#:^6!xM%y!&U[$of0!3s&$OZO1SOzQ!#:W8O^Q!#9['O`QOaQ!#8H`!#8KPOc!$<95!$;P&SO{!#8S4{!#8SHD!#8A/SO|!#8D95!#8D3SO}!$:?D!#6mD!#5I~!#5IYFO3SO~!#7:&P0!$1aZ!#8HD!$9O'SP1QCB!#6_j!3GB,SP2!$0yo!$ToBOmQ!%/s$4QKTO2!-&J+9!$I6$8O2SP3!#5n,f9O2!DMh$IQ!#5j'CwO!$TF@!#5`U!s+$u!#5f$O!$VC%P4QOuQOvQOwf<Q!#4u-!#4s%fy!$T+~!$T+$!#4u?!#JK$!#4zBP!&cW%Yf0O1!4$d61!4$d1!sT$!3&&8!&hf7!#P[2!3B++MIfTO2Q11fTQ32QMIQOOO!#RG,!s\+W!s\0LfU!s\%U!s\$L!#9r6J!'GM'!#Ol3!sp-TfX!sp%X!sp$!3EW7M!sp,RQOSQ!#OL'OVQOYf1QOZ!#8E~!#8EgD0O3O3SP6!#8:3P6!#8:<!#HgD!#7IEi!#7k~!#7k'!#I49B!$@gF!#Ex'!#6A,!#D|q!#5NC?cQOnQOo!$bv&f4QP!$W`$!#CUl!#4s+1QOxfmO2SP7!#4r:!#Bi+!#4r~!#4r$!#B+0!#A|~!#A|2!$BuE!|l2!$VT&C0QCmO3SP8!|a&SP9!|d-8!s:&:!s:&!s/,9!$Uo]C9!$q;?!#B3F!3mZs!$U9'!#?j%!$d/;!$TLvCQQOfO7QOg!t$E!#3n~!$XkA!$rD-N[!%Mr-!$O2[!$XjB!#51%~!t6L!#F%[P1QN!wE/!#Dc0O!$Nbl!30K0B013!'$e$Rp!$N#P!#`f+f5!$LI+8QEhO!$Mt+!$N>&4!3dK+CXQOp!#7:$!#7Q&>Q11QD@!$Mz$!$MX'If@!#UD$OqO!$M?+;Q32f8f:!4Os'1!-Gx$2!C:0$!#UA,!3c}$SP;O2Q11QP;Q!3cw~!3cw8p!$MX6P4QP7!ty-2fm!#Ur&P<!t{&!AL#'OuQ11QO!+@q-f:QOvO3!s,$!#9i2!3IQ$Zf_!#Ga%Ep!#9m~12eQ!#Fw~T!&C`<!8KM52HO4SP=g03A3!sB5p+01eO!'eS%!#uK%I!w4%LIQ32QM!8BB'uQP=!#If'Cz!#If6!%S2KM!0lG$!%Ro+M{Q!%MZ1N0Q!%M<~!%M<IMU!#Hu$!%Ly,P>!%Ly?P>!%LyS!sY%9!ul$!%LSbGgp!/5F%!%L80!%KY7!%KJ3!%K;~!%K;IHMp!/1-%2SP?!%Jx&P@!%Jx?P@!%Jx$PA!w>H!%Jx%!s\%!%JxhN;p!/0f%!%J6'P!/Z_%PC!%J6B!%J#~2[QP@p!%J#-!vCKp!$V-&!vF-!%IV'PCQ!%Hq=YHp!%Hq3QNCp!%H;Ff7!#xw5!:G1/NB!#xwB!:Fp0OU!#xwAPD!#9<'[QPDO3SPEeSPFQPE!#xw<`O2SPG!#xw2!4B+'QNm!s6%!#xw/`!#ww/m!#ww+PHQNN!yu$!%Fz:TO4SPIO2SPJ!#y6/PIO!%Fz0!sK%KQP!4ka+1QPI!tH/P!E+$+SPLQNRQ1!%znd!%/G8{f1QJg!#J[D!%:e,D>!#C^N!tP-JQM!@~D$QN]!#@5:f!$L?:!@\J$PMp+02nfkf\O!3{=$!#>e~!yy9PGQ!x}+PJQ!wga!#F&6!wp8O|f1Q!4>%G!#Hz8KL!#JT@Mu!#g%1!#gz+!$tXD2=!$xF%Mu!$x'$3!ss1!#I~^!#w77If5Q!3RM$J!$d%%1Q32!&4X$KT!6fz$QD!%Jg-!#G5B7!%<%-32fk!z#$O2SP!&5j%PN!#F]%!%1m&nfkQPMf]!%J?~!%J?$O@!#9ij!$l3@C!#7C$5O2SPOp!$kwDPO!$kwV!s\%9Q!$k`yP?p!$k`DP?!$k`V!s\%9Q!$k5wPBp!$k5DPBQ!$k$U!s\%!#>`$nQ!$j>`Npp+!1ru$2SPP!$iW/!$hr~02]QPPp!$hrZNsp+!1{A$2SPQ!$h3V!s\%9Q!$g`UNvp+!1V<$2SPR!$fpV!s\%9Q!$fY~!$fYKNyp+!1nI$!$er'PSp!$erDPSQ!$eeU!s\%!zz%}Q!$dn`!3aE$W!wO%T!$c{/!$c>JPTQ!$c1k!&{J$X!$bJ+!$b3kO7p+!1ZV$!$aC%!$a+~!$a+IO9p+!1mr$!$`E'PUp!$`EDPU!$`EV!s\%!yM$!$_tcO<p+!1h3$2SPV!$_5/!$^PbPVQO?O9Q!$^+GOA!s>$!$]E~!sLD!$]E~!$]E/V2HjpB213Vi3W3Hp!&2<$W!$]:Xlp!'$>%!$]<B!&},=!&ZW@MO!&2=/@O!'wE@L?Q!'Ok7!'$X~!'$XAi3X4HfwdpB013X!&6gKi3Y4Hb63!s:$Yi3Z2Hb!s2$Z!vO,ABQAKQAQO5eQADf0O6i3[5Hcopy!sQ$[!tR$i!74S0f0O!74W$i!t7%!s+$g!wr-g!sV:g!sV'012f!sJ:f!u3'\5H!7<P&3\!s;$\!u-,?E!w}&!85&+PO!6vr&!&Wb$!s9%O2O2Q>c!sT'1!sF&>Q>PO1!sA0!85&$!$Y[%!85&+OO2Q>Q!sm2!$X/$!%$`31d!&ov%SPW!sH$F!sH9!6`Cb!sk$;Q3;Q>Q!tp%3MQ>NO!6`C~!6`CV!-rJ'!50dV>f!8cg'fO!50X7>u!&kf'!82nP!vS&2!3ia&PWO!3iB81dQ!6_oSd!6_oMdQ!50P~!50P?>f!'$k$PXO2QP!70f5P!70f<P!70f<P!70f1PX!s9$O!'$k/P!C+2R?b!#cH%!#\p71i!+svE1i!&+%A1i!+svBp!5-M$!&ru3!82X~!82X/Q?H!'zH&U!#6=9U!#6a,S!sJ:S!sJ%!9;`6^O4!#8S$]4EnrwpB213]i3^3Hu!#70$^i3_3Hlo!s3$_i3`2H!+7y$`i3a4_H1!0C&$ai3b3G1!%ME$b!$vmBi3c4_H!%NW%c!sTEd3_H!%O;$d!sSEe3_H8!sS$e!sSEf3_H7!sS$f!sSEg3_H!uX%g!sSEh3_H!%PZ$h!sSEi3_!0Gq%i!sSEj3_H!$pq$j!sSEk3_!0HA%k!sSEl3_!0HB%l!sSEm3_H!x0%m!sSC!s+$!tNFn2G!uO%n!sREo2G!uN%o!sREp2G!uM%p!sR?!#@]&3li3q2Hz!s2$q!sX+!#CI9i3r4Hgo!'Ci$r!sTEs2Hm!sR$s!sREt3Her!sS$t!sSCp!wO1!sL>!wOA212mi3u3H!uH&ui3v2Ho!s2$v!t,C!#K+Ni3w3mo!w]%!-N&$O!%%--!EU}%kQ2mg03c3SPZ!#@T;2NQ2qO7SP[!sZ'zQ!s2,~!s2,3=!s2-?!s2-A!s2-Hg03d>SP\!#Al<!#CI$!ENj5!s[>!#Bj%VQ17Q!uBA3]!+:,%EO9!sQC^O7!#AH?9!ta?!#A]/!EJV&3b!tB?3_Q3dO7!s|@!#Aj$!EJ45!s~Bh!uB+!#<3$!EIq%!u@$IO9!#;a1!ssBlO7!#BCO!w-BmO7!#Bc/3x!sXCz!uD+!#>sX9!#>sZ!#?EM40O5e!}&1R!uK=pfBfAO8!s\%!tt$A!s+$B!s+$C!s+$!8El$0!$V0$!EdC12[Q1K!Ed<2!%:i$!%Hl&2!5Io$SP]Q1Af9Q1Cf:!%1D/!Ed'B!si%;!/MI$2f;O8!$6%52!0?>,SP^!#VD+GA!#`#cf?f>Q2!'q3%O2SP_!v0$!'TO&P`Q!&b6nf@f!6Q#42!Dj|$Pa!tS%!#`[62[QP!$zw%fCO2SPb!#`eEf<f1!s`&Pb!%A~'P!&Qe%f?f!6PX:2!Djg$SPc!#a2<2!5Nb?f!6PU7f!6PRLP!6O[&P!'PK,2f<O3!wJj[!1tC%!xCgAf!-Va42[QP^O5SPe!$;[<2[QPeQ!Es%%!x:B=f3!sV,!x:4@f?!'r`3!x+/P!6x<$SPf!ws0!&`H$f!-U`1!&`E$!EqH:!&`?+f>!,O^'?!wt$!vfcDfCQ2[!E29%!w_gEfDQP!7Ik=!vo%!|e%HO2SPg!wQGA!|e&eQPg!wQ5Df!>;H4!wQ%!wC2!|8&!>:s7f!>:p;1!#Bo&?!v=eCfBQ2[f?f4O=Q?1!wF'Af@!F<F'GO2f;f0O!5jg$!#D_%i3x2!#Ji%x!#De@3x!~:/!#D^-P`!#:Z?[f@f?O8QPd!#:Z=i3y1on10113y!#e=$12001f4f3!~<$4i3z2HkpB213z!sk={2s!t{%{!s+$0i3|1f!s1$|i3}1!sN$3}i3~1Y!s1$~i404Hof!sJ$4!wT%Zi413!s9'1g04[2!wc6!wG'!wk?!#o[2!F&;~!F&;8Deo").
Qed.

End Rows.

End WithCeiling.
