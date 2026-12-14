(* SPDX-License-Identifier: MIT *)
(** * GzR.PDecomp — gz_decomp's contract on the empty file

    1.4's empty-file reads reach gz_decomp: a 'G' handle's first look leaves how = GZIP ([GzR.PLook]), and gz_fetch's
    GZIP case decompresses.  On the empty file gz_decomp takes only its end-of-input arm: gz_avail (avail_in is 0),
    then gz_avail's -1 (state->err), or avail_in still 0 and gz_error(state, Z_BUF_ERROR, "unexpected end of file")
    unless again is set; x.have = 0 (nothing was produced), x.next = next_out; the result 0 or -1.
    [gz_decomp_stmt] states it in [GzR.GzReadContracts]' shape, with next_out / avail_out as the caller set them (C
    sets both before each call; [GzRel.gz_fields] pins them only for a compressing write); [gz_decomp_ok] proves it
    from [GzR.RDecomp14]'s segments, gz_avail's d-form contract ([GzReadContracts.gz_avail_stmtD]) and gz_error's
    ([GzContracts.gz_error_stmt]).  The handle lemmas after gz_error (its head and message written, with
    [out] as it was) are below, for the plain world. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts GzEnvLaws
  GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts GzRFrame RAvail RLook PAvail RDecomp14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require GzComp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require GzContractsRs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_PDecomp () := KReplay.lz_vm "#%%NC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only2Gz9GzEnvLaws8env_laws!t'j3Lib5Image5psegsI47Corelib4Init5Logic3and00I45stdpp9bitvector;definitions2bv00K!sd+7Numbers7BinNums1N02!sD=8positive!sKI3!tt29Datatypes6option00!sH<4list!sF?prod!sF/!u@4Z00!wCn3Mem7mem_inv!xBoFrame3stkC!w}@;bv_unsigned!uj,5Lists7ListDef6Forall!vS4!y3%2or00C56Stdlib6ZArith6BinInt1Z2leC!w1;3snd!sC=fst!|Om5GzRel5fp_ofI4!tz&7Sorting;Permutation!s2/!xVp!wW%5munchK!z[A2K!z[A1!teuwmono!teB1!xm9ex!vFv3ivl!s{t7outside!u>:q!{,>3addI!zLl6GzDefs4gzst00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!#5tF1C;!vWiGzR7PDecomp6!s,%3Run7pd_finv!vJ=opp!sC=pow!#8t=Z02!#3Q=tC!x$73not!sy@1C!x$s5g_err!s}t4Z_OK!s|t;Z_BUF_ERROR!v$xof!}an2FP4frm!#3Yn4Exec3ev!#9Fm;GzContracts7gz_pos!t+z5owned!#7A;!#A#&!#8bkGzR?GzRead!tQ+6rd_pos!yRt6g_self!u0n!#4]'!#4R$!u$us_aout!v$xtrm!#Ek<bool!#:=>eqb!#5Y?3!|]n6MState2MS!#>5tmkR!#F-@7Z_to_bv!yKn9R!yK%14;PC_GDC_TAIL!}$D2!tQj6Common8PropExec7seg_rom!#5WnStep8rw_cellsI!w|nCells4cell00K!s~y5!wP<3na!#GS>!sE$1!tdz1!#8<x3gzf!#3dvmode!s~t7GZ_READ!#9q}5gz_er!t/~5rd_ok!t/~8same!#<,w5g_how!s}t4GZIP!s|m!#T$$;GZ_OFF_STRM!}Hz2!#Le~!#Le$env0!w6t=GZ_STATE_SIZE!u;~Run6pd_spi!xLs7gzf_rel!#5jx5gz!}Ym!u&+6gz_relK!#Ub:!#PCt4LO!#ODu8g_direc!#Ekxiz!#9,t5s_a!#Hjvx_hav!t}u3g_x!t{wnext!#IG<mul!x?wwan!y?u4g_fd!s|t;Z_MEM!#W]y<Z_DATA!t+%!#`gv_z0!#8yt3s_zK!t{y1!s~z3!#8bx6msg!#8co!|1'b_data!#5Jtg_!#V6yjun!u}u7g_again!#eF76eq_indC!#pU&9micromega9SatDivModCZ_mod_nonneg!s,&!#5C;6modulo!sF<>pow_pos!sn&!#l,74True!#Xp=:pow!sf9!#P?+:comparison!sp>7!sL%eI!uv5:ZM!s1';!s\%!wS$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#\q<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op201K!uOA!u/G3!vZ<8B!sJ&C!y'@CZ!sT$Checker_soun!#fX<!#a&$1!sxA=!sx0C!y_<4fin!#=9m!#Im'_hea!#>9t5x!#h>zpath!#6+vleve!#C7t:g_strategy!v'wsee!#Mms8msg_addr!z'tpad0_14!s~tzs!{'r!s~%9gz_fields!t$s6gz_mem!u#wzstate!t$s<ivs_disjoin!$1Jtgz_fp!#41tb_pt!#}xug_!#RYn!}&&out_li!#RZu7g_star!#F7wpast!u#wrese!#X[xkip!#P9s6gz_src!#P;u5s_src!#3+scomp!z'y6s_n!#M;v8GZ_WRITE!~+uzlenK!y%{1!#N<78!#N<$_!#o{n!#gP&9pd_zs_fix!t'n5RLook9glk_hd_of!t%t6!t%%!vL,!$ET1firstn!sE;5skipn!tcmP8GzHead14Chead!#|a$_pad0_len!#Qr2Peano2le00!$FG;6leng!#F4k!$4~'8evt_monoI!$>}9?!s<2>Riscv!sE+=machine_state!$CIo!$,7%6ret_pc!#dR<sub!ycn!$+5+8gdc_tail!#Mf5;ZifyClasses7rew_iff!#X#<of_nat!smB5mkrelI!$$U?!#W534Znat5Nat2Z6inj_le!sH>9i!#Y2&!#W/?2!#SQH5!#TCD2!t6@3!sgE3!tYI!spF7!#U/E!uH7!#Zj:!vCE5Psatz06!sOK2!tLN!#X_E4!#:/l!#w+2fn0U!tOE6!#al;sym!#X=A!$I4<7eqb_neq!#;=u4pd_!#Ulm!$Cb/POS_MAX!t+y6in_int!wYE5!#7Dm!$<X$<munch_weaken!#|373and!$E,o8GzR!tJ$:!$T6%!#Mal!t,0<in_gzfp!$E3$!zN<div_mod!#:=<di!$RB<=mod_pos_b!#a:?!#h`-2K!#in<!$Zpn9LiaTuning9zify_done!#6BE7!#k]75False!$[#u6sub!#UNl3GzR6PAvail:pa_stk_!#?Cp!#G'0to!zvw9!$-P$_hz!t+w5hz_iv!#6|u;pd!#^g%_h!#Ses5gzbuf!#Sdvg_msg!s}m!#jp+live!$3\9x!$Dez5keeps!t&y9!t&$_nil!ySn!$Va6res!t0~8look!t2n!$I/4w!#4{t9pa_gzw_wz!yh9or!#uo3!s@,2!#CN77f_equal!$+^vst!$;}u8set_have!u$t3gzx!#@po!#5i&7pd_ok!#Ejk!t%3er_h!#Qj<eq_dec!#=d16Specif7sum!$\9%!y279False_!#yal!u0/8!$_z$_h".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(* ------------------------------------------------------------------------- *)
(* The statement                                                             *)
(* ------------------------------------------------------------------------- *)

Section Stmt.
Variable segs : list Segment.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable gfuel : nat.
Variable pc_of : gz_fn -> Z.
Variable stack_of : gz_fn -> Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable rd_eof : St -> Z -> Prop.
Local Notation gzc := (gz_contract segs pc_of stack_of dblocks iblocks env frame).

(** gz_decomp(state), [user] saying whether next_out is the caller's buffer, on a read handle at GZIP with nothing
    pending in [out], next_out = [Bo] and avail_out as the model has them: 0 or -1 in a0, the handle still the
    empty-read handle at [file], nothing produced ([same_pos]: x.have still 0, no bytes), and at the end of the input
    after a 0. *)
Definition gz_decomp_stmt : Prop :=
  forall (g : G) (file Bo : Z) (user : bool),
  g_how g = GZIP -> x_have (g_x g) = 0 -> s_aout (g_strm g) < 2 ^ 31 -> 0 <= Bo < 2 ^ 63 ->
  gzc FGz_decomp (Some g) (gz_decomp gops gfuel g user) [] (fun r => Some (fst (fst r)))
    (fun _ s m _ a0 _ _ _ _ _ _ _ =>
       rd_live segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof g file s m a0
       /\ rw_cells segs m (file + GZ_OFF_STRM + 24) [C8 (wz Bo); C4 (wz (s_aout (g_strm g)))])
    (fun r s' m' a0' =>
       rd_pos segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof g file (fst (fst r), snd r) s' m' a0'
       /\ (snd r = 0 -> g_eof (fst (fst r)) = 1) /\ snd (fst r) = []).
End Stmt.

(* ------------------------------------------------------------------------- *)
(* Helpers                                                                   *)
(* ------------------------------------------------------------------------- *)

(** A NUL-terminated literal in rodata, with the slack musl's strlen reads past it. *)
Lemma pd_lit : forall m M msg sl, mem_inv psegs m -> 0 <= M -> M + zlen msg + 1 + Z.of_nat (length sl) <= 2 ^ 64 ->
  ro_bytes psegs M (gz_bytes (msg ++ [0])) -> ro_bytes psegs (M + zlen msg + 1) sl ->
  (- (M + zlen msg + 1)) mod 8 <= Z.of_nat (length sl) -> Forall (fun c => 0 < c < 256) msg ->
  cstr psegs m M msg /\ ro_bytes psegs M (gz_bytes (msg ++ [0]))
  /\ exists sl', ro_bytes psegs (M + zlen msg + 1) sl' /\ (- (M + zlen msg + 1)) mod 8 <= Z.of_nat (length sl')
                 /\ M + zlen msg + 1 + Z.of_nat (length sl') <= 2 ^ 64.
Proof.
  intros m M msg sl MI H0 H1 Hro Hsl Hm8 Hc. split; [split; [|exact Hc]|].
  - apply ro_bytes_at; [exact MI| exact H0| |exact Hro].
    unfold gz_bytes, zlen in *. rewrite length_map, length_app. cbn [length]. lia.
  - split; [exact Hro|]. exists sl. split; [exact Hsl| split; assumption].
Qed.

(** "unexpected end of file" at 0x102b0 (1.4's plain image), then "invalid bit length repeat". *)
Lemma pd_lit_eof : forall m, mem_inv psegs m ->
  cstr psegs m GDC_MSG_EOF msg_unexpected_eof /\ ro_bytes psegs GDC_MSG_EOF (gz_bytes (msg_unexpected_eof ++ [0]))
  /\ exists sl, ro_bytes psegs (GDC_MSG_EOF + zlen msg_unexpected_eof + 1) sl
                /\ (- (GDC_MSG_EOF + zlen msg_unexpected_eof + 1)) mod 8 <= Z.of_nat (length sl)
                /\ GDC_MSG_EOF + zlen msg_unexpected_eof + 1 + Z.of_nat (length sl) <= 2 ^ 64.
Proof.
  intros m MI. unfold msg_unexpected_eof.
  apply (pd_lit m _ _ (gz_bytes [105; 110; 118; 97; 108; 105; 100]));
    [exact MI| vm_compute; discriminate| vm_compute; discriminate
    | apply ro_bytes_b_sound; vm_compute; reflexivity
    | apply ro_bytes_b_sound; vm_compute; reflexivity
    | vm_compute; discriminate| repeat (apply Forall_cons; [lia|]); apply Forall_nil].
Qed.

(** Cells side by side. *)
Lemma pd_rw_cells_app : forall m A B cs1 cs2,
  rw_cells psegs m A cs1 -> rw_cells psegs m B cs2 -> B = A + Z.of_nat (cells_size cs1) ->
  rw_cells psegs m A (cs1 ++ cs2).
Proof.
  intros m A B cs1 cs2 [[W1 B1] (HA1 & HN1 & HW1)] [[W2 B2] (HA2 & HN2 & HW2)] ->.
  pose proof (cells_bytes_length cs1 W1) as L1.
  unfold rw_cells, cells_at. rewrite cells_wf_app, cells_bytes_app, cells_size_app, bytes_at_app.
  split; [split; [split; assumption|] |].
  - split; [exact B1|]. rewrite L1. exact B2.
  - split; [lia|]. split; [lia|]. intros i Hi. destruct (Z_lt_dec i (Z.of_nat (cells_size cs1))).
    + apply HW1. lia.
    + replace (A + i) with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1))) by lia. apply HW2. lia.
Qed.

(** The z_stream head with next_out / avail_out as their own cells hold them. *)
Lemma pd_zs_fix : forall m S ni ai ti no ao to p1 p2 no' ao',
  rw_cells psegs m S (zs_head ni ai ti no ao to p1 p2) -> rw_cells psegs m (S + 24) [C8 (wz no'); C4 (wz ao')] ->
  rw_cells psegs m S (zs_head ni ai ti no' ao' to p1 p2).
Proof.
  intros m S ni ai ti no ao to p1 p2 no' ao' H Hc. unfold zs_head in *.
  change [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti); C8 (wz no); C4 (wz ao); CB 4 p2; C8 (wz to)]
    with ([C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti)] ++ [C8 (wz no); C4 (wz ao)] ++ [CB 4 p2; C8 (wz to)]) in H.
  apply GzContractsRs.rw_cells_app_rs in H. destruct H as [H1 H]. apply GzContractsRs.rw_cells_app_rs in H.
  destruct H as [_ H3].
  change [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti); C8 (wz no'); C4 (wz ao'); CB 4 p2; C8 (wz to)]
    with ([C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti)] ++ [C8 (wz no'); C4 (wz ao')] ++ [CB 4 p2; C8 (wz to)]).
  apply (pd_rw_cells_app m S (S + 24)); [exact H1| |].
  2: { change (Z.of_nat (cells_size [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti)])) with 24. reflexivity. }
  apply (pd_rw_cells_app m (S + 24) (S + 36)); [exact Hc| |].
  2: { change (Z.of_nat (cells_size [C8 (wz no'); C4 (wz ao')])) with 12. lia. }
  change (Z.of_nat (cells_size [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti)])) with 24 in H3.
  change (Z.of_nat (cells_size [C8 (wz no); C4 (wz ao)])) with 12 in H3.
  replace (S + 36) with (S + 24 + 12) by lia. exact H3.
Qed.

(* ------------------------------------------------------------------------- *)
(* The handles: after gz_error, and at gz_decomp's exit                     *)
(* ------------------------------------------------------------------------- *)

Section RelP.
Context {St ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Hypothesis zrd_keeps : forall b m m' S d, zrd b m S d ->
  keeps psegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) m m' -> zrd b m' S d.
Hypothesis zri_keeps : forall m m' S i, zri m S i ->
  keeps psegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) m m' -> zri m' S i.

Local Notation own := (owned dblocks iblocks).
Local Notation grel := (gz_rel psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** gz_error's handle: x.have [h], the error and the message. *)
Definition pd_ge (g : G) (h e : Z) (mg : option (ptr * list Z)) : G := set_msg mg (set_err e (set_have h g)).

(** What gz_error keeps of a live read handle: [in], [out], the path, the stream's blocks. *)
Definition pd_own_err (g : G) : list (ptr * Z) :=
  buf_allocs (g_in g) ++ buf_allocs (g_out g) ++ (fst (g_path g), zlen (snd (g_path g)) + 1) :: z_allocs dblocks iblocks g.

(** What gz_error's call keeps from its entry: the stream's private half, [in], the path, the stream's blocks. *)
Definition pd_kept (g : G) : list (Z * Z) :=
  (addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB, addr (g_self g) + GZ_STATE_SIZE)
  :: fp_of addr (buf_allocs (g_in g) ++ (fst (g_path g), zlen (snd (g_path g)) + 1) :: z_allocs dblocks iblocks g).

Lemma pd_own_err_perm : forall g : G, g_size g <> 0 ->
  Permutation (own (Some g)) ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ pd_own_err g).
Proof.
  intros g Hs. cbn [owned]. unfold gz_allocs, gz_owned, pd_own_err, msg_allocs.
  rewrite (proj2 (Z.eqb_neq _ 0) Hs). apply perm_skip.
  rewrite <- app_assoc. apply Permutation_sym.
  eapply perm_trans; [apply Permutation_app_comm|].
  rewrite <- !app_assoc. cbn [app].
  apply Permutation_app_head. apply Permutation_app_head. apply perm_skip. apply Permutation_app_comm.
Qed.

Lemma pd_own_err_owned : forall (g : G) pn, g_size g <> 0 -> In pn (pd_own_err g) -> In pn (gz_owned dblocks iblocks g).
Proof.
  intros g pn Hs Hpn. unfold gz_owned. rewrite (proj2 (Z.eqb_neq _ 0) Hs). unfold pd_own_err in Hpn.
  apply in_app_or in Hpn. destruct Hpn as [Hpn|Hpn]; [apply in_or_app; left; apply in_or_app; left; exact Hpn|].
  apply in_app_or in Hpn. destruct Hpn as [Hpn|Hpn]; [apply in_or_app; left; apply in_or_app; right; exact Hpn|].
  apply in_or_app. right. destruct Hpn as [<-|Hpn]; [left; reflexivity|]. right. apply in_or_app. right. exact Hpn.
Qed.

Lemma pd_own_err_sep : forall g : G, g_size g <> 0 -> ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => addr (g_self g) + GZ_STATE_SIZE <= fst iv \/ snd iv <= addr (g_self g)) (fp_of addr (pd_own_err g)).
Proof.
  intros g Hs H. unfold gz_fp, gz_allocs, fp_of in H. cbn [map ivs_disjoint fst snd] in H. destruct H as [H _].
  rewrite Forall_forall in H |- *. intros iv Hiv. apply H.
  unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
  apply (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn))). exact (pd_own_err_owned g pn Hs Hpn).
Qed.

Lemma pd_gz_fp_rd : forall (g : G) pi po, g_size g <> 0 -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po ->
  gz_fp addr dblocks iblocks g =
    [(addr (g_self g), addr (g_self g) + GZ_STATE_SIZE); (addr pi, addr pi + zlen (b_data (g_in g)));
     (addr po, addr po + zlen (b_data (g_out g)));
     (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))]
    ++ fp_of addr (msg_allocs g) ++ fp_of addr (z_allocs dblocks iblocks g).
Proof.
  intros g pi po Hs Hpi Hpo. unfold gz_fp, gz_allocs, gz_owned, buf_allocs, msg_allocs.
  rewrite (proj2 (Z.eqb_neq _ 0) Hs), Hpi, Hpo. unfold fp_of. cbn [app map fst snd].
  rewrite map_app. reflexivity.
Qed.

Lemma pd_ge_perm : forall (g : G) h e mg, g_size g <> 0 ->
  Permutation ((g_self g, GZ_STATE_SIZE) :: msg_allocs (pd_ge g h e mg) ++ pd_own_err g) (own (Some (pd_ge g h e mg))).
Proof.
  intros g h e mg Hs. apply Permutation_sym. exact (pd_own_err_perm (pd_ge g h e mg) Hs).
Qed.

Lemma pd_ge_ok : forall (g : G) h e mg, gz_ok g -> (h = 0 \/ h = x_have (g_x g)) -> in_int e -> gz_ok (pd_ge g h e mg).
Proof.
  intros g h e mg (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                   H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26) Hh He.
  refine (conj _ (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj He (conj H19 (conj H20 (conj H21
         (conj H22 (conj H23 (conj H24 (conj H25 H26))))))))))))))))))))))))).
  change (0 <= h < 2 ^ 31). destruct Hh as [-> | ->]; lia.
Qed.

Lemma pd_ge_er : forall (g : G) h e mg, er_api g -> g_mode g = GZ_READ ->
  (e = Z_BUF_ERROR \/ e = Z_MEM_ERROR) -> (e = Z_BUF_ERROR -> g_eof g = 1 /\ g_how g = GZIP) ->
  (h = 0 \/ h = x_have (g_x g)) -> msg_ok (pd_ge g h e mg) -> er_api (pd_ge g h e mg).
Proof.
  intros g h e mg H Hm He Hb Hh Hmo _.
  destruct (H Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & _ & H13 & H14 & _ & H16).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj _ (conj H6 (conj H7 (conj H8 (conj _ (conj H10 (conj H11
         (conj Hmo (conj H13 (conj H14 (conj _ H16))))))))))))))).
  - change (h <> 0 -> x_next (g_x g) + h = 2 * g_size g). intros N.
    destruct Hh as [E|E]; [contradiction| subst h; exact (H5 N)].
  - change (e = Z_OK \/ e = Z_MEM_ERROR \/ e = Z_DATA_ERROR \/ e = Z_BUF_ERROR).
    destruct He as [-> | ->]; [right; right; right| right; left]; reflexivity.
  - change (e = Z_BUF_ERROR -> g_eof g = 1 /\ g_how g = GZIP). exact Hb.
Qed.

(** The handle after gz_error, with [out] as it was: its head and message written, the
    z_stream's public part as given, the rest kept ([pd_kept]) and [out] still in place. *)
Lemma pd_ge_rel : forall (m m' : mem) (g : G) h e mg nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1
                         p1 p2,
  (h = 0 \/ h = x_have (g_x g)) ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem psegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate psegs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  rw_cells psegs m' (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  g_mode g = GZ_READ -> g_size g <> 0 ->
  (s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off) ->
  keeps psegs (pd_kept g) m m' -> u8arr psegs m' outp (gz_bytes (b_data (g_out g))) ->
  rw_cells psegs m' (addr (g_self g)) (head_cells addr (pd_ge g h e mg) nxt inp outp start skip how eof past rst pad0 pad1) ->
  (forall p bs, mg = Some (p, bs) ->
     u8arr psegs m' (addr p) (gz_bytes (bs ++ [0])) /\ 0 < addr p /\ addr p + zlen bs + 1 < 2 ^ 63
     /\ Forall (fun iv => addr p + zlen bs + 1 <= fst iv \/ snd iv <= addr p)
               ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (pd_own_err g))) ->
  grel m' (addr (g_self g)) (pd_ge g h e mg).
Proof.
  intros m m' g h e mg nxt inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2
         Hh Hf Hmem Hz Hdisj Hrng Hzs Hm Hs Hsrc KP U Hhead Hmsg.
  pose proof Hf as (Hfi & Hfo & _).
  destruct (Hfi Hs) as (pi & Epi & Einp).
  assert (Hol : out_live g) by (split; [exact Hs| left; exact Hm]).
  destruct (Hfo Hol) as (po & Epo & Eoutp).
  subst inp outp.
  set (pre := [(addr (g_self g), addr (g_self g) + GZ_STATE_SIZE); (addr pi, addr pi + zlen (b_data (g_in g)));
               (addr po, addr po + zlen (b_data (g_out g)));
               (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))]).
  assert (Efp : gz_fp addr dblocks iblocks g = pre ++ fp_of addr (msg_allocs g) ++ fp_of addr (z_allocs dblocks iblocks g))
    by exact (pd_gz_fp_rd g pi po Hs Epi Epo).
  assert (Efp' : gz_fp addr dblocks iblocks (pd_ge g h e mg)
                 = pre ++ fp_of addr (msg_allocs (pd_ge g h e mg)) ++ fp_of addr (z_allocs dblocks iblocks g))
    by exact (pd_gz_fp_rd (pd_ge g h e mg) pi po Hs Epi Epo).
  assert (Eoe : fp_of addr (pd_own_err g) = tl pre ++ fp_of addr (z_allocs dblocks iblocks g)).
  { unfold pd_own_err, buf_allocs, fp_of. rewrite Epi, Epo. cbn [app map fst snd]. reflexivity. }
  pose proof Hdisj as Hdisj0. rewrite Efp in Hdisj0.
  apply GzComp.ivs_disjoint_app in Hdisj0. destruct Hdisj0 as (Dpre & Drest & Dx).
  apply GzComp.ivs_disjoint_app in Drest. destruct Drest as (_ & Dz & _).
  pose proof Hrng as Hrng0. rewrite Efp in Hrng0.
  apply Forall_app in Hrng0. destruct Hrng0 as [Rpre Rrest]. apply Forall_app in Rrest. destruct Rrest as [_ Rz].
  assert (Dxz : Forall (fun a => Forall (fun b => snd a <= fst b \/ snd b <= fst a)
                                        (fp_of addr (z_allocs dblocks iblocks g))) pre).
  { eapply Forall_impl; [| exact Dx]. intros a Ha. apply Forall_app in Ha. exact (proj2 Ha). }
  assert (Hm' : forall q cs, mg = Some (q, cs) ->
            Forall (fun iv => addr q + zlen cs + 1 <= fst iv \/ snd iv <= addr q)
                   (pre ++ fp_of addr (z_allocs dblocks iblocks g))
            /\ 0 < addr q /\ addr q + zlen cs + 1 < 2 ^ 63).
  { intros q cs Em. destruct (Hmsg q cs Em) as (_ & Hq1 & Hq2 & Hq3). rewrite Eoe in Hq3.
    split; [| split; assumption]. unfold pre in Hq3 |- *. cbn [tl app] in Hq3 |- *. exact Hq3. }
  assert (KI : In (addr pi, addr pi + zlen (b_data (g_in g))) (pd_kept g)).
  { right. unfold buf_allocs. rewrite Epi. left. reflexivity. }
  assert (KPa : In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1)) (pd_kept g)).
  { right. unfold fp_of. rewrite map_app. apply in_or_app. right. left. reflexivity. }
  exists nxt, (addr pi), (addr po), start, skip, ni, no, ti, to, how, eof, past, rst, ao, pad0, pad1, p1, p2.
  split; [exact Hhead|].
  split.
  { exact Hzs. }
  split.
  { destruct Hf as (Hf1 & Hf2 & Hf3 & Hf4 & Hf5 & Hf6 & Hf7 & Hf8).
    split; [exact Hf1|]. split; [exact Hf2|].
    split.
    { intros Hol' Hhv. destruct Hh as [Eh|Eh]; [exfalso; apply (Hhv Hm); exact Eh|].
      apply Hf3; [exact Hol'|]. intros Hmr. rewrite <- Eh. exact (Hhv Hmr). }
    split; [exact Hf4|]. split; [exact Hf5|]. split; [exact Hf6|]. split; [exact Hf7| exact Hf8]. }
  split.
  { destruct Hmem as (Hin & Hou & Huser & Hpath & Hmsg0).
    split.
    { intros _. apply (GzCall.u8arr_agree psegs m m' _ _ (Hin Hs)).
      eapply keeps_agree_iv; [exact KP| exact KI| lia|]. unfold gz_bytes, zlen. rewrite length_map. lia. }
    split; [intros _; exact U|].
    split.
    { intros Ha. destruct (Hsrc Ha) as (off & Eoff). specialize (Huser Ha). rewrite Eoff in Huser.
      change (s_src (g_strm (pd_ge g h e mg))) with (s_src (g_strm g)). rewrite Eoff. cbv iota.
      exact Huser. }
    split.
    { apply (GzCall.u8arr_agree psegs m m' _ _ Hpath).
      eapply keeps_agree_iv; [exact KP| exact KPa| lia|].
      unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia. }
    intros p bs Em. exact (proj1 (Hmsg p bs Em)). }
  split.
  { unfold gz_zstate in Hz |- *.
    change (s_z (g_strm (pd_ge g h e mg))) with (s_z (g_strm g)).
    change (gz_live (pd_ge g h e mg)) with (gz_live g).
    assert (Hz_keep : forall l, (forall pn, In pn l -> In pn (z_allocs dblocks iblocks g)) ->
              keeps psegs ((addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB, addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE)
                           :: fp_of addr l) m m').
    { intros l Hl. eapply keeps_sub; [exact KP|]. apply not_outside_sub. constructor.
      - exists (addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB, addr (g_self g) + GZ_STATE_SIZE). split; [left; reflexivity|].
        cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia.
      - apply Forall_forall. intros iv Hiv. exists iv. split; [|lia].
        unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
        right. apply in_fp. apply in_or_app. right. right. apply Hl. exact Hpn. }
    destruct (s_z (g_strm g)) as [|d|i] eqn:Ezz.
    - destruct Hz as [j Hj]. exists j. apply (GzCall.rw_cells_agree psegs m m' _ _ Hj).
      eapply keeps_agree_iv; [exact KP| left; reflexivity| unfold GZ_OFF_STRM, ZSTREAM_PUB; lia|].
      change (Z.of_nat (cells_size [CB 64 j])) with 64. unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
    - destruct Hz as (Hd & Eti & Eto). split; [|split; assumption].
      apply (zrd_keeps _ m m' _ d Hd). apply Hz_keep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn.
    - destruct Hz as (Hi & Eti & Eto). split; [|split; assumption].
      apply (zri_keeps m m' _ i Hi). apply Hz_keep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn. }
  rewrite Efp'. unfold msg_allocs. change (g_msg (pd_ge g h e mg)) with mg.
  split.
  - apply GzComp.ivs_disjoint_app. split; [exact Dpre|]. split.
    + apply GzComp.ivs_disjoint_app. split; [destruct mg as [[q cs]|]; cbn; [split; [constructor| exact I]| exact I]|].
      split; [exact Dz|].
      destruct mg as [[q cs]|] eqn:Emg; [| constructor]. cbn [fp_of map fst snd].
      constructor; [| constructor]. destruct (Hm' q cs eq_refl) as (Hs' & _ & _).
      apply Forall_app in Hs'. destruct Hs' as [_ Hs']. eapply Forall_impl; [| exact Hs'].
      intros b Hb. cbn [fst snd] in Hb |- *. lia.
    + rewrite Forall_forall. intros a Ha. apply Forall_app. split.
      * destruct mg as [[q cs]|] eqn:Emg; [| constructor]. cbn [fp_of map fst snd].
        constructor; [| constructor]. destruct (Hm' q cs eq_refl) as (Hs' & _ & _).
        rewrite Forall_forall in Hs'. specialize (Hs' a ltac:(apply in_or_app; left; exact Ha)). cbn [fst snd]. lia.
      * rewrite Forall_forall in Dxz. exact (Dxz a Ha).
  - apply Forall_app. split; [exact Rpre|]. apply Forall_app. split; [| exact Rz].
    destruct mg as [[q cs]|] eqn:Emg; [| constructor]. cbn [fp_of map fst snd].
    constructor; [| constructor]. destruct (Hm' q cs eq_refl) as (_ & Hq1 & Hq2). cbn [fst snd]. lia.
Qed.

(** gz_decomp's exit handle when nothing was produced: x.have 0, x.next [xn]. *)
Definition pd_h (xn : Z) (g : G) : G := set_xnext xn (set_have 0 g).

(** [gz_fields] for it, with any x.next / next_out / avail_out words (a read handle pins x.next only while x.have is
    not 0, and next_out / avail_out only when compressing). *)
Lemma pd_fields_h : forall (g : G) xn inp outp nxt start skip ni no how eof past rst ao nxt' no' ao',
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> g_mode g = GZ_READ ->
  gz_fields addr (pd_h xn g) inp outp nxt' start skip ni no' how eof past rst ao'.
Proof.
  intros g xn inp outp nxt start skip ni no how eof past rst ao nxt' no' ao' (H1 & H2 & H3 & H4 & H5 & H6 & H7 & _) Hm.
  refine (conj H1 (conj H2 (conj _ (conj H4 (conj H5 (conj H6 (conj H7 _))))))).
  - intros _ Hh. exfalso. apply (Hh Hm). reflexivity.
  - try (apply conj); intros Hc; exfalso; try unfold comp_live in Hc;
      lazymatch type of Hc with _ /\ _ => destruct Hc as (_ & Hc & _) | _ => idtac end;
      change (g_mode g = GZ_WRITE) in Hc; rewrite Hm in Hc; unfold GZ_READ, GZ_WRITE in Hc; lia.
Qed.

Lemma pd_ok_h : forall (g : G) xn, gz_ok g -> 0 <= xn <= 2 * g_size g -> gz_ok (pd_h xn g).
Proof.
  intros g xn (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
               H19 & H20 & H21 & H22 & H23 & H24 & H25 & H26) Hx.
  refine (conj _ (conj Hx (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9
         (conj H10 (conj H11 (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20
         (conj H21 (conj H22 (conj H23 (conj H24 (conj H25 H26))))))))))))))))))))))))).
  change (0 <= 0 < 2 ^ 31). lia.
Qed.

Lemma pd_er_h : forall (g : G) xn, er_api g -> er_api (pd_h xn g).
Proof.
  intros g xn H Hm. destruct (H Hm) as (H1 & H2 & H3 & H4 & _ & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj _ (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj H12 (conj H13 (conj H14 H15)))))))))))))).
  intros N. exfalso. apply N. reflexivity.
Qed.

End RelP.

(** The handle gz_decomp returns from the handle [g1] its loop ends with ([gz_decomp]'s tail, not at Z_STREAM_END). *)
Definition pd_fin {ptr DS IS : Type} (g1 : gzst ptr DS IS) (user : bool) (had : Z) : gzst ptr DS IS :=
  let have := had - s_aout (g_strm g1) in
  let g2 := set_have have g1 in
  if user then g2 else set_xnext (s_nout (g_strm g2) - have) g2.

Lemma pd_fin_h : forall {ptr DS IS : Type} (g : gzst ptr DS IS) (user : bool) (had : Z),
  s_aout (g_strm g) = had ->
  pd_fin g user had = pd_h (if user then x_next (g_x g) else s_nout (g_strm g)) g.
Proof.
  intros ptr DS IS g user had E. unfold pd_fin, pd_h. rewrite E. replace (had - had) with 0 by lia.
  destruct user.
  - destruct g as [self [xh xn xp] mode fd path size want inb out direct junk how again start eof past level strategy
                   reset skip seek err msg strm]. reflexivity.
  - cbv beta zeta iota. f_equal. cbn. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* gz_decomp                                                                 *)
(* ------------------------------------------------------------------------- *)

Section Decomp.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.
Variable stack_of : gz_fn -> Z.
Hypothesis Hsd : 96 <= stack_of FGz_decomp.
Hypothesis Hsda : 96 + stack_of FGz_avail <= stack_of FGz_decomp.
Hypothesis Hsde : 96 + stack_of FGz_error <= stack_of FGz_decomp.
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
Hypothesis AVAIL :
  gz_avail_stmtD psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    rd_eof.
Hypothesis ERR : gz_error_stmt psegs gops gzio_pc stack_of addr env frame.

Local Notation gzh := (gzf psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation own := (owned dblocks iblocks).
Local Notation rpos := (rd_pos psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).

Ltac laws :=
  let L := fresh "L" in
  pose proof LAWS as L;
  unfold env_laws, law_mem_inv, law_stk, law_stack_sep, law_perm, law_own_write, law_push, law_pop, law_frame_local,
         law_frame_refl, law_frame_trans, law_frame_mono, law_frame_above, law_client_sep, law_client_write in L;
  destruct L as (Lmi & Lstk & Lsep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).

Lemma pd_implM_gbind' : forall {A B} (x : @M St A) (f : A -> @M St B) s Q ms,
  implM psegs x s (fun a s' ms' => implM psegs (f a) s' Q ms') ms -> implM psegs (gbind gops x f) s Q ms.
Proof. intros A B x f s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'. Qed.

Lemma pd_implM_gret : forall {A} (a : A) s Q ms, evt psegs (Q a s) ms -> implM psegs (gret gops a) s Q ms.
Proof. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

(** The model on the empty file: gz_avail, then -1 (state->err), or the end of the input (gz_error(Z_BUF_ERROR)
    unless again). *)
Lemma pd_model : forall (g : G) user s (Q : G * list Z * Z -> St -> machine_state -> Prop) ms,
  s_ain (g_strm g) = 0 ->
  implM psegs (gz_avail gops gfuel g) s (fun z s1 ms1 =>
    (snd z = -1 -> g_err (fst z) <> 1 /\
                   evt psegs (Q (pd_fin (fst z) user (s_aout (g_strm g)), [], if g_err (fst z) =? 0 then 0 else -1) s1) ms1)
    /\ (snd z <> -1 -> s_ain (g_strm (fst z)) = 0 /\
          implM psegs (if g_again (fst z) =? 0 then gz_error gops (fst z) Z_BUF_ERROR (Some msg_unexpected_eof)
                       else gret gops (fst z)) s1
            (fun g' s2 ms2 => evt psegs (Q (pd_fin g' user (s_aout (g_strm g)), [], 0) s2) ms2) ms1)) ms ->
  implM psegs (gz_decomp gops gfuel g user) s Q ms.
Proof.
  intros g user s Q ms Eain H. unfold gz_decomp. cbv zeta.
  destruct gfuel as [|n].
  { cbn [gz_decomp_loop]. apply pd_implM_gbind'. rewrite gunr_munr. apply implM_unr. }
  cbn [gz_decomp_loop]. rewrite Eain. change (0 =? 0) with true. cbv beta iota.
  apply pd_implM_gbind'. apply pd_implM_gbind'.
  eapply implM_mono; [exact H|]. intros [ga ra] s1 ms1 [Hm1 H0]. cbn [fst snd] in Hm1, H0. cbv beta iota.
  destruct (Z.eq_dec ra (-1)) as [Er|Er].
  - subst ra. destruct (Hm1 eq_refl) as [Hne Hev]. change (-1 =? -1) with true. cbv beta iota.
    apply pd_implM_gret. apply evt_done. cbv beta iota.
    replace (g_err ga =? Z_STREAM_END) with false by (symmetry; apply Z.eqb_neq; unfold Z_STREAM_END; exact Hne).
    cbv beta iota. apply pd_implM_gret. unfold pd_fin in Hev. cbv zeta in Hev. exact Hev.
  - destruct (H0 Er) as [Ea Himp]. replace (ra =? -1) with false by (symmetry; apply Z.eqb_neq; exact Er).
    cbv beta iota. rewrite Ea. change (0 =? 0) with true. cbv beta iota.
    apply pd_implM_gbind'. eapply implM_mono; [exact Himp|]. intros g' s2 ms2 Hev. cbv beta.
    apply pd_implM_gret. apply evt_done. cbv beta iota.
    change (Z_OK =? Z_STREAM_END) with false. cbv beta iota. change (Z_OK =? Z_OK) with true. cbv beta iota.
    apply pd_implM_gret. unfold pd_fin in Hev. cbv zeta in Hev. exact Hev.
Qed.

Section Run.
Variables (g0 : G) (Bo : Z) (user : bool) (c : Cl) (sE : St) (mE : mem) (sp tp gp ra : word) (lo : Z).
Variables (s0r s1r s2r s3r s4r s5r s6r s7r s8r s9r s10 s11 : word).
Hypothesis HenvE : env c sE mE (own (Some g0)) sp tp lo.
Hypothesis HlenE : lo <= bv_unsigned sp - stack_of FGz_decomp.
Hypothesis HspE : bv_unsigned sp mod 16 = 0.
Hypothesis Hhv0 : x_have (g_x g0) = 0.
Hypothesis Hhad : 0 <= s_aout (g_strm g0) < 2 ^ 31.
Hypothesis HBo : 0 <= Bo < 2 ^ 63.

Local Notation usp := (bv_unsigned sp).
Local Notation A := (addr (g_self g0)).
Local Notation had := (s_aout (g_strm g0)).
Local Notation DR ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v t3 t4 t5 t6 :=
  (mkR ra' (wz (usp + -96)) gp tp t0 t1 t2 (wz A) s1v a0 a1 a2 a3 a4 a5 a6 a7 (wz (A + 136)) (wz had) (wz (-1))
       (wz (-3)) (wz (-4)) (wz 1) (wz 2) (wz (-2)) s10 s11 t3 t4 t5 t6).
Local Notation pfrm j s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra :=
  [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** gz_decomp's post. *)
Local Notation Qp :=
  (gz_post psegs env frame ra sp gp tp s0r s1r s2r s3r s4r s5r s6r s7r s8r s9r s10 s11 c sE mE lo [] []
     (fun r : G * list Z * Z => own (Some (fst (fst r))))
     (fun r s' m' a0' => rpos g0 A (fst (fst r), snd r) s' m' a0' /\ (snd r = 0 -> g_eof (fst (fst r)) = 1)
                         /\ snd (fst r) = [])).

(** Inside gz_decomp's frame, with the handle [g] at [A]: next_out / avail_out as the caller set them. *)
Definition pd_finv (g : G) (s : St) (m : mem) : Prop :=
  env c s m (own (Some g)) (wz (usp + -96)) tp lo /\ frame c sE s mE m sp []
  /\ (exists j, rw_cells psegs m (usp + -96) (pfrm j s9r s8r s7r s6r s5r s4r s3r s2r s1r s0r ra))
  /\ stk psegs m lo (usp + -96)
  /\ gzh s m A (Some g) /\ g_mode g = GZ_READ /\ gz_er (Some g) /\ rd_ok rd_eof (Some g) s
  /\ same_pos g0 g /\ mem_inv psegs m /\ g_how g = GZIP /\ s_aout (g_strm g) = had
  /\ rw_cells psegs m (A + GZ_OFF_STRM + 24) [C8 (wz Bo); C4 (wz had)].

Lemma pd_env0 : 0x60000 <= lo /\ usp < 2 ^ 63 /\ A + GZ_STATE_SIZE <= lo.
Proof.
  destruct (law_img _ _ _ _ _ _ _ HenvE) as [H1 H2]. split; [exact H1|]. split; [exact H2|].
  pose proof (law_below _ _ _ _ _ _ _ HenvE) as Hb.
  change (fp_of addr (own (Some g0))) with (gz_fp addr dblocks iblocks g0) in Hb.
  rewrite Forall_forall in Hb. exact (Hb _ (in_gzfp_self addr dblocks iblocks g0)).
Qed.

Lemma pd_spi : bv_unsigned (wz (usp + -96)) = usp + -96.
Proof. pose proof pd_env0 as (H1 & H2 & H3). rewrite unsigned_lit; lia. Qed.

Lemma pd_sp96_mod : bv_unsigned (wz (usp + -96)) mod 16 = 0.
Proof. rewrite pd_spi. pose proof HspE. Z.div_mod_to_equations. lia. Qed.

(** The tail from [PC_GDC_TAIL] with the handle [g] and s1 = [r] (0, or the error gz_avail left): x.have = 0,
    x.next = next_out, and the return with 0 or -1. *)
Lemma pd_tail : forall (g : G) (r : Z) s m (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  pd_finv g s m -> - 2 ^ 31 <= r < 2 ^ 31 -> r <> 1 ->
  (r <> 0 -> g_err g <> Z_OK /\ g_err g <> Z_BUF_ERROR) -> (r = 0 -> g_eof g = 1) -> frm0 fc ->
  evt psegs (Qp (pd_fin g user had, [], if r =? 0 then 0 else -1) s)
    (MS (DR ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz r) t3 t4 t5 t6) F (wz PC_GDC_TAIL) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_PDecomp ()) [] "#KWep%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp'2p'3p'4p'5p,4LAWSg0000g001MS10p,2Stp,3ptrp,2Clp,4addrp,3envp,5framep,6clientO8g002dS11!sS&2Stg003?S12g003bS13g004@S14Q!s%1g004eS15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g005JS1=Q12Q13Q17!s\%>O1S1?pB1000S1@g005lS1Ag006LS1B!u=%g006lS1CO2S1DO1S1EQ1<!s%$C!uL%f6f5f4f3f2f1f0O7S1Fg007JS1GQ10f5O2S1H!t3%i202lopB1120i212tp!s2$1i222s!s2%2i231O!s1$3i241m!s1$4i251s!s1$5i261c!s1$6S1IQ!vZ/Q1@Q!tn-Q!tX$8aS1J!tX$f1g00:6S1KQ1;f3O2S1LO4!ti%!tc%!t]%!tW%!tR%!tM%!tH%!tC'M!tCE:`S1NQ1B!s7$!vZ$OQ1Og00;AS1Pg00;[S1Qg00<7S1R!sL%f0O3S1Sf2O2Q1QQ!tt%4O2S1Tg00<TS1U!sO/VO2O2i272ivpB0127g00=1S1W!z='!z8$f4O3S1XO3!u]UY!u]8!u`,g00>GQ1Df4f3O3!x{&8f7!y#$!x}$O7!s<&9!s>$!y=&O7S1Z!t]+!tc8i282O'!s2$8!to=[!to5!wQ0!tK&!t_-f0O7g00?2S1\g00@IS1]!w^%@iS1^!v}&1Q1LO4Q1XO3f6f5O3g00AIS1_Q10f7f6O3Q!{B%7O2!tQ$!t5$;f:!ut+4O7!~K'!s>$:!ux$6g00B`S1`Q1OO1S1aO7O2!v#2!v3>!v#%i292m!v9%9!v37b!v3A!v6-!t{%4f3!v6%Q11Q1Q!us%!z?%LQ1TO2S1cO2Q1\Q!vI$Q!vD+2!z`&5O2O4Q!z536O3O3f8f7O3Q!vW%9f8!vW+9O2S1d!tV&=f<!v?$!vY$O7!v/>!v52i2:3sp!v&%:!vB/!v<=e!}q>!v9%!s=+!tl&:!z{/!{7+;!yf&!s>$O7!}f,!y%$!s0$8O2S1fO2Q!#4+$;Q1f!s@&9O2O4!so&>!uu$!yR&!us=i2;2O!um%;i2<2m!s2%<i2=2s!s2%=!v9/!v2:!v+2g!yB8<Q1A!z`&h!xZ$!xi40!u?&2O2S1iO4Q1aO3!~e%!x[&5f4!|E$C@S1j!#3>&j!w,'j!sn%!|J19f2f7!zI'Qf0!yo$2pB0120!s-&1!s-&3O2!|m+9f8!},0!vY6>3lo!y<%>i2?1X!s1$?!v;-!yA8k!v;5<Q1h!tG+4f3!xs$!#3]%!s{4!su2l!su0!s',!w<'!t,3!}T2!uf-!s>'!#6_%!s>&:!s@/!u~4!ti+i2@2m!x{%@i2A2m!t{%Ai2B2m!yM%Bi2C2s!sJ%Ci2D2s!sJ%Di2E2s!sJ%E!uM'm!uM5!uE-<Q1hQ1Ag00CZS1nO1!uU25f4!u=%Q1c!#9H$DoS1of3f0O2Q1of5f1!#5y&i2F1x!tE$F!#6Z/!}U%6!}S$!xk6G2X!xj%G!u}-!|$/!xk&i2H2s!sP%H!s+$!x$+p!uY@hQ1<!t^+7!#AC-!~u&L!|;&1O2!uJ%3Q1iO2g00FHS1qQ1?!u3$1f7f3O1!#=?,!x-1F!u5-!zt5!u%2r!#@0@C!#8S2!#=0'!#Eq'!vu$5!u=$5Q1N!~]$OQ1PQ1Qg00FbS1s!~O$2Q1V!#8}%Sf4!}h+7!#8_37O3!uR1i2I1n!u#$Ii2J1!yh%J!s+$!#4s-!#4m=t!#>;>!s%'Z!uI,:f9!uI,!#5'33Q1s!u{$2!#5#&!#:P%_Q10f:f9!#:\':!#>5->f=!zE,!}F->f=!#8%%9!t836Q1sf6!#<#&aO3!#>FA!xq'I!vAF!#4y7uO2S1vO2S1wO2S1xO2S1yO2S1zO2S1{O2S1|O2S1}O2S1~O2S20O2S21O2S22g00G?!#LA'DSp,2ISO3S23!#;v/<!s%Pg00HWQ13g00ICS2!#LC$!#L;$25O1Q1<O2S26!#Kw&9!s@%7g00IhfEfCfBO3S28!#@B$g00KNS29g00KkS2:g00LHS2;!s{/<Q2;Q24!s%,!s?%O1S2=O1S2>O1S2?O2S2@O1S2AfE!}Y$LfS2BfEQ2@O2!s7$MBS2CQ1qQ1CfFQ2;!sn%3O1Q!s=+Gg00M[S2D!s=$1!s@,g00N9S2E!vk3fIO4S2Fg00OPS2G!st0Q!s>$PfS2HO3O!#5c'!t9&HQ2DO3S2I!t/+RCS2J!t/4JO4!tz,!sh%g00SZS2Kf5O1g00TmS2LQ10g00VAS2MQ!#R&6!#Q{-Q1BQ1BQ23Q1AQ1CO!yC$N!#L[$2Op,2rap,2spp,2gpp,2tpp,3s0rp,3s1!s+$2!s+$3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9!s\%0!s+$1p,1cp,2sEp,2mEp,2loQ1aQ1aQ2Og00W_S2P!ux3p,7dblocksp,7i!s0%g00Y;S2Q!u:$U!u@-!s4$N!#N#%O3O2O6i2K1rpB012KS2RQ!uW$!{_,1g00Y]S2S!vT4!tM+!#U]&zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&!u&5p,6rd_eofp,2g0!s}&g00[?S2T!tD52g0O4O1S2UQ1^!uX$C!ua;3O3S2VO3Q1R!s8/WO4!#@p%E!|{$!zR%W!z6$!s4'!z-4!t2;4!vm$!zI4!sn$!sR'R!s`/!t_%`!yv%3!#RO$L3a0'!wQ$L!s+$9!s+$H!wc'X!u`$N!u`$^!sr-g00\WS2Y!|&4Kp,4userg00^1S2Z!sA,g00_IS2[!vv;3S2\O6!tn+4g00`aS2]!}@%aAS2^fJQ2DO2Q2Dg00a^S2_!up$n010!s#$20000O4fIOQg00b<S2`g00cQS2afGg00dfS2bQ1;Q1s!#?,$!|b$O2S2cQ2_!#[Z1!#5,+S2dO1S2eO1S2fO1S2gO1S2hO1S2iO2S2jO2S2k!}Q,fFfEfDQ!t9%2UO2S2l!s4%fJO2fCfBfAf@f?!#Ku$Q!ta+2UQ!#6e%!tN+7O1S2m!#6Z$O1S2nO2S2oO2S2p!t-'\O2S2q!s4'!v0%O2S2r!s9,!#7G+2S2s!sQ-6!s9%t!s9';!sd+u!s9'<O2S2v!sZ-!sr/w!#3P-!#=O&OOf7!sV%g00eLO2S2xf6g00fmS2yQ1<O1S2zfHg00gOS2{Q10O1O7!#C29!#EY3M2f!#]G$Mi2N1!#CO$Ni2O2t6!s2$Oi2P2t!#=D$Pi2Q2t!#=V$Qi2R2t!#=n$Ri2S2a!#K+$Si2T2a!sb%Ti2U2a!sb%Ui2V2a!sb%Vi2W2a!sb%Wi2X2a!#>d$Xi2Y2a!#>v$Yi2Z2a!#?0$Zi2[2t!sJ%[i2\2t!sJ%\i2]2t!sJ%]i2^3ra!#GK$^!s+$!#?O-Ki2_1g!s1$_S2|f0Q1IQ22Q11Q1MQ21Q!s:%!s1$11Q1YQ20!s:&!s1$11Q1[Q1~!s:&!s1$11Q1bQ1}!s:&!s1$11Q1eQ1|!s:&!s1$11Q1gQ1{!s:&!s1$11Q1kQ1z!s:&!s1$11Q1lQ1y!s:&!s1$11Q1mQ1x!s:&!s1$11Q1pQ1w!s:&!s1$11Q1rQ1v!s:&!s1$11Q1tQ1u!s:&!s1%!#AO^Q26Q27Q28!#E8'p,1cfDfCQ!#:tHQ2QQ23fFO2S2}O6Q!~E$tpp,2loO7!s|$!#hT&!#<5%fDp,2mEfCp,2spQ1a!#[R%jQ1AQ1>O1S2~Q2~g00hnS30Q10fDQ2jQ1]g00jGS31g00k_g00m7S32Q!s%7g00mVS33!~r$34!s,%5!#3+'36!#OW$]Q!ss$n5S37!#>7$O1!s<%Q!s7%8!s737!s736!s735!s734!s733!s732!s731!s730!s712raO1Q1`Q31O1O3!s$9S38O4i2`1jpB012`O!|%%JQ10!wB$loQ2jO4!#?5$oMS39!#?5~!s0$!yn%UQ2}OB!#=u'g010gS3:!#;p3FO4g012?S3;O3!tu$13XS3<!#>=32}!u=&159S3=!u::!#@X%Q2}fD!z1$g016ZS3>!#<^7fFO5!tq$G!vN$!v[&!t~&8>S3?!t~:9US3@!t~$!#@>&!#=y,Q!#=t4fFO4O3Q2\O3Q!{T%CQ1s!#;4$g01:kS3AO2S3BQ2;Q2fO1O2S3C!x{+!#9>$p,2BoO2!y;'g01<GQ2q!y;1S3DO4O2!s$7!t|$QQ2AfFO2Q2BfF!#KI%!#K,,!#KD22IO!#K5/Q!#K05JO4S3EQ!#K'23EQ!#J~7I!#Cn@fK!#CS52Kf6O1Q2LQ10Q!#JgF!#JL~!#JL?RQ!#D\;Q!#DW5L!#DW%Q!#C|0Q2]!v<$^fK!#Cr&Q!#Cm:JOQQ2`Q2afHQ!#B^/GfFfEQ!#BS'KO2fD!#BU0Q2pQ2qQ2rQ2sQ2tQ2uQ2vQ!#@^1!#gp$9OOf8Q2xf7Q2zfIQ!#@?Kf0!#9i,!t_$!#9iNHO2!#9fHG!#9f$F!#9f32~Q2~!}'&GQ2jQ38O4!#6'4F!#6'/Q!#5~~!#5~&GfFQ2U!u_&IO2S3F!#60,Q!#6'5IO4Q!#5~%Q!#5y53F!u3&!#5tB3FfG!v?%!#5o:I!#5o-F!#5o,Q!#5j5!te$!#5eOI!#5e2FQ3CQ!#4i?!xa5H!xa%G!xa@H!xa=G!xa~!xa:HfG!xa,JO2S3G!xaBJ!xaBG!xaKGfH!xaAJ!xa/GO2S3H!xd@J!xdTJ!xd3G!xd?Q!#:M'J!#:M$J!#:M3K!#^k8LQ!#^f4!#:W6NO4S3I!#:W4I!#:W8M!#:WAO!#:W8:!#:W~!#:W~!#:W?P!#:WBO!#:WCN!#:W'L!#:W0KfJfI!#:W+OO2fH!#:l$!#:_&!#:WG!#;'%OOf<Q2xf;Q2zfM!#:WP!#3y2J!#3y$I!#3y?K!#3y<J!#3y~!#3y8KfJ!#3y+MO2S3J!#3yAM!#3yAJ!#3yJJfK!#3y@M!#3y-J!#9\AM!#3vSM!#3v2J!#3vC!x81L!x8=K!x8~!x8:LfK!x8,NO2S3K!x8BN!x8BK!x8KKfL!x8AN!x8/K!x8BN!x8TN!x83K!x8=Q!#9-'N!#9-$N!#9-3O!#9-8P!#9-IRO4S3L!#9-4L!#9-8Q!#9-AS!#9-8>!#9-~!#9-~!#9-?T!#9-BS!#9-CR!#9-'P!#9-0OfNfM!#9-+SO2fL!#9C$!#96&!#9-G!#9Z%OOf@Q2xf?Q2zfQ!#9-N!#3M2N!#3M4!sG1O!sG1!#3l+O!#3l~!#3l8PfO!#3l+RO2S3M!#3lAR!#3lAM!#3lJMfP!#3l@R!#3l-O!#3lAR!#3lSR!#3l2O!#3lFR!#3l$R!#3l3S!#3l8T!#3lIVO4S3N!#3l4N!#3l8U!#3lAW!#3l8B!#3l~!#3l~!#3l?X!#3lBW!#3lCV!#3l'T!#3l0SfRfQ!#3l+WO2fP!#4%$!#3t&!#3lG!#4@%OOfDQ2xfCQ2zfUQ!#rfQf0!#3K+Q!#3K&!#3E+R!#3E~!#3E8SfR!#3E+UO2S3O!#3EAU!#3EAO!#3EJOfS!#3E@U!#3E-R!#3EAU!#3ESU!#3E2R!#3EA!wj$S!wj~!wj:TfS!wj,VO2S3P!wjBV!wjBP!wjKPfT!wjAV!wj/S!wjBV!wjTV!wj3S!wj;Q!#8/'V!#8/$V!#8/3W!#8/8X!#8/IZO4S3Q!#8/4Q!#8/8Y!#8/A[!#8/8F!#8/~!#8/~!#8/?\!#8/B[!#8/CZ!#8/'X!#8/0WfVfU!#8/+[O2fT!#8D$!#87&!#8/G!#8[%OOfHQ2xfGQ2zfY!#DuPJQ10fU!#3#~!#3#8WfV!#3#+YO2S3R!#3#AY!#3#AR!#3#JRfW!#3#@Y!#3#-V!#3#AY!#3#SY!#3#2V!#3#>!wS~!wS+XfW!wS,ZO2S3S!wSBZ!wSBS!wSKSfX!wSAZ!wS/W!wSBZ!wSTZ!wS3W!wS9Q!#7R'Z!#7R$Z!#7R3[!#7R8\!#7RI^O4S3T!#7R4T!#7R8]!#7RA_!#7R8J!#7R~!#7R~!#7R?`!#7RB_!#7RC^!#7R'\!#7R0[fZfY!#7R+_O2fX!#7g$!#7Z&!#7RG!#7~%OOfLQ2xfKQ2zf]!#7RO!~h~!~h+!ua$!~h'\O2!~eB]!~eA!sm%]O2S3U!~oKUf[!~oA]!~o/Z!~oB]!~oT]!~o3Z!~o>!v6;^!v6G^O2S3V!v6KVf\!v6A^!v6/[!v6B^!v6T^!v63[!v67!#5}+^!#5}$^!#5}3_!#5}8`!#5}IbO4S3W!#5}4W!#5}8a!#5}Ac!#5}8N!#5}~!#5}~!#5}?d!#5}Bc!#5}Cb!#5}'`!#5}0_f^f]!#5}+cO2f\!#6:$!#6,&!#5}G!#6Q%OOfPQ2xfOQ2zfa!#FQP!}K;`!}KGaO2S3X!}KKXf_!}KAa!}K/^!}KBa!}KTa!}K3^!}K;!ug<bO2S3Y!ugKYf`!ugAb!ug/_!ugBb!ugTb!ug3_!ug5!#42+b!#42$b!#423c!#428d!#42IfO4S3Z!#424Z!#428e!#42Ag!#428R!#42~!#42~!#42?h!#42Bg!#42Cf!#42'd!#420cfbfa!#42+gO2f`!#4G$!#4:&!#42G!#4^%OOfTQ2xfSQ2zfe!#C1P!||;d!$oc$!|yF!sV%eO2fc!}$Ae!}$/b!}$Be!}$Te!}$3b!}$9!uGJfO2fd!uGAf!uG/c!uGBf!uGTf!uG3c!uG3!#3G+f!#3G$f!#3G3g!#3G8h!#3GIjO4S3[!#3G4[!#3G8i!#3GAk!#3G8V!#3G~!#3G~!#3G?l!#3GBk!#3GCj!#3G'h!#3G0gfffe!#3G+kO2fd!#3\$!#3O&!#3GG!#3s%OOfXQ2xfWQ2zfi!#3GP!|\IhO2ff!|\Ai!|\/f!|\Bi!|\Ti!|\3f!|\7!tk;j!tk/g!tkBj!tkTj!tk3g!tk1!~G,j!~G%j!~G4k!~G9l!~GJnO4S3\!~G5\!~G9m!~GBo!~G9Z!~G~!~G~!~GBp!~GCo!~GDn!~G+l!~G1kfjfi!~G,oO2fh!~\%!~O'!~GH!~s&OOf\Q2xf[Q2zfm!~GQ!|$:l!|$/j!|$Bm!|$Tm!|$3j!|$6!tJ$k!tJBn!tJTn!tJ3k!tJ/!}J,n!}J%n!}J4o!}J9p!}JJrO4S3]!}J5]!}J9q!}JBs!}J9^!}J~!}J~!}JBt!}JCs!}JDr!}J+p!}J1ofnfm!}J,sO2fl!}_%!}R'!}JH!}v&OOf`Q2xf_Q2zfq!#V@P!{_$m!{_Bq!{_Tq!{_3n!{_4!t;;r!t;Tr!t;3o!t;,!|r,r!|r%r!|r4s!|r9t!|rJvO4S3^!|r5^!|r9u!|rBw!|r9b!|r~!|r~!|rBx!|rCw!|rDv!|r+t!|r1sfrfq!|r,wO2f!}/&!|z'!|rH!}F&OOfdQ2xfcQ2zfu!#`4V!{P5t!{PTu!{P3r!{P2!slHv!sl3s!sl'!|<,v!|<%v!|<4w!|<9x!|<JzO4S3_!|<5_!|<9y!|<B{!|<9f!|<~!|<~!|<B|!|<C{!|<Dz!|<+x!|<1wfvfu!|<,{O2ft!|Q%!|D'!|<H!|h&OOfhQ2xfgQ2zfy!|<V!{%Cx!{%3v!{%5y!{%%y!{%4z!{%9{!{%J}O4S3`!{%5`!{%9|!{%B~!{%9iO1g01=_!uF';!%=a2!s%82h!%0@&!s$5S3a!z<$O2S3b!u[$BQ2cQ2:Q!%Lj+>O1S3cO1S3dO2S3eO2S3fQ1Q!%%S'?ES3gO2S3h!sr+iO2S3!#I-%3bQ3j!}1~!}1~!}1?p+01B!}4Bp+01A!}7Cp+01@!}:+}!}:1|f{fz!}:+!sv$O2fyfx!}T%!}G%!}=H!}k&OOfmQ2xflQ2zf~!}=/f0!wq&11Q3fQ3i!wz~!wz~!wzCF!wzFE!wzGD!wz'!xx$!w}0!wn$!xF$f~!x'0EO2f}!xC%!x3'!x'H!xW&OOfqQ2xfpQ2zp+01C!x-3fQ3ig01@d!#3b%1KQ1;Q2kO2S3kQ2jO3f\!$/p~!$/p&p+01Hp+01!$|<+p+01J!$/y%g01BIS3l!tV$!tQ~H!tL0KO2O@!y7$qQ1=Q23O1S3m!sF,LO2!#b7%0O2S3nO3!ty%CaS3o!#7J31!#9N$2B!y=$UO2S3pQ2BQ3hQ!#5z$qO2S3rO2S3s!#:n'12_!|d~!|d~!|dCL!|dFK!|dGJ!|d/H!|d4Gp!}y$!}Z%!|g-KO2p+01D!{|$p+01Bp!}:-f}f|!|vH!}N&OOfwQ2xfv!|v&!%5d/f]Q!zx~!zx&J!zx0M!zx$!#IC+U!t:&Q!%Z]5+01NO4O1O3g01E=S3t!tz~!tz$KQ2U!tE%!|l'!|d/PO2Q!|Z$!{m~!{m~!{mQP!{mFO!{mGN!{m/L!{m4K!y:$!zY&!{m-O!{m%!#6y$p!|9+p!|%6!{vGp!|M,OOf{Q2xfz!{y&!%'-5!#Hx+!z^BP!z^%Q!zY~!zY&N!zY&Q!zY8SO2S3u!z\7f0!sF$g01FTS3vQ3mQ3u!#r,'o!uK7SO4Q3r!sH?T!sH$!{_~!{_~!{_CU!{_FT!{_GS!{_/Q!{_4Pp+01O!xI&!{_-T!{_%Mp+01Lp!|01p!{x1!{_K!|D3O!tE$AQ2xp+01@!{n&R!#Ba2!xi8V!xi%11Q3pQ3q!xr~!xr~!xrCY!xrFX!xrGW!xr/U!xr4Tp+01S!wC&!xr-X!xr%Qp!y>1p!y-6!xrK!yR3!xr%E!xr&D!xr&V!xr3pQ3qffp+01\Q!#3D$!#3z'\O2O2fj!#`p%P!#V#&?!vo7\O4S3wg01FnS3x!#aK-3w!#a\0g01HDS3y!sl<zQ2DO3S3{!#WC'g01I^S3|!sY<}!sY&~O1S40!#uo,!u'+z!x3'O3Q1PQ3{!s?-!#YD'!#lJ-g01K6S41!t<,!#Zg5!tO&O3!#Xs%!t@-!#Xy4!t|'42!#YI-42!tO/!#Z[-g01LMS43g01MeS44!tK;1!#[?'!#M^$sg01O:S45Q!sZ9]O4S46O1Q43Q46O1S47O2g01PRS48Q2<Q!w/9!s]$9O2!#[+'!ud%3~!vh'}g01PoS4:!uo<;!uY'!#KS'4;O2Q2BQ4;!#Zg+14Q2=O1O1S4<O2S4=!#yc-Dg01RGS4>!v+;!xf1!#^>4!t[+?Q2G!x{%!wO&?g01S]S4@!s<4U:S4A!wx,?Q2HO3S4B!z#,!u|$g01VX!t8,O2S4Cg01X0S4D!y]D!v}$EO3g01YE!sk1F!w9/40Q1j!s\%!st$1qQ4CQ!t/F^O4O3S4Gg01Z]!sA,f0O3S4HO3i2a1ipB012a!#a9+1g01\5S4I!ve:!w3$!#6t$C!wi+f0O2S4JQ2Bf0!#a0,:!#`X%2S4KO!&5\$6S4Lg01]RS4M!t0%g01^jS4N!xM<!|u1g01`AS4O!xT<P!~V/!x,%!%<H%!w~$4!$^4,!}h9!w^$Q!}Z,S4R!{W'?!sV<SQ3@O3S4T!#d{0g01aYS4U!vk;!tf%!s$?!{C04SQ!#6i&4T!u>,!#6Y8!tf$V!#5~$4W!#fv+49!s:&XO1S4Y!t57V!#6:04W!s?-!#6:7Q!#65/4E!#5v64!%?p%4R!#5L0Q47!#4~2Q!#4y;^O4S4Z!#4y%ZO1O2Q!#4q>^!yW%!#4n/4X!v#,!#4i8!vX$[!#4i4[!#4i%[Q!#4Q1Q!#4L8]!#4LI!t>$\!#4L2\Q!#4G1\Q!#4B-!$9]$S4]!x/,!uP%4CQ4GQ!#3J1Y!#3JY_O4O3Q4HO3!#3/3Q!#3&8]!#3&-4LQ!~F'Q!~A9]!~A5Q!~<9!vD$^!~<5^!~</]Q!~<B^!#n|-!sP&!~69!$dv&!~01Q!~'9]!~'F!#H#~!#H#~!#H#@^!#H#E]!#H#F\!#H#-Z!#H#3Yp+01Xp+01W!#H#/]!#H#$Vp+01Up!#HP0p!#H@0!#H#J!#Hd2!#H#$J!#H#%I!#H#%[!#H#1!#GVA_O4S4_Q!#GQ04_!$&/1!#7q8_!yt&!#wc,|!sN?O1O!#7|4!t%9`O4S4`!#8>0!tj&`!#F4/`!#8IG!#3L8`!#GXN!t`$!$lJ/4a!#GX:Q43!#8w9`!#GN6!#9N<aO4S4b!#9N%bO1S4c!#9QA!sX$d!#9T3!we?!uP$!$ah$S4f!u8'e!#9|9!sT$g!#9|4g!#9|%g!#9|I`!#9|I!t>$h!#9|2h!#9|2h!#9|/h!#9|%i!z/,!uP%!#9UH!vc$jO3!#:M12CQ4fO1!#:RYb!#Fv$k!#:UO`!#:UP`!#:UK!vu$l!#:U4l!#:U-iQ!#:UA!vG$m!#Ek-n!z%'?!sV:!#:[L`!#:[F!#3QD!tr$o!#3Q7o!~,0o!#DtHj!#Dt7!$SN%4n!~h3c!~LMbO4S4p!~L&p!#DtCb!#Dt5!tC&!$mm$S4q!s7,!~+9!v;$r!~+5!$C+$Q4r!~+Ja!~+J!t>$s!~+3s!~+3s!~+0s!~+&t!xb,!uP%4CQ4k!}[6q!}[\c!#E/Sa!}XQa!}XL!vI$u!}X5u!}X/t!}XCb!#E/Kb!}ROa!}RD!#E,~!#E,~!#E,@b!#E,EaQ!#E,E`!#E,-^!#E,3]p+01\p!#CV$!#E,,a!#E,$Zp!#EQ0p!#EA5!#E,J!#Ee2O!#mA&xp!#tb$zp+01_!#E,;y!|V:S4v!#6s7v!#6s/v!#CF]d!#CFNdO4S4w!tJ0w!#CFTd!#CFPeO4S4x!#7x%xO1S4y!#7{A!sX$z!#CFO!uP$!$Al$S4|!u8'{!#8@9!sT$}!#8@4}!#8@%}!#8@Id!#8@I!t>$~!#8@2~!#8@2~!#8@/~!#8@$5!#ja,!uP%!#7lHeO4S51!#CF7|!#8i[fO4O3S52!#8lOd!#8lPd!#8lKdO4S53!#8l353!#8l,50!#8lB!vG$!#8o,S55!z%'?!sV:!#8rLd!#8rD!~L9!x%$!~545!#P{%55!}c3y!}GMfO4S5!#n2%56!#BACf!#BA<!#r|%57!s7,!}#9!w&$8!}#458!}#%58!}#Je!}#J!t>$9!}#259!}#259!}#/59!}#&:!w_,!uP%4CQ52!|V557!|V\gO4S5;!#BDQe!|VQe!|VL!vL$<!|V5<!|V/:!|VCf!#BDKf!|POe!|PB!#BB~!#BB~!#BB@f!#BBEe!#BBFd!#BB-b!#BB3!s=$`p!#@k$!#BB,e!#BB$!#aY$p!#Bf'p!#BV5!#BBJ!#Bz2!#BB$R!#BB%Q!#BB%c!#BB2!#5q5;!#A$LhO4S5=!#A$-5=!#A$Th!#A$PiO4S5>!#6_%>O1S5?!#6bA!sX$@!#A$O!uP$A!#7#%B!uS'A!#7#9!sT$C!#7#4C!#7#%C!#7#Ih!#7#I!t>$D!#7#2D!#7#2D!#7#/D!#7#%E!#7#,!uP$!#6SH!%/;$!#7M4B!#7M[j!#@}$F!#7MOh!#7MPh!#7MK!vr$G!#7M4G!#7M-E!#7MB!z%$H!#@}-!'&n%!#7S9i!#7SNh!#7SB!#@[/!'+?$Q5I!}>25?!|zMjO4S5J!|z&J!#@[Cj!#@[;5@!|Z&K!s7,!|Z9!v`$L!|Z5L!|Z&L!|ZJi!|ZJ!t>$M!|Z3M!|Z3M!|Z0M!|Z&N!|Z-K!{`&5F!|46K!|4\k!#[vSi!|1Qi!|1L!vI$O!|15O!|1/N!|1Cj!#@XKj!|'Oi!|'@!#@V~!#@V~!#@V@j!#@VEi!#@VFh!#@V-f!#@V3ep+01dp!#?#$!#@V,i!#@V$bp!#@z0p!#@j5!#@VJ!#A62!#@V$V!#@V%U!#@V%g!#[r:!z19kO4S5P!#@6/P!#@6Tl!#@6PmO4S5Q!#6:%QO1S5R!#6=A!sX$S!#@6OlO4S5!&@%$S5U!uS'T!#6Z9!sT$V!#6Z4!&09$Q5V!#6ZIl!#6ZI!t>$W!#6Z2W!#6Z2W!#6Z/!%i'$S5X!#6Z,U!#6-Lm!#@69U!#7$[n!#@6$Y!#7'Ol!#7'Pl!#7'K!vr$Z!#7'4Z!#7'-X!#7'Bm!#7'Km!#7'Nl!#7'@!#?m/R!|YMnO4S5[!|Y&[!#?mCn!#?m<S!|9&\!s7,!|99!}B$]!|95]!|9&]!|9Jm!|9J!t>$^!|93^!|93^!|90!%90$S5_!|9-\!{?&5Y!{k6\!{k\o!#?mSm!{hQm!{hL!vI$`!{h5`!{h/_!{hCn!{hLn!{hOm!{h>!#?k~!#?k~!#?k@n!#?kEm!#?kFl!#?k-j!#?k3ip+01hp!#><$!#?k,m!#?k$fp!#@70p!#@#5!#?kJ!#@K2!#?k$Z!#?k%Y!#?k%k!#?k1!#?$Do!#?$O20O4S5a!#5M%a!#5MB!sU%b!#5P:b!#5P%c!s7,!#5P7!sm%d!#5P4d!#5P%d!#5PH20!#5PH!t>%e!#5P2e!#5P2e!#5P/e!#5P%f!#5P,c!#4|K21!#>c9c!#5vZ22!#>c$g!#5yN20!#5yO!vp%!#5yF!vr%h!#5y4h!#5y-f!#5yA21!#5yJ!sP$!#5yJ!ul$!#5y;1!#FqB21O4S5!%ll$S5j!uP'i!{4:!sT$k!{45k!{4&k!{4J1!{4J!t>$l!{43l!{43l!{40l!{4&m!{4-j!z:&5g!zf6j!zf\3!#=^R21!zcQ1!zcL!vI$n!zc5n!zc/m!zcC2!zcL2!zcO1!zc<!#=\~!#=\~!#=\?22!#=\D21!#=\E20!#=\-n!#=\3mp+01l!#<,%!#=\+21!#=\$jp!#>$0p!#=p5!#=\J!#><2!#=\$^!#=\%]!#=\%o!$3=;|!|N:S5!$Bt/5o!#4%9!|y$!#3~1!sP94O4S5p!#4@%p!#4@I4!#4@I!t'$q!#4@2q!#4@2q!#4@/q!#4@%r!#7=,!v4>4!|<&S5s!#49L5!#<s9s!#53[6!#<s$t!#56O4!#56P4!#56K!w?$!$AU45!$AU-5r!#56B5!#56K5!#56N4!#56<!znE5O4S5!%[?$Q5v!znJ5!znJ!t'$w!zn3w!zn3w!zn0w!zn&x!znI5!zn+y!yt&5t!zH6y!zH\7!#<US5!zEQ5!zEL!vn$z!zE5z!zE/x!zEC6!zEL6!zEO5!zE:!#<S~!#<S~!#<S@6!#<SE5!#<SF4!#<S,22!#<S221p+020!#:|%!#<S,5!#<S$np!#<w0p!#<g5!#<SJ!#=32!#<S$b!#<S%a!#<S$23!#<S2!#3f@7O4S5{!#3f%{!#3fI8!#3fI8O4S5|!#3f2|!#3f2|!#3f/|!#3f%}!#3fH8!#3f'~!#3:L9!#;V9~!#44[:O4O3S60!#47O8!#47P8!#47K8O4S61!#47361!#47-}!#47B9!#47K9!#47N8!#47:!z4B9!z4J9O4S62!z4262!z4262!z4/62!z4%63!z4I9!z4'64!y:&60!yf564!yf\;!#:tS9!ycQ9!ycL!vn$5!yc55!yc-63!ycC:!ycL:!ycO9!yc8!#:r~!#:r~!#:r@:!#:rE9!#:rF8!#:r-6!#:r35p+02!sO$3!#:r/9O2p+02!s'$!#;>,!#;-6!#:rJ!#;R2!#:r$f!#:r%e!#:r%7!#:r2!#3+=;!#3+I<O4S66!#3+26!#3+26!#3+/6!#3+%7!#3+H<!#3+'8!~XM=!#::868!#3R[>!#::$9!#3UO<!#3UP<!#3UK!w?$:!#3U4:!#3U-7!#3UB=!#3UK=!#3UN<!#3U8!yeE=O4S6;!ye3;!ye3;!ye0;!ye&<!yeI=!ye+=!xk&69!y?6=!y?\?!#9kS=!y<Q=!y<L!vn$>!y<5>!y</<!y<C>!y<L>!y<O=!y<6!#9i~!#9i~!#9i@>!#9iE=!#9iF<!#9i-:!#9i39p+028p!#8:$!#9i,=!#9i$6p!#:50p!#9}5!#9iJ!#:I2!#9i$j!#9i%i!#9i%;!$:U;E!|H:S6!%N;26?!~]3?!~]0!%N1$!~ZI@!~Z+@!~-MA!#9A9@!#3$[B!#9A$A!#3'O@!#3'P@!#3'K@O4S6B!#3'4B!#3',!w|?!vs$HO!#F:CA!#3MKA!#3MN@!#3M6!xvBA!xv+C!w|&6A!xP6C!xP\C!#8RSA!xMQA!xMLAO4S6D!xM5D!xMJA!xMJB!xMLB!xMOA!xM4!#8r~!#8r~!#8r@!&6CE2!&6CF2@!#8r->!#8r3=p+02<p!#7C$!#8r,A!#8r$:p!#9>0p!#9-5!#8rI!#9R3!#8r$n!#8r%m!#8r%?!$ey7!}n9C!x{&!}?MD!#7c8!t3?D!z0'!~[[F!~[TD!~[QD!~[LDO4S6E!~[5E!~[JD!~[JE!~[LE!~[OD!~[5!x-EE!x-cG!x-TE!x-QE!x-LEO4S6F!x-5F!x-JE!x-JF!x-LF!x-OE!x-2!#7a~!#7a~!#7a@!&B&E2!&B&F2!&B&-2!&B&32Ap+02@p!#62$!#7a,E!#7a$>p!#8,0p!#7u5!#7aJ!#8A2OOp!#qo$xp!$/~$zp+02C!$D?:!}O9G!}OcI!}OTH!}OQH!}OLHO4S6!$pL46G!}OJH!}OJI!}OLI!}OOH!}O3!v`<I!v`QI!v`LIO4S6H!v`5H!v`JI!v`JJ!v`LJ!v`OI!v`0!#5/~!#5/~!#5/@J!#5/EI!#5/FH!#5/-F!#5/3Ep+02Dp!#3X$!#5/,I!#5/$Bp!#5S0p!#5C5!#5/J!#5g2!#5/$6!#5/%5!#5/%G!#5/1!|%9K!|%QL!|%LLO4S6I!|%5I!|%JL!|%JM!|%LM!|%OL!|%1!vANM!vALMO4S6J!vA5J!vAJM!vAJN!vALN!vAOM!vA-!#3B~!#3B~!#3B@N!#3BEM!#3BFL!#3B-J!#3B3Ip+02Hp!}k%!#3B,M!#3B$Fp!#3f0p!#3V5!#3BJ!#3z2!#3B$:!#3B%9!#3B%K!#R-2!{bJO!{bLPO4S6K!{b5K!{bJP!{bJQ!{bLQ!{bOP!{b/!udEQO4S6L!ud5L!udJQ!udJR!udLR!udOQ!ud+!~F~!~F~!~FCR!~FFQ!~FGP!~F/N!~F4Mp+02Lp!|o%!~F-Q!~F%Jp!~j1p!~Z6!~FK!~~3!~F%>!~F&=!~F&O!#oB:!{,9SO4S6M!{,5M!{,JT!{,JU!{,LUO4S6N!{0$S6O!{3HT!{3,!#qE+N!&$9'6O!tl,!%bc7!tl%D!&$-C!sN+O1S6P!#;k$!sWAV!sW-Qfe!uo@VO4S6R!u+$g01c2S6S!sS=WO4S6T!{t$qQ1Cf0!s^$i2b1zpB012bf0Q3@p+01RO6!tE'@!t'+NQ2!'a^$8O1S6UO2S6V!$0H%2cO2!s1&6U!s1'g01d?Q2c!s9$S6WO2S6X!w`%!s+%S6Yg01d_S6ZQ2<Q3dO2S6[!$E4%2<O2S6\!s|&3!$o$%2DQ3e!xN'S6]!s/'^!tW'!s\$_g01eGS6`g01ecS6a!t,%f1O3pB0000i2c2Ha!uk$cS6bQ6_Q6`!t9'eO2S6c!tw+!sI$dQ!tr%2?O2S6eQ!tg+2?!tg+2@O2S6f!ta'g!s/'h!t,&!tU%2?!tU,!tO'i!tO0!sn%j!tO1k!tO&4!uW$l!tO,4<!tO+4=!v8,m!s/'n!tL04<!tL5o!tL04=O2S6p!tL1qp,4Hhad!{z$!ts%\O2S6r!tH$\!u%&sO2S6t!|L$rQ6s!{NC!%rD'1f0!sX%p,3HBo!t3+!,%t%S6uQ2B!s3$!wc&vO2S6w!t7$uQ6v!t7Cf!t70uQ6vf;Q3vg01fGS6xg01fm!yS'O2Q6\eS6yO1S6zQ6mf>Q!s3%{Q6gfA!s3&|Q6]p-0Q1`g01gNS6}O1Q1AQ6}O1g01h:S6~Q1C!s3%XS70!s3'i6S7!s-$ZS72!s;'jES73g01jdS74Q74g01kDS75g01kdS76Q!sQ&Q73Q!sG$Q!sB$lHS77!&GW$m3S78Q1C!{g%79g01mVS7:Q!s<&DO2S7;O4g01n=S7<O7Q2yQ74!tM$n]!t/7f2O6O8g01oA!sE,5O2S7=g01ocf0f2Q3vQ2]g020US7>O2Q1q!s6%15f0f2O2Q7>O3dg021a!tV%f1O3O4S7?i2d4__ffpB212di2e8__varmap!s8$ei2f5__wit!s5$fi2g4__p1!zs$g!wA$!#90$!%_1$f1!zo-g!#`NDmO4S7@!y+'EO2i2h7__arith!t?$hi2i7__sat69!s7$ii2j!s7&7!s7$ji2k!s7&5!s7$ki2l2H!&Nq$li2m2H!t|%mf1f0O2n20!#>i&12!s/&i2n1a!sc$ni2o2H!}J%oi2p1!,KP$p!sb=!s]'q!tS&4!s7$q!tY'r!s=&6!s7$r!u%'s!s=&8!s7$s!uQ't!s=%7!s|%!w:%J!tP$Jf0O1!#;R+6RQ3@!#=Q-!#;c8!#:b&Q6QO!$$S/6T!sfHW!#<KI!sN'O1!#<FDX!~e/!#<C>!+?i4!ts9Z!tsJZ!ts/!szB[!szJ!sN'O!#sJC\!um6!tI8]!tIJ^!sw-i2u1S!y>$ui2v3_!{$&v!zu60!zu'012pi2w2_!{I%w!{I?!{i$0O1!sD-211000!s'$Q6P!,rd,!s/~!s/?!+g<$!s/?1!'?e$p+02eQ2Ug022@S7A!%32;2hO4S7BO1fAg023XS7CQ7BO1!+'K5!sT&!$L%9hO4!&w^&1!#G'%!#Lq&g024oS7D!s]:!yo$!xm9!t=$!tW;f@f?!yu:hO4f8f>f7f6g026GS7E!sM:g027`S7F!sl;5f=g029<S7G!to;2!t&>:TS7H!sE4!&zC%!sL$5g02;mS7!#dY7hf3O5f2O!#qF%!xI-3Bg02=ES7Jf<!&,8E!w-%f:f;f4f9!{l$!$`N$g02>]S7K!tr?f@f?fA!,~6'!,zY+A!sg%@7S7LQ10!sj;!&|M82e!t',<O!,bq$2ANS7M!sq8!&}gO!vA&!t/%:f9O?!t,%BhS7Ng02DES7O!t}RhO7S7PO!#el$!,sa$!$hl&1!%R7%1SQ3eO!,sW'S7QQ7PO!$;i/i2x2p!sF%xO2i2y2!#?N%yO2i2z4pad!s6%zO2i2{4pad!#4I${O2i2|2ao!s4$|O2i2}3rst!s5$}O2i2~4pa!s6&~O2i303eofpB0130O2i313how!s5$1O2i322t!sq$32O2i332ti!s4$3O2i342n!sB%4O2i352n!sB%5O2i364skip!s6$6O2i375star!tE$37O2i384out!sG%8O2i393in!s5%9O2i3:3nx!sT%:!#Zx~!#Zx~!#Zx@W!#ZxEVQ!#ZxEU!#Zx-S!#Zx3Rp+02Qp+02P!#Zx/V!#Zx$Op+02Np!#[I0p!#[90!#ZxJ!#[]2!#Zx$C!#Zx%B!#Zx%T!#Zx/tQ1!#;n~!#;nmgQ2UQ!#;i>jO4S7RO1fAQ7CQ7R!#;d;j!#;d;j!#;d<Q!#;_8j!#;_?j!#;_;j!#;_?j!#;_+Q!#;Z8jO4Q!#;U8j!#;U$Q!#;P8j!#;P;!sx$!#;K>jO5Q!#;F8j!#;F9gQ3BQ!#;AJj!#;A9Q!#;<?j!#;<?Q!#;7Vg!s~,!#;7$Q!#;2ig!#;2%j!#;2'Q7NQ!#;$SjO7S7S!#;$'7QQ7S!#:\0p!#:V%p!#:P%p!#:H%p!#:@%p!#::%p!#:3%p!#:'%p!#9|%p!#9u%p!#9o%p!#9i%p!#9c%p!#9]%p!#9U%p!#9L%p!#9D%p!#9=%Q!#3_~!#3_kh!#3_BkO4S7TO1fBQ7CQ7T!#3_;k!#3_;k!#3_Sk!#3_?k!#3_;k!#3_?k!#3_Ck!#3_;k!#3_?k!#3_;k!#3_Bk!#3_;k!#3_9h!#3_Nk!#3_Wk!~_$B!#3_nh!s~,!#3_ph!#3_%k!#3_`kO7S7U!#3_/U!#3_~!#3_Z!#Eg~!#Eg~!#Eg@[!#EgEZ!#EgFY!#Eg-W!#Eg3Vp+02Up!#D8$!#Eg,Z!#Eg$!tZ$!#F3,p!#E{5!#EgJ!#FG2!#Eg$G!#Eg%F!#Eg%X!#ya2!#8}~!#8}dj!#8}BmO4S7VO1fDQ7CQ7V!#8};m!#8};m!#8}Sm!#8}%7!&5_92m!#8f?m!#8fCm!#8f;m!#8f?m!#8f;m!#8fBm!#8f;m!#8f9j!#8fNm!#8fWmf@f?fD!#8fnj!s~,!#8fpj!#8f%m!#8f`mO7S7W!#8f/W!#8f~!#8fT!#37~!#37ck!#37BnO4S7XO1fEQ7CQ7X!#37;n!#37;n!#37Sn!#E6?n!#E6;nO4fA!#3N;n!#3NCn!#3N;n!#3N?n!#3N;n!#3NBn!#3N;n!#3N9k!#3NNn!#3NWnfAf?fE!#3Nnk!s~,!#3Npk!#3N%n!#3N`nO7S7Y!#3N/Y!#3N~!#3NR!#E-~!#E-~!#E-@_!#E-E^!#E-F]!#E--[!#E-3Zp+02Yp!#CW$!#E-,^!#E-$Wp!#ER0p!#EB5!#E-J!#Ef2!#E-$K!#E-%J!#E-%\!#E-~!#E->!#8lOm!#8lA30O4S7ZO1fGQ7CQ7Z!#8l:30!#8l:30!#8lR30!#8l>!t8%!tR;fC!#8l:!sD$!#8l?!t$$!#8l7!sb$!#8l;!s^$2!sx=!#8l=30!#8l:30!#8l9m!#8lM!vh%!#8lR30fCf?fG!#8lnm!s~,!#8lpm!#8l$30!#8l_30O7S7[!#8l/[!#8l~!#8lL!#3=~!#3=Zn!#3=B1O4S7\O1fHQ7CQ7\!#3=;1!#3=;1!#3=S1!#3=?1!#3=;1O4fDf@!#3=91!#3=C1!#3=;1!#3=?1!#3=;1!#3=B1!#3=;1!#3=9n!#3=N1!#3=W1fDf@fH!#3=nn!s~,!#3=pn!#3=%1!#3=`1O7S7]!#3=/]!#3=~!#3=J!#D{~!#D{~!#D{@c!#D{Eb!#D{Fa!#D{-_!#D{3!so$]!#CL%!#D{,b!#D{$[p!#EG0p!#E75!#D{J!uN$!#E[,!#D{$O!#D{%N!#D{%`!#D{~!#D{5!#8[N30!#8[B3O4S7^O1fJQ7CQ7^!#8[;3!#8[;3!#8[S3!#8[?3!#8[;3O4fFfB!#8[93!#8[C3!#8[;3!#8[?3!#8[;3!#8[B3!#8[;3!#8[830!#8[N3!#8[W3fFfBfJ!#8[m30!s~,!#8[o!v,$!t&%!#8[_3O7S7_!#8[/_!#8[~!#8[D!#3+~!#3+Q1!#3+B4O4S7`O1fKQ7CQ7`!#3+;4!#3+;4!#3+S4!#3+?4!#3+;4O4fGf!$Q/9!sD$8f?!#3+=4!#3+;4!#3+?4!#3+;4!#3+B4!#3+;4!#3+91!#3+N4!#3+W!vd$fKf?!#3+l1!s~,!#3+p1!#3+%4!#3+`4O7S7a!#3+/a!#3+~!#3+B!#DY~!#DY~!#DY@g!#DYEf!#DYFe!#DY-c!#DY3bp+0!sB%`!#DY/f!#DY$_p!#D}0p!#Dm5!#DYJ!#E92!#DY$S!#DY%R!#DY%d!#DY~!#DY+!#8JO3!#8JB6O4S7bO1fMQ7CQ7b!#8J;6!#8J;6!#8JS6!#8J?6!#8J;6O4fIfE!#8J96O4f8fA!#8J=6!#8J;6!#8J?6!#8J;6!#8JB6!#8J;6!#8J93!#8JN6!#8JW6fIfEfMfA!#8Jl3!s~,!#8Jp3!#8J%6!#8J`6O7S7c!#8J/c!#8J~!#8J<!~s~!~sJ4!~sC7O4S7dO1fN!~s$d!~s<7!~s<7!~sT7!~s@7!~s<7O4fJfF!~s:7!~s$B!~s>7!~s<7!~s$>!~s:7!~s<7!~sC7!~s<7!~s:4!~sO7!~sX7fJfFfNfBf>!~sk4!s~,!~sq4!~s&7!~sa7O7S7e!~s0e!~s~!~s<!#D7~!#D7~!#D7@k!#D7Ej!#D7Fi!#D7-g!#D73fp!$n+&d!#D7/j!#D7$cp!#D[0p!#DK5!#D7J!#Do2!#D7$W!#D7%V!#D7%h!#D7~!#89P6!#89B9O4S7fO1fPQ7CQ7f!#89;9!#89;9!#89S9!#89?9!#89;9O4fLfH!#8999O4f8fD!#89=9!#89;9O4f5f@!#8999!#89;9!#89B9!#89;9!#8996!#89N9!#89W9fLfHfP!#r;$!#89h6!s~,!#89p6!#89%9!#89`9O7S7g!#89/g!#89~!#894!~b~!~bA7!~bC:O4S7hO1fQ!~b$h!~b<:!~b<:!~bT:!~b@:!~b<:O4fMfI!~b::!~b$E!~b>:!~b<:!~b$A!~b::!~b<:!~bC:!~b<:!~b:7!~b&=!~bG:!~bX:fMfIfQfEfAf=!~bi7!s~,=!~bp7!~b&:!~ba:O7S7i!~b0i!~b~!~b4!#Cm~!#Cm~!#Cm@o!#CmEn!#CmFm!#Cm-k!#Cm3jp+02i!#B>%!#Cm,n!#Cm$gp!#D90p!#D%5!#CmJ!#DM2!#Cm$[!#Cm%Z!#Cm%l!#Cmv!#8$O9!#8$B<O4S7jO1fSQ7CQ7j!#8$;<!#8$;<!#8$S<!#8$?<!#8$;<O4fOfK!#8$9<O4f8fG!#8$=<!#8$;<O4f5fC!#8$9<!#8$;<!#8$B<!#8$;<!#8$99!#8$%?!#8$F<!#8$W<fOfKfSfGfCf?!#8$h9!s~,?!#8$o9!#8$%<!#8$`<O7S7k!#8$/k!#8$~!#8$+!~Q~!~Q8:!~QC=O4S7lO1fT!~Q$l!~Q<=!~Q<=!~QT=!~Q@=!~Q<=O4fPfL!~Q:=!~Q$H!~Q>=!~Q<=!~Q$D!~Q:=!~Q<=!~QC=!~Q<=!~Q::!~Q&@!~QG=!~Q&<!~QP=fPfLfTfH!#O9%!~Qf:!s~,@!~Qp:!~Q&=!~Qa=O7S7m!~Q0m!~Q~!~Q+!#CK~!#CK~!#CK?33!#CKD32!#CKE31!#CK-o!#CK3np!$VP%2l!#CK-!v}$!$hX&!#Co,p!#C_5!#CKJ!#D'2!#CK$_!#CK%^!#CK$30!#CKm!#7oO<!#7oB?O4S7nO1fVQ7CQ7n!#7o;?!#7o;?!#7oS?!#7o??!#7o;?O4fRfN!#7o9?O4f8fJ!#7o=?!#7o;?O4f5fF!#7o9?!#7o;?!#7oB?!#7o;?!#7o9<!#7o%B!#7oF?!#7o%>!#7oO?fRfNfVfJfFfBf>!#7of<!s~,B!#7oo<!#7o%?!#7o`?O7S7o!#7o/o!#7o~!#C:^!~@P=!~@C@O4S7pO1fW!~@$p!~@<@!~@<@!~@T@!~@@@!~@<@O4fSfO!~@:@!~@$K!~@>@!~@<@!~@$G!~@:@!~@<@!~@C@!~@<@!~@:=!~@&!+jtF!vh%f;f?!~@P@fSfOfWfK!#N^%!~@f=!s~,C!~@p=!~@&@f;!~@_@O7S7q!~@0q!~@~!&=i~!&=i~!&=i@37!#C%E6!#C%F5!#C%,33!#C%232p!$HY&0!#C%/6!#C%$op!#CM0p!#C=5!#C%J!#Ca2!#C%$c!#C%%b!#C%%4!#C%d!#7^O?!#7^BBO4S7rO1fYQ7CQ7r!#7^;B!#7^;B!#7^SB!#7^?B!#7^;BO4fUfQ!#7^9BO4f8fM!#7^=B!#7^;BO4f5fI!#7^9B!#7^;B!#7^BB!#7^;B!#7^9?!#7^%E!#7^F!vh$f=fA!#7^OBfUfQfYfMfIfEfA!#7^f?!s~,E!#7^o?!#7^%Bf=!#7^^BO7S7s!#7^/s!#7^x!~/~+03@!~/CCO4S7tO1fZ!~/$t!~/<C!~/<C!~/TC!~/@C!~/<CO4fVfR!~/:C!~/$N!~/>C!~/<C!~/$J!~/:C!~/<C!~/CC!~/<C!~/:@!~/&F!~/G!vh$f>fBf4f:!~/LCfVfRfZfN!#N'%!~/f@!s~,F!~/p@!~/&Cf>f:!~/]CO7S7u!~/0u!~/w!#B_~!#B_~!#B_@;!#B_E:!#B_F9!#B_-7!#B_36p+035p!#A0$!#B_,:O2p!$S0&!#C',!#Bs6!#B_J!#C?2!#B_$g!#B_%f!#B_%8!#B_[!#7MOB!#7MBEO4S7vO1f\Q7CQ7v!#7M;E!#7M;E!#7MSE!#7M?E!#7M;EO4fXfT!#7M9EO4f8fP!#7M=E!#7M;EO4f5fL!#7M9E!#7M;E!#7MBE!#7M;E!#7M9B!#7M%H!#7MF!vh$f@fDf4f<!#7MKEfXfTf\fPfLfHfD!#7MfB!s~,H!#7MoB!#7M%Ef@f<!#7M\EO7S7w!#7M/w!#7Mp!}vxC!}vCFO4S7xO1f]!}v$x!}v<F!}v<F!}vTF!}v@F!}v<FO4fYfU!}v:FO4f9fQ!}v>F!}v<F!}v$M!}v:F!}v<F!}vCF!}v<F!}v:C!}v&I!}vG!vh$fAfEf4f=!}vLFfYfUf]fQ!#MP%9!}veC!s~,I!}vpC!}v&FfAf=!}v]FO7S7y!}v0y!}vo!#B=~!#B=~!#B=@?!#B=E>!#B=F=!#B=-;!#B=3:p!$4?&8!#B=/>!#B=$7p!#Ba0p!#BQ5!#B=J!#Bu2!#B=$k!#B=%j!#B=%<!#B=R!#7<OE!#7<BHO4S7zO1f_Q7CQ7z!#7<;H!#7<;H!#7<SH!#7<?H!#7<;HO4f[fW!#7<9HO4f;fS!#7<=H!#7<;HO4f5fO!#7<9H!#7<;H!#7<BH!#7<;H!#7<9E!#7<%K!#7<F!vh$fCfGf4f?!#7<KHf[fWf_fSfOfKfGf;!#7<dE!s~,K!#7<oE!#7<%HfCf?!#7<\HO7S7{!#7</{!#7<h!}eoF!}eCIO4S7|O1f`!}e$|!}e<I!}e<I!}eTI!}e@I!}e<IO4f\fX!}e:IO4f<fTf8!}e<I!}e<I!}e$P!}e:I!}e<I!}eCI!}e<I!}e:F!}e&L!}eG!vh$fDfHf4f@!}eLIf\fXf`fT!#Lu%<f8!}ecF!s~,L!}epF!}e&IfDf@!}e]IO7S7}!}e0}!}eg!#As~!#As~!#As@C!#AsEB!#AsFA!#As-?!#As3>p!$#V&<!#As/B!#As$!#]>$p!#B?'p!#B/5!#AsI!#BS3!#As$o!#As%n!#As%@!#AsI!#7'OH!#7'BKO4S7~O1fbQ7CQ7~!#7';K!#7';K!#7'SK!#7'?K!#7';KO4f^fZ!#7'9KO4f>fVf:!#7';K!#7';KO4f5fR!#7'9K!#7';K!#7'BK!#7';K!#7'9H!#7'%N!#7'F!vh$fFfJf4fB!#7'KKf^fZfbfVfRfNfJf>f:!#7'bH!s~,N!#7'oH!#7'%KfFfB!#7'\KO7S80!#7'-80!#7'`!}TfI!}TCLO4S81O1fcQ7CQ81!}T<L!}T<L!}TTL!}T@L!}T<LO4f_f[!}T:LO4f?fWf;f7!}T:L!}T<L!}T$S!}T:L!}T<L!}TCL!}T<L!}T:I!}T&O!}TG!vh$fGfKf4fC!}TLLf_f[fcfW!#LB%?f;!1yB%!}T\I!s~,O!}TpI!}T&LfGfC!}T]LO7S82!}T02!}T_!#AQ~!#AQ~!#AQ@G!#AQEF!#AQFE!#AQ-C!#AQ3!x@$Ap!#?z$!#AQ,F!#AQ$?p!#Au0p!#Ae5!#AQJ!#B12OOp!$<y$xp!$Y^$zp+03D!#AQ@!#6rOK!#6rBNO4S83O1feQ7CQ83!#6r;N!#6r;N!#6rSN!#6r?N!#6r;NO4faf]!#6r9NO4fAfYf=f9!#6r9N!#6r;NO4f5fU!#6r9N!#6r;N!#6rBN!#6r;N!#6r9K!#6r%Q!#6rF!vh$fIfMf4fE!#6rKNfaf]fefYfUfQ!%T~%9!#6r`K!s~,Q!#6roK!#6r%NfIfE!#6r\NO7S84!#6r/4!#6rX!}C]L!}CCOO4S85O1ff!}C$5!}C<O!}C<O!}CTO!}C@O!}C<OO4fbf^!}C:OO4fBfZf>f:!}C:O!}C<OO4f6fV!}C:O!}C<O!}CCO!}C<O!}C:L!}C&R!}CG!vh$fJfNf4fF!}CLOfbf^fffZ!#Kg%B!#Kg%!}C^L!s~,R!}CpL!}C&OfJfF!}C]OO7S86!}C06!}CW!#A/~!#A/~!#A/@K!#A/EJ!#A/FI!#A/-G!#A/3Fp!#ll&D!#A//J!#A/$Cp!#AS0p!#AC5!#A/J!#Ag2!#A/$7!#A/%6!#A/%H!#A/7!#6aON!#6aBQO4S87O1fhQ7CQ87!#6a;Q!#6a;Q!#6aSQ!#6a?Q!#6a;QO4fdf`!#6a9QO4fDf\f@f<!#6a9Q!#6a;QO4f8fX!#6a9Q!#6a;Q!#6aBQ!#6a;Q!#6a9N!#6a%T!#6aF!vh$fLfPf4fH!#6aKQfdf`fhf\fXfT!%Qv'8!#6a^N!s~,T!#6aoN!#6a%QfLfH!#6a\QO7S88!#6a/8!#6aP!}2TO!}2CRO4S89O1fi!}2$9!}2<R!}2<R!}2TR!}2@R!}2<RO4fefa!}2:RO4fEf]fAf=!}2:R!}2<RO4f9fY!}2:R!}2<R!}2CR!}2<R!}2:O!}2&U!}2G!vh$fMfQf5fI!}2LRfefafif]!#K4%E!#K4&!}2]O!s~,U!}2pO!}2&RfMfI!}2]RO7S8:!}20:!}2O!#@e~!#@e~!#@e@O!#@eEN!#@eFM!#@e-K!#@e3Jp!#a9&H!#@e/N!#@e$Gp!#A10p!#@y5!#@eJ!#AE2!#@e$;!#@e%:!#@e%L!#@e1!#6PLQ!#6PBTO4S8;O1fkQ7CQ8;!#6P;T!#6P;T!#6PST!#6P?T!#6P;TO4fgfc!#6P9TO4fGf_fCf?!#6P9T!#6P;TO4f;f[!#6P9T!#6P;T!#6PBT!#6P;T!#6P9Q!#6P%W!#6PF!vh$fOfSf7fK!#6PKTfgfcfkf_f[fW!%Nn,7!#6P\Q!s~,W!#6PoQ!#6P%TfOfK!#6P\TO7S8<!#6P/<!#6PH!|yKR!|yCUO4S8=O1fl!|y$=!|y<U!|y<U!|yTU!|y@U!|y<UO4fhfd!|y:UO4fHf`fDf@!|y:U!|y<UO4f<f\!|y:U!|y<U!|yCU!|y<Uf4!|y8R!|y&X!|yG!vh$fPfTf8fL!|yLUfhfdflf`!#JY%!%M>'!|y]R!s~,X!|ypR!|y&UfPfL!|y]UO7S8>!|y0>!|yG!#@C~!#@C~!#@C@S!#@CER!#@CFQ!#@C-O!#@C3Np+03Mp!#>l$!#@C,R!#@C$Kp!#@g0p!#@W5!#@CJ!#@{2!#@C$?!#@C%>!#@C%P!#@CG!}D-T!#6?BWO4S8?O1fnQ7CQ8?!#6?;W!#6?;W!#6?SW!#6??W!#6?;WO4fjff!#6?9WO4fJfbfFfB!#6?9W!#6?;WO4f>f^!#6?9W!#6?;W!#6?BW!#6?;Wf6!#6?7T!#6?%Z!#6?F!vh$fRfVf:fN!#6?KWfjfffnfbf^fZ!%Kf,:!#6?\T!s~,Z!#6?oT!#6?%WfRfN!#6?\WO7S8@!#6?/@!#6?@!|hBU!|hCXO4S8AO1fo!|h$A!|h<X!|h<X!|hTX!|h@X!|h<XO4fkfg!|h:XO4fKfcfGfC!|h:X!|h<XO4f?f_!|h:X!|h<X!|hCX!|h<Xf7O5f3!|h4U!|h&[!|hG!vh$fSfWf;fO!|hLXfkfgfofc!#I~%!%J6&;!|h]U!s~,[!|hpU!|h&XfSfO!|h]XO7S8B!|h0B!|h?!#?y~!#?y~!#?y@!++7E3!++7F3!++7-3!++73!#F#$Qp!#>J$!#?y,!++7$!#_k$!#@E,p!#@55!#?yJ!#@Y2!#?y$!++7%3!++7%3T!#?y>!}3-W!#6-BZO4S8CO1fqQ7CQ8C!#6-;Z!#6-;Z!#6-SZ!#6-?Z!#6-;ZO4fmfi!#6-9ZO4fMfefIfE!#6-9Z!#6-;ZO4fAfa!#6-9Z!#6-;Z!#6-BZ!#6-;Zf9O5f5!#6-3W!#6-%]!#6-F!vh$fUfYf=fQ!#6-KZfmfifqfefaf]!%H^,=!#6-\W!s~,]!#6-oW!#6-%ZfUfQ!#6-\ZO7S8D!#6-/D!#6-8!|W9X!|WC[O4S8EO1fr!|W$E!|W<[!|W<[!|WT[!|W@[!|W<[O4fnfj!|W:[O4fNfffJfF!|W:[!|W<[O4fBfb!|W:[!|W<[!|WC[!|W<[f:O5f6!|W4X!|W&^!|WG!vh$fVfZf>fRf2!|WJ[fnfjfrff!#IK%!%G-&>!|W]X!s~,^!|WpX!|W&[fVfR!|W][O7S8F!|W0F!|W7!#?W~!#?W~!#?W@!'~#E3!'~#F3!'~#-3!'~#33Vp!#EZ&!'~#/3!'~#$3!tZ$!#?{,p!#?k5!#?WJ!#@72!#?W$!'~#%3!'~#%3X!#?W5!|z-Z!#5uB]O4S8GO1ftQ7CQ8G!#5u;]!#5u;]!#5uS]!#5u?]!#5u;]O4fpfl!#5u9]O4fPfhfLfH!#5u9]!#5u;]O4fDfd!#5u9]!#5u;]!#5uB]!#5u;]f<O5f8!#5u3Z!#5u%`!#5uF!vh$fXf\f@fTf4!#5uI]fpflftfhfdf`!%EV,@!#5u\Z!s~,`!#5uoZ!#5u%]fXfT!#5u\]O7S8H!#5u/H!#5u0!wK0[!|FC^O4S8IO1fu!|F$I!|F<^!|F<^!|FT^!|F@^!|F<^O4fqfm!|F:^O4fQfifMfI!|F:^!|F<^O4fEfe!|F:^!|F<^!|FC^!|F<^f=O5f9!|F4[!|F&a!|FG!vh$fYf]fAfUf5f1!|FH^fqfmfufi!#Hp%!%C~&A!|F][!s~,a!|Fp[!|F&^fYfU!|F]^O7S8J!|F0J!|F/!#?5~!#?5~!#?5@!'x-E3!'x-F3!'x--3!'x-3!#64$Yp!#=^$!#?5,!'x-$!#N{$!#?Y,p!#?I5!#?5J!#?m2!#?5$!'x-%3!'x-%3!'x-2!|l+]!#5gB`O4S8KO1fwQ7CQ8K!#5g;`!#5g;`!#5gS`!#5g?`!#5g;`O4fsfo!#5g9`O4fSfkfOfK!#5g9`!#5g;`O4fGfg!#5g9`!#5g;`!#5gB`!#5g;`f?O5f;!#5g3^!#5g%d!#5gFaO4O3f\f`fDfXf8f4!#5gGaftfpfxfl!#?1%!%7j&D!#5g\^!s~,d!#5go^!#5g%af\fX!#5g\aO7S8L!#5g/L!#5g/!wI/_!wI&e!wIGb!wI$]fafEfYf9f5!wIHbfufqfyfm!#:4%U!#:4&!wI]_!s~,e!wIp_!wI&bf]fY!wI]bO7S8M!wI0M!wI,!#:0~!#:0~!#:0@!'m;E3!'m;F3!'m;-3!'m;3!}5%]p!#8Y$!#:0,!'m;$!#@=$!#:T,p!#:D5!#:0J!#:h2!#:0$!'m;%3!'m;%3`!#:0:a!|j&g!|jGd!|j$_fcfGf[f;f7!|jHefxftf|fp!#57%X!#57&!|j]b!s~,h!|jpb!|j&ef`f\!|j]eO7S8N!|j0N!|j-!vPCffyfuf}fq!#4>%!$v|&I!vP]c!s~,i!vPpc!vP&ffaf]!vP]fO7S8O!vP0O!vP'!#4:~!#4:~!#4:@!'\tE3!'\tF3!'\t-3!'\t3!|:%!sB$!'\t/3!'\t$!#:E$!#4^,p!#4N5!#4:J!#4r2!#4:$!'\t%3!'\t%3!'\t2!{q@hf{fwp+01@fsfo!$$@$!%7h&!{t]fp+03if|fxfl!{tpf!{t&ifdf`!{t]iO7S8P!{t0!,1='!uj[gp+03jf}fyfm!ujp!+xK%3jfefa!uj]jO7S8Q!uj0Q!uj%!~^~!~^~!~^C!'KCE3!'KCF3!'KC-3!'KC3!{R%ep!}/%!~^-!'KC$!#8g$!#3&,p!~r6!~^K!#3>2!~^%!'KC%3!'KC%3!'KC2!{3Wip+03l!~v%{fo!{6p!+b:%3mfhfd!{6]mO7S8R!{60R!{6&!tzm!+Wf%3nfife!tz]nO7S8!,&W/8SO!,ny~!,ny~!,nyB3!'8^E3!'8^F3!'8^-3!'8^33j!zh+!'8^/3!'8^$!#77$!}T-p!}D6!}0K!}h3!}0%!'8^%3!'8^%3!'8^2!zCj!+M=%40fkfg!zC\41O7S8T!zC0TO!,p0%!svW2O7S8!+~3/8UO!&|L~!&|L~!&|L@4!&|LE!182$!{9B4!&|L-3!&|L33n!x^$!yb&!{9,42!{9%kp!{]1p!{M6!{9K!{q3!{9%!&|L%3!&|L%4!&|L2!y?W4O7!y</!sfT5!tJ$=!#FG?46p!1Gx&Fp!0xP&Bf}!#NP$!$9b&!#FP$!,\A@47O!,]d'1j!sG'3pt!/GH'=!s5%O1g02E[S8V!s6%g02G2S8W!sz7!/1T$2Q!sB%f0O2S8X!,y>&p+01M!uA&f0O1O3S8YO2i3;1!,M-$;O!-Gw+g02HHS8Z!u0:S8[!u+CQ!u#'!-/W8!tz&!tm1I!tm0!$0t$!te0Q8[!vs'!#iB648O!2`-%!/hkC49O4S8\O!/hn&!,|,-p+01QQ1s!ta$Q45Q8\O1O!/h7'!t\,!tY?!vD$]!t\$S8^!sT+p+01Dg02IaS8_!u9:!,e],fk!,f/8!sM3g!-#68!sM'!sJ$cg02K:S8`!sO<S8a!#Kd$!uY,2CQ8^O!,j++f_g02LRS8b!t==8!-NY/!s]%~g02MkS8c!vJ:!uC%!w},!#]]C!s[&!x+%g02OCS8dp-0g02P]S8e!sfD8O4S8f!v<+|!x_&Mf0O2O3Q6`i3<3offi3=5bytesn0112F00021013<2013=13<!|B/R4S8g!t{:!v&,w!t9&Hg02SNS8h!tz-8fO3!-8W$!sQ$[!1~00!sD$!-4$28]g02TfS8i!vc2!#4#88!#4#%S8jO1Q!vR$Q!vMF!|>$kO3S8lQ1P!uC,}!uC&N!vV&11Q4JQ1Qf0g02V@S8m!x>$!-;D&!#4g8:O4O!#mL/!t&'2D!{L/0!u/&n!y<M:!y<+S8o!t-&6`!x9A8j!tA&8dQ8lg02WVS8pQ2D!-0c,!tI08k!zH'!w`&!s-,!s$/!#@C~!#@C~!#@C@8!#@CE7!#@CF6!#@C,44!#@C243p+042p+041!#@C/7O!s;$0p+03op!#@l0p!#@\0!#@CJ!#A$2!#@C$d!#@C%c!#@C%5!$>m2!}-A9!#>/K!#<%+!|<9;!#<%5O!#=p1q!#<+7Z!|1:S8r!#=fb<!tc6L!#=fDr!vR':!u`:S8s!#<3%t!#=lE<O4S8u!#=l;T!#4[%LQ45Q8u!#=lT!vJ$v!t_&wQ!#=l-GQ!#=g8;!#=@0n!#=g9!sM2j!#=g9;!#=g,fQ!#=b8!sJ$S8x!#=b6w!#=b-bQ!#=]8!t3%8x!#=]3p+01BQ!#=[8:!#=[,8o!#9QN!xT$y!yO/@!wn&P!#<{'!#<kBQ!#<f8:!#<f-z!s|&KQ!#<a0y!#<a/^!#<a1y!#<a6vQ!#<\I;!#<\'z!v1O!{-${O3S8|!#<\-p+01A!u<&Q!v:%S8}Q!#<b+Q!#<]G=!#<]7p!26g&!uN$!#<SN=O4S8~!#<V&90!#<VJ!4J4$!#<V$|Q!#<Q@{!#<QH!#5<;;O4S91!#5<b=!#5<+8Y!#5#69!#3F@<!#KgL=O4S92!#4y;U!#F-&Q45Q92!#4y88t!xL0H!#4Q9<!#4&0o!#4Q9!sM2k!#4Q9<!#4Q,g!#4Q9!sJ$S93!#4Q6t!#4Q-c!#4Q9!t3%93!#4Q7C!#4Q9;!#K-@8y!#Jo'!}`'|Q8}!#4+\;!#4+-{!#9r'!#4+0{!#4+/_!#4+1{!#4+6s!#4+J!/R['94!#4+88~O3S95!#3j2B!tz&R!#IK3!#3gH>!#3g;B!#3gW>!#I<+96!#3dI9!wB'8dQ95!#3d,90!#3J>!#Hs~!#Hs~!#Hs@<!#HsE;!#HsF:!#Hs-8!#Hs37p!#^c%45!#Hs/;!#Hs$!si$!#I?,p!#I/5!#HsJ!#IS2!#Hs$h!#Hs%g!#Hs%9!#Hs1!#8k8=O4!#8hb?!#8h,!#HKM>O4!}x':!s}:S97!#EG$98!#9,E@O4S99!#9,;X!#B8&Q45Q99!#G$T>O4S9:!t_&;!~:0K!#9U9?!#9-0r!#9U9!sM2n!#9U9?!#9U,j!#9U9!sJ$S9<!#9U59;!#9U-f!#9U9!t3%9<!#9U7F!#9U9>!#9U,96!#CuN!xT$=O!#G$,D!wn&T!#G$b>!#9z-~!s|&O!#9z09=!#9z/b!#9z0!sD$!#9z29:!#9zJ?!#9z'>!v1O!{-$?O3S9@!#:<2E!u<&U!#G$%9AQ!#:?RA!#:?;E!#:?WAO4S9B!#:B'C!#:BJ>Q!#:B+@!#G$@9?!#G$EQ!#3o;?!#3oA@!#EpL!uc$D!#3i;Y!#Kg&Q45Q9D!#3i898!w<0L!#3A9@!~r1s!#3A9!sM2o!#3A9@!#3A,k!#3A9!sJ$S9E!#3A68!#3A-g!#3A9!t3%9E!#3A7G!#3A9?!#Ep@!~z$!#Ep/9@Q9A!~t]?!~t-p!#Sw-!~w2?!~w0c!~w2?!~w77!~wK!/_5'9F!~w99BO3S9G!~]3F!tz&V!#EsYB!~Z<F!~ZXB!#Es,H!~WKFQ!~W,G!#Es-C!~==!#Eq~!#Eq~!#Eq@@!#EqE?!#EqF>!#Eq-<!#Eq3;p+04:p!#DB$!#Eq,?!#Eq$8p!#F=0p!#F,5!#EqI!#FQ3!#Eq$l!#Eq%k!#Eq%=!#EqGA!#7^ABO4S9I!#Bn%J!#7dECO4S9K!#7d;[!|l&SQ45Q9K!#7d9J!|F0O!#7d9C!#7=0v!#7d9!sM2r!#7d9C!#7d,n!#7d9!sJ$S9L!#7d6J!#7d-j!#7d9!t3%9L!#7d7J!#7d9B!#D#-H!#@tN!wS$MO!#D#,H!wF&X!#D#bB!#811C!xG+!#810M!#81/f!#811M!#816I!#81J!/_X&S9N!v4ODO4S9OO3S9P!#8K2I!u<&Y!#D&&Q!#8NSE!#8N;I!#8NWEO4S9R!#8Q'S!#8QJN!#8Q,P!#D&AO!#D&C!u?+!#3-9!z$$T!#3-%U!um0P!}u:D!}N1w!}u:!sM2s!}u:D!}u-o!}u:!sJ$S9V!}u7U!}u/k!}u:!t3%9V!}u8K!}u:C!#B[AM!#B[3PQ9Q!}P]C!}P2!#OR'!}P2O!}P0g!}P2O!}P7T!}PK!/dJ&S9W!#B[9RO3S9X!}63J!tz&Z!#B[YF!}3<J!}3XF!#B[,Y!}0KW!}0-X!#B[-S!|n;!#BY~!#BY~!#BY@D!#BYEC!#BYFB!#BY-@!#BY3?p+04>p!#A&$!#BY,C!#BY$<p!#B}0p!#Bm5!#BYJ!#C92OOp!$DN$xp!$FI$zp+04A!&O`2!#67=EO!3wZ+!zk+R!#619F!#5b0y!#619!sM2u!#619F!#61,q!#619!'Vv$!#6-4!uI?FO4S9Z!uL$!#6S-n!#6S9G!tU-r!tU:!sJ$S9[!#6w7N!#6w9F!#An-Y!#>`NGO4S9\O!#An,L!#4G%\!#AnbF!#7D1G!t#&W!#7D1\!#7D/j!#7D1\!#7D6Z!#7DJ!/ib&S9]!v4OHO4S9^O3S9_!#7^2M!u<&]!#7^YI!#7^;M!#7^WI!#7^'!#7[J]!#7[,_!#AeA^!#AeAf1p+03V!{c-p!#G@$_!{f>!|5'z!~3:!sM2v!~3:!sM%9[!vi6T!tO:H!t$1{!tO:!sM2w!tO:H!~,-s!~,:H!#3\&!#;?~!#;?~!#;?@I!#;?EH!#;?FG!#;?-E!#;?3Dp+04Cp+04B!#;?/H!#;?$Ap+04@p!#;h0p!#;X0!#;?J!#;|2!#;?$5!#;?$44!#;?%F!#;?6p+01V!z9:J!yj1~!z9:K!|13!z99K!z9-v!z9:K!z9+!|%/@!tG:L!|%3!tG9L!tG-w!tG:!'6X$!{X~!{X~!{XDM!{XFL!{XGK!{X/I!{X4Hp+04G!z%&!{X-L!{X%Ep!{|1p!{l6!{XK!|83!{X%9!{X&8!{X&J!{X;B!yh:N!{X3!yh9O!yh-z!yh:!&{1$!{/3!sv9P!sv-{!sv:!sJ%!z^~!z^~!z^BQ!z^FP!z^GO!z^/M!z^4Lp+04K!y/&!z^-P!z^%Ip!{&1p!zr6!z^K!{>3!z^%=!z^&<!z^&N!z^=!y?9R!y?-~!y?:SO4O3g02Y0S9`Q1C!#8'9TO4S9aQ1C!%=`'4!&QNB4UO4S9bO1p+01mQ7CQ9!,dz;4!&QQ;4!&QQS4!&QQ?4!&QQ;!t8$!0hn&e!%Ps8!sJ'I!39h$Ep+01A!%P|84!&Q`;4UO4f|p+01]!%Q#84!&Qc;4!&QcB4!&Qc;4UftO5fpOHO4!$n8@Vp!0kq&fp+01nf!x0$^p!1ls&!sF$!$nX+Bf}fyOA!y~%!xM:WO4S9c!#R{0f3!z&:XO4S9dO!#SM0L!#7&9!sS$e!sS2H!{w:X!{w,p+01D!{z:XO!#S/2!#6G~!#6G~!#6G?X!#6GEW!#6GFV!#6G-T!#6G3!t;$Rp+04Q!#6G/W!#6G$Pp+04Op+04Np+04Mp!#6z0p!#>{$!#6GH!#762!#6G$D!#6G%C!#6G%!5+E/i3>4HfrdpB113>i3?7Hfields!s7$?i3@5Hhea!sF%@pB0137!#5[+!&i~B!#67$f!#5[$lQ7CQ9!,VO;4!&j%;4!&j%S4!&j%?4!&j%;!t8$!0wF&!&`49!sJ'HQ9ap!3BS&!&`>94!&j9;4TO4f{p+01!&`A94!&j<;4!&j<B4!&j<;4TfsO5fo!#5\DUp!#8Z'p+01m!#4[9!#8_%]p!1{d&!s^$Ip!#8l'f|fx!#5tAV!#an2!t::WO4S9gQ9g!#5E1K!#5r9!sV$h!sS2G!#5r9W!#5r0C!#5r9W!#5r3!#>u$9h!#>[/!&P$B!#7^$i!{~$20!{~$i!{~<!&P';4!&P'S4!&P'?4!&P';!t8$!0m[&h!{~:XO4f0Q9dp!3E\&D!{{:!&P8;!t5'@p+01`!{~:!&P>;4!&P>B4!&P>;4XfwO5fs!{~E!{K$mp!|'&21!zj:Y!u?%ap!|'+!#?,$!|$0!{~BZO4S9j!|%H[O4S9kQ9k!#?G0!{~9!sS$l!|S4!{~9!sS$m!|%/G!|%:[!#>u~!#>u~!#>uP!&6sE4!&6sF4!&6s-4!&6s34Vp!#7+%4!&6s/4!&6s$!#?<-p!#?+:!#>uJ!#?P,p+04!&6s$4!&6s%4!&6s%4!&6s/!#>m$!#>b$!#>Y,!%m\+4!&hEB!#7E$n!#>Y$oQ7CQ9nO1Q9c!#5B9!&h1S4!&h1?4!&h1;!t8$!1KE&!&^M9!sd$9hQ9gp!3St&!&^U94!&h?;4WO4f~p+01!&^X94!&hB;4!&hBB4!&hB;4WfvO5fr!#5@DXp!#8?'!#:D$!#8$$`p!1yu&XQ9ep!#8:'p!%P'$!#5&AY!#>&IZO4S9oQ9o!sQ/!#4}8!sQ$pQ9p!#5$1J!#5$9!sV$q!#5$-F!#5$9Z!#>':q!#>'/!&NLB!#6B$r!#>'$3!{P$!+yX;4!&NO;4!&NOS4!&NO?4!&NO;!t8$!1@:&k!{g:[O4Q9lQ9k!#Ua$G!{d:!&NZ;!t3'!wG$c!{g:!&N`;4!&N`B4!&N`;4[fzO5fv!{gE\p!0ui&lp+024!zi:\!u?%!|'-!zg:\O4!#>C$!|?-!|=B]O4S9s!|@H^O4S9tQ9t!|@E!sQ$uQ9u!#>l0!|=9!sS$v!|=/J!|=:!sP$w!#>B~!#>B~!#>BN!3FaE4!3FaF4!3Fa-4!3Fa34Yp!#7-%4!3Fa/4!3Fa$!#>a-p!#>Q:!#>BJ!#V{2!#>B$!3Fa%4!3Fa%4[!#>BE!%{4+4!&foB!#72$x!#5p$2Q7CQ9xO1Q9j!#5Y9!&f[S4!&f[?4!&f[;!t8$!1;E&!&]09!sd$9pQ9oQ9q!#9=$!#5Z8!&fg;!t4'Bp+01!&]<94!&fm;4!&fmB4!&fm;4ZfyO5fu!#5ZD[p!#8W'!#:\$9kp!29|&_p+01[Q9lQ9mp!#A='f~!#5&A\!#>AI]O4S9yQ9y!#5#D!sQ$zQ9z!sQ/!#4}8!sQ${Q9{!#5$-I!#5$9!sS$|!#>B8|!#>B/!&MQB!#5s$}!{P%6!{P$}!#>B;!&MT;4!&MTS4!&MT?4!&MT;!t8$!12:%1n!{g:^O4Q9uQ9tQ9vf0!{d:!&M];!t1&!#jd$f!{d:!&Mc;4!&McB4!&Mc;4^f}O5fy!{dE_p!1Gf%!{i$27!zh:_!u?%g!|$,!zf:_O4!zU:_!#>Z&!|S%!|QB`!|QJaO4S9~Q9~!|QEaO4S:0Q:0!|QE!sQ$1Q:!$8b'f3!|N:a!#Ui~!#Ui~!#UiPa!#>ME`!#>MF_!#>M-]!#>M3\p!#78%4Z!#>M/`!#>M$!#>l,p!#>\:!#>MJ!#VS2!#>M$M!#>M%L!#>M%^!#>MD!5rn&p!u+%!#5{@]O4S:2!#5{$5Q7CQ:2O1Q9s!#5d9!&eZS4!&eZ?4!&eZ;!t8$!1@s%1!&\@9!sd$9zQ9yQ9{Q9|!#5e9!&ed;!t2&!#aS$!&\J94!&ej;4!&ejB4!&ej;4]f|O5fx!#5eD^!#8`+!#:e$9tp!#{m&bp+01^Q9uQ9vQ9w!#8#'B!#4yA_!#4yI`O4S:3Q:3!#4yD!sQ$4Q:4!#4yD!sQ$5Q:5!#4y&!#4w9!sN$6Q:6!#4}1!0bp$!$HTE!3cw$!#>p-!&Q_%!x\$!#SJ$]p!#gX&!xr$YfxftO!60T&bfkQ!0j>$iO6!sl,]!sl,d!sF%!#Z:$`p!#Pq&XfwfsO8O4g02YN!tH'p!32$%!tF;!0]$$2\!th$3WO>!u/9!sh+!sU&!u-0g02Zk!v'7b!xg$Q2U!~h=bO4S:7O1S:8p+02:!~k$!s6$9!y_:!sX$:!#309!sC$;!#33Qb!#33$S:!2W?9!s|%=!#399!sC$>p!1<S&2!#3<9!sM$?!{0:!sC$@!{x:!sC$A!{?:!sC$B!{4:!sC$!#c6:!sC$D!#4R9!sC$!y<$!xn$j!#4U9b!#4U;!sg$F!#4X@bO5S:Gp!$0&$p+041f4OP!z?,_!0Pv$\FS:HQ!y6':9Q::Q:;Q:<Q:=Q!w@0:?!0rK8!tv$:@!0pS8!sC%AQ:BQ:CQ:DQ!un0:FQ:Gg02]^S:IQ1>Q35!u#$O3Q!s6'g02^=S:J!s4$!6rH-6!4h^':K!s[&O3f}OJ!|A$^[!u]&`!|/@cO4S:L!#;q$;!|+$L!#Jn;c!#Jn;c!#<0Sc!#<0?c!#<0;c!#<0$7p+023!{r:cO4!{o:cO!#_d:c!#Gy;!sZ$`!s@;!{c9c!#=4;!u6%!4B/$k!{]:c!{]<c!#=4BcO5!s^8p!#SY$f5OPg02`CS:M!yc0:K!yc,Ng02`]S:OQ1>!s^$O2O2g02a=Q10g02bVS:!0\B$!6|7$!s/~!s/@!7Du$1Q1qQ:Pf?!#Fp%!#Ic5!/>o$!#Ii-!#Fr$!#H#-53!0|5'2S:!0qu$!sD1!#HE>!#HS12!7L\/5!#K#^!7Kh'Op+04`g02c]S:R!u]$!}l$4_Q2zf!&/v/Q!&dt&f0Q2UQ:Hg02e6S:SQ2\Q2\O2S:TQ:S!#<[$:TO2S:UQ7C!#3$854O4!~p;5!/;~;5!/;~S5!/;~?5!/;~;!t8$!1+6&D!~p9!sd$!x=%!xI%!#7m754O4!x71!sZ,3x!#3X8!sZ6!#8T7!tP$!#4$7!tj%J!sZ<`!s@;!#4$75!/>D;!vF&1\p+02<!#3f85!/>0B54O5Q!#:G-T!#:G,Q!#:B$!#:'$TO3O!4cP%J!&pi,f0Q2o!#C|$28!#E_%0!#C|-lp!4/D&H!&bD&!7Of3Q2UQ3BO!7NO$S:Vp+051f!#Vp&_!#;>$!s8-G!tG$O!7`m&0!#TU$2cO4O2S:WO!$jE'pB0129!s-&O!s-&P!s-&Q!s-&R!s-&S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&!%gd%2[!s-&\!s-&]O2i3A3ms'pB013A!#W|~!#W|~!#W|:d!#W|Ec!#W|Fb!#W|-`!#W|3_p!#Pi%4]!#W|/c!#W|$!#XC,p!#X3:!#W|J!#p52!#7C$P!#W|%O!#W|%!5sI,g02eSQ2!6:R&\!u0,!#6v;4dO4S:!0/a;4d!#Bk;d!#BkSd!#Bk?d!#Bk;d!#6y$8p+024!#Bk9!sd$U!s@;!#Bk8d!#BQ;d!#BQ;d!#BQ;!tt%!#3[$l!#B79d!#B7Bd!#5O1D!#5O:D!#5O&!$>{$p+01\f{fwg02g1S:YQ:MQ:NQ!#B<'DO2S:ZO2Q1QQ6Ug02gXS:[Q:ZO1S:\O2S:]g02h8S:^g02h]S:_Q1C!sl$[Q1Qg02i<S:`Q:NQ6UQ3vQ1C!18[$:aQ:ZQ:\!s:&:\O2O<f0O4S:bQ!s{$i^S:c!tX,EO2S:dO1S:e!14/%:[Q:d!#AH$fQ6VQ6YQ6[Q6^Q6bQ6dQ6eQ6hQ6iQ6kQ6lQ6nQ6oQ!14v+!14U-3p!14-1!13a-!sC%!s1$6zQ6mQ6{Q6gQ6|Q6]Q1CQ1`Q!12Z02jCS:gQ1Cf!tj$hQ!12Z%Q71!10t6Q!12<8Q77Q1CQ7;g02jaS:ig02kHS:!+eT$5O2S:kO4Q7<O7S:l!12&&Q:lO8Q7=Q7?pB212d!s+$e!s+$fi3B4__x1pB013BQ1C!0pw$f0O2S:m!s3&1!#[=&pB113Bf0!4p}$3QO2!sl$!10'$i!1,d$!1-%$pB012l!s+$!1/P=!1-l$!sL$!0p|$!1/@C!s+$!1/5%!s+$r!tD-s!tV-ti3C4cst!sF$3Ci3D2L!sj$3DQ!ye$Q:eQ!y;di!y;?i!y;BC!yA9kkS:n!{g$!yG$2O2S:of1!s5&3O2O4S:p!yX_g02lIS:q!t3$kQ!yV&4!#Jk'rO3S:sg02llS:t!sF&2!sF,u!y{+v!y{,v!y{=!ys%i3E4__x!%n6$Ei3F4__x3!s4$F!v--QQ1sf0!|6%w!8--'sf1!v$%xf3!zL1!s+$E!s+$F!#A`&3g!z`&cO!15W$!z`~!z`]p!zX$p!zRsq!zR?q!zRE!zO1Q!zJ&of1Q!1@L%O4S:y!#4p_:sQ:ig02mSS:zQ1CQ79Q13Q3cO1O3S:{!yv+|!yv,|!yvC!yn%!u<&2BQ:wQ3eO2!s1$x!1J?,!yM/f0!yB,PO3p!yB~!yB~!yB\6t!yB>!sC%!#;'KQ!#:ta:kQ:iQ!x}/2>!x}%}!x}+~!x}+!#;~XQ:tQ!#;i+;0!1Fm+2n6S;!sz9;0Q:~O7O8!z?C!z6%f0!1Lg$;!1RO%f1O2S;!#O>$!s6$2O2S;4Q2Bf2!5Pn%!zV+!#<Q/\f9f:!zR~!zRpp+04cQ43Q:X!#eq$<!#hH9d!#cq;d!#cW;!#G6%h!1Od&!#T$$4@!#P`$+04`!#Pe$!#Mj0!#Pj/!#MfI!#Q:_!$?5?p+04!tz$?p+04;!}zm1Q!#;:$:S!1Z$%2hO1S;5O!y~$6!~?>!sC%!#@/C]Q6}g02nZg02oFS;!#?$%ooS;8Q1CQ34O2Q!s<$Q!s7&2Q3!1FU$!s6&3O2O3O3g030XO2!#3?&O3S;9!#3D+!#@`_!1R0%3aO2!~B2:!#39_:kQ:tg031DS;;!s7$rQ:uO3!t,+<!#4@`!u+$;5O2S;=!u/$!#B9';>!t$,!tpDQ!tk+;=!tk+O8!#4aD!#;z$p!#Bb43af0O2S;?!8BU$:Sf2f3!yi%@Q1QQ;5f4O2S;AQ1Qf3Q:Sf4!u>$!#4{3!#C-;8stack_ofg031gS;BO1Q2c!{2$p+03hp,5HlenEp,3HsdO!1Qh$!#CN~!#CN~!#CNVf!#CN>f!#=2~!#=2:!#Bv';C!z[+;C!#;]K3eO2S;DQ2Bf1!#Bn3f0Q2cp+03d!#Pc~!#Pcbp!xY-f1f2!#7mm!s/$1Q!#oX&O2S;E!#7c>E!xps!#AE+Q!#A@<!#4:E!#6{'O7!y1G4JQ11Q;3Q1Qf1!8?o$!#A@4:!y'~!y'p!#Hjmw!#Hj>w!xltC!#:hB!y6H;C!#GPJ;D!xc$1Q!#G2&!1NO&!#9/2f!#p}$f4f5!#N`~!#N`~!#N`\1QQ:T!1oY&;F!~o?F!#U1T!#Tt`!#Mf%r!~M&!#@>H!#@8%kQ:kO3S;G!si0!#U9O;3!v<$S!#3<$f2!#U68!$<~'!yS~!yS~!ySa!#Q%$Ap+04!6=~$!s0$!#Q+%!yb>!s_-53!s_'53!s_-!#4%o!#cHV3!xv%:}!#Ih1Q:~O7S;H!#4Z+H!#4<F!uh'f0O2Q;2O2S;I!s;,1!uz$f1!#T^2!#4L$+05:p+040!#:C~!#:Cnp+03cp$1IQ:PQ!$50~!$50~!$50=!22?+2S;J!$5024!$50~!$50LaQ!$5'/`!$5'1S;K!$5-5Q:TQ!$4i>5!$4i=5!$4i;5!$4iS5!$4i?5!$4i;5!#|n$Ip+02!08K9!sd$!wv%!x&%!$4i85!$4i9;J!$4i<5!$4iI5!$4i;5!$4i;5!$4i;5O!$4i:!s@$F!vF=1]p!2<>$!sd=!$4i>5!#~@1U!#~@:U!#~@&Q!$4i;9!$4i%1!$4i-mp!5=4&I!$4i,!$4M$2!$4M3!s8%!$4++S;LO!$4/~!$4/?pB013A!2$T$!#5T~!#5TU@Q!~Y$!v<~!v<B!$76~!$76~!$76:!'n?E4!'n?F4ef2ORf0!xdj!yBgB!#;pa6!#;p-M!#;p2!/4rAS;N!#;s~!#;s-c!#;s0b!$IxD!#;pB7!#;p=!0AB;5!0ABS5!0AB?5!0AB;!t8$!1SF&G!#;p97!#;p+M!#;p<7!#;p:M!#;p<7!#;pI7!#;p;7!#;p;7!#;p;7!#;p;!0C`;!vF&1_p!2]?$!sd=!#;p>7!#;p1W!#;p:W!#;p&S!#;p;;!#;p%3!#;p-op!5sn&K!#;p34!#;p34!#;p1!#8W~!#8W8!#56~!#56NC!#56=?!#56E7!#56-O!#5627!#J$~!#J$Ld!#530c!#53d8!#53=8!#53;8!#53S8!#53?8!#53;8!#53$Lp+02!0>B9!sd$!#4W%O!#53<8!#53:O!#53<8!#53I8!#53;8!#53;8!#53;8!#53;8!#53;!vF%1`p+02@!#5398!#53B8!#531X!#53:X!#53&T!#53;<!#53%4!#53,!%Hx$Pp+01L!#5335!#5335!#53~!#53E!#F\~!#F\~!#F\:!+&=E4!+&=F4if6!#F\~!#F\>!#8C0E!#8C=A!#8CE9!#8C-P!#8C29!#8C~!#8CLf!#8C0e!#8Cd:!#8C=!0Cu;5!0CuS5!0Cu?5!0Cu;!t8$!1Tc&J!#8C9:!#8C+P!#8C<:!#8C:P!#8C<:!#8CI:!#8C;:!#8C;:!#8C;:!#8C;!0F;;!vF&1bp!2<`$!sd=!#8C>:!#8C1Z!#8C:Z!#8C&V!#8C;>!#8C%6!#8C-2p!5SN&N!#8C37!#8C37!#8C~!#8C?!#4z~!#4zEF!#4z=Bf>!#4zC:!#4z-!$wK3!/FbAS;R!#4}~!#4}-g!#4}0f!#4}d;!#4}=;!#4};;!#4}S;!#4}?;!#4};;!#4}$Op+02!0@x9!sd$!#4I%!$w+=;!#4}:!$w+=;!#4}I;!#4};;!#4};;!#4};;!#4};;!#4};!vF%1cp!2Jg$!sd=!#4}>;!#4}1[!#4}:[!#4}&W!#4};?!#4}%7!#4}-!#U'$p+01O!#4}38!#4}38!#4}~!#4}=!#F:~!#F:~!#F::!+?GE4!+?GF4mf:!#F:~!#F:5!#850H!#85=Df@!#85C<!#85-S!#852<!#F1~!#F1Li!#820h!#82d=!#82=!0FS;5!0FSS5!0FS?5!0FS;!t8$!1Ul&M!#829=!#82+S!#82<=!#82:S!#82<=!#82I=!#82;=!#82;=!#82;=!#82;!0Hq;!vF&1ep!3_o$!sd=!#82>=!#821]!#82:]!#82&Y!#82;A!#82%9!#82-!#{K$p+01Q!#823:!#823:!#82~!#827!#4i~!#4i<I!#4i=EfAf=!#4iA=!#4i-T!#4i2=!#4i~!#4iLj!#4i0i!#4id>!#4i=>!#4i;>!#4iS>!#4i?>!#4i;>!#4i$Rp+02!0CS9!sd$!#45%T!#4i<>!#4i:T!#4i<>!#4iI>!#4i;>!#4i;>!#4i;>!#4i;>!#4i;!vF%1fp!2Jm$!sd=!#4i>>!#4i1^!#4i:^!#4i&Z!#4i;B!#4i%:!#4i-6p!&]V&R!#4i3;!#4i3;!#4i~!#4i5!#Em~!#Em~!#Em95!+U{E52!#EmE51f>!#Em~!#Em+!#7y0K!#7y=GfCf?p!#7y@?!#7y-U!#7y2?!#7y~!#7yLl!#7y0k!#7yd@!#7y=!0I-;5!0I-S5!0I-?5!0I-;!t8$!2;>&P!#7y9@!#7y+U!#7y<@!#7y:U!#7y<@!#7yI@!#7y;@!#7y;@!#7y;@!#7y;!0KL;!vF&!&F{$H!#7y9!0K8B5@!#7y1`!#7y:`!#7y&\!#7y;D!#7y%<!#7y-8p!5\A&T!#7y3=!#7y3=!#7y~!#7y/!#4X~!#4X3L!#4X=HfDf@!#4XA@!#4X-V!#4X2@!#4XQ<!#4Xxm!#4X0l!#4XdA!#4X=A!#4X;A!#4XSA!#4X?A!#4X;A!#4X$Up+02!0F-9!sd$!#3|%V!#4X<A!#4X:V!#4X<A!#4XIA!#4X;A!#4X;A!#4X;A!#4X;A!#4X;!vF%!&bo$I!#4X9A!#4XBA!#4X1a!#4X:a!#4X&]!#4X;E!#4X%=!#4X-9p!&m:'!#4X3>!#4X3>!#4X~!#4X,!#EK~!#EK~!#EK:!0Uk:;N!#Dz$5fB!#Dz~!#7?1N!#7?=JfFfBp!#7?@B!#7?-W!#7?2!/^>AS;X!#7B3>!#7Bxo!#7B0n!#7BdC!#7B=!0K;;5!0K;S5!0K;?5!0K;;!t8$!1tw&S!#7B9C!#7B+W!#7B<C!#7B:W!#7B<C!#7BIC!#7B;C!#7B;C!#7B;C!#7B;!0MY;!vF&!&MT$K!#7B9!0MEB5C!#7B1c!#7B:c!#7B&_!#7B;G!#7B%?!#7B-;p!6<V&W!#7B3@!#7B3@!#7B~12W!#Dlz!#4J0O!#4J=KfGfC!#4JAC!#4J-Y!#4J2C!#DcQ?f;!#4Gu50!#4G0o!#4GdD!#4G=D!#4G;D!#4GSD!#4G?D!#4G;D!#4G$Xp+02!0H;9!sd$!#3k%Y!#4G<D!#4G:Y!#4G<D!#4GID!#4G;D!#4G;D!#4G;D!#4G;D!#4G;!vF%!&iQ$L!#4G9D!#4GBD!#4G1d!#4G:d!#4G&`!#4G;H!#4G%@!#4G-<p!&st'!#4G3A!#4G3A!#4G~12W!#D[~!#D[~!#D[:!0Wg:;R!#D[$9fF!#D[v!#7-0Q!#7-=MfIfEp!#7-@E!#7--Z!#7-2E!#7-Q!/42$!#7-s2!#7-/51!#7-dF!#7-=!0ME;5!0MES5!0ME?5!0ME;!t8$!1u2&V!#7-9F!#7-+Z!#7-<F!#7-:Z!#7-<F!#7-IF!#7-;F!#7-;F!#7-;F!#7-;!0Oc;!vF&!&SX$N!#7-9!0OOB5F!#7-1f!#7-:f!#7-&b!#7-;J!#7-%B!#7-->p!'Qz'!#7-3C!#7-3C!#7-{!#46}R!#46=NfJfF!#46AF!#46-[!#462!/nOAS;\!#493!/[6$!#49s3!#4902!#49dG!#49=G!#49;G!#49SG!#49?G!#49;G!#49$[p+02!0JH9!sd$!#3]%[!#49<G!#49:[!#49<G!#49IG!#49;G!#49;G!#49;G!#49;G!#49;!vF%!&oR$O!#499G!#49BG!#491g!#49:g!#49&c!#49;K!#49%C!#49-?p!&yr'!#493D!#493D!#49y!#D9~!#D9~!#D9:!0YcE5!0YcF5=fJ!#Dbm!#7I0T!#7I=PfLfHp!#7I@H!#7I-]!#7I2H!#DYQ!1^X/p!#7Fk5!#7F04!#7FdI!#7F=!0O{;5!0O{S5!0O{?5!0O{;!t8$!1uq&Y!#7F9I!#7F+]!#7F<I!#7F:]!#7F<I!#7FII!#7F;I!#7F;I!#7F;I!#7F;!0RA;!vF'1p!4Yb$!sd=!#7F>I!#7F1i!#7F:i!#7F&e!#7F;M!#7F%E!#7F-Ap!'W_'!#7F3F!#7F3F!#7Fs!#3}tU!#3}=QfMfI!#3}AI!#3}-^!#3}2I!#3}Q!/^f&!#3}q6!#3}05!#3}dJ!#3}=J!#3};J!#3}SJ!#3}?J!#3};J!|]%^p+02!0L{9!sd$!#3I%^!#3}<J!#3}:^!#3}<J!#3}IJ!#3};J!#3};J!#3};J!#3};J!#3};!vF&2p!2h%$!sd=!#3}>J!#3}1j!#3}:j!#3}&f!#3};N!#3}%F!#3}-!'A;$p+01^!#3}3G!#3}3G!#3}q!#D=~!#D=~!#D=:!0\,:;!'k$$5AfN!#Cld!#6d0W!#6d=SfOfKp!#6d@K!#6d-_!#6d2K!#6dQ!/^z'!#6dp8!#6d07!#6ddL!#6d=!0R,;5!0R,S5!0R,?5!0R,;!t8$!2X4&\!#6d9L!#6d+_!#6d<L!#6d:_!#6d<L!#6dIL!#6d;L!#6d;L!#6d;L!#6d;!0TK;!vF'!s'$T!#6d9!0T7B5L!#6d1l!#6d:l!#6d&h!#6d;P!#6d%H!#6d-Dp!']A'!#6d3I!#6d3I!#6dk!#3lkX!#3l=TfPfL!#3lAL!#3l-`!#3l2L!#3lQ!20,+!#3lo9!#3l08!#3ldM!#3l=M!#3l;M!#3lSM!#3l?M!#3l;M!|L%ap+02!0O,9!sd$!#38%`!#3l<M!#3l:`!#3l<M!#3lIM!#3l;M!#3l;M!#3l;M!#3l;M!#3l;!vF&5p+02U!#3l9M!#3lBM!#3l1m!#3l:m!#3l&i!#3l;Q!#3l%I!#3l-!'FB$p+01a!#3l3J!#3l3J!#3li!#CJ~!#CJ~!#CJ:!0]~:;!'n0$5EfR!#CJ[!#6S0Z!#6S=VfRfNp!#6S@N!#6S-a!#6S2!0+&AS;b!#6V3!/b+'!#6Vp;!#6V0:!#6VdO!#6V=!0T:;5!0T:S5!0T:?5!0T:;!t8$!2:Y&_!#6V9O!#6V+a!#6V<O!#6V:a!#6V<O!#6VIO!#6V;O!#6V;O!#6V;O!#6V;!0VX;!vF'7p!2v|$!sd=!#6V>O!#6V1o!#6V:o!#6V&k!#6V;S!#6V%K!#6V-Gp!'bE'!#6V3L!#6V3L!#6Vc!#3^b[!#3^=WfSfO!#3^AO!#3^-c!#3^2O!#C3QK!#O{,!#3[m<!#3[0;!#3[dP!#3[=P!#3[;P!#3[SP!#3[?P!#3[;P!|;%dp+02!0Q:9!sd$!#3#%c!#3[<P!#3[:c!#3[<P!#3[IP!#3[;P!#3[;P!#3[;P!#3[;P!#3[;!vF&8p!3IQ$!sd=!#3[>P!#3[020!#3[920!#3[&l!#3[;T!#3[%L!#3[-Hp!+Qg'!#3[3M!#3[3M!#3[a!#C'~!#C'~!#C':!0_zE5!0_zF5IfV!#CTR!#6k0]!#6k=YfUfQp!#6k@Q!#6k-d!#6k2Q!#6kQ!/e\'f9!#6kn>!#6k0=!#6kdR!#6k=!0Vm;5!0VmS5!0Vm?5!0Vm;!t8$!2:s&b!#6k9R!#6k+d!#6k<R!#6k:d!#6k<R!#6kIR!#6k;R!#6k;R!#6k;R!#6k;!0Y3;!vF':p!2vO$!sd=!#6k>R!#6k12!#6k:2!#6k&n!#6k;V!#6k%N!#6k-Jp!+m3'!#6k3O!#6k3O!#6k[!#3JY^!#3J=ZfVfR!#3JAR!#3J-e!#3J2!0;VAS;f!#3M3N!#Oq-!#3Ml?!#3M0>!#3MdS!#3M=S!#3M;S!#3MSS!#3M?S!#3M;S!|,%gp+02!0Sp9!sd$!~q&e!#3M<S!#3M:e!#3M<S!#3MIS!#3M;S!#3M;S!#3M;S!#3M;S!#3M;!vF&;p!3&~$!sd=!#3M>S!#3M13!#3M:3!#3M&o!#3M;W!#3M%O!#3M-Kp!+V_'!#3M3P!#3M3P!#3MY!#C2~!#C2~!#C2:!0bG:;b!#Ba$MfZ!#BaI!#640`!#64=\fXfTp!#64@T!#64-g!#642T!#BXQ!/hf'f<f8p!#61kA!#610@!#61dU!#61=!,-O;5!,-OS5!,-O?5!,-O;!t8$!2:g&!,-O9!sd$!#5U%g!#61<U!#61:g!#61<U!#61IU!#61;U!#61;U!#61;U!#61;!,0^;!vF'=p+02]!#619!,0GB5U!#6115!#61:5!#61%21!#61;Y!#61%Q!#61-Mp!+q/'!#613R!#613R!#61S!#39Pa!#39=]fYfU!#39AU!#39-h!#392U!#39QQ!#Nm-!#39_5!#39-B!#390A!#39dV!#39=V!#39;V!#39SV!#39?V!#39;V!{q%jp+02!0Uz9!sd$!~]&h!#39<V!#39:h!#39<V!#39IV!#39;V!#39;V!#39;V!#39;V!#39;!vF&>p!3%o$!sd=!#39>V!#3916!#39:6!#39&2!#39;Z!#39%R!#39-Np!+Za'!#393S!#393S!#39Q!#B<~!#B<~!#B<:S!#B<:f!#B<$Qf^!#B<@!#5x0c!#5x=_f[fWp!#5x@W!#5x-i!#5x2W!#5xQ!2/=&Cf?f;!w9_f7!#5x-D!#5x0C!#5xdX!#5x=!,2#;5!,2#S5!,2#?5!,2#;!t8$!2rD&!,2#9!sd$!#5D%i!#5x<X!#5x:i!#5x<X!#5xIX!#5x;X!#5x;X!#5x;X!#5x;!,48;!vF'@p!3U}$!sd=!#5x>X!#5x18!#5x:8!#5x&4!#5x;\!#5x%T!#5x-Pp!+u9'!#5x3U!#5x3U!#5xK!#3$Gd!#3$=`f\fX!#3$AX!#3$-j!#3$2X!#3$QT!#N7-!#3$_8!<_X%Op+05E!#3$0D!#3$dY!#3$=Y!#3$;Y!#3$SY!#3$?Y!#3$;!,:Y$!2F_$!0X+9!sd$!~L&j!#3$<Y!#3$:j!#3$<Y!#3$IY!#3$;Y!#3$;Y!#3$;Y!#3$;Y!#3$;!vF&Ap+02a!#3$9Y!#3$BY!#3$19!#3$:9!#3$&5!#3$;]!#3$%U!#3$-Qp!+^6'!#3$3V!#3$3V!#3$I!#Ar~!#Ar~!#Ar:!0f9E5!0f9F5Ufb!#BC7!#680f!#68=bf^fZp!#68@Z!#68-k!#682!,?dAS;l!#6;3!2/h&FfBf>!w\_f:f6!#6;+G!#6;0F!#6;d[!#6;=!,69;5!,69S5!,69?5!,69;!t8$!2U~&!,699!sd$!#5_%k!#6;<[!#6;:k!#6;<[!#6;I[!#6;;[!#6;;[!#6;;[!#6;;!,8L;!vF'Cp!38,$!sd=!#6;>[!#6;1;!#6;:;!#6;&7!#6;;_!#6;%W!#6;-Sp!+y6'!#6;3X!#6;3X!#6;C!~r?g!~r>cf_f[!~rB[!~r/m!~r3[!#B+QW!#N0-!~o`;f7f3!~o'H!~o1G!~oe\!~o>\!~o<\!~oT\!~o@\!~o<!$OR$!2}k$!0Zb9!sd$!~;&m!~o=\!~o;m!~o=\!~oJ\!~o<\!~o<\!~o<\!~o<\!~o<!vF%!}:%d!~o:\!~oC\!~o2<!~o;<!~o'8!~o<`!~o&X!~o/Tp!$gI&0!~o4Y!~o4Y!~oB!#A|~!#A|~!#A|:!,Xi:;l!#AS$Yff!#AS-!#5V0i!#5V=efaf!+&#/!#5V5]!#5V-n!#5V2]!#5VQ!07i'fEfA!w#_!20O%!#5V%J!#5V0I!#5Vd^!#5V=!,9>;5!,9>S5!,9>?5!,9>;!t8$!2UM%2!,9>9!sd$!#4z%n!#5V<^!#5V:n!#5V<^!#5VI^!#5V;^!#5V;^!#5V;^!#5V;!,;S;!vF&!65K$f!#5V9!,;9B5^!#5V1>!#5V:>!#5V&:!#5V;b!#5V%Z!#5V-Vp!+w<'!#5V3[!#5V3[!#5V;!~^6j!~^>ffbf^!~^B^!~^/o!~^3!0]NAS;p!~a4Z!#M+-!~a`!$d6$2!~a%K!~a1J!~ae_!~a>_!~a<_!~aT_!~a@_!~a<!,AU$3!z-$!0\l9!sd$!~,&o!~a=_!~a;o!~a=_!~aJ_!~a<!,C<;!sZ%`!s@;!~a9_!~a<!vF%!6A3$g!~a:_!~aC_!~a2?!~a;?!~a';!~a<c!~a&[!~a/Wp!+~E'!~a4\!~a4\!~a:!#A1~!#A1~!#A1:!0jZ:;p!#A1$]fj!#A1$!#5H,l!#5H=hfdf`p!#5H@`!#5H-q!#5H2`!#A$Q\!0U?+fD!vv_!20Q'Op+05M!#5E0L!#5Eda!#5E=a!#5E;a!#5ESa!#5E?a!#5E;a!#5E$5p!53-$y!sd;!#4i%q!#5E<a!#5E:q!#5E<a!#5EIa!#5E;a!#5E;a!#5E;a!#5E;a!#5E;!vF%!'q;$i!#5E9a!#5EBa!#5E1A!#5E:A!#5E&=!#5E;!,@\%2!,@\-!4k]$9p+025!#5E3^!#5E3^!#5E3!~M,m!~M>ifefa!~MBa!~M/r!~M3a!~MR]!#LQ-!~M`!21l&!~M$N!~M1MQ2zf1!~M91!~MIb!~M>b!~M<b!~MTb!~M@b!~M<!$KB$!2`K$!,Ck9!sd$!}q&r!~M=b!~M;r!~M=b!~MJb!~M<b!~M<b!~M<b!~M<b!~M<!vF%!6<3$j!~M:b!~MCb!~M2B!~M;B!~M'>!~M11!~M,f!~M&^!~M/Zp!$bb&6!~M4_f1!~M2!s8,G!t'$O!,-i&1!#?5$!,-i$!~i+!#A&~!#A&~!#A&9!0qTE5!0qTF5afn!#AS$qQ:Pfo!#5~=kfgfcp!#5~@!;qf+2!#5{2c!#5{Q_!0cC+fG!w>_!21?'Op+05P!#5{0OQ2zf!8VH/Q9`Q:P!u~>lfhfd!u~Bd!#8~-s!v%3d!v%R`!#DO-!v%`!2&G&!v%$Q!v%1PQ2zf!4'e,Q:P!}r,5!#9#Hf!#9#=f!#9#;f!#9#Sf!#9#?f!#9#;!$B,$!2XC$6!#9#9f!|U2e!x:/t!#99<f!#99:t!#99<f!#99If!#99;f!#99;f!#99;f!#99;f!#99;!vX%!'ZY$n!#999f!#99Bf!#991F!#99:F!#99&BOJO4S;u!zH0!#9<&j!#9<%b!#9<-^p!$M3&:!#9<3cf5!#9<1!s8,H!#95%5!#954S;v!#98~!#98~!#98<!+/9E5!+/9AS;wO4S;x!|4$f1OR!+FT&013A!wx,4!#3BHe!#3B=e!#3B;e!#3BSe!#3B?e!#3B;e!#3B$9p+035!#3B9e!#EC+s!#30<e!#30:s!#30<e!#30Ie!#30;e!#30;e!#30;e!#30;e!#30;!vF%!6<C$m!#309e!#30Be!#301E!#30:E!#30&A!#EC04!#3,+i!#3,%a!#3,-!+AN$p+029!#3,3bf4!#3,1!s8,G!t'$!#EC'4!#EC711Q;uQ;v!#3:~!#3:i!}t&!#@~=nfjffp!#@~@f!#C~0;w!#@R3!23r&RfNfJ!uG_!24Z'Op+05S!#@R0RQ2zf6!#CU,R!17#&f7!#44Hh!#44=!7:o;5h!#44S!7:j?5!7:j;!t8$!34`&8!#449h!#7m1g!#@P-y!#4F<h!#4F:y!#4F<h!#4FIh!#4F;h!#4F;h!#4F;h!#4F;h!#4F;!vX%2Pp!3mK$!sd=!#4F>h!#4F1H!#4F:H!#4F&D!#4F08!#4F+m!#4F%e!#4F-ap!$K^&=!#4F3f!>'7$!#4F,!s8,G!t'$!#4F'8!#4F4!tR,9!tR,n!tR&f!tR/!'s~$p+02>!tR4g!>+W$!tR-!s8,d!tK&9!tK3!#Ar~!#Ar~!#Ar:!+&OE5!+&OAS;z!#T/$!$0J>rfnfjp!#6y@j!#6y1z!#6y3f!#6{-!vb_!1z2'Op+05W!#6y0VQ2zf:!#6y7;!z-+30!z-&h!z-/dp!$94&@!z-4jf<!z-2!s8,!{Z$<!{Z+<!z54!so/kf=!so2!s8,!so$=!so+=!so1!z|~!z|~!z|=!'k9E5!'k9AS;{!z|%!#jw>vfrfnp!z|An!z|2{!z|4j!z~/!vb_!$+}&!z|%[!z|1ZQ2zf>!z|2!yR+mf?!yR2nf@!yR/@!yR+@!yR2!s[/ofA!s[/A!s[+A!s[/!z,~!z,~!z,<6!'SQE62!z,C|!z,$61!z,>zfvfrp!z,@62!z,2|!z,4n!z//!vb_!$4-&!z,%_!z,1^Q2zfB!z,3!y>&61fC!y>/D!y>+D!y>0!sG+E!sG+E!sG,!y]~!y]~!y]=!4jPE6!+\\C}!y]%5!y]>~fzfvp!y]A6!y]2}!y]4r!y_/!vb_!#MI&!y]%!+][05bQ2zfF!#<b2!#]`&H!x{,g033hS;~Q2]!u9&!+@p-<0g034DS<1!wS$!+zi$q!sR%!+y5$Q<1!0@C,f2f1O3O1S<!-P%'!s@'1f0O3O!se-2f1!se&!sQ%S<3Q<2!sF,3f2!sF0g034d!tC%f0!+zT/!s-%0i3G1ypB013GpB012FS<4!u,&<!-L6$!>R$$FS<5f!|]$!+5W'p+04o!,'J%pO4!tS&<1Q<0O3Q6S!s4&!+i5~!+i5~!+i5;6!0W?E6!0W?AS<6O4S<7!vo&!|M;p!-yE,p!|S:f0Q2DQ<6!|C4w!1Vv'cf_!v[_!#sA&!|C%h!|C1gQ2zf!8>@-Ri3H1b!yi$HQ9`!|2,!+<$-<8Q2]!#FN%K!#VIG6<!#VI<6!5Si;6!5SiS6!5Si?6!5Si;!t8$!2=J&!5HD9!sd$!w{-!#V676<!#V68f0!#V5;!sY6!#V57!tN$!#V57!th%J!sZ<`!s@;!#V576!5V,;!vD&2dp!2r,$!sd=!#V5=6<!#V51\!#V5:\!#V5&XOJ!-PL$3HfBQ<1f0!-PI&!=jc$!z=E!+A4=6!+A4;6!+A4S6!+A4?6!+A4;!t8$!2'm&!+A49!sd%O!s@;!yq9!sZ$U!s@;!yc9!+@X;6!+@X;6!+@X;6!+@X;!uj&!,Pt$!+@X96!+@XB6!+@X12!+@X:2!+@X&2!+@X$!-%~32\O2S<9O!-%~%Q:[Q<9O1S<:O2S<;Q:^Q!-%o0Q!-%j':aQ<9Q<:!-%_%<:O2O<p+01IO4Q<;Q!-%Z,2]O2S<<O1!-%W+<<O1O2!,?@a!-[a$DQ:TO3S<=!,?2=!sC%!,>nX!,ETA7:Q;GO!,>6%!,=yD!u&+Sf0f0!0Ik%!,Pq&O1!sV$!,DL~!,DLh<=!-vG%:TQ!-^U&fM!#4D$f0!-Fd&f0O2!#4L<>O4S<>!#4O;!+/f;6!+/fS6!+/f?6!+/f;!t8$!1~/&!+/f9!sd%O!s@;!#4O8>!#4O;!+/2;6!+/2;6!+/2;6!+/2;6!+/2;!uj&2fp!2Sx$!sd=!#4O>!+/212!+/2:2!+/2&2Z!#;4&2bf1!-1s$!#;4&L!#;4%!|D$!#al%DO2S<?!ys=!+DC=6!+DC;6!+DCS6!+DC?6!+DC;!t8$!2+t&!+DC9!sd%O!s@;!yp9=!yp<!+Cg;6!+Cg;6!+Cg;6!+Cg;6!+Cg;!uj&2ep!4]]$!sd=!yp?!+Cg12!+Cg:2!+Cg&2!+Cg$9`Q23g035ES<@!t-3!#F+$!#M9&45Q<>O1!09~0!-m/7!#3_$i3I!s_$n0113I!#ME+A!sH%5Q23!#P]~!#P]~1f0!#P;9!'3TAS<B!#Y_$=!#P8@!/3<&p!#P84<BO2!#`a$!#Y@&!uu_!#gf&!#Ow$k!#Ow0jQ2zf!/yX-RpB012_Q<A!/3&$4Y!<%c86!0lO&!9kU'!-fp96@O4S<CO1S<!vU$BQ<D!<TG&!sf05Q!sL%E!#Br$<E!:GC>!s|%FO2S<G!sq29g036]S<HO1Q7C!s{&I!s{&IQ<H!sV&g038;S<J!#6&9!t/$K!0=W$<J!#659!+5J$!u=/<!>TC$Q<F!u[5;!>iy$<L!#5q9!tA$M!tx&M!sV$!<UG<3cO!<UA6<N!tC'<!+s+9!u',<J!#6J9!uM5!#6>8!u#$O!ug&O!,gi%!t$&!#6V8!tJ/!#6^8!sH/!#6f8!sH0F!t4Db!uXJc!uX<P!uX&P!uX-!#FM$!-jn76!+9<+2^Q<!0,k,;!#365!#id$<J!#8e9!tw5!-}LD!u+%QO3S<!>%L$Q<R!<#K,9O1S<SO2S<T!}<4!#8H/!si%!8a2%<UQ!|y1!sY'!0K]/!sY%!8==%<VQ!t1&!0KT'<K!0O{'Q!<`zBp+06!9WC%!~g>AO4S<WO2S<XO!#ei%!tr%!tB,!9?4%!w{'!0KUF6!1'F%!tI$!x9'!#3/8A!/+8$2S<Y!xP'Q2<!#[$1<WO!:Tv/!0qA7!yO$!tr8!17x7!tr5<Y!xR'!y}4!tP41!#;9$CQ11Q:mQ!<$#,<ZQ1R!tG&!#D2@!1$Y$<[!{&%2B!u,&<[O2Q<SO2Q<J!#Br9!{=$O2!s$QQ!,t]$1Qf2Q<XO!,j&$1!#9wCBO4O1S<\!zS&\!#9t9!sc9CO4S<]O1S<^!{n&^!zM@!sV$_O2S<`!t329Q!#:1'!sv$a!sv&a!#:1+Q!#:+;!s}$b!#:+AC!#:+4_!uk&_!uk4!#9|;!t9$!8lj%<cQ!#9GEC!#9GCC!#9GI!tJ$!8m,%<d!#9GFC!#9GCC!#9GCC!#9GCC!#9GCC!#9GI!uX$!-LF%<e!#9GIC!#9G/e!#9G_C!#9GV!u+$fO3S<!;q'%<gQ!#94C!sV$h!y_&hQ!{w1!#948!sY$i!t1&i!#944b!#94PDO4S<jO3S<k!}k@!sN$lO2S<m!#9::_!#9:UD!#9:K!tO$n!#9=%o!#9==l!#9=FC!#9=P!tu4<o!#9==l!#9=6!#9%L!1%v$<p!#9%2p!#9%CC!#9%Z1!#83C!wE$qO1S<r!zm&rQ<mO!#7f;!sQ$s!sQ&s!#7f0<n!#7LAD!#7L4l!{X&l!#7LL!u%$t!tQ&t!#7LFD!#7LCD!#7LI!tJ$u!u&&u!#7LFD!#7LCD!#7LCD!#7LCD!#7LCD!#7LI!uX$!:Ro%<v!#7LID!#7L/v!#7L_D!#7L@!#5'$w!to&w!#72D!sV$x!yE&x!{C2!zF+!:jc%<k!#6x4n!#6xPE!#I-CEO4S<yO2S<z!#6r:l!#6rUE!#6rKE!#I-'{!#6o=y!#6oFD!#6oP!tr4<{!#6o=y!#6o`!1-p$<|!#6o2|!#6oCD!#6oT!yb+f6!z&$f6Q<zO!#Hw2!#7,:FO4O1S<}!ze&}!yV@F!$Kp/!#7I2!t/9GO4S<~O1S=!z&$QQ=0!#HKFGO4S=1!#7}AG!}h4!u-9!ss$!|j$BQ=2!#8?L!s^$3!u,&3!#8?FG!#8?CG!#8?I!tJ$4!u&&4!#8?FG!#8?CG!#8?CG!#8?CG!#8?CG!#8?I!uX$5!uX&5!#8?IG!#8?-=5!#8?_G!#8?@!#6d8!u+$6O3S=7!u1&7!#8YC!sV%8!y_&8!|r&=2!|[1!sa'!#89/!sa%9!t9&9!#8s3=1!#8sPHO4S=:O3S=;!~I@!sN$<O2S==!#8y9=2!#8yUH!#8yK!tO$>!#8|$=?!#8|<=<!#8|FG!#8|P!tu4=?!#8|<!tP3!#8|R!104$=@!#8|1=@!#8|CG!#8|Y!#7`H!wH$AO1S=B!zx&B!#7`0=>!#7FAH!|o4=!9A\%=<!#7+L!tV$C!tQ&C!#7+FH!#7+CH!#7+I!tJ$!#pR%=D!#7+FH!#7+CH!#7+CH!#7+CH!#7+CH!#7+I!uX$E!uX&E!#7+IH!#7+/E!#7+_H!#7+@!#4[$!#r@%=F!#6jD!sV$G!yE&GQ==O!#6b5=!<l8%=;!#6P4>!#6PPI!#HECIO4S=HO2S=I!#6J:<!#6JUI!#6JK!tO$J!#6J%K!#6J=H!#6JFH!#6JP!tu4=K!#6J=H!#6J`H!#6J$L!#6J2L!#6JCH!#6JR!yc+!?y7$Qf:Q=IO!#HF/!#6`BJO4O1S=!#yu%=M!#G?FKO4S=N!#6wA!sK$O!|e2!z[9!sQ$!#vl%=P!#7<L!s^$Q!u0&Q!#7<F!sX$R!#7?A!sK$S!#7BG!sQ$T!u0&T!#7BF!sX$U!#7EA!sK$V!#7HA!sK$W!#7KA!sK$X!#7NAK!#7NI!ss$Y!ud&Y!#7NI!s[$Z!#7Q,Y!#7Q_!su$[!#7T>!#5y8!s^$\O3S=!;ZY%=]!#7nD!sV$!#r_%=!#r_&=P!}3-!sa-!#GZ0!sa$!#q=%=_!#804N!#80PLO4S=`O3S=a!#86?!sN$bO2S=c!#86:P!#86UL!#86K!tO$d!#86%e!#86=b!#86FK!#86P!tu4=e!#86=b!#86`!yh$fO3S=g!#892g!#89CK!#89V<JQ=d!#6uA!wF$h!|-2=!>H|$Q=b!#6[L!so$i!{b&i!#6[F!sX$j!#6[A!sK$k!#6[G!sQ$!#jB%=l!#6[F!sX$m!#6[A!sK$n!#6[A!sK$o!#6[A!sK$p!#6[AL!#6[I!ss$q!ud&q!#6[I!s[$r!#6[,q!#6[_!su$s!#6[>!#42$t!tu&t!#6AD!sV$u!y]&uQ=cO!#695=a!sw&a!#6#4d!#6#PM!#G1CMO4S=vO2S=w!#5y:b!#5yUM!#5yK!?Mx%2S=x!#5v=v!#5vFL!#5vP!tr4=x!#5v=v!#5v`!yc$yO3S=z!#5v2z!#5vCL!#5vP!ya+f>!z%$f>Q=wO!#G/$!#FE;N!#Qw,!#6K8O!}r4!yi9OO4S=!;:G%={!#6bL!s^$|!|'&|!#6bFO!#VUCO!#VUI!tJ$!<YB%=}!#6\FO!#VUCO!#VUCO!#VUCO!#VUCO!#6PI!uX$~!uX&~!#6PIO!#VU/~!#6M_O!#VU@!#4o8OO4S>0O3S>!-z^$Q>1!#6dC!sV%!sI$QQ>!;m5&={!|'-!sa-!#6D/!sa%!-~m$Q>3!#6~33!zw;!#7=PPO4S>4O3S>5!#7C?!sN$6O2S>7!#7C:{!#7CUP!#7CK!tO$8!#7F$>9!#7F<>6!#7FFO!#7FP!tu4>9!#7F<!tP3!#7FROO!wV$:!#7C1>:!#7CCO!#7CT!#6a;P!|24>6!zK&6!#6GL!w|$;!{f&;!#6GFP!#6GCP!#6GI!tJ$!#gz%><!#6GFP!#6GCP!#6GCP!#6GCP!#6GCP!#6GI!uX$=!uX&=!#6GIP!#6G->=!#6G_P!#6G@!#3_$>!to&>!#6,D!sV$?!yE&?Q>7O!#5}5>!#xf%>5!#5k3!#3#$!#5TLQ!#EkCQO4S>@O2S>A!#5N9>6!#5NUQ!#5NKQ!#Ek&>B!#5K=@!#5KFP!#5KP!tr4>B!#5K=@!#5K`P!#5K$C!#5K2C!#5KCP!#5KN!y\+f!#tf$fBQ>AO!#Ef'!#5a8RO4S>D!{O2!yE9SO4S>!#p@%>E!#5~L!s^$F!{_&F!#5~FS!#5~CS!#5~I!tJ$G!u&&G!#5~FS!#5~CS!#5~CS!#5~CS!#5~CS!#5~I!uX$H!uX&H!#5~IS!#5~/H!#5~_S!#5~@!#4K8!u+$IO3S>!@&H$Q>J!#6@D!sV$K!y_&K!#51%>!<aJ,!sa/!#EG0!sa$!<Y}%>L!#EGIS!#EGRTO4S>MO3S>N!#6w?!sN$OO2S>P!#6w:E!#6wUT!#6wK!tO$Q!#6z%R!#6z=O!#6zFS!#6zP!tu4>R!#6z=O!#6z`S!#6z$S!#6z2S!#6zCS!#6zS!#=['!$m}%>O!#5{L!wX$T!{B&T!#5{FT!#5{CT!#5{I!tJ$U!u&&U!#5{FT!#5{CT!#5{CT!#5{CT!#5{CT!#5{I!uX$!$lX%>V!#5{I!s[$W!#5~,V!#5~_T!#5~@!#3>$X!tr&X!#5dD!sV$Y!yH&YQ>PO!#5\5>!@#w$Q>N!#D~4Q!#53PU!#D~CUO4S>ZO2S>[!#5,:O!#5,UU!#5,KU!#D~'\!#5&=Z!#5&FT!#5&P!tr4>\!#5&=Z!#5&`T!#5&$]!#5&2]!#5&CT!#5&L!yZ+!@Gr$QfFQ>[O!$M51!xv9VO4S>!?If$Q>^!#5ZLWO4S>_!{8&_!#5ZFW!#5ZCW!#5ZI!tJ$`!u&&`!#5ZF!sX$a!#5]AW!#5]CW!#5]CW!#5]CW!#5]I!u%$!#w=%>b!#5]IW!#DZ/b!#5Z_WO!#DZU!u+$cO3S>!$p|%>d!#5tD!sV$e!yb&e!#4e?!t-$!<NK,!s{/!#Dt0!s{$!$ml%>g!#DtIW!#DtRXO4S>hO3S>i!u-@!sN$jO2S>k!#6m:f!#6mUX!#6mK!tO$l!#6p%m!#6p=j!#6pFW!#6pP!tu4>m!#6p=j!#6p`W!#6p$n!#6p2n!#6pCW!#6pQ!#5x@!w8$o!{<&o!#5xFX!#5xCX!#5xI!tJ$!<Co%>p!#5xF!tJ/!#5u8X!#5uCX!#5uCX!#5uCX!#5uI!uX$!$%D%>!$%DJX!#5u/!$%A`X!#5u@!~s%!=as%>r!#5[D!sV$!$rZ%>sQ>kO!#595>!$zb%>!$zb4!~;%!#4hLY!#DQCYO4S>tO2S>u!#4b:j!#4bUY!#4bKY!#DQ'v!#4_=t!#4_FX!#4_P!tr4>v!#4_=t!#4_`X!#4_$w!#4_2w!#4_CX!#4_J!yX+!@Re$QfJQ>uO!#DO-!#4u;ZO4S>!$r@%>x!#4uF[!#4uC[!#4uI[O4S>!>v4$Q>y!#4uF[!#4uC[!#4uC[!#4uC[!#4uC[!#4uI!uX$z!uX&z!#4uI[!#4u/z!#4u_[O!#ClU!u+${O3S>|!u1&|!#57D!sV$!$q:%>!$q:@!t-$~!zy-!s{-!#Cl0{O3S?0!tS%?0!#ClI[!#ClR\O4S?1O3S?2!u-@!sN$3O2S?4!#60:~!#60U\!#60K!tO$5!#63$?6!#63<?3!#63F[!#63P!tu4?6!#63<!tP3!#63R[O4O3S?7!#631?7!#63C[!#63N!#5;;\!#5;C\!#5;I!wz$!=^A%?8!#5;F\!#5;C\!#5;C\!#5;C\!#5;C\!#5;I!uX$!$r=%?9!#5;I\!#5;-?9!#5;_\!#5;@!~9%:!to&:!#4yC!sV%!$+|%?;Q?4O!#4W5?2!sw&2!#4E3!}Y%!#4-L]!#C2C]O4S?<O2S?!$ty:?3!#4$U]!#4$K!@+|%2S?>!#3}=!$tvG\!#3}P!tr4?>!#3}=!$tva\!#3}$?!#3}2?!#3}C\!#3}H!yV+fN!yv$fNQ?=O!$E?+!#4;7^!#4;C_!#4;I_O4S?@!zw&@!#4;F_!#4;C_!#4;C_!#4;C_!#4;C_!#4;I!uX$A!uX&A!#4;I_!#4;/A!#4;__O!#BPU!u+$BO3S?!=`:%?C!#4UD!sV$D!#4U%D!#3F?!t-$!#}4F!s{%!$tY%?F!#BPI_!#BPR`O4S?GO3S?H!u-@!sN$IO2S?J!#5N:!#}4V`!#5NK!tO$K!#5Q%L!#5Q=I!#5QF_!#5QP!tu4?L!#5Q=I!#5Q`_!#5Q$M!#5Q2M!#5QC_!#5QL!#4o;`!#4oI!wV$!#vG%?N!#4oF`!#4oC`!#4oC`!#4oC`!#4oC`!#4oI!uX$!$$D%?O!#4oI`!#4o/O!#4o_`!#4o@!}m%!$vl%?P!#4UD!sV$!$vd%?QQ?JO!#435?!$5M%?H!#B+4!%l&Qa!#B+CaO4S?RO2S?S!#3\:I!#3\Ua!#3\Ka!#B+'T!#3Y=R!#3YF`!#3YP!tr4?T!#3Y=R!#3Y``!#3Y$U!#3Y2U!#3YC`!#3YF!yT+!@kT$QfRQ?SO!#B&+!#3o7b!#3oIcO4S?!$,}%?V!#3oFc!#3oCc!#3oCc!#3oCc!#3oCc!#3oI!uX$W!uX&W!#3oIc!#3o/W!#3o_c!#A`V!u+$XO3S?!%#/%?Y!#41D!sV$!1J[%?Z!~z@!t-$!3?j-!s{-!#A`0!s{$!%r<%?\!#A`Ic!#A`RdO4S?]O3S?!%r_@!sN$_O2S?`!#5&:[!#5&Ud!#5&K!tO$a!#5,%b!#5,=_!#5,Fc!#5,P!tu4?b!#5,=_!#5,`c!#5,$c!#5,2c!#5,Cc!#5,K!#4K@!w2$!$&`%?!%t^Gd!#4KCd!#4KCd!#4KCd!#4KCd!#4KI!uX$!%t^%?!%t^Jd!#4K/!%t^`d!#A<A!}I$!@?&$Q?f!#41D!sV$g!#41%gQ?!%tD7?!$6h%?^!#A<4a!#3>Pe!#A<CeO4S?hO2S?i!#38:!%t+Ve!#38Ke!#A<'j!#35=h!#35Fd!#35P!tr4?j!#35=h!#35`d!#35$k!#352k!#35Cd!#35D!yR+!@t{$QfVQ?iO!$=q1!#3K8fO4S?!%/E%?!%/EGg!#3KCg!#3KCg!#3KCg!#3KCg!#3KIgO4S?m!uX&m!#3KIg!#3K/m!#3K_g!#@pV!u+$nO3S?o!u1&o!#3eD!sV$p!#3e%p!~V@!t-$qO!#9b/!#@p8!s{$!$-b%?r!#@pIg!#@pRhO4S?sO3S?t!u-@!sN$uO2S?v!#4^:q!#4^Uh!#4^K!tO$w!#4a%!%0I=?u!#4aFg!#4aP!tu4?!%0I=!tP3!#4aRg!#4a$y!#4a2y!#4aCg!#4aH!#3i;h!#3iCh!#3iCh!#3iCh!#3iCh!#3iI!y&$!$'g%?!$'gJ!'Nk-Q?!$'g`h!#@6A!|g$!%2y%?{!#3OD!sV$!%2q%?|Q?vO!#@66!%<o%?t!#@64w!~\Qi!#@6CiO4S?}O2S?~!~V;u!~VVi!~VLiO4S@0!~V%@1!~V>}!~VGh!~VQ!tu4@1!~V>}!~Vah!~V$@2!~V2@2!~VDh!~VC!yS+!@}n$QfZQ?~O!#ZK'!~l9j!~lDk!~lDk!~lDk!~lDk!~lJkO4S@!%4z%@3!~lJk!~l/@3!~l`k!#?WV!u+$!xg$!%$@%@5!#3-C!sV%!&&L$Q@6!}w@!t-$!=>T-!s{-!#3$/!s{%!$/R%@8!#?WIk!#?WRlO4S@9O3S@:!u-@!sN$!~S$<!#4#9@7!#4#Ul!#4#K!tO$=!#4#%!$&V=@;!#4#Fk!#4#P!tu4@!$&V=!tP3!#4#Rk!#4#$!$&V2@!$&VDk!#4#F!#3E;l!#3ECl!#3ECl!#3ECl!#3EI!x^$!$&|%@@!#3EIl!#3E/@!#3E_l!#3E@!|C%!$&;%@A!#3'D!sV$!%|$%@BQ@<O!~a6@!$6X%@:!~O4!{c%!~8Mm!#?3CmO4S@CO2S@D!~2;;!~2Vm!~2Lm!#XC&@E!~/>C!~/Gl!~/Q!tr4@E!~/>C!~/al!~/%F!~/3F!~/Dl!~/A!yN+!A0A$Qf^Q@DO!#?-'!~E9n!~EDo!~EDo!~EDo!~EJoO4S@!%47%@G!~EJo!~E0G!~E`o!#>dV!u+$HO3S@I!u1&I!~_E!sV$!$VR$Q@J!}P@!t-$K!xS-!s{-!#>d0!s{$!%1w%@!%1wJo!#>dQ70O4S@MO3S@!%1w?!sN%OO2S@!%1w:@K!#3XT70!#3XJ!tO%!%1w%@!%1w=@!%1wGo!#3[O!tu5@!%1w=@!%1wao!#3[$!%1w2@!%1wDo!#3[D!~y;!uY$!~y@!sH0!~y8!sH,!~yA!x:%!%}f%@T!~yI70!~y0T!~y_!tw6!#>@0!{w$!%2~%@U!~_E!sV$!C%E%@VQ@!%-X7@!$77%@!%-X4@!%-XP71!#>@B71O4S@WO2S@!&vw:@!%-XU!tG$!}fI1!#>@'!&vw=@!&vwF!xh$!}cN!tr4@!&vw=@W!}c`!y`$3S@Z!}c3Z!}cC!zB%O!}a>!#>>$b!#>>$bQ@!&vR&!}y<2!}yD3!}yD3!}yJ3O4S@!?s0%@[!}yJ3!}y0[!}y`3!#=tU!u+%\O3S@!&,u%@!&,uD!sV%!&,u%@!$,u?!t-%!>`n,!s{/!#=t0!s{$!%14%@`!#=tH!v^$!#3-O4O4S@aO3S@b!u-@!sN$cO2S@d!#34:!#{kU74!#34K!tO$e!#37%f!#37=c!#37F3!#37P!tu4@f!#37=c!#37`3!#37$!&-K2@!&-KC!{X%O!#37=!~U<4!~UD4!~UJ!wn$h!zu&h!~UJ4!~U0h!~U`4!#=PA!{S$!$~^%@i!~;E!sV$j!~;&jQ@dO!#=P6!%98%@b!#=P4e!}HQ5!#=PC5O4S@kO2S@l!}B;c!}BV5!}BL!tO$m!}B&n!}B>k!}BG4!}BQ!tu4@n!}B>k!}Ba4!}B%o!}B3o!}BD4!}B=!yM+!AEB$QffQ@lO!#=Q+!}X86!}XD7!}XJ7O4S@!%4c%@p!}XJ7!}X0p!}X`7!#=/V!u+$qO3S@!$&g%@!%2KD!sV%!%2K%@s!|c@!t-$!?l^,1!#=/;!s{$!&|,%@u!#=/I7!#=/R8O4S@vO3S@w!u-@!sN$xO2S@y!~k;t!~kV8!~kL!tO$z!~k&!&w1=@x!~kG7!~kQ!tu4@!&w1=!tP3!~kS7!~k%!&w12@!&w1C!{X%O!~k<!~1<8!~1J!wJ$!&2b%@}!~1J8!~10}!~1`8!#<cA!{/$!&1y%@~!}oEvO3SA!{/$QQA0Q@y!}M7@!'%w%@w!#<c4z!||Q9!#<cC9O4SA1O2SA2!|v;x!|vV9!|vL9!#S5&A3!|s=A1!|sG8!|sQ!tr4A3!|s=!tP3!|sS!67N$A4!|s2A4!|sD8!|s;!yH+!AP3$QfjQA!s?$!#jI%!}18:!}1J;O4SA!#~n%A!&ypI7;!}1/A!&yp_7;!#<<V!u+$6O3SA!&yp%A!&ypD!sV%!&yp%A8!|<@!t-$9!wE-!#<<:!s{%!#uP%A:!#<<I;!#<<R<O4SA;O3SA<!u-@!sN$=O2SA>!~D:A9!~DV<!~DL!tO$?!~G&@!~G>=!~GG;!~GQ!tu4A@!~G>=!~Ga!6+3$AA!~G3A!~GD;!~G@!}eA!v~$B!z,&B!}eJ<!}e0B!}e`<!}eA!zc%!%$K%A!%$KD!sV%!%$K%ADQA>!}%7A!&:u%A<!|o4!z'%!|XM=!#;pC=O4SAEO2SAF!|R;=!|RV=!|RL=!#;p'G!|O>E!|OG<!|OQ!tr4AG!|O>E!|Oa!6$1$AH!|O3H!|OD<!|O9!yF+fn!#;n$nQAFO!$XR2!|e8>O4SA!#{V%AI!|eJ?!|e/!s~9!5kb%!||\?!#;cV?O4SAJO3SAK!uH&K!}>E!sV$!D-]%AL!|/@!t-$MO!#;cE!s{$!#rs%AN!#;cI?!#;cR@O4SAOO3SAP!u-@!sN$QO2SAR!~7;M!~7V@!~7L!tO$S!~:&!$~0=AQ!~:G?!~:Q!tu4A!$~0=!tP3!~:S!5xn$A!$~02A!$~0C!{X%!~::!}B>@!}BE@!}Bb!'tyA!z@%!$~h%AV!}$E!sV$W!}$&WQAR!|^7A!%0/%AP!#;@4S!|5Q!'t:C7AO4SAXO2SAY!|/;Q!|/V!'t:K7!'t:'AZ!|+>X!|+G!'t:P!tr5AZ!|+>X!|+a!'s~$A!'s~2A!'s~C7!'s~7!yD+f!'a5$frQAYO!#;>%!|B>B!|BEB!|Bb!'ktV7CO4SA\O3SA!#zb%A!#zbD!sV%!#zb%A!#zb@!t-$!#zbF!s{%!#zb%A!#zbJC!#:^RDO4SAaO3SA!#zb@!sN$cO2SA!#zb:A!#zbV!'lUK!tO%!#zb%A!#zb=A!#zbG!'lUP!tu5A!#zb=A!#zba!'lU$A!#zb2A!#zbDC!}X;!|2<!'dZA!y0%!#z0%Ah!{pE!sV$!'%g%AiQA!#x?7A!#x?%A!#x?4A!#x?Q!'dZC7EO4SAjO2SA!&-T:A!#x?V!'dZK7!'dZ'Al!zt>!&-QF7!'dZP!tr5Al!zt>!&-Q`!y`$3SAm!zt3m!ztD!'dZ5!yB+fv!#9L$vQAkO!$f#+!{28F!#8>VGO4SAnO3SA!${/%A!${/D!sV%!${/%A!${/?!t-%!${/F!s{%!#wF%A!${/I7G!#8>RHO4SAsO3SA!${/?!sN%uO2SA!${/:A!${/U7!'[~K!tO%!${/%A!${/=A!${/F7!'[~P!tu5A!${/=A!${/`7!'[~$A!${/2A!${/C7G!|H:!#7r8!xd$!$xu%Az!{LE!sV${!{L&{QA!$w+7A!$w+%A!$w+4A!$w+P7!'T/C7IO4SA|O2SA}!zS;!$w+U7!'T/K7I!#7r'~!zP>|!zPG!'T+P!tr5A~!zP>|!zPa!'T+$B0!zP2B0!zPD!'T+3!y@+fz!#7p$zQA}O!#^V1!#7NEJ!ta%!'+=%B!'+=D!sm9KO4SB2O3SB!'rm%B!z0A!sV$4O!#7eD!s{%!#tz%B5!#7eIK!#7eRLO4SB6O3SB7!u-@!sN$8O2SB9!|8:B4!|8V!'L1K!tO%:!|;%B;!|;=B8!|;G!'L1P!tu5B;!|;=!tP3!|;SK!zX%<!|;3<!|;DK!|;8!{48!xb%=!zr&=QB9!zP7B!#z/%B7!z>4!wR%!z#M!'D1C7MO4SB>O2SB?!yy;8!yyV!'D1K7!'D1'B!#x:=B>!yvG!'D1P!tr5B!#x:=!tP3!yvSL!yv%!#x:2B!#x:D!'D-1!y>+f~!#71$~QB?O!#na2!#6BDN!t_%!$vQ%BB!y<@NO!#6<F!t79!'6[$B!#ww%BC!#6SI!'<FR7P!{RDPO4SBDO2SBE!{R:!s^9OO!#6dV!'<WK7P!{i+F!{i>D!{iG!'<TP!tr5BF!{i>D!{ia!xw&G!{i3G!{iD!'<T1!,?6']!s%&1Cf0!+5k;7RO4O1SBH!{|GR!tr%I!+qF0Q1!A\O+!t>&1!t>=!'$I$!t;FSO4O3!+rX1B!$u9%B!$u9?!sa$!v&$i3J2xnpB213J!u{?Q!#S]$C!,0A%BHO2!y?%f0QBHO3SBKeQBK!,1]443O2SB!#w}%!,1]$BLO1SBMO2SBN!,1]ABLQBM!tB'M!,1]%2`O4SBOQBN!,1`-44O2SBPO1SBQ!w1&:[QBPO1O2SBR!3J$g!+<%<7^!y<%S!wE&S!wE@^O!t{$T!#6v%!3JeA!tD>c!tD%!+gH%BU!tD@c!tD%V!tD'!3RJq!3^3^g039XQ1CQ79Q:r!3kI+7SBW!3KP'BW!3R>HSBX!u;'!64q+!v7$!3^]$!#7[$!3^p%!s?&!~y'B1!3R`1SBYf0!vo:jO4SBZ!wd=jO4O1p!4LJ$p!,5t~!,5tki3K6heq_!~q&K!s+$J!#4;F!'Bw$!#3#+I!#3#-IO3SB[eQB[Q!}n%BQQ!}Il!tkF!AmV$B\!|5&\Q!}1M!t+F!%pT$B]!t+&]Q!|qDBXQ!ym$BZ!t-G!=w}$K!yZ~!yZpp!yP-n0113H01020101!s:$H!vz+p+01!#Dn$!s0$QBEO2O2ei3L4_H17!~'$Li3M3H!>0s%M!u#+1!u#5012pi3N4_H16!sT$N!sTEO4_H15!sT$O!sTEP4_H1!,LE$P!sTEQ4_H1!4<M$Q!sTER4_H12!sT$R!sTES4_H1!4Db$S!sTET4_H1!-:7$T!sTEU3_H9!sS$U!sSEV3_H8!sS$V!sSEW3_H!xD%W!sSEX3_H!x6%X!sSEY3_H!x5%Y!sSEZ3_H!x4%Z!sSE[3_H!x3%[!sSE\3_!>Px$3\!sSE]3_!>QA$3]!sSC!s+$v!syE^3Hnx!sy$^!syHw!sL?212p!#</3!#;O86?!#D}&g03:;SB^Q:V!4_i1!,7\$3kO4SB_!E2_2!DW2Op+06@O2O6O3O3SB`p+06=fO!t5$o!tD&!t1fAO2O6SBaO3O!E9h%!#OO$1!42P&!3c\+3k!ut$1!tN$!tEbB!tE%bO3!-Zt$!tC,Q2Uf2!tA%2Q3!B'G$1Q6`O2SBcf0!tk2!%ZZ$f3!tkpE!w=%f4!xX$;YSBd!tm05O2SBeQ2Bf5!tp/g03<4!7v,S6FO7f5!ty+!BEy6!+]G%BfQ1sQBfQ3gO2SBgf0g03=S!t=UO6!uE,Bff!#fG$f5QBg!uB&9`!,BK$!ta>!+VF%C!sp+f!EOr$2Bf7Q1sf0!tt$!sv%!}<$bf0!4G$$4g!tN/2Uf6O2SBhQ2Bf6Q3h!tQ&!#B>$2]!,C|0=AO1Q=G!#Ot2i!#Bd'9QBiO3SBjeSBkQBj!,YG5iO2SBl!#Nh/lO1SBmO2SBn!#NhBlQBm!#D'&m!,YG&VO4SBoQBn!,YJ/jO2SBpO1SBq!#Nh,p!#Nh$r!#DELg03?4!>o2'B!>iR,6U!#Yh02cQ1sQ48Q6Ug03?U!s['O2Q6!%8l,SBtg03@2!sE%Q3vQ6xg03@!&<O%!>pW%eO3SBuQ11Q6XQ2BQ6W!sr&SBvg03A?SBwg03A[!ti,xeSByQBx!#FG6!x`/!Dm#+!7m`$1!#Ey=!s^/!$M=$fK!s^0uQ6vf:Q6`Q6_f?!4U&$!z0$nSBzQ6_Q6!E_=$nSB{f@!>jb$B|Q6mf=!s[&D!s[1}!s[$j!s['~fE!s[%C0Q6gf@!s[&I!s[0C1!s[$!E%Z$nSC2fJ!s[&3!4@u0!s%5!4Rg8!s+-!4Rn%f9Q!4ZO-8O2f4!4S2+O4f2!sb1!sL$6O2f9!s2&9O2O4f9!sZ0!t>7!sT%5!s`$!sR+!s22!sV57O2f3!sV9O4O4SC4!#S`Ag03C:SC5!3xKj!43-&!3~t&SC6!sVBrQ:iQ!4]F'!>n|%!E2:->!,F='C7O2!#Tn,O6!4/=B!uN:!t_A!4^p&24Q2d!tH$2Q7:Q7;!tG'!tED!t\t2mO2SC8!tU;;!uty16O1SC9O1O2SC:Q7:!4ad+!s<%!tX,!t9W!sy/!xY&5!w5%!s~+O7O8!xRw!vi&!z&+5!uD1!4Jt_!vA'!uC$2!vT-e!t1+!t/+!}-Q!|YYnO2O3SC;!|E-!4J\$O8SC<!4JcNi3_4__x!#LN$_i3`4__x!#M1$`i3a4__x!#Ml$ai3b4__x!#NO$bi3c4__x!#O2$ci3d4__x!#Om$dQ!#7K>!#@p%!z>$=!#G5$1sf0QC7!#J0'C^SC>!#lf&!#?s%2DO3Q!s<26!s<3!#=T%f8f9!sT58f:!s;-!#`I&!sC&!3]N+!t45!EhE$!u-$5f!+%X$!ES|$5!wO%2O2!sZ+!s+;SC?!#aa4!s+$F!s+$_!s+$`!s+$a!s+$b!s+$c!s+$df0Q?}Q2HQ2G!%c_9i!,\q$hQ3;Q@0fXQ2UfQp!6Vd%5\p+05]p+068O>!xy$!#[\-si3e2z!s8$3!y?%!#ZP$r!s8-!#Zn$q!s8%i3f2!#SF%fi3g2!#R}%g!#P,'!#[f9i3h2!#R|%hpB012l!sXC!#@C/D!wB%D!#@C'!ti%m!s+$o!s+$p!tu,!#\qT!t;0!#HQ'!#K^&ei3i2H!#cn$!si$3iQBwO4i3j2H!#SL$!E72$!#S+'1!uK4Q1oQ:V!{c%@e!sZ-Fg03D;SCAQ:VQB`O2ef?O6Q1\Q!#Qf'O3p+06cp,1cp+06?p+06>fPQBa!5-#$tpp,!4T:$5hf0f<f8O<!E>6/!s\$!sW5!E\U+!t%0!t-+2kQ!Esc$!ss4@fQQBb!ssB@!s'+?fQ!ss'!-9%~!-9%~1Q!,jo4f!}/$CO5!,gd9!2TjBC!,gd%A!,gd@K!,gi+p!,gg4CBO2!-Bk$!,gi&!v:_!-IH&!,gg$!2UI05nQ2zfR!-A}0!y-1BfS!#V$SD!E2N5!ya3C!s'+BfT!ya+!,}3$2!#?Y$JQ10fVf0Q2c!,va&g03ESQ!DH^-Q2cf<!#Rv6<}!#j}E6F!#|55CC!#S?'7QCCO3SCDeQCD!#S<5gO2SCE!#S<-CEO1SCFO2SCG!#S<ACEQCF!u1&CF!#S<&TO4QCG!#S9/hO2SCH!$-K%D!t4$HO1SCI!-,`c!4i5%2jO2SCJ!#P~=!sC%!#y'@CQ!4gyO!4gDD!4f_D!4f#P!#BX%r!#BX&iO2SCK!4f2e;?Q;@Q!4ef&1sf4!t'$!#yI,!s+/!4ef>Q!4ea15K!4ea~!4ea|!s+$KO7Q3kp+04mO6!DSO&Q3k!~/%+06a!~l'EfV!#3lSGO2O6SCLp,2sp!#;}0!#8Y'!s{Q,2g0O2O6f2p,5HenvE!#4?0Q!#4:$!#X+$bSCM!#_v9<~O1Q=8!#3]2N!#3]'8QCNO3SCOeQCO!#3]+CH!#3P'CIO2SCP!#3HBHQCI!#3H&I!#3H&UO4QCPQ:cQBl!#3;'Bm!#33d!#6m$O2SCQ!#31>Q!-9jx!#MN'CKO3!4Q,0!-9uD!54G$!}L$f!#JN$!4im&!-9r~!-9rbSCRp!#FX4!|a%nO6f0O?!#=D0EfVQ!{x&!#<k/+06R!sJ'F!s'+EfW!|K'Q1aQ1`Q1nO1f2!{\,CMQ!#gW$!#fF$BqQBrQ!tc>oO6!w5$o!ss+0O2f!#s}-FO<!#>I2!t_6!sd&O7g03G0!}y3!#C?6:p+06IO5SCSfXQ2UQ2DQ!-6#>IO4O1SCTQ=!+D6:IO4SCU!-5nQ!23S%SCVQ=H!'ab9!t#$Wp!8pU&!23B9!sM%X!''F9!sC$Y!&iI9!sC$Z!&P[9!sC$[!&8p9!sC$\!&8k9!sC$]!&8f9!sC$^p!;RE&Q!&7f9!sM$_!#RV9!sC$`!-5^@!xQ$ap!0ux'p+05Xp+01Vf;OQ!-<$%!6QR&!xr%!xS%CUQ!w[%!wA0CXQCYQCZQC[QC\QC]Q!u;0C_QC`QCa!6#j5QCS!#pF$5!tV$OHO4!5|G%2UQ1!-DJ&Z!#rT%AO2SCb!-xY%!;DmC!{G7<p+06KO5SCcO4O3p!;>Q$!-yA'3!0?;$p+02_O!5|m'!~$'D!t`/!5{O&3O!5{n$!smEfM!&;aFJ!tf&4SO6!#u}@!,4\$Cdp+04j!-@~'YQ1sQCd!vK$!tp&N!vHW;!t1%5!vE'!2'7-3Bp!/'m&!2'7$!wy5[f0!yR,!#3F;!+yF$=dQ=h!#3%;=yO3O1Q=bQ=ip!9-u&\Q=jQ=kQ=lQ=mQ=nQ=oQ=pp!;wJ&TQ=rQ=s!{kA!;L$8!v&7=!sU&p+02l!s,%hOH!-EH+!wnAK!wn%ep+04k!wn+ZQCe!v@F!,4=$=NQ=O!v@=f!v@%PQ=Qp!9#H&[Q=RQ=SQ=TQ=UQ=VQ=WQ=Xp!;_2&SQ=ZQ=[!v@A!;Yp8QC!{@$k!v#%g!}j4!9$9h6JQCbp+06Mp!9wx&EO?!w8%p!1Q~$!w;?!yp$SCfp+04lO6!tckI!|l$f!|l$!t5$p!:T$&DO?g03HK!t58!$%l%!t<P!$&B6,9zrd_!#>6%9zri!s2&+06Jf\!vL$!z~7>!s@$O5SCgQ<?p!8}>&]!#;@9MO4SChp!9Cb&!yj$!1&n$!wQ,!#<@9!sa$i!#;{9!sC$!8=d9!sC%kp+035!/1M%m!#:>/!9$u$eQ!tg-MQCiQCjQ!s]&p!#9h%!4M`$Qf0p!?Dk+B^Q:Vg03IiSCl!{X>!vC$m!vn&!#Bc%!sW@NO5!$4I4!zW?O!zW%n!$4j+!Eod$CnQ2nO2Q2;Q2gO1SC!8o/%O1Q6`Q!$3e1!t/?Q!t/%p!$4-+!t/&p!t/%!t#1!$0]ES!$0]5!#lc,!#J2%!t%'SC!%&D$!$0h&1!$0h$53!$0h'!$4M&1sQ2o!t]/!$4y'!$1$&!#iL&Q6`!#P39!#638!+M%$>Y!#PJ2r!#PJ'EQCrO3SCseQCs!#]%435O2SCt!#]%/tO1SCuO2SCv!#P_BtQCu!#P_&u!#P_&bO4QCv!#]%-36O2SCw!#]%/wO!-c`OQBsQBtQBuQBvQ!$/FG!+e?$fE!$/FR!EbX+!$/F7BzQB{Q!$-z,B}QB~Q!$-V,C1QC2Q!$-2S!$'bC!#yU}C;!#]{%!zc$!$&q7!#yRP!s+$_!s+$`!s+$a!s+$!-y3$c!s+$!#xzB!#xq&!|u%!#wA+!#vMc@k!#vM>7!4r-$74Q3;Q@mfW!#vM'Pp+05hp+05ip+06D!#vM6pB!#vGJ!uz$!vX%g!#V,F!#v5W!$o0$fC!#v5{BwO4!#8a+!$?#'!$D`-!tA$!#uv&!u@$j!u:=Q!#ur1Q!#um$CmO2efLO6fHf1f2g03KC!#:{>f>!#>:+!#<<3Q!#<A:Q<!3>--1_p+05\OGp+04VQ3v!t?%!#925QCgO4O2Q3vg03LbSCx!sH%O1!$p~5!sS,Q!sN-!$oZ4!sN-!FuY&!#G-&O2SCy!#VP5!sY/=QCyO1g03N;SCz!sP>!@\\D!sS%3!t#&!$t$6!tG/!$u{6!sF2y!sF>2]g03OR!sH:Ot!CgH~cksf\!#>a@!2>a$CgO@g03PjSC{!1+16!s/~!s/<26Q26!s/$7Q27Q!0PJ3!#yY@!1uq$p+01`p!/=%@!E1oASC|O2p!3:-'p!B\B&!4\b$p!6}o+!#}V^!9Xq%wfsOOp+06L!#zE/6KQ2zf!AlI,!/?k=Af@!3qY0!>Yv'!3Ra%!tv_f6f!Fqd$Of!351,f!35-82Kf!-,L$!#ey0^f0!#nTO!FRQ9!$$bMQp+06`!$$b/C|O4SC}O3SC~O3SD0O2O6!#g]3!F'76!u9$p,2m!5B}$!Ev?+g03QDSD1Q10Q1a!sH&O4SD!#K$$!FWh~!FWh6Q!FW@-D0!FV{'Q!ul$D3!#t/$^f0f>!FW#-D!+1v$!$O`&!#Os3!wTeRp+06a!$,8;!6jPCO3!FX8PC~O!FX81!s$,pB!0]/$i3k3fc!6=h$kO2i3l2F!s4%lO!1/&1!s-&!46pe!s-$Z!s-&!5/-3p+01VQ!#74~!#74G!#7'`!6ur,p!#7'@!0`8BD4!#7'$!3WT$p!4MF'p!$2l4!#53[!$39%!#7$$!0`?06JQ2zfn!#7$F!un$!#7'~!#7'f]!#7'~!#7'7Pp+06_!~U0D4O4SD5O3SD6O3SD7!#7'O]!#7'6Q!#6l~!#6lK7!#6l+!uU%!4vI$6]!#6l38!#6lAD0!#5AND6!#5ADp!#5:%p!#54~!#54;p+01R!#5+~!#5+?!#4{`!6uG,p!#4{@!0ymASD9!#4{$!7rw+!4iB$p!7s%0!#3'_!9c:$q!#4{$!0yw06IQ!Dt30!unG!#4~~!#4~d\!#4~~!#4~7!vv$^O5SD:!#5%-9O4SD;O3SD<O3SD=!#5%O\!#5%~!#5%`=!#5%,!uU$!/>,$6\!#5%3>!#5%B7!#5%O<!#5%~!#5%^!}h$!#4y~!#4y6!#4p`!2er$p!6}Q$!#4p?\!#4pB!8qL$!7qs,Qp!5SU'p!7h{'!~u`|fxftfp!#4p$I!#4p0HQ2zfl!#4pJ!un:!#4s~!#4sV[!#4s~!#4s7Np+06]!#Bs0?O4SD@O3SDAO3SDB!#4pO[!#4p~!#4p`B!#4p,!uU$!3}:$6[!#4p3C!#4pB=!#4pOA!#4p~!#4pV!~N6!A'2$SDD!~Q>EO2SDF!#5H~!#5H,!#5?`!7hA-!#5?@!1LPASDGO2SDHp!#a1@+01@!#3D_{!/o$$!#5B$!1L]06GQ2zfk!#5BJ!uq;DH!#5C~!#5CTZ!#5C~!#5C7Mp+06\!#5C0GO4SDIO3SDJO3SDK!#5COZ!#5C~!#5C`K!#5C,!uU$!33n$!w<$DH!#5D/L!#5DBB!#5DOJ!#5D~!#5DNp+01J!#4\~!#4Sb!#^V%+01[p!#4S@!1eqBDMO2SDNp!#^Y?!/S2$!~Q\!$jl%!#4P$!1ex06FQ2zfj!#4PJ!un;!u7&!#4S~!#4SRY!#4S~!#4S7Lp+06[O5SDO!#4V-MO4SDPO3SDQO3SDR!#4VOY!#4V~!#4V`R!#4V,!uU$!2T7$!w?$DN!#4V/S!#4VBK!#4VOQ!#4V~!#4VFp+01!#B+x!#4E`!#]x%+01Zp!#4E@Y!#4EBTO2SDUp!#]{?f}!~C`yfufqf!9B`$6F!#4E0EQ!E^S0!unY!u7/!#4H~!#4HPX!#4H~!#4H7Kp+06Z!#Au0TO4SDVO3SDWO3SDX!#4EOX!#4E~!#4E`X!#4E,!uU$!2'<$!w<$DU!#4E/!FKWAQDR!#4EOW!#4E~!#4E>!}C$!#4=n!#44`!#ZL%!DjP$!#44?!27XASDZO2SD[p!#]??f|!~/`xftfpf!=TF$6!27b06DQ2zfh!#44J!un;!u74!#47~!#47NW!#47~!#477Jp+06Y!#470ZO4SD\O3SD]O3SD^!#47OW!#47~!#47`^!#47,!uU$!1[4$!w<$D[!#47/_!#47BX!#47O]!#47~!#476f}!#4+e!#3{`!8E;,p!#3{@!2PWASD`O2SD!~'$!#[x<!0Kn$!}s\!0Kz%!#3{$!2Pa06CQ2zfg!#3{J!un;!u79!#3~~!#3~LV!#3~~!#3~7Ip+06XO5SDb!#4%-`O4SDcO3SDdO3SDe!#4%OV!#4%~!#4%`e!#4%,!uU$!1<6$!w?$Da!#4%/f!#4%B^!#4%Od!#4%~!#4%-fy!#3y\!#3p`!#XM%+01Wp!#3p@!2D-ASDgO2SDhp!#[=<fz!}b`!%G'%!#3m$C!#3m0BQ2zff!#3mJ!uk;!u4?!#3p~!#3pIU!#3p~!#3p7Hp+06WO5SDi!#3p-gO4SDjO3SDkO3SDl!#3pOU!#3p~!#3p`l!#3p,!uU$m!#3p$Uf0QDh!#3p/!F-<AQDe!#3pOk!#3p~012Tfu!#3hS!#3_`!#Wg%+01Vp!#3_@!2x|ASDnO2SDop!#ZW<fy!}Q`u!;F8$!#3_$!2y'06AQ!FFO0!ukY!u4A!#3_~!#3_GT!#3_~!#3_7Gp+06V!#MQ0nO4SDpO3SDqO3SDr!#3\OT!#3\~!#3\`r!#3\,!uU$s!#3\$Tf0QDo!#3\/s!#3\Bl!#3\Oq!#3\zfq!#3TJ!#3K`!9&6-!#3K@!39\ASDtO2SDup!#Yn<fx!}=`t!;V/$!#3K$!39c06@Q2zfd!#3KJ!uk;!u4~!#3KfS!#3K~!#3K7Fp+06U!#3K0tO4SDvO3SDwO3SDx!#3KOS!#3K~!#3K`x!#3K,!uU$y!#3K$Sf0QDu!#3K/!F%iAQDr!#3KOw!#3Krfm!#3CA!#3:`!$oD-!#3:@!GQRASDzO2SD{p!#Y,<fw!}+`!0~%%!#3:$@!#3:0?Q2zfc!#3:J!uk;!u4~fs!#3:dR!#3:~!#3:7!#>k$!#3:0zO4SD|O3SD}O3SD~!#3:OR!#3:~!#3:`~!#3:,|O3SE!1zN$!w<$D{!#3:-E0!#3:Bx!#3:O}!#3:jfi!#328!#3%`!$kB-!#3%@!3a%$SE1!#3+<E2O2SE3p!#XA9!1;O$!|s\!%xF%!#3%$!3a,06>Q2zfb!#3%J!uk;!u1~n!~~cQ!~~~!~~9Dp+06SO5SE4!#3%,E2O4SE5O3SE6O3SE!$lOPQ!#3%~!#3%_E!$lO,!uU%!$lO%Qf0QE3!#3%/!$lPC~!#3%NE!$lPcfe!~y0!~pa!$i7-!~pAQ!~p&9!~p>:O2SE;p!#WR9fu!|e`!;vd%!~p%!3yF06=Q!G+10!ukY!u1~mfi!~paP!~p~!~p9Cp+06RO5SE<!~p/:O4SE=O3SE>O3SE?!~pPP!~p~!~pb?!~p-!uU$!5xV$!w?$E;!~p0@!~pBE!$j?OE>!~p[faQC{!~_b!$f~-!~_A!9r{ASEAO2SEBp!#TU9ft!|Q`!2;B%OOSE!zW$=!~_1<Q2zf`!~_1EC!|}]O!|}~!|}9Bp+06QO5SED!|}/AO4SEEO3SEFO3SEG!|}PO!|}~!|}bG!|}-!uU$H!|}%Of0QEB!|}0H!|}C?!|}PF!|}Sp+06:!|x$!|oW!$bS-!|oA!4FVASEIO2SEJp!#R29fs!|o`!1SC%OOSEK!|`%!|o0;Q2zf_!|o2!sO3!|rQN!|r~!|r9Ap+06PO5SEL!|r/IO4SEMO3SENO3SEO!|rPN!|r~!|rbO!|r-!uU$!4Eo$!w?$EJ!|r0P!|rCG!|rPN!|rKp+069QC{!|aP!$^a-!|aA!4\qBEQO2SERp!#Oj6!1m#$!|^\!14$%OOSES!|O%!|^0:Q2zf^!|^2!sO<!|a6!sB$!|d6M!|d~!|d9@p+06OO5SET!|d/QO4SEUO3SEVO3SEW!|dPM!|d~!|dbW!|d-!uU$!3a%$!w?$ER!|d0X!|dCO!|dPV!|dCf]QBd!|PG!$Zl-!#de/Fp!#Lk6fq!{q`!<St%!#Nx$:!{E19Q!Gc&0SEYQEY!{K/9!{K6Lf]!{K~!{K7?p!%y#$SEZ!#dq-EO4SE[O3SE\O3SE]!{K8SE^!{N;L!{N%]!{N,SE_!{Q$!%VE/]O4SE`!{c~!{cK]!{c-!um$!2r+$!wW$DF!{c0!G^TAQEW!{cP\!{c3SEbO2SEcO2SEdO2SEe!%eE$:PQEYO2QBd!yW-Eep+05?QBdQE^QEdf6QE^e!s&$BdQE_QE!yn$\!wc2!wh+p+06K!wm,p+061f5O;!sd$`QEbg03R`!wa%!wv$3!tN$!ws~!wsFZ!z^&f!wh/SEg!wk,D!-W[$SEh!wn>T!wn5SEi!wq0`!s-0O3SEj!wH$g03T@!uz~!uz2Q2UQ!ud0DSEkQ1!GDJ;!~u'CQEfO3SElO5SEmg03U!+j13QEfO4SEn!yo%1qQ1<QDFg03WFSEoQDEO1SE!9ma&PQ!vo+D!CYT,SEqO2SE!DLQ,!%mn5E!G{=&SEs!u1$!FhV~!FhV'!#6P$!F_3%QEZO2SEtOBSE!2^<$!GVi4EtO4SEv!GJcDEt!t,$O7SEwO2SExO2SEyO2SEzO!&M>$<QDFQ1<!vs&ERf0O!&o|$HQ3v!sE%O2QEpg03X`!w0$O6!}-$rQEzQDDQ!'a}%!CsC']Q!1sz&!#C|9!E_a%E!E_a&E{!wk,O2f0g03Z<!st'!Cj#$SE}!s7-!sS'!&-X&DO2SE~O3g03ZV!sN'!sK%!sd%F0!s<3!si3!s6&2!&d{%H!t|'pB213H!uf$sQEyp+05]!s4$uQExQBd!Fe=~cks!y,%Et!F[a3QET!Fc:%SF1!Fc=2!|1&!F]{@!{Q$!uy%t!u9~!u9'ZO@p+04n!&5MF!05h%C!th~!th$^f0QETO!9RP$!'?p+nO6O4Q23QF1g03[0SF2!w>$3Q3m!FqK$Q23f0!zg$[MSF3!vy4!uM5g03\eSF!&623!'U`$6QO5SF5O4g03^?SF6!1D=8QF5O4SF7!BJ%&F7!x-%:!sO8!&Um5!s>%!%}~5!s>$!%|u5F!7||8!s>%!&#q5!sV%N!t-:y!sV:O!sV:?!sV:U!t^:_!s>9!#<D5F!7|`8!v>&E!s>:F!sn:b!s>:c!sn:G!tv:!tF:!&&L5!sV%[!s>8OKi3m1on10113m0!:s6$2_01i3n1!&/2$n!#3K&!FyE+1O2f0O6Q1q!s?%!3&B$!s3%Df2O3SF8Q6S!s6$<Q23Q1!Fgi6f0O!Fh0$i3o2g!'U8$oQBd!sQ6QE<!sR$g03_V!sC3p+06RfCp+04lfBO7!si$pQ3qp+04h!'JM$4O4f3f0O6!}u$pf0!&d8%!&`6$J!tJ%O4QBdQEvQEw!~0%!#>9;f1!#>8&F9Q!~P;Q!~KHQ!~F<RO5SF:O4Q!~A=:O4SF;O1fC!~A$;!~A<!7TE8!s>%!~A7:!~A:!7S{8!s>%!~A7:!~A::!~A::!~A::!~A::!~A::!~A::!~A::!~A::!~A::!~A::!~A::!~A::!~A::!~A::!~A::!~A::O4OK!~<5!~71D!~7+2O2f1O6SF<QF8!~0'<f3O3SF=!~0'4!#?E%!|$90!|$&!#H+%!sN&!x%4f1O4SF>!FFZ1F>!C-8C!s_%!EZg$SF@!'R$+!zm5!sQ%!EcQ%FBO1SF!;aC&!tk/F?!#Ci,1PQF@!s?-!#Mc&!s\+!s@$!&`7Af!,ha$!#S[$!DFi-J!tq9D!#T--FD!tD/Q1!+/\,!~d8!t;$!E6YIf2O4SFE!E6V$FEO1!+,i%!'c56f2O4!+,^1PQF!Eg7&F!Eg76!uD%F!u-'11!'Ub%F!/+K%FF!Dd?Ef!E--F!t8%G!D>_1FG!D>_1FG!D>_-FG!DJ>$FH!xt,F!Eg-I!v+$!D,U2FC!CuUUf!E-FP!G6V&!+1{$!C\k@f!E-@H!v[%!Chd4F!Chd-F!I5b,!zv6!E-:Hf!E-7K!u]$!tL%!s$?i3p3H!I|P$3!<X8$o!tK'!#TN54!#4:%g03a1!sE3p+06TfEp+05_!s2$Q!Fu006T!tA%!J#}$013pf4f0!I~T$!#?&43!#?0/QEve!#?%%F9Q!#6L$!#6?0!#[S++06R!{m70O!AC2&op+05Zp+06S!tr3SO2O2p+05bO3f4!#@o;w!tk1we!'YH$O4!yr&!#Xr%QEo!#`Z&!#Y^%FJO1!yf2F!;J;$SFK!s7-!#Y-'FL!#5~-!w[7l!#8o,!#Y$~!#Y$;lO2SF!Hxq%!#X}5FMO4!#XzDFM!#Xz%!zZ,eQEk!#c&$mQEn!u{,!&mK;NO4SFNO!1$x:,2g0O4SFOO1SFP!#;\-!&ye8N!#?27!sm+Q!sh/!-3l8N!#@47!sh+R!sh/43Q!u2$43Q!tp%S!~f+!'#I8!?2c9!t''T!~Y'!#a8D!#de+TQEQO4O3SFUO5p+05Q!w:C!0NU$!vmGQO4Q!vSG!sN$!v93!tK9!+=r$!vHD!sx$!v-,!tvBR!tvJR!tvMR!tv3>D!t_+!weO!$Jt$O3O5!,$,'>W!t{HU!t{MU!vsIU!vs-!tLCV!tLMV!tLIV!tL+!v^NDiQDg!v^3q!thKY!thIY!th,!szEZ!szIZ!sz&!ubOOQDM!ub2!tU<\!tUI]!tU'!#cj'!~u<^!~uL^!|}&SFV!y]C^!y]&SFW!vzB!v/7:QD!AQj$!ub'SFX!ue@^!ue&SFYO2SFZO2SF[O2f=QBdQFVQF[f9!s1$WQFZf5!s1$XQFY!'/^/!t/%2D!#lH&2bQE~QFSp,4Hhv0O6f0!#>x&i3q2P!'^K$qi3r2P!'^K$r!&fb>!+0M$s2P!#mM$s!sREt2P!#A<$t!sREu2P!#R9$u!+0~<QBdQEh!#PE>!#vE%DO!;w8+EqQ!#NF-!#TH5ETO4SF!H7A4F!H7A3Ehp+0!&gx&QEqg03bLp!$4p'SF]g03blSF^!si%!sA+3SF_Q2CQF_O1O2SF`Q!sI/!-9w$SFa!sI$aO1SFb!u'DDO4SFc!u'5c!u'+!}C'p!$J5&3SFd!yH0;I!s_+f1!#Qq,!sv,f2!#QT'!t^@!#6#%SFe!t`5e!ve3!t$%!&Wh/>a!$$37C!$8v'f!8jpA!#M$-!vXADbO4SFf!tv5f!tv+SF!I}\$Ji3v5HreofpB113vi3w5Hrerr!s5$wi3x3Hr!#L@$xi3y2H!s?%y!y7$KQ1!#S0$!/[g%6fO!+_w,2D!w63E}!w+HUO4SFh!u45h!zk4!#vI'J!wt:!w9B!#w;%!$=/=Fi!w=-!'3g$FiQ1CQ1Cp-0f0Q6`QC>QC>n0112b0003!~`&1!~Z'3nQBw!sl'f0O6QC>g03cLSFjQFgf!8uF&!#Nb-v!s+$!&r1$!'i;$yp!$aL$p+05Gp+05Fp+05Ep+05Df3O;i3z2E!t>%zf0!vV%FdO1SFk!sO$f0O1i3{1N!sI${!C`F'12500021113n1012I!tZ$=!tZ%!#N?$FKQ!#4?>FU!#4?2FL!z`CF!xR$l!xR5l!xR2O2eQEneO4O4QEg!#L/$iQEj!#4W$5AQF]Q!#3r$FaQFbQFdf0!s'$!v$-FkQF!Ebn%p!$aw&3Q!3#/$E9Q<1Q<4Q!2|W&RQ!Con$!wY%!+d6$!2|A$E9!3j7$2]QE1!s+$|!t3$Hf4!2oB&F!:B0&!#}4&!y?-!y<$!;cC&!y??!2\#$C>QFjQC>!y5/!Clf$!tf$2!x5:013n11!x5+!'/h%JQ3v!$032O2!vs%beQEb!#Sy,!s$G!'m?~!'m?iE[p+06LQEYORei3|5Hrel!vh$3|i3}2Hz!s2$}i3~3GH!s?%~i403ZP!s3$40!s9'13Fr!s9%1i425Henv4!s5$2i434STKt!s4$3i444Hfr'pB0144i45!sQ$!s5%5!'t''!#>1$1!'w&3463MUo!sp$6i473H!+Yr$47!tU$J!3%K9!D}H/g03ck!sLBp+055O7O6i483GH'!t2$!Csv$p!xD~!xDk!3'Bb<6!3'%~!3'%Ae!w3%Q<8!#^I$212pi494STK!y<%9i4:3MI!s3%:!#E$11!#E$34;2WM!sR$;!sRE<2MU!sR$<!sRE=3ZP!tS%=!#F%1!sS4!sL$8!{D?012pfp!#a3,!sRB!s+$9!tF7!;rR$!ts'>2w!sx$4>!sRE?2w5!sR$?!sRE@2w4!sR$@!sREA2w3!sR$A!sREB2e7!sR$B!sREC2e!uR%C!sRED2e!uR%D!sREE2e!uR%E!sREF2e!uR%F!sREG2e2!sR$G!sREH2e1!sR$H!sREI2w!s~%I!sREJ2w!s~%J!sREK2w!s2$4K!sRCpB013AO6i4L3L1!}k$4Li4M2GH!s2$Mi4N2ZP!s2$Ni4O3Hzs!s3$O!s`$>!s+$?!s+$@p+01If9f!JS2$9!sG9Jf7!sGAKf8!sGA`f9fcf[f>O9i4P3Eps!ua$Pi4Q3Eef!s3$!+bi+!~c<R3Ehw!sS$R!sSES3E!CpX$4S!sS?!';w'\!u1%!wD7!t#/!sL$]!sLG!+^V3!sL9w!sL?!#76$T4Hrng!uB$Ti4U5Hdisj!s5$U!u~C!t}$}!tWCi4V4Hmem!sz$V!uyH?!sLG4O!srH!#5,'!#7#?x!sr7!|#32y!sLHz!sLH{!sLH|!sLH}!sLH~!sLG30!sLH1!sLH2!sLH3!sLH4!sLH5!sLH6!sLH7!sLH8!sLH9!sLH:!sL=i4W3HszpB214Wi4X4Hbu!#52$Xi4Y3Hjk!s3$!+lw+!#4j;Z3Hob!sS$Z!t=7!sS1[4Hmo!t%%[!sTE\3Hz!#:3$\!sSE]3Hz!s3$4!#5HCi4^4Herr!sT$^!sTE_3Hfd!sS$_!sSE`5Hwan!#7t$`!sUEa5Hsize!sU$a!sUEb3Hhv!sS$b!sSEc4He!D&q$4c!sTEd4Eain!sT$d!sTEe4Edi!v`%e!sTEf2EL!sR$f!sR?!#O0$g4HA6!#Ar$gi4h3HA!xE%h!zJEi4Hg!yu&i!sT?!t7%j3H!sS&ji4k4Hrel!s4$ki4l5Hfil!w\%l!tFC!uI=i4m4Hgz!t@$4mi4n4Hspi!s4$ni4o4HAlo!t2$oi4p5Hsp!un&p!uaEq4Hlo!v7%q!uaBpi4r3Hfc!sS$!wy$!#^_6i4s2H!sJ%si4t3E!D1q$4t!xLEu4E!D1b%4u!sTEv2MI!sR$!#?ZCi4w4Hpo!#B_$w!sTEx4Hr!x@&x!sTEy3He!{#%y!sSEz2H!#?X$z!sRE{3Hgz!sS${!sSE|3STK!sS$|!sSE}2FR!sR$}!s8$!#3e7!#8T-!sF'!#@::i4~3Hf!u{%~!tMD504Hen!yQ$50!t%C!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$!302$!DGI$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$!'wp$5!s+$!vo$2_i513Lc!zW$51i525Lcse!th$52!v9D536Labov!~c$53!sVE45Lmo!,02$54!sUE56Ltran!{C$55!sVE65Lrefl!sU$6!sUE74Llo!~,$57!sTE84Lpo!v8%!#W4Ci595Lpush!sU$9!sUE:4Lown!sT$:!sTE;5Lper!|{$5;!sUE<4L!xB'<!sTE=4Lstk!sT$=!sTE>3Lmi!sS$>!sS=i5?1LpB215?o").
Qed.

(** gz_error(state, Z_BUF_ERROR, "unexpected end of file") at the end of the input, returning to the tail with
    s1 = 0. *)
Lemma pd_err : forall (g : G) s m (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  pd_finv g s m -> g_eof g = 1 -> frm0 fc ->
  implM psegs (gz_error gops g Z_BUF_ERROR (Some msg_unexpected_eof)) s
    (fun g' s2 ms2 => evt psegs (Qp (pd_fin g' user had, [], 0) s2) ms2)
    (MS (DR (wz PC_GDC_TAIL) t0 t1 t2 (wz A) (wz (-5)) (wz GDC_MSG_EOF) a3 a4 a5 a6 a7 (wz 0) t3 t4 t5 t6) F
        (wz GZ_ERROR_FN) fc None m (seg_rom psegs)).
Proof.
  laws. intros g s m t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc INV Heof1 Hfc.
  pose proof INV as (Henv & Hfr & [j FR] & STK & Hgz & Hm & Her & Hrok & Hpos & MI & Ehow & Eao & Hc).
  pose proof pd_env0 as (Hlo0 & Hsp63 & HAlo). pose proof pd_spi as Hspi. pose proof pd_sp96_mod as Hsp96.
  pose proof Hgz as Hgz0. destruct Hgz as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [HA0 HA63]].
  destruct (Her g eq_refl Hm) as (EL & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfd & Herr & Hz0 & Hz1 & Hmok & Hob &
                                  Hjk & Hbuf).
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
                ltac:(rewrite <- Hfile; exact HA0) ltac:(rewrite <- Hfile; exact HA63) Hplen Hpin HOdisj Hmok Hmsgr) as GE.
  cbv zeta in GE. unfold call_contract in GE.
  change (wz GZ_ERROR_FN) with (wz (gzio_pc FGz_error)).
  assert (Henv' : env c s m ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ pd_own_err dblocks iblocks g)
                    (wz (usp + -96)) tp lo).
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
  rewrite ret_pc_even by (unfold PC_GDC_TAIL; lia).
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  destruct Her2 as (h & e' & mg & Eg' & He' & Hh'). subst g'.
  change (set_msg mg (set_err e' (set_have h g))) with (pd_ge g h e' mg) in *.
  (* what gz_error kept *)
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
  assert (T2 : pd_finv (pd_ge g h e' mg) s' m').
  { split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]]]]].
    - eapply Lperm; [exact (pd_ge_perm dblocks iblocks g h e' mg Hsz)| exact Henv2].
    - eapply Ltrans; [exact Hfr| eapply Lmono; [exact Hfr2| rewrite Hspi; lia| intros x Hx; exact Hx]].
    - exists j. apply (pa_rw_cells_eq psegs m m' _ _ FR). intros x Hx. eapply Labove; [exact Hfr2| rewrite Hspi; lia| exact I].
    - pose proof (Lstk _ _ _ _ _ _ _ Henv2) as S2. rewrite Hspi in S2. exact S2.
    - split.
      + split; [exact Hfile|]. rewrite Hfile.
        refine (pd_ge_rel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_keeps zri_keeps m m' g h e' mg nxt
                  inp outp start skip ni no ti to how eof past rst ao pad0 pad1 p1 p2 Hh' Hfields Hmem Hz Hdisj Hrng ZP2 Hm
                  Hsz Hsrc KPe U2 Hhead2 _).
        intros p bs Em. exact (Hmsg2 p bs Em).
      + intros g1 E. injection E as <-. split; [| split; assumption].
        apply pd_ge_ok; [exact Hgok| exact Hh'|]. destruct He' as [-> | ->]; unfold in_int, Z_BUF_ERROR, Z_MEM_ERROR; lia.
    - exact Hm.
    - intros g1 E Hm1. injection E as <-.
      exact (pd_ge_er g h e' mg (Her g eq_refl) Hm He' (fun _ => conj Heof1 Ehow) Hh' Hmok2 Hm1).
    - intros g1 E _. injection E as <-. exact (rd_frame _ _ _ _ _ _ _ _ Hfr2 (Hrok g eq_refl Hm)).
    - destruct Hpos as (P1 & P2 & P3 & P4 & P5). refine (conj P1 (conj P2 (conj P3 (conj _ P5)))).
      change (h = x_have (g_x g0)). rewrite Hhv0. destruct Hh' as [E|E]; [exact E| rewrite E, P4; exact Hhv0].
    - exact MI2.
    - exact Ehow.
    - exact Eao.
    - eapply pa_keeps_cells; [exact Hc| exact Hk2| exact KA| unfold GZ_OFF_STRM; lia|].
      unfold GZ_OFF_STRM, GZ_STATE_SIZE. cbn [cells_size csize Nat.add]. lia. }
  apply (pd_tail (pd_ge g h e' mg) 0 s' m'); [exact T2| lia| lia| intros N; exfalso; apply N; reflexivity
                                            | intros _; exact Heof1| exact Hfc'].
Qed.

Hypothesis HgfE : gzh sE mE A (Some g0).
Hypothesis Hmode : g_mode g0 = GZ_READ.
Hypothesis Her0 : gz_er (Some g0).
Hypothesis Hrok0 : rd_ok rd_eof (Some g0) sE.
Hypothesis Ehow0 : g_how g0 = GZIP.
Hypothesis HcE : rw_cells psegs mE (A + GZ_OFF_STRM + 24) [C8 (wz Bo); C4 (wz had)].

(** gz_decomp from its entry. *)
Lemma pd_main : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  frm0 fc ->
  implM psegs (gz_decomp gops gfuel g0 user) sE Qp
    (MS (mkR ra sp gp tp t0 t1 t2 s0r s1r (wz A) a1 a2 a3 a4 a5 a6 a7 s2r s3r s4r s5r s6r s7r s8r s9r s10 s11 t3 t4 t5 t6)
        F (wz GDC_DECOMP) fc None mE (seg_rom psegs)).
Proof.
  laws. intros t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hfc.
  pose proof pd_env0 as (Hlo0 & Hsp63 & HAlo). pose proof pd_spi as Hspi. pose proof pd_sp96_mod as Hsp96.
  pose proof (Lmi _ _ _ _ _ _ _ HenvE) as MI0. pose proof (Lstk _ _ _ _ _ _ _ HenvE) as STK0.
  pose proof HgfE as Hgz0. destruct Hgz0 as [[Hfile0 Hrel0] Hok0]. destruct (Hok0 g0 eq_refl) as [Hgok0 [HA0 HA63]].
  destruct (Her0 g0 eq_refl Hmode) as (EL & Edir & Eain & _).
  assert (Hsz : g_size g0 <> 0).
  { destruct EL as [E|(_ & _ & S)]; [|exact S]. rewrite Ehow0 in E. unfold GZIP, LOOK in E. lia. }
  pose proof Hrel0 as Hrel0'.
  destruct Hrel0' as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                      p1 & p2 & Hhead & Hzs & _).
  rewrite Eain in Hzs.
  pose proof (pd_zs_fix _ _ _ _ _ _ _ _ _ _ _ _ Hzs HcE) as ZP.
  pose proof (glk_hd_of g0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hmode Hhead) as GH.
  apply pd_model; [exact Eain|].
  eapply implM_evt.
  { eapply gdc_entry with (A := A) (lo := lo) (had := had);
      first [exact GH | exact ZP | exact STK0 | exact MI0 | lia]. }
  intros ms (m1 & j & -> & FR1 & STK1 & GH1 & ZP1 & MU1 & WM1 & MI1).
  assert (MU1' : munch ((lo, bv_unsigned sp) :: fp_of addr (own (Some g0))) mE m1).
  { eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [exact Hx| exact I]. }
  pose proof (law_below _ _ _ _ _ _ _ HenvE) as Hb.
  change (fp_of addr (own (Some g0))) with (gz_fp addr dblocks iblocks g0) in Hb.
  assert (T0 : pd_finv g0 sE m1).
  { split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]]]]].
    - apply (Lpush c sE mE m1 _ sp _ tp lo HenvE); [rewrite Hspi; lia| exact MU1'| exact WM1| exact MI1].
    - apply (Lloc c sE mE m1 sp [] lo MU1 WM1). exists (own (Some g0)), tp, lo. split; [exact HenvE| lia].
    - exists j. exact FR1.
    - exact STK1.
    - eapply pa_gzf_away; [exact zrd_frame| exact zri_frame| exact HgfE| exact Eain| exact MU1| exact WM1|].
      eapply Forall_impl; [| exact Hb]. intros [x y] Hxy. cbn [fst snd disjoint_from] in *. split; [lia| exact I].
    - exact Hmode.
    - exact Her0.
    - exact Hrok0.
    - exact (same_pos_refl g0).
    - exact MI1.
    - exact Ehow0.
    - reflexivity.
    - eapply (GzCall.rw_cells_agree psegs mE m1 _ _ HcE). intros x Hx. apply MU1. cbn [outside]. split; [|exact I].
      change (Z.of_nat (cells_size [C8 (wz Bo); C4 (wz had)])) with 12 in Hx. unfold GZ_OFF_STRM in Hx.
      unfold GZ_STATE_SIZE in HAlo. lia. }
  eapply implM_evt.
  { eapply gdc_head_avail with (A := A) (had := had); first [exact ZP1 | exact MI1 | lia]. }
  intros ms ->.
  pose proof (AVAIL g0 A Bo had Hsz) as AC. unfold gz_contract, call_contract in AC.
  change (wz GZ_AVAIL) with (wz (gzio_pc FGz_avail)).
  pose proof T0 as (Henv1 & Hfr1 & [j0 FR0] & _ & Hgz1 & _ & _ & _ & _ & _ & _ & _ & Hc1).
  eapply implM_mono.
  { eapply AC; [exact Henv1| | rewrite Hspi; lia| exact Hsp96| exact Hfc].
    cbv beta. split; [| exact Hc1]. split; [split; [exact Hgz1| reflexivity]|].
    split; [exact Hmode|]. split; [exact Her0| exact Hrok0]. }
  intros [g1 rr] s' ms' Hp. unfold gz_post in Hp.
  destruct Hp as (k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & k8 & k9 & k10 & k11 & k12 & k13 & k14 & F' & fc' & m' & -> &
                  Hfc' & Henv2 & Hfr2 & Hk2 & ((Hres & Hpos1 & Hlr1) & Hkp & Hc2)).
  destruct Hres as (Ea0 & Hrr & Hm1 & Hgz2 & Her1 & Hrok1).
  cbn [fst snd] in Ea0, Hrr, Hm1, Hgz2, Her1, Hrok1, Hpos1, Hlr1, Hkp, Henv2.
  rewrite pa_gzw_wz in Ea0. subst k3.
  rewrite ret_pc_even by (unfold PC_GDC_AVAIL_RET; lia).
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  destruct Hkp as (Eout1 & Enout1 & Eaout1 & Ehow1 & Heof1).
  assert (T1 : pd_finv g1 s' m').
  { split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]]]]].
    - exact Henv2.
    - eapply Ltrans; [exact Hfr1| eapply Lmono; [exact Hfr2| rewrite Hspi; lia| intros x Hx; exact Hx]].
    - exists j0. apply (pa_rw_cells_eq psegs m1 m' _ _ FR0). intros x Hx.
      eapply Labove; [exact Hfr2| rewrite Hspi; lia| exact I].
    - pose proof (Lstk _ _ _ _ _ _ _ Henv2) as S2. rewrite Hspi in S2. exact S2.
    - exact Hgz2.
    - exact Hm1.
    - exact Her1.
    - exact Hrok1.
    - exact Hpos1.
    - exact MI2.
    - exact (eq_trans Ehow1 Ehow0).
    - exact Eaout1.
    - exact Hc2. }
  pose proof Hgz2 as Hgz3. destruct Hgz3 as [[Hfile2 Hrel2] Hok2]. destruct (Hok2 g1 eq_refl) as [Hgok2 _].
  destruct Hrel2 as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 & past2 & rst2 & ao2 &
                     pad02 & pad12 & p12 & p22 & Hhead2 & Hzs2 & _).
  pose proof (glk_hd_of g1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm1 Hhead2) as GH2.
  destruct (Her1 g1 eq_refl Hm1) as (_ & _ & Eain1 & _ & _ & _ & _ & _ & Herr1 & _).
  pose proof Hgok2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hie1 & _ & _ & _ & _ & _ & _ &
                       _ & Hag1).
  unfold in_int in Hie1, Hag1.
  cbn [fst snd].
  split.
  - (* gz_avail's -1: s1 = state->err, the tail *)
    intros Erm. subst rr. destruct Hlr1 as [_ Hlr]. specialize (Hlr eq_refl).
    assert (Herr1' : g_err g1 = Z_MEM_ERROR \/ g_err g1 = Z_DATA_ERROR).
    { destruct Herr1 as [E|[E|[E|E]]]; [exfalso; exact (proj1 Hlr E)| left; exact E| right; exact E|].
      exfalso. exact (proj2 Hlr E). }
    split; [destruct Herr1' as [E|E]; rewrite E; unfold Z_MEM_ERROR, Z_DATA_ERROR; lia|].
    eapply evt_cut.
    { eapply gdc_avail_m1 with (A := A) (had := had); first [exact GH2 | exact MI2 | lia]. }
    intros ms (a0' & ->).
    apply (pd_tail g1 (g_err g1) s' m'); [exact T1| lia| | intros _; exact Hlr| | exact Hfc'].
    + destruct Herr1' as [E|E]; rewrite E; unfold Z_MEM_ERROR, Z_DATA_ERROR; lia.
    + intros E. exfalso. destruct Herr1' as [E'|E']; rewrite E' in E; unfold Z_MEM_ERROR, Z_DATA_ERROR in E; lia.
  - (* 0: avail_in is still 0 *)
    intros Nrm. destruct Hrr as [Er0|Er1]; [subst rr| exfalso; exact (Nrm Er1)].
    specialize (Heof1 eq_refl).
    split; [exact Eain1|].
    rewrite Eain1 in Hzs2.
    pose proof (pd_zs_fix _ _ _ _ _ _ _ _ _ _ _ _ Hzs2 Hc2) as ZP2.
    destruct (Z.eq_dec (g_again g1) 0) as [Ag|Ag].
    + (* no again: "unexpected end of file" *)
      replace (g_again g1 =? 0) with true by (symmetry; apply Z.eqb_eq; exact Ag). cbv beta iota.
      eapply implM_evt.
      { eapply gdc_eoi_err with (A := A) (had := had); first [exact GH2 | exact ZP2 | exact MI2 | exact Ag | lia]. }
      intros ms ->.
      apply (pd_err g1 s' m'); [exact T1| exact Heof1| exact Hfc'].
    + (* again: no error *)
      replace (g_again g1 =? 0) with false by (symmetry; apply Z.eqb_neq; exact Ag). cbv beta iota.
      apply pd_implM_gret. apply evt_done. cbv beta.
      eapply evt_cut.
      { eapply gdc_eoi_again with (A := A) (had := had);
          first [exact GH2 | exact ZP2 | exact MI2 | exact Ag | lia]. }
      intros ms (a0' & ->).
      apply (pd_tail g1 0 s' m'); [exact T1| lia| lia| intros N; exfalso; apply N; reflexivity| intros _; exact Heof1
                                  | exact Hfc'].
Qed.

End Run.

Theorem gz_decomp_ok :
  gz_decomp_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame rd_eof.
Proof.
  unfold gz_decomp_stmt, gz_contract, call_contract. intros g file Bo user Ehow Hhv Hhad HBo.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as (([Hf Ha0] & Hmode & Her & Hrok) & Hc).
  pose proof Hf as Hf0. destruct Hf as [[Hfile _] Hok]. subst file. subst a0.
  destruct (Hok g eq_refl) as [Hgok _].
  assert (Hhad' : 0 <= s_aout (g_strm g) < 2 ^ 31).
  { pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & [Ha _] & _).
    lia. }
  change (wz (gzio_pc FGz_decomp)) with (wz GDC_DECOMP).
  eapply pd_main; eassumption.
Qed.

End Decomp.
