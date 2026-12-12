(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 858a87d5fd1d152f30c3f46ac7dbd591 *)
                                                  

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac SysStep Mem Cells.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzWrite GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzLeaf GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzR Require Import GzRFrame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzC3 Require Import GzVFrame GzVLists.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzC3 Require Import GzPrintf PGzPrintf PGzVacate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzC2W Require Import C2WErr14.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_PGzVprintf () := KReplay.lz_vm "#&_zI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3!sKG!u<=3mulC;9OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only7PlainE04GzC3:PGzVprintf1V@swrap32_small_c3!tb=sub!sC<>pow_pos_nonneg!xb84True!xc>:pow!sf&K!sf72eq01!t$29Datatypes:comparison!t2>7!sL%eK!sm;4list02I4!sg&9micromega:ZM!s1';!s|%!w[$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!t5K5!sOK7!v+N1!wLB!x[=!sF%!w@76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!xR8!t|34K!t|L!su77EnvRing5PExpr!{LF3Op2!#5z-!uO8!y5=6option!t7K5!u%E!sIF!vfG5!sJF3!t9E7!#:D=N!ul8!sg26!sIE4!z4<8B!ty&!sH6!~%-CZ!sT$Checker_sou!zi?bool00K!sFA1I!#8F:0!tZA=!tZ0!sR6!}s&4find!#;$<oppC45stdpp9bitvector;definitions8bv_swrap!t1+!sj&:!s,%_dec;Z_lt_le_dec!uF26Specif7sum!v-%!uf:x00I!tV@2bv00!tyA7Z_to_bvC!t173iff!#<R9x01!sY88eq_ind_r!s^83and!s_:7and_!w=@addC9!#@{l3Lib7ZBridge;!u|&_eqm!{zE3!#3VH!u^96!v?%!u]<6modulo!sF<9mod!#Bd$!ys34Zdiv?Z_mod_plus_ful!#DM~!#DM,>!#DM&mod_c3I!wmn2Gz6GzDefs4gzst00C!t'q;GzContracts5gz_okC!u4x6x_have!t'y3g_x!u,|next!t'zg_size!x@~7POS_MAX!u6y5x_pos!u5~6in_in!wD}mod!zPz4g_fd!u-|wa!v3{8g_direc!t,z5g_how!t&y7g_star!u0}eof!x@|past!v5|level!t+y:g_strategy!u5|rese!#7$}kip!t'}eek!#CX<eqb!zk}rr!t&zs_ain!vP}trm!t'zs_nou!y_{s_aout!#Je8no!~:{GZ_READ!t+y4zle!xW{b_data!u-zg_!z_t5GzRel8out_li!#FEz5g_out!#RL+5Lists7ListDef6Forall00C!#Uu:3sn!#?Z|path!#81{ag!#3Z{7set_ain!#NSx3gzx!#WG3!#ZO,prod00!tJy5gzbuf!tL>!#a7&!tNz6gzstrm00K!}}zzst01!y+~!#L't!#3,$9gz_fieldsC:!t,m!#V}:6ni_pin!t9|8GzP!t7$5wr_c3!wVy8GZ_WRITE!zi|_src!#Y4s!}@'s_srcK!u1~c!#ft:or!~=t5GzOp!tF$arg!vQt!t+%:gvsn!z~%!t-o4Spec5Monad1M!#p#C1!|B~!|B&9vsn_shape!t:~!t:&;SN_TEXT!#[7u!#\B/gz_room!t1~6api_okC4ELinuxProcessSemantics5Riscv7Prelude5bvmap!t\~5owned!vp~7at_fil!#E+o3Lib5Image5psegs!z=~!z=&6fmt_!#9~~!#9~'vargs!#r6@;bv_unsig!x$~cts6wr_okfK!z;~gz_fn0H!y2s2FP4frm0!#6|y5implM!w@r7GzWrite9gzv!#92t!#5=5post!#N+<f!#`As!tN0res_api!xgs6MState2MS!#3usFrame3mkR!w]~7!si$pc!t1o6Common8PropExec7seg_r!#;$s9GzEnvLaws8env_laws!t0|;law_mem_inv!t3|7law_stk!t/|=!t/%ack_sep!wU}law_perm!u?~aw_own_write!u?~aw_push!xa~aw_po!wR}?law_frame_local!t7|>!t7,refl!uG~!uG+trans!uG~!uG+mono!uG~!uG+above!uG~aw_client!~]~ws@!t6-!}Vt3Lib3Mem7!#73u!#<c,!#7+t!#]a$5fp_of!#H:@D!#H:,_in_range!sYA:bv_modulu!$+m~3gz!#Hi~!#Hi%C!$A?59SatDivModC!$9G$!$Sw$!s,&!#R6:?!s<2>Riscv!#RU+wview!z[w2wa!s}w3mr!$?YpGzP6GzLeaf:keep_intro!t0z4ke!#3zp!}d,:munch_reflK!#mP@1!tOy5!tO$!uSzwmono!#<Bs!u3-w!#:}r!t&,9stk_carve!~36;ZifyClasses;rew_iff_rev!$Eb<of_nat!sqB5mkrel!$J+8!t0%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#s{;3na!$E<q3Lib4Step8rw_cellsI!xksCells4cell!#t|p!t'35!$Vq=Z03!#7'sTacA!vS'_split_CB!#Wx<app!tQw;mk_CB!tT%!t-s7SysStep=impl_from_evt!y7tNodes4node!{Bu!t'%7at_nodeI:!t+rITree3Exc3exc!u4v!t-$5epo!#^Mp!#Z326v_addi!#E-@9bv_!#E_$K!$ZxC1!#FTA!$Wz&obligation_1!#nP@3Sem5alu64K!sN@5Instr5aluop01!#oLH4s!$PUq!v~38alu!w$%!y7r8StepFast;sf_evt_stepI!#G%X=machine_state!{3{4impl!x1Hinstr08K!x1Itree02!sSO1!#JIY:fetch_word!$g3A2!t0Z8is_ecallI!vFM0!{QBDecodeC:d!s-$_any!zJ|8sf_congTK!uuY>!zG'result01!yEN7!sRHmsize04!weZ<write_to_mem!#=jsMem3le8!wd|@sf_install_stor!#VLA6bv_add!vIK6BvBase=Z_to_le_bytesI!#8$C4core00K!sOJ1!v<~f!v4%8!$Yb&!$Cx:firstn!sE;5skipn!tu|=sf_addr_zto!$p/98eq!#dCt!#:w29b_add!#<,r3!#K[&D!#^9'!#>o&!zI$!ud67f_equal!$o>;sym!$nv<add_assoc!ww|6!ww$!zv}7sf!#Umw!wM$7zhand!$/jt!t'$5z!$k-r3!#P#':!#N[%!t/v!u2$>!#Of'boun!$xQs3Tac5dfac!|lz!#jU%!#5G$_cbytes!#TP~1!$|g7!%;[$1!uYx!#TO,!uZ$!$v@p!uV,5c!{'}6!w_%!{#~lls!#qSx!u7%8cell_upd!u9x4ztg!#a=B7!#b0%!sMB9and_morph!#aJBeq!su%!$FC:lengt!#g's3Mem:!t%%_!#DQu3Tac?!~j&tx!#lo$K!t2v4ibn!#kEu3Tac5ib!~Bv3Tac9!v7+!#?,24Znat5Nat2Z9i!%Iu&!%;LE6!$PC75Fals!#T+vFrame6inside!v?w4zins!t#w=!#r0$!#N3$h!t0w:zin!#8p%!w=y;!#qn$!$%7xTac;stk!v?+!$IZz9P!$R''sp_minus!$\aq!vO,<!xb&eaken!t1y7out!{rw!|w&sub_fp!~eF7!#;\sExec3ev!$uG85proj2!tBo!$-N'7gzf_r!%$\z=GZ_STATE_SIZE!{L~!{L'<gzf!$6J%c3!t>~!t>'=!$B'$disj_c3!%@k~!%@k+<wr_c3_of!$L<r!$No5used!uL~!uL-6vp!zF}6g_self!|Px6gz!u/v!}T+_head!t'x8msg_addr!u1ypad0_14!t'x;GZ_OFF_STRM!u4yzs!w?}6gz!#hTr!$v%/zsta!$M's!t,%<ivs_disjo!%D5t!$AW%gz_f!$&To5GzC2W8C2WErr14=head!%%W$_c4!#Y1~2!%l><add_0_r!#|,D2w0!#pXM5!sRG;branch_co!%XK$!#v|F6bv_!%;dq3!#t,6!#eC|<sf_!uo&p!#gYs!%ZV&Binr64!$I3+lit!t9{6zr!t,$!$;r;eqb_eq!#D~79False!%[=?7eqb_neq!#vmY=ov_read!#sR$!$L&Dextract!%gg?1!#t~Q@!#ty&_to_wor!#fitMem4sx32!t#w3le4!s~w@sext!w6'_!t3v4Step@!#c&'!xt$a!{mt!#6f$7cell!t+v!#3</load_goa!$/$N6!$$aM3!u4|?!#~u,load!#8:H9bvmap_!%OJq!#y|25v_lui!#4m<shiftl!$:<Dconca!tx~ec5b_lui!xkN1!t\~c7!$=M$w!$<$H32!sNFlow!#4rp!u&4w!u&%!vbN;!#@XS2!#lH;4neg!&1z<4lan!%r#{A!#>I-_!t8$!#[#;1!#o#'4Bool!s'$=negb_true_iff!#7QsExec8evt_don!#JOr!%#C&;no!$g,$ing!uX6>or!uW'ntro!x3=and!%Z<y4Z_OK!%yN8or!%Fos!%<^$4gr!%_&z>Z_STREAM_ERROR!u5x5gbind!t%x8gz_error!zNz7gz_init!t,z?gz_seek_pending!t5z9gz_vac!#U>t!y[&;Z_BUF!yXx!t0&Bmsg_stalled_!%3Dw!~='lp!%bDz5lset!%Rp~src!t+y6in_off!#B^<to_na!&Js=min!$^6<or!#<^<3lt!sC>ge!#83zlg!#6oz!wp$in!u/p!%=Q,4m!#8yq!t&-9implM_ret!#lT~!#lT+;vp_epi_sam!#4gr!$zG1!$w~p!$tu+6gzw_wz!vM~!vM-5vp_!$oV,!#Al,negb_f!#Ze$!}}>4ones!$G&<land_!sI$!vKy>mod64_int_eq_!&7c~!&7c,7vp_main!#CX;!#JH<?and!#Ed/!v5y7sx32!y[~!y[17!}&%0!~@~!~@2res!~@%!%Q1~!t>$>!%K@'_stmt".
Open Scope Z_scope.

(* sb zero, next[size - 1] = 0: the stored byte, a literal, as a cell *)
Local Ltac cell_of_bytes bs ::=
  lazymatch bs with
  | le8 ?v => constr:(C8 v)
  | le4 ?v => constr:(C4 v)
  | le2 ?v => constr:(C2 v)
  | [?b] => constr:(C1 b)
  | le1 (zxb ?b) => constr:(C1 b)
  | le1 (Z_to_bv 64 0) => constr:(C1 (Z_to_bv 8 0))
  end.

(* a branch condition on small values, as zify_cond leaves it, for lia *)
Local Ltac kclean K :=
  try (change 18446744073709551615 with (Z.ones 64) in K; rewrite !Z.land_ones in K by lia);
  repeat (rewrite Z.mod_small in K by lia).

(** The next_in pin for a write handle with its buffers: gz_fields' last conjunct, stated
    on its own. *)
Definition ni_pin {ptr DS IS : Type} (g : gzst ptr DS IS) (inp ni : Z) : Prop :=
  g_mode g = GZ_WRITE -> g_size g <> 0 ->
  match s_src (g_strm g) with
  | SrcIn off => (ni = inp + off /\ 0 <= off <= zlen (b_data (g_in g))) \/ (ni = 0 /\ off = 0 /\ s_ain (g_strm g) = 0)
  | SrcUser _ _ => True
  end.

Section V.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Variable gfuel : nat.
Variable stack_of : gz_fn -> Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (vsn_stk vac_stk : Z).
Hypothesis Hlaws : env_laws psegs addr env frame client.
Hypothesis Hzrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis Hzri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis Hzrd_keeps : forall b m m' S d, zrd b m S d ->
  keeps psegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) m m' -> zrd b m' S d.
Hypothesis Hzri_keeps : forall m m' S i, zri m S i ->
  keeps psegs ((S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (iblocks i)) m m' -> zri m' S i.
Variable wr_ok : St -> Z -> Prop.
Hypothesis Hwr_frame : law_wr_frame frame wr_ok.
(* zlib 1.4: gz_error(state, Z_OK, NULL) at entry *)
Hypothesis ERR : gz_error_stmt2 psegs gops gzio_pc stack_of addr env frame.
Hypothesis Hinit : gz_init_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame.
Hypothesis Hzero : gz_zero_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
  wr_ok.
Hypothesis Hcomp : gz_comp_stmt2 psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
  wr_ok.
Hypothesis Hvsn : vsn_call psegs gops addr env frame vsn_stk.
(* zlib 1.4: gzvprintf's second vacate is a call *)
Hypothesis Hvac : gz_vacate_stmt gops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame wr_ok vac_stk.
Hypothesis Hstk_err : 48 + stack_of FGz_error <= stack_of FGzvprintf.
Hypothesis Hstk_init : 48 + stack_of FGz_init <= stack_of FGzvprintf.
Hypothesis Hstk_zero : 48 + stack_of FGz_zero <= stack_of FGzvprintf.
Hypothesis Hstk_comp : 48 + stack_of FGz_comp <= stack_of FGzvprintf.
Hypothesis Hstk_vsn : 48 + vsn_stk <= stack_of FGzvprintf.
Hypothesis Hstk_vac : 48 + vac_stk <= stack_of FGzvprintf.
Hypothesis Hstk_nn : forall f, 0 <= stack_of f.
Hypothesis Hvsn_nn : 0 <= vsn_stk.
Hypothesis Hvac_nn : 0 <= vac_stk.

Local Notation gzf' := (gzf psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** What gzvprintf does to the entry's handle [gE] so far: the mode and the fd kept, the position used grown by
    at most the text, x.pos not lowered ([GzContracts.gz_step] for 80). *)
Definition vp_rel (gE g : G) : Prop :=
  g_mode g = g_mode gE /\ g_fd g = g_fd gE /\ gz_used g <= gz_used gE + SN_TEXT_MAX /\ x_pos (g_x gE) <= x_pos (g_x g).

(** gzvprintf's post, for the entry's handle, registers and world. *)
Definition vp_Q (gE : G) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo file : Z) : option G * Z -> St -> machine_state -> Prop :=
  gz_post psegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] []
    (fun r => owned dblocks iblocks (fst r))
    (fun r s' m' a0' => res_api psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks (Some gE) SN_TEXT_MAX
                          file r s' m' a0').

(** gzvprintf inside its 48-byte frame at [pc] (zlib 1.4): the entry's ra and s0..s4 in the frame, the other
    callee-saved registers as at entry, [Rr] what the code point needs of s0..s4, a0 and a1; the handle [g'] at
    [file], with [wr_c3] and [vp_rel] from the entry's [gE]; the world framed from the entry's, memory at and above
    the entry sp unchanged.  ([Rr] reads s0, s1, s2, s3, s4, a0, a1, a2.) *)
Definition vp_at (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo file : Z)
    (gE : G) (pc : Z) (Rr : word -> word -> word -> word -> word -> word -> word -> word -> Prop) (g' : G) (s' : St)
    (ms' : machine_state) : Prop :=
  exists (ra' t0 t1 t2 r8 r9 a0 a1 a2 a3 a4 a5 a6 a7 r18 r19 r20 t3 t4 t5 t6 : word) (F' : bvmap 5 word)
         (fc' : bv 32) (m' : mem),
    ms' = MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 r8 r9 a0 a1 a2 a3 a4 a5 a6 a7
                  r18 r19 r20 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F' (Z_to_bv 64 pc) fc' None m' (seg_rom psegs)
    /\ Rr r8 r9 r18 r19 r20 a0 a1 a2 /\ frm0 fc'
    /\ env c s' m' (owned dblocks iblocks (Some g')) (Z_to_bv 64 (bv_unsigned sp + -48)) tp lo
    /\ frame c s s' m m' sp []
    /\ rw_cells psegs m' (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ gzf' s' m' file (Some g') /\ wr_c3 g' /\ vp_rel gE g'
    /\ (forall x : word, bv_unsigned sp <= bv_unsigned x -> m' x = m x).

(** The address of a handle's [in] (0 before its allocation). *)
Definition in_addr (g : G) : Z := match b_ptr (g_in g) with Some p => addr p | None => 0 end.

(** A pure callee ([gret] of its result): its contract is a run to its post. *)
Lemma implM_mret_evt_c3 : forall {A} (a : A) s (Q : A -> St -> machine_state -> Prop) ms,
  implM psegs (mret a) s Q ms -> evt psegs (Q a s) ms.
Proof. intros A a s Q ms H. unfold implM, mret in H. exact H. Qed.

(** A one-byte cell as a byte array. *)
Lemma u8arr_of_C1_c3 : forall (m : mem) A b, rw_cells psegs m A [C1 b] -> u8arr psegs m A [b].
Proof.
  intros m A b [[W B] R]. split.
  - cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B.
  - cbn [cells_size csize Nat.add] in R. exact R.
Qed.

Lemma rw_C1_of_u8arr_c3 : forall (m : mem) A b, u8arr psegs m A [b] -> rw_cells psegs m A [C1 b].
Proof.
  intros m A b [B R]. split; [split|].
  - cbn. tauto.
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact B.
  - cbn [cells_size csize Nat.add]. exact R.
Qed.

Lemma rw_cells_hd_c3 : forall (m : mem) A c cs, rw_cells psegs m A (c :: cs) -> rw_cells psegs m A [c].
Proof.
  intros m A c cs [[W B] R]. cbn [cells_wf cells_bytes cells_size] in W, B, R.
  apply bytes_at_app in B. destruct B as [B _]. destruct W as [W _].
  split; [split|].
  - cbn [cells_wf]. split; [exact W | exact I].
  - cbn [cells_bytes]. rewrite app_nil_r. exact B.
  - cbn [cells_size]. destruct R as (R1 & R2 & R3). split; [lia|]. split; [lia|]. intros i Hi. apply R3. lia.
Qed.

Lemma list_ext_c3 : forall {A} (l l' : list A), length l = length l' ->
  (forall i, (i < length l)%nat -> nth_error l i = nth_error l' i) -> l = l'.
Proof.
  intros A l. induction l as [|a l IH]; intros [|b l'] E H; cbn in E; try discriminate; [reflexivity|].
  f_equal.
  - specialize (H 0%nat ltac:(cbn; lia)). cbn in H. congruence.
  - apply IH; [lia|]. intros i Hi. apply (H (S i)). cbn. lia.
Qed.

(** Two 8-byte cells at one address hold one word. *)
Lemma rw_cells_C8_same_c3 : forall (m : mem) A v w cs, rw_cells psegs m A (C8 v :: cs) -> rw_cells psegs m A [C8 w] ->
  v = w.
Proof.
  intros m A v w cs H1 H2. apply rw_cells_hd_c3 in H1.
  destruct H1 as [[_ B1] _]. destruct H2 as [[_ B2] _]. cbn [cells_bytes cbytes] in B1, B2.
  rewrite app_nil_r in B1, B2. destruct B1 as (_ & _ & B1). destruct B2 as (_ & _ & B2).
  assert (E : le8 v = le8 w).
  { apply list_ext_c3; [rewrite !length_le8; reflexivity|]. intros i Hi.
    rewrite <- B1 by exact Hi. rewrite <- B2 by (rewrite length_le8 in *; exact Hi). reflexivity. }
  rewrite <- (le_bytes_to_word_le8 v), <- (le_bytes_to_word_le8 w), E. reflexivity.
Qed.

Lemma swrap32_small_c3 : forall x, - 2 ^ 31 <= x < 2 ^ 31 -> bv_swrap 32 x = x.
Proof.
  intros x Hx. unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with (2 ^ 31). change (bv_modulus 32) with (2 ^ 32).
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma swrap32_mod_c3 : forall a b, a mod 2 ^ 32 = b mod 2 ^ 32 -> bv_swrap 32 a = bv_swrap 32 b.
Proof.
  intros a b E. unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with (2 ^ 31). change (bv_modulus 32) with (2 ^ 32).
  rewrite (Zplus_mod a), (Zplus_mod b), E. reflexivity.
Qed.

(** [addw]'s result for [avail_in + len] (below [2 * size], so below [2^32]) as a 64-bit word [Y]: [Y] is the
    sum below [2^31], the sum's 32 bits sign-extended above. *)
Lemma swrap_word_c3 : forall X sz, 0 <= X < 2 ^ 32 -> 0 <= sz < 2 ^ 31 -> X < 2 * sz ->
  exists Y, Z_to_bv 64 (bv_swrap 32 X) = Z_to_bv 64 Y /\ 0 <= Y < 2 ^ 64 /\ (X < sz -> Y = X)
            /\ (Y < sz <-> X < sz) /\ (sz <= X -> bv_swrap 32 (Y - sz) = X - sz).
Proof.
  ltac2:(KReplay.run1z (kr_t_PGzVprintf ()) [] "#$8lp%1p%2p%3p'2g0000S10Q10g000NS11g000iS12g001ES13f1O2S14g001cS15f1g002?S16g002\S17g003:S18g003_S19O1O1S1:Q17Q18!s%1!sB&;O1!s/%<O1S1=O2S1>O2S1?O2Q11Q14Q15f1Q16Q!sm$g004DS1@Q!s%,!so$!sj%AO1S1BO2S1CO2O2Q15f3g004iS1DQ1:f2O2S1EO2Q12f3f4O2S1Fg005FS1Gg007=S1Hf5!s?%Ig007ZS1J!tG$!tg$KQ15Q13Q1:O2S1LQ12!s4$=!t8$!s1$>O2pB1!vf$M!s/'N!sN'!s\$Og008BS1Pg008^S1Q!t,%f1O3pB0000i202HapB0120S1RQ1OQ1P!si'!t-+pB1!sF$SQ!to&!ul$TQ!td,B!td,C!td,U!s/'V!t#'!tO%B!tO,!tI'W!tI1C!tI3X!xm$9BS1Yg009\g00:B!u_'O2Q1LeS1ZO1S1[Q1Uf4Q!s3%\Q1Mp-0Q!z#':cS1]g00;CS1^g00;oS1_g00<[S1`!sI%=DS1a!s1&mS1bQ1bg00>LS1c!xh$2S1dQ!sS$Q!sN$Q1bQ!sA$2S1eg00>k!sc%?T!sC$:O2!sN'cO2S1fO3O3O3g00@=S1gO2g00@iS1hQ1^O1!s?$AIS1i!s5$g00AiS1j!sx%BGS1kQ10!yp%l!v0$BeS1mQ10O1O4S1ng00CCS1o!s8$g00CaS1pg00DES1q!s;'E0S1rg00EOS1sQ1sg00EoS1tg00FOS1uQ!sQ&Q1rQ!sG$Q!sB$G3S1v!tX%G^S1w!uJ$!|j&2S1xg00HAS1yQ!sA&9O2S1zO4g00HhS1{O7g00IHS1|Q1sO1Q1p!t77Q!tN9Q!tI$Q1zg00IjS1}g00JQS1~!t_%K4S20!w6'S21Q1xO3O4Q1{O7Q!t?Ag00KWS22!sB:L;S23!sB7f4O6S24!t~CQ!ty$L_S25Q10Q21g00MBS26Q1<O1S27O3S28!ty&S29!t~-!tb9!t?@g00M!zY$!t<'Q26Q1AO1O3S2!v9$;Q1yg00NCS2<!tp'xO3S2=!vM+!uG?2=Q1}Q2:!sS&O7O8O8O8g00Nf!s],tO2S2>g00OHf0f2Q!}k$P:S2?g00PZS2@!{^$Q:S2AQ!s;$QTf!{>$Q2@O3dg00R@!tl$3f1O3O4S2Bi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__p!sB%6!~~+Q12f1f0!#7q$1Q!#7b$1f4Q15f2Q1>!#3o$1Q12g00R_Q1CO1S2CQ1H!#8-%2D!#5]$2DQ!#8b$!#4r'!s+/124!s+$5!s+$6f0!#5K$f<O2f;f<f7f8f:O6i277__arith!uH$7i286__sat3!s6$8i29!s6%1!s6$9i2:!s6%0!s6$:!s<';!s<%2!s6$;!sb%O2!#6}$Q1FQ2A!yO%S<S2EQ27Q1IO2Q1IO3!u%%g00Scf5!uI$g00TJS2FQ15!s8&!u3$Cf5!v;$!s?%6!s?/6!s[%j!w%'1Q2Ag00UD!zX$8!{l&GO1S2HO1S2Ig00UgS2JQ2HQ!t^$f8O2S2KO2S2LQ!s>$f0O2S2MO3!wT$1!v^&!s;$NQ15f0!#=X'Q!t$%OO2S2PO2O2S2Q!sX$5f8f7O2S2R!uv%f1f9!ug'Q11g00VMS2S!st$f7O2Q2R!#=`$!t]&T!s]%!tp%Q1Hf1f8!y6%Hf9!sI%U!sv'O2!s$%i2<1Y!z2$<O2f0Q15f7!vt'VfS2V!vB/Q2IQ!u{/9O2S2WO2Q!un'!u?+!t=&X!u?+:!u?-Q!u:'8O2Q2X!u:%8!st%Y!u:59!u:':!sI%Z!u:3!u5%S2[f8g00W@S2\Q10f8!u-1M!wn&9O2!wk2!s|$]!u,$Q!wX%!s]$!u3':!u342X!u,%!t|22ZO2Q!tm5i2=1z!tr$=g00W^S2^!vj/!vH%_Q2_!te2!s>$`!y,$!te&S2a!tP$!y6'9f9O3S2b!#@a%2c!tn'R!y1$S2dQ!y'22UO2S2eQ!xw,S2fO2S2gO2S2hO2Q1Y!th$_O2Q2^Q2aQ2hQ1KQ1NQ1RQ!#BL'!z|%i!#BL+2O!#BL'2P!#BL'2j!s/'k!#BL/2O!#BL32l!#BL/!sk,!#BL%2mQ1TQ1VQ1WQ1XQ1[Q1UQ1\Q2jf7!#B7$2nQ1M!xb$!#@F$Q!#@?%Q!#@/$1O2S2oQ!#?n%!#>$:!#:~UQ!#=|%3O2S2pQ1yQ1z!#<&'qQ29O7S2r!#<0B2q!#=LE!#<1,HO3S2s!#;9,Q2>Q2B!#:$$!#9t$!#9k$!#9c$!{r'!#4:&>!yf%tQ!#K%,!y{%!#8b-f0fBf@O2S2u!#8>&>!#7`$5!s6$>!#7`$!#7|$!#80-!#7~-i2?!sZ%4!s6$?!s`%!yt$cQ2gQ2Rg00X9S2vQ!}<'1>O2S2wQ2b!s9&:!s9$Q2v!|&&:O2S2x!s@&CO2S2y!{z&;f;O3Q!sB%;!#8C%YQ10f=O2i2@2H!v/%@i2A2H!#3A$Af8O5i2B2H!#<l$Bi2C2H!zW%Cf7O5i2D1H!s5$D!u,$dQ2fQ2vQ!}T'!tj%dQ2`Q2wQ!u>/CO2!#5D%!#4k%zQ2zO2Q2]Q2yQ2^Q15f<f;O2S2{Q15f=f<!|K,|Q2|Q2{f!tX%@S2}Q2}O4!u&%!tx%f7O5!tv%!tm%f6O5f3O4!s$%Q2KQ1Gf8!}w1!|T7!#KX+!|J2!|@E!ztG!#By&S2~!#FxA!|,>!#Fq93O6S30!#Ey`Q2;!}n0Q2~!#Dt$!|cA!s+$!#C2'!|f$C!#Bm%4f!#Bw'Q2C!s3%5f2!#Bb8!#B\&6!#<o$?!yg$f?f7f=O!|C%7!|wGO2O6O4i2E2Hl!ti$Ef!ud$2Q1C!#>n$V!ub$[g00XVS31f8Q1HQ2P!|~%32O2S33Q!#:=+!#@i%Q33!#;z2!s9$Q15Q33!#::&34!#::-Q31f9Q!sy%5!#@U+S36!#:B%!sb$f7O2S37!#:L$38!#:L21HQ35f8O2S39O2!#:S-3:O2S3;O2S3<O2g00Y3Q2KQ33!{QG!{NC!#L:@ZWS3=!tr$<!u^$=!{N&2:O3S3>Q28O3S3?Q1~!#8j,7!#QI&3@!sG$O3g00[:S3AQ3>!z3+!#7gB!vx'!v7$1!z,&S3B!x-&CQ1D!t9'!s9&DO2Q3B!vU$!#7u$?O1!ygM!t?38!t?&E!#5H$!t+%E!uB%aS3F!sS0!#5T$S3G!tY&H!sV$S3I!u@,1Hg00\=S3J!#:1%S3K!|Q&H!#8A%S3LO!ux%=Q2\!t/$JQ3H!sB&M!sr/!}5'!sX,S3N!s['HQ3N!y2~v!y#-?!xy$Q3AQ!#R+'!y&%O!xWR1HQ3C!v-+!v@'P!x<-@!x<P3Mg00\]!v]%!#8b~!#8b@2:!#AZ03Q!#8bY30Q!#WBbQ!#C7$3?!#VgG3?Q1}Q!#Xh'!#8qT2Q1C!#T{$1f2Q!#fa'!#b>$!|D$!#8p$!xY&R!#6b%R!#C6%!#9,>2Q13f@O2f@f8f>!#9,O3O6!|d$I!t5$g00]@S3S!y=$!#3S+!sK$Gf0O6!s\$D!#7O&KQ1H!#A9%O3S3TeQ3T!}'&1H!#CQ&3U!{<,!~K$2PO2S3V!tE$1f:!#8w%W!#9B$!~N'!z`/2iQ2kQ2lQ!#I~<Q!#Iw;!}wK!#7r$3O!#7b%3@Q2sO3!~&%!#86+!~3$2s!#7n%S3X!#7fT3P!#7Q-!v'%YO2!#7{$!v&%Z!~E-C!~E0!#HCG!s+$!#H9'!tF+UQ!t6%5O3Q!#7V'3L!s<$S3[!wl/Q1Hf;!#87$!to%\Q3V!#725L!sE&]!sc-\f0!x4,Y!s9$]O2!sU$[!sU$Q3SQ3L!ux/!yv$W!yv/!s3$i2F2Ew!s9$FO3Q2^Q34Q3<!y2y!#4+9r!#3hfX!#3hHXQ1}Q!#O>Q!#O+%!#Bv$1f1!yX&^!#3D%^!#O?5Q!#O7&!yh[^Q36Q3;Q2R!wQY!#cg,]Q1^Q1_!#n~&!#o/'eQ!#nW$Q1gO2!w~'O3S3_!#U0+!#`Q$!#n'$f!s6+!s+%lf2!sA'O4!s2/O4!#LBe!#mg%@Q1;!#C_$`O!#lIGQ!#;5[!#lFB3`!#i}1!t6,!z1B3A!#<}+!#jZ$!#:sE5!#:y0!#Lo$f!v%$a!#;0%!s3$b!#h~'!#vB$O2S3c!#JC+3!zl$f3!#IQ&!#;&9!#hg2BO2S3dfBfCf:f;f@!#3=%!{6Z!#hG%2^Q38Q3:!s/$7Q2X!tU%!{K$5!#KQ%!s9&37!#41]!#]95n!zQ`!#3=$1x!zA4!{-F!s['S3e!xfI!x]+Q3Zf1!#R7$1f!#3g1!w{%f0!wh%O3!wdg!#3q\!zc,!#3C-!w:D3e!~'~!~'A1x!~';!#XU95O6!}qSi2G4__p!#^C$G!vE1aQ3bQ3cf6!}LG!s+$Gf!y&%1fC!~1%BO2Q!}Y07!xseO4Q2T!#@H%2eQ!#?X'!#V-+Wf9O2S3fO2!#?j+g00]eQ39Q2U!}l|!#E-D2=!#Uj&!#Dp$8Q3@O3!#Du%!#P=+3X!#~g/!}GM!#T[,!#7/$Q1DQ1!#OR$!#V~+g!#H`%hO2!vN$!}y$!#EB&!}l/O2!wu_!t\,2UQ!t;$39!#EJ-2Z!s<%!u-,K!#EJ&f:!#Lo%!#Dq'3S!sV$!u1$3Q3f!#DT'CO3Q2Uf4f0O1O6!sT$D!#d'&O4i2H2Hh!s<$Hf0O1i2I1si2J1ln200112I01021112J!s'$!sy$Ii2K4Hlo!#EJ$Ki2L3HXs!sk$Li2M2H!s2%Mi2N2HX!s2$Ni2O2s!#rA$Oi2P1!s=%Po").
Qed.

Lemma gz_ok_ain_c3 : forall (g : G) a, gz_ok g -> 0 <= a < 2 ^ 32 -> gz_ok (set_ain a g).
Proof. ltac2:(KReplay.run1z (kr_t_PGzVprintf ()) [] "#1=7p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g00_ZS10p,3ptrp,2DSp,2ISO3g0000S11g00a7S12!sH3f1O4g000NS1!sR$iS14g001ES15f1O2g001cS16f1g002?S17g002\S18g003:S19g003_S1:O1O1S1;Q18Q19!s%1!sB$O1S1<!s,%=O1S1>O2S1?O2O2Q!u/5Q13!s%$4Q15g00bXS1@g00d5S1A!u940O4S1BO1S1CO2Q16Q1CQ17Q!tZ$g004DS1DQ!s%,!t\&O1S1EO1O2S1F!tT%!tA0eOS1GQ!s}%HO2!s>$Hg004iS1IQ1;g00flS1J!t\9KO2S1L!s}0g00R_S1Mg00hIS1NO1g00ilS1O!t4&P!t4&PQ1N!s`&g00kHS1Qg00ljS1R!t;9SO1!t1$Qg00nGS1T!sM7!sJ&!uW&Q1K!vI&KQ!uu48Q1<O1S1Ug00obS1V!tE9W!t~&W!xa7!s%/DQ1EO1S1X!w?'!s$/S1Y!tM+Qg011?S1Z!u7>Qg012^S1[!u[Eg014:S1\!u59]!uw&]!yB+Q!tp$2S1^!t`05XS1_!t`B74S1`!sJB8QS1a!sJB9oS1b!sJB;PS1c!utH<nS1d!ut9e!ut&eQ!ud+g00Q:S1fQ11g01>KS1g!sb7g00P:S1h!sM%?hS1i!sm$5O2!yo$8!|p$n010!s#$20000O3!u4+@ES1j!u4HAaS1k!sJ,g01C=S1l!uF9mO3S1n!uK&nQ!#3_&!sw0DZS1o!s_,Q!s[%p!{,&pQ!}g1!s^,F7S1q!s^4r!t;&r!t;&g01GTS1sQ!v`$Q1Sg01GmS1tO3O1!sr$!sj0!u>51O4O3Q1I!zK$J!sE7S1uO2O2pB1000!tx&!t>+KQ15!t9%!x0&IKS1v!s1%JfS1w!sx%g01LCS1x!tM8!uu$IQ!xK$Q1iQ!#3x51O4Q1tO2S1y!xZ'Q1;!x]1Q!tv$3!tv%!yp$1M^S1z!x%7!u5'v!s+$!ts,O<S1{!tsFy!}r'!z34!tT6PXS1|!s]$!z'%6Q15f!vh$6f0!#4u0=!#4Q'2O2i201cpB0120S1}g01Q9S1~!tz'0AIS20Q11O1g01QVS21!{G83S22!{p&6!ug&2!uC$>O2!|'%S3S23!|'9O2!s$S!{+/Q1@Q!#<$4g01TQS24!t@44f1O5S25O4S26O1S27!{S%27!#8|45Q1GQ!sL%8!|Y%28!{+<Q!sz%9O2S2:!so2MQ1NO1Q1O!st&;!st&;!#;V+Q1Q!zR6!s{&<!#5z&Q!#;H4!sI$!#;I129!uK&9!uK5UQ!#;<4!t5&=!te&=Q!#:X-Q!#:S4!tB/QQ!#:O4!tb7!#:K4!tD&>!tz&>Q!#:<-Q!#:74!tD2`!sFBa!sFBb!sFBc!uLHd!uL:?!uL&?!uL/!~n%g!sY8!#4I+2?!#9iHQ!#9d4!tq8!#9`,!#7C5!t~&@O3S2A!u'&A!#9\5Q!#9W/!sV%B!yG&BQ!{Y1!sY+q!sY4!#FF%2C!t1+!#85&2<Q!#9HKQ!~865f2O5S2D!#9b?Q2DO4S2EO!#9c:29!#9c/!#7d1Q!#9T4!sx$O!#9UD!sN$!#9V$2F!#9V<!ti$!#8$+Q!#9Q4!yD&!tl8{!tlF2F!#9N<!tL4!#9I$}Q!#8a&Q!#8\%Q!#8W4!z:%3S2G!#8X2GO!#8X'Q!#8S4!zr&O2!s$Si211HpB1121f!s|&g01Uo!#;L$g01WK!u'1O2S2H!sD,kS2I!sG%O1Q!s1-1!s%Hg01YIQ2HO!s0$!|r-O!#:=H[JS2!#AA4GfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OKS2KO4S2LO1S2M!|j&M!#:i:!sL$N!}k&N!|3>!sz$OO2S2PO!#:i;!st$Q!st&Q!#:iD!s{$R!#:i?K!#:i4O!uK&O!#:iJ!t5$S!te&S!#:iDK!#:iAK!#:iG!tD$T!tz&T!#:iDK!#:iAK!#:iAK!#:iAK!#:iAK!#:iG!uL$U!uL&U!#:iGK!#:i/U!#:i]K!#:iT!t~$VO3S2W!u'&W!#:iD!sV$X!yG&XQ!{Y1!#:i8!sY$Y!t1&Y!#:i4R!#:iN!~d5H!~fQOKS2Z!#;=AZO4S2[O!#;=;O!#;=SZ!#;=IZ!#;='\!#;==[!#;=DK!#;=N!tl42\!#;==[!#;=^K!#;=$]!#;=2]O!#;=@K!#;=Xg00X9S2^!zZ-@fGO1!zL%!s2%!#6&%S2_!{'1G!sO'4!s2&!yH%fCO2S2`!sY%a!sY-!#8<'!s^-!s2$!#8<%S2b!sT1FO1S2cfF!t[$fF!tV+d!sM,2cfE!sE%E!sE$S2eO2S2f!tx/!t_%gQ16fC!sK&hO2S2i!sK-Uf!#EU$fB!#82%S2j!t40!#HQ$f?!tS+k!sE0=!sE%=!sE+l!tP0;!sE%;!#5K%S2m!sd0:!sE%:!sd+n!sE0!#N?$f!#N>&S2o!sE08!sE%8!sE+p!sE0!#QJ$f!#QI&S2q!sE06!sE%6!sE+r!u005!sE%5!u0+s!sB$fQ11f!#7B+f5!#7ABS2t!tE03!s~%3!tE+u!tE/!#7C/f1O3S2v!sW$Q2v!#7&B!sU%w!x=$Q2wQ!zI'x!sX'!s[+q!s[3y!t2&y!#7'2fF!#7&9f2O3S2z!{`&DO2S2{!#5l+S2|!t=$!sl'C!#5n>fB!tv%}!#5[-fG!#5E%~!#5E;fD!#3v+S3!#5G;Z!#5G9fAO!#510~!#51;!t8%S31!#53EfDO3S3!sU$!w9%!#4x&3!t<$>O2S34!x},<!x}%<!x}'35!s,%6O2!s$MQ13Q!#4S$!#3~$!#3V$!#35$!~q%!~R%!~9%!}x%!}_%!}F%!},%!|l%!|S%!|:%!{y%!{`%!{,%!zl1fcO2S37Q16fc!yP&S38!sN$!z3$!xt%!wa=!#Q54cQ2ZO5S39O4S3:Q!w8'S3;Q!v1QO2Q!#7]4H!#7],HO1Q2{O!|_1!#7P+!sQ,!s2$!#Hf-!x%'G!x%%G!#6Y$3<O2S3=!um$d!vC0DO2S3>Q16fD!sQ&?!tC0UfC!t9$fC!#H5-!t4'@!t4%@!y7+@!sE0!#[>$f>!sE+A!tJ0!yu,!#4t$3B!sd0!#7E+!sd&CQ!x}>!s|+!#69+!#FI0f5!}v,6!#F2G!tW'4!sx%4!tW&!t</!#5i0!|g$D!sT$Q3D!#5iC!sU$E!v}$Q3E!x_2!sX'2z!sv%2z!#5U3G!#5U:3O3S3F!#5U%EO2S3G!#DC8fD!#5R?C!w>%H!#5R/H!#5R$3I!#5R<!#X/E!#G84I!#G:POKS3J!#6<'!#7F-3I!#6&<!#XKJfEO3S3K!#Cv13KO!#Cv%2lO2!s$QQ2^!z_&eO2S3LQ16fe!xA$S3M!y:1@fI!#Cr,I!#Cr'!sL1G!sL'4!s2&Q3GO!#38:!sQ,!s2$!#386H!{L%H!|}+NQ13Q!#3;$!tD'!yc%OQ2e!t60Uf!{[$4fD!#3'6!#bQ$fA!t#+PQ1!#87&!t#+!#C1+!~j&Q!tL$5!s+$!~W:!sc+!#B'+!~Q26!zu,7!~QP!#B?+!w@/3LQ3MO!~0>!}/$R!w0%3R!wW2!sX'3!#Ga$Q3F!~04H!~0;!#O`'f!t^$!~&8E!~&@D!t8%!~#-I!~#&S!~#=F!~#E!#;m4e!~<7J!~>QOKO!#d1+!#4/-3S!~;=F!~;KFO3S3T!~;3TO!~;&3AO2!s$SQ!~0%f!xA$!~J+Q1@fKO1O2S3U!~,&K!~,&S3V!yl'UQ3V!yl3G!s^%!~<&!s[$!xm$GO2S3WO!~F;!s[,!s2$!~F7J!{A%J!tT&XO2S3Y!sH0I!sH%I!sH&ZO2S3[!tm/!tT%\Q3<!tU0U!#O{$4fF!~e7CO2Q2hO2S3]!ul$P!sx0!#O0+!~^&^!sK$AQ1!#D<&!~j5!sc+!#NI+!~^28!{T,9!~^G!#?11gO2S3_Q16fg!#=cC5O3S3`!wC%3`Q!wj1!sX+q!sX3a!u1$Q3a!~j4J!~j;6!~j+HO!~j;G!~j@!#5&%!~j-K!~j&b!~j=H!~jWg!~j7LfK!~nO!~j0!u@2E!u@13b!~|=H!~|KHO3S3c!~|3cO!~|'@O2!s$SQ!~]+L!~]&Q!#Z|/GfM!~L-M!~L+IO2S3dO!{w$e!y`-!~O,!s^,!s2$!#ZS&3!#Yb,2cfL!|/%L!#<q'g!sE0!$;U$f!$;T$S3!}[$!#Y~-5!tW%jQ!~j%!#=P-U!#>v$4fH!#ZA&3!#Nz$!tO$!~I%!sl+!#>H+!~C&m!sK$@Q!#>N'!~O5!#Z3%!{<$:!zo,;!#X%C3!#>n,!w0,!#H}-7O3S3o!}7&o!~@D!sU$!$6/%3pQ!w^'!#39'!~C8!s[$!$6+%3r!~C4L!~C;8O3S3s!xu&JO2S3t!#Wh,3!#RH$!sl'I!~L@H!tv%v!~O0M!~O&w!~O=J!#Wh-!#ZF$!#I?GNfM!~AOOKS3y!~>;!#Aw%!~>+w!~>=!t}$S3z!~AGJO3S3{!~A3{!~A'1!|#'B!zo%B!|F+|!s,%}O2!s$K!y11@!}g'6!s2&!#E7,!~@%!}p%!}W%!};%!|~%!|e5!|LM!{q7fiO2S3~Q16fi!{a-!{5%!yv%!xc=!#874iQ3yO5O4Q!wG+!vCOO2O2Q!#589N!#58,N!#@a8!#{\$f!#{[$S40O2S41Q!ve+!ui+JO2S42Q3X!w]0U!#A#$4fI!#@E,!#iE1DO2Q3?O2S4!~J0!y7-!#?`'!#@g$!w]<!#X2$!}m$;!}E,<!#@+G!#A+/!#4z08O3S4!#WO$Q44!#4zC!sU$!t@$4Q45Q3tO!#@<53s!sv%3s!#4f3M!#4f:9O3S46!#4f%KO2S47!#@19J!#4c?IO2O2S48!#4c/N!#4c$49!#4c<K!#VyVO!#4bPO!#tU+!#6T-49!#4K<K!#?cJKO3S4:!#4H14:O!#?c&]O2!s$O!#KP,GfOO1O2S4;!s8$!s5$Q47O2S4<!y?1@!sP%!#4S%OO!#V~14;Q4!#Io0!}c,O!}c-O!}c9N!|A%N!}c&=O2S4>!s~$!#~H/!yS%?Q3h!t90U!#L-$4fJ!}c-!#c`%!#A&&!#s\'!#?L$4!}A$3!#fm$!}S:!#Vm$!zW%<!z/,=!}MG!#KY$!u-+kO2S4AQ16fk!}=D!|<$!$;i%4B!wT$O!}=44!#cX$Q46!}=4N!}=;:!#JB'LO2S4C!}::K!}:@J!t;%!}7-O!}7&D!}7=L!#JEVk!}L7P!}NQ!#JE/!#3?-4D!}N=L!}NKLO3S4E!}N3EO!}N&43O2!s$SQ!}@+PO1Q4C!#J3/!|a,Q!|a-Q!|a+S4F!y;,2cfP!|d%P!#@8&4G!sE0!$5y$f!$5x$S4HO2S4I!zu0MO2S4JQ!#<'$K!sA-U!#J\$4fL!#IX&4LQ13Q!#Ui$!#aV'3OQ!#~-$!}'&MQ13Q!#;t$!#@=%!}74!#U:$!zH%>!y{,!$FZCS4NQ!#<?'1!#;U7;O3S4!$8f%4O!}>D!sU$!$ba%4P!|H&!v0$Q!uD%R!sb'!se+q!se3S!t<&S!}\4P!}\;<O3S4T!t=&NO2S4U!#I[,4!#[g$!#<a,!}b>L!tv%W!}e0Q!}e&X!}e=N!#I[,4!#[M$!#;yGRfQ!}WOOKS4!#{2;KO!#3n/4X!}f=!t}$S4[!}iGNO3S4\!}i3\!}i'2!#N~$4!#<@K!xn1@!}O'6!s2&!#;k0!sL&G!}u-!s2$Q!yh%Q13Q!}x%!}_%!}C%!}-%!|m5!|[M!|$7fmO2S4^Q16fm!{p-!{:%!y{%!xh=!#7R4mQ4ZO5O4Q!wL+4!#?{R!#4j1Q!#4K$Q!#4K%_O2S4`Q!v:+!u>+!|0$aQ4=!w+0U!#Iu$4fM!#>P-!uG$!#o%$!sf+!$3y+!#H{'!#>r$!vx;!s`+!#{-+!#b?1?!|{,@!#>jG!#{H/!#4b0!~l$b!yi%4b!#4bC!sU$c!yr%4cQ4UO!#>z6!$EF%4T!#4D3Q!#4D:=O3S4d!#4D%OO2S4e!#>}9N!#4A?MO!|n$f!#4A/R!#4A%g!#4A<O!#I9V!#4@Q!#I9,!#62-4g!#4%<O!#>iJOO3S4h!#3~2hO!#I9&=O2!s$M!#I7&!#>N+S!#I<$i!s=$!s5$Q1!|$$j!yB1@!sP%!#4O%S!#4O;S!#4O,SO1Q4e!sL-4iQ4j!sZ/2cfR!{s%R!}e&kO2S4l!sS$`!t&/!yQ%mQ4H!tB0U!#Iw$4fN!}e/!#X7$!#m{&3\Q!$-:$!#?2%!#We$!$2P,!}g6!#a],@!z,,A!#S^G!#z%0oO2S4oQ16f!#aJD!|:$!#aJ%4p!vZ1!sX+4d!wM%4d!};4!$I|:f>!#I7'PO!#lS:!$H_?f!#N8%!}2-S!}2&q!}2=P!#I4Vo!}G7T!}IQ!#I40!#3:,4q!}I=P!}IKPO3S4r!}I3rO!}I'NO2!s$SQ!}8+T!}8&!#I4+2cf!#6v$fT!#H^'s!y%,2cf!#D[$fS!|R&!w]$!$9t0QO2S4vQ!#;T$w!sA-U!#Ib$4fP!#H^'xQ1!#SE&!#k~'3jQ!#wj$!|R&yQ!#;W'!$7o-!|^/!#S/$!yr%B!yM,C!#H^DzQ!#;z3!#:z0?O3S4{!{m&{!|eD!sU$|!|e&|!{o&!v0$}!uD%~!sb'!se+q!se25!$u0$Q50!}'4T!}';@O3S5!#q2&RO2S5!}1-S5!t=%!#<-,!}4>!}l$S54!}70U!}7%55!}7=R!#H^,56!t?$!#;FGVfU!}%OOKS57!#H^:OO!#3@/55!}8=!t}$S58!};GRO3S59!};259!};+!{3%5:O!}4F!yS3@fU!#;3,U!#;3;U!#;3,UO1Q!yf%!sL-!#<V+!sQ,!s2$!#]a,!~&%!}f%!}Q%!}85!|~M!|K7fqO2S5;Q16fq!#I%-!{]$!zF%!y3=!#7G4qQ57O5O4Q!wo+!w+K!s$'!uj's!tt0!|1$<Q4k!va0U!#IG$4fQ!#=x,!#`q$!#kV'42Q!$,Z$!#jU+!#L^$!vO:13Q!$E<'!#HQ1C!|n,D!#HQG|Q!y'0k!~_3!$9A$Q5=!#4UC!sU$>!y<%5>Q52!sU/!sX'5!zV&51!#473U!#47:AO3S5?!#47%SO2S5@!#>B9R!#44?!#Wd$5A!#44/V!#44%B!#44<S!#HQVW!#43P!#HQ,!#5}-5B!#3t<S!#>-JSO3S5C!#3q2CO!#3q&iO2!s$K!#HO%2cfVO2S5DQ16fV!#=M$5E!y11@fW!#43,W!#43;W!#43,WO1Q5@O!#43:!sQ,!s2$!#jn05DQ5EO2S5!#SU0!$kS$fU!ts&GO2S5H!tR/!yh%IQ4t!tD0U!#IP$4fR!}n/!#W?$!#ka&4?Q!$+W$!#?<$5JQ1!#Ss'!}w:!#Wc$!zl%D!zD,E!}bH!$+n0sO2S5KQ16fs!}RD!|Q$!#c@$Q5L!w&2!}R+!%&b%5?!}R4V!}R;B!#Hh'TO!#Hh:S!}L@R!t8%!}I-W!}I&M!}I=T!#HhVs!}^7X!}`Q!#Hh/!#3Q-5M!}`=T!}`KTO3S5N!}`3NO!}`'gO2!s$SQ!}[%W!{f&O!#Hf/WO2Q5OO2S5!#<_0UO2S5QQ!|<%R!sA-U!#IA$4fT!#H=&5SQ1!#RK&!#jc'4JQ!$#h$!|#&TQ1!$'L1!|34!#R5$!yG%F!xz,G!#H=C5UQ!#;_-1!#:f4CO3S5V!{B&V!|:D!sU$!%KX%5!#X]$;!v0%X!uD%!$Cf'!se+q!se3Z!t<&Z!|X4X!|X;DO3S5[!t=&VO2S5\!#H=-!~Z%!#;r,!|a>!}A$S5^!|d0Y!|d&_!|d=V!#H=-!#We$!#;2GZfY!|VOOKS5a!#H=:SO!~m05_!|e=!t}$S5b!|hGVO3S5!$?m25!$?m'4>!vQ%dO!|aG!xj0@fY!#;-,Y!#;-;Y!#;-,YO1Q!yd%!sL-!#;-+!sQ,!s2$!#~v6X!t@$fX!#SX&5eQ13Q!}}%!}h%!}O5!}=M!|b7fuO2S5fQ16fu!|R-!{t%!z]%!yJ=!#734uQ5a!#HT$!x-'!wCI!s$,Q!#4c1!|B$gQ5E!vt0U!#>@$4fU!#=^-!#`0$!#jo&4aQ!$&b$!#Gs'!$5G-!vI5!tA+!$[++!#HU1G!}-,H!#_[G!$gn/!#4m0!~w$h!yx%5h!#4mC!sU$i!yV%5iQ5\!sU/!sX'5[!sv&[!#4O3Y!#4O:EO3S5j!#4O%WO2S5k!#>/9V!#4L?UO!zo$l!#4L/Z!#4L%m!#4L<W!#HUV[!#4KP!#HU-!#6=,5m!#44<W!#=sJWO3S5n!#412nO!#41&IO2!s$I!#HS+YO2S5oQ16fY!#=v%!$`Y/Q1@f[!#4K,[!#4K;[!#4K,[O1Q5kO!#4K:!sQ,!s2$!#4K6!#;D$fZ!tb&qO2S5!$|a&5oQ5pO2S5!#SC0!yf$tQ5O!tD0UfV!t:$fV!}s/!#Vi$!#j}&4mQ!$'R$!#?R%!sD%!$5Z,!}|5!#W5$!zj%H!zB,I!#HSG!$fA0wO2S5vQ16fw!}PD!|O$!$}K%5w!w&2!}P+j!wu%5j!}P4Z!}P;F!#HS'XO!#HS:W!}J@V!t8%!}G-[!}G&x!}G=X!#HSVw!}\7\!}^Q!#HS0!#3O,5x!}^=X!}^KXO3S5y!}^3yO!}^'GO2!s$S!{\$q!$WL-!}q%z!{r&{!xq-U!#=r$4fX!#H1'|Q13Q!#Ql$!#j6'4!z3$Q!{]+}Q1!$%u1!{i4!#QV$!x}%J!xX,K!#H1D~Q!#;B3!#:B0GO3S6!#h2%60!{pD!sU$!#3M%6!#h1&YO2S6!vM$S6!{z+!se+q!se3!$Hm%64!|64\!|6;HO3S65!t=&ZO2S66!#H1,67Q!|?/Y!|?@!#J%$6!$Gx0]!|B%6!$Gx=Z!#H1,6:Q1!#:fJ^f]!|4OOKS6;!#H1:!$d{%!u/'6!$H8=!t}$S6<!|FGZO3S6=!|F26=!|F+l!vQ%>O!|=E!xh0@f]!#:b,]!#:b;]!#:b,]O1Q6!sr3!#:b+!sQ,!s2$!#:b6\!t@$f\!#:b$6?O2S6!%&n0!#Ay$f[!sH&AO2S6BQ13Q!~,%!}l5!}ZM!}#7fyO2S6CQ16f!%6z+3Q!|9%!zz%!yg=!#7-4yQ6;O5O4Q!xK+!w`G!s$/Q!#4e1Y!vq$fY!#=A,!#_r$!#jF'5<Q!$%a$!#H6+!$4H,!v15!uq+!$eH+!#H61K!}3,L!#=TG!$qR,!#4r2!~|$!%,F%6!%,FD!sU$!%,F%6EQ66!sU/!sX'65!sv&5!#4T3]!#4T:IO3S6!%,F&[O2S6!%,F:Z!#4Q?!#93$6!%,F0^!#4Q%!%,F=[!#H6V_!#4PP!#H6,!#6B-6I!#49<!%JQJf[O3S6J!#462JO!#46&uO!{CF!%,9-!wJ$KQ6!$9d1@f_!#4F,_!#4F;_!#4F,_O1Q6!%,/<!sQ,!s2$!#4F6^!t@$f^!#UO&6L!sE0!&#q$f]!#4C%MO2S6!$=N&!u:$!tH0U!#Hy$4fZ!}k/!#VC$!#jC&5IQ!$&z$!#?O$6OQ1!#SG'!}t:!#Vg$!zb%L!z:,M!}XH!$p90{O2S6PQ16f!$%^D!|G$!%^^%6Q!w-2!}H+!%+^%6!%+^4^!}H;J!#H-'\O!#H-:[!}B@Z!t8%!}?-_!}?&R!}?=\!#H-V{!}T7`!}VQ!#H-/!#3G-6R!}V=\!}VK\O3S6S!}V3SO!}V'sO2!s$S!{A$?!#H-,U!#=V$4f\!#Gk&6!zR$!#Q+$!#\#'5QQ!#rz$!{B&UQ1!$$_1!{N4!#Pn$!xb%N!x=,O!#GkC6!$J:$!%_G<fKO3S6!%_-%6!%_-C!sU%!%_,%6X!z_&]O2S6!uh&ZQ!{b2!{;0!se$!#[M%6!#[M4`!{s;LO3S6\!t=&^O2S6]!#Gk-!wI%!#;',!{|>!|\$S6_!|#0a!|#&`!|#=^!#Gk-!%Y5$!#:CGbfa!{qOOKS6b!#Gk:[O!~006`!|$=!t}$S6c!|'G^O3S6d!|'3d!|''5!#8C%eO!{xC!xf0@fa!#:I,a!#:I;a!#:I,aO1Q6YO!#:I:!sQ,!s2$!#:I6`!t@$f`!#:&%fO2S6!%%a0_O2S6hQ16f_!sK&iO2S6!$HJ/!{9%kQ6!%>&%!~#5!}mM!}:7f}O2S6lQ16f}!#G~-!|L$!{5%!yz=!#6~4}Q6b!#G~$!x^'!wsE!s$1!uX'r!s+$!$wm&5gQ!$&J$!#G$'!#Jy%!um:!uU+!$cR+!#Gb1O!}&,P!#=0F!#=r$1!#4i7!~s$m!yx%6m!#4iC!sU$n!yV%6nQ6]O!#=@6!#NA$Q6\!#4K3a!#4K:MO3S6o!#4K%!yt$p!#=F9^!#4H?!t_$S6q!#4H/b!#4H%r!#4H<_!#GbVc!#4GP!#Gb-!#69,6r!#40<_!#=2J_O3S6s!#4,2sO!#4,&PO!{#G!#G`%U!#8m$tQ14f^Q1YO2S6!%cI1@fc!#4G,c!#4G;c!#4G,cO1Q6pO!#4G:!sQ,!s2$!#4G6!$[]$fb!#3z%vO2S6w!sH0aO2S6xQ16fa!sK&yO2S6z!tf/!yv%{Q6i!t,+6tQ6u!s4%!#Ua%!#RY'tQ!$&d$!#?P%!#Us$FQ!}~>!#V,$!zl%P!zD,Q!}bH!$nM/p+01@O2S6}Q16!s3$!}XD!|W$~!vg%6~!w62!}X+!%7U%6o!}X4b!}X;N!#Gr'`O!#Gr:_!}R@!#4u%!}O-c!}O%70!}O=`!#GrU!vH%!}g6d!}iQ!#Gu0!#3Z,70!}i=`!}iK`O3S71!}i27!{j$!}i$!#9tQO2O2Q!}j%_!}j$Q2^Q!#PQ$6!%aH&5zQ!#sy$!{3%7!#:,$!$#h-!{?4!#PE$!xM%R!x$,S!#G]C7!{6%!#:r/!#9r0OO3S7!#g4%7!%0{D!sU$!tC$4Q7!#g3&aO2S76!uD%7Q!{M2!z~0!se$!%sU$Q78!{^4d!{^;PO3S79!t=&bO2S7:!#G],7;Q!{g/a!{g@!%qc$7<!{j0e!{j&=!{j=b!#G],7!#=c$!#:>Gffe!{YOOKS7?!#G]:_O!}s07=!{h=!t}$S7@!{kGbO3S7A!{k3A!{k+r!vQ%BO!{^A!xd0@fe!#::,e!#::;e!#::,eO1Q76O!#:::!sQ,!s2$!#::6!$cd$fd!#Z~&7C!sE0c!sE%c!#:4$7DO2S7!$G_/!{1%FQ6y!tR0U!#H\$4f`!#[0,!~5/!}{M!}H7p+01BO2S7G!#9X%B!}>-!|`%!{I%!z6=!#6}7BQ7?O5O4Q!xu+!x2C!s$3!u['!#l&,15!$$0,!#Gu+!#Jp$!uw:!s`+!$bi+!#Gu1S!}B,T!#=9G!%&O=PO3S7!$2{$Q7H!#5%C!sU$!%Am$Q7IQ7!&IR77!&Pr%79!#4c3e!#4c:QO3S7J!#4c%cO2S7K!#=I9b!#4`?aO!{1$L!#4`/f!#4`%!$Hu=c!#GuVg!#4_P!#Gu,!#6Q-7!$H^=c!#=2JcO3S7!$H^27!$H^'6!{2FQ2^Q6hQ6!#dE/Q1@fg!#4K,g!#4K;g!#4K,gO1Q7KO!#4K:!sQ,!s2$!#4K6fO2S7OQ!%e1$FO2S7PO2S7Q!sK0!&fN$fe!sH&RO2S7!&pT&37Q7D!tN0U!#H\$4fb!#4G-jQ!#4M'13Q6KQ!#vg$!#?V%!#R~-!}l:!#Uj$!zZ%T!z2,!&@mG!$mR0p+01DO2S7U!#51%!#ryD!|E$!$4$$Q7V!w:2!}F+!%fy$Q7J!}F4f!}F;R!#Gc'dO!#Gc:c!}@@b!t8%!}=-g!}=&W!}==d!#GcYD!}U7h!}WQ!#Gc/!#3H-7W!}W=d!}WKdO3S7X!}W3XO!}W'!%b<V6hQ6f!}m$!#]^&6kQ!#qJ$!z~&YQ!#:0'!#P5%!{24!#P/$!x@%V!ws,W!#GVDZQ!#:S3!#9S0SO3S7!#fw%7[!{3D!sU$!#jl$Q7!#fv&eO2S7!#Xs$7^Q!{@2!zq0!se$_!t<&_!{Q4h!{Q;TO3S7`!t=&fO2S7a!#GV-!&@U$!#:_,!{Z>!%9Q$7c!{]0i!{]&d!{]=f!#GV-!#_n$!#9wGjfi!{LOOKS7f!#GV:cO!}f07d!{[=!t}$S7g!{^GfO3S7!%/|27!%/|'6!%@O$7!$fX?!xb1@fi!#:/,i!#:/;i!#:/,iO1Q7]O!#:/:!sQ,!s2$!#:/6!$LE$fh!#GT'!&E$0g!sE%g!#:%%kO2S7!#BU&3LQ7R!tH0U!#HK$4fd!#:%-zQ!#:/'!}oM!}<7p+0!tU%m!#9?%F!#GJ-!|T$!{=%!z&=!#6d7FQ7f!#GJ$!xi'7!$kXMO2O2Q!#k81!$#J+!#Fb'!#Gl-!uq5!s`+!$VU+!#GD1W!}0,X!#<rF!$kL-!#4o2!~y$!&|O%7n!#4oC!sU$o!y`%7oQ7a!sU/!#<|'!#nk$Q7`!#4Q3i!#4Q:UO3S7p!#4Q%gO2S7q!#=&9f!#4N?eO!zy$r!#4N/j!#4N%s!#4N<g!#GDVk!#4MP!#GD-!#6?,7s!#46<g!#<kJgO3S7t!#432tO!#43&jO!zvC2^Q6xQ6y!xk1@fk!#49,k!#49;k!#49,kO1Q7qO!#49:!sQ,!s2$!#496!$N6$fj!#3r%uO2S7v!sH0iO2S7wQ!%lR$!sK$xO2S7!u4'3_Q7!$~:2f!tD$ff!#4?,!#UE$!#hY'6{Q!#v=$!#?B%!#4]$LQ!}j>7!}N-X!z0,Y!}NH!$^r/p+01HO2S7{!#5%%!#QbD!|C$!%3S%7|!w:2!}D+p!x,%7p!}D4j!}D;V!#GB'hO!#GB:g!}>@f!t8%!};-k!};&}!};=h!#GBYH!}S7l!}UQ!#GB0!#3F,7}!}U=h!}UKhO3S7~!}U3~O!}U'!$sSV6xQ6v!$0v%7FQ!#pn$!zx%8!t]$!#~_$!#Of%!{+47!$8g,Z!wm,[!#G<C81Q!#:K3!#9K0WO3S8!xn$6Q82!{,D!sU$3!{,%8!z7'iO2S84!uD%5Q!{:2!zk0!se$!%gp%8!%gp4l!{K;XO3S87!t=&jO2S88!#G<,89Q!{T/i!{T@!|4$S8:!{W0m!{W%8;!{W=j!#G<,8!%nj$!#9oGnfm!{FOOKS8=!#G<:!z9$!u/,8;!{U=!t}$S8>!{XGjO3S8?!{X28?!{X+w!vQ%!#O{=!x`1@fm!#:#,m!#:#;m!#:#,mO1Q!yZ%!sL-!#:#+!sQ,!s2$!#:#6lO2S8AQ16fl!#9]$8BO2S8!#gn0k!te$fk!sH&DO2S8!#gn&3~Q7x!tN0U!#H7$4fh!#:#-SQ!#:,'!}sM!}@7p+01JO2S8F!#9=%!#Xa+3Q!|X%!{A%!z-=!#6b7JQ8=O5O4Q!xm+8!#U#Q!uO'z!uU?!u='!$UJ,!#F|1[!|p,\!#<TG!&gG/!#4W0!~a$!&[W$Q8G!#4WC!sU$!'O\%8HQ88!sU/!sX'8!';[%87!#493m!#49:YO3S8I!#49%kO2S8J!#<d9j!#46?iO!|c$K!#46/n!#46%L!#46<k!#F|Vo!#45P!#F|,!#6#-8L!#3v<k!#<MJkO3S8M!#3s2MO!#3s%7EO!zXA2^Q!&d>'^O2S8!zJ0Q1@fo!#4',o!#4';o!#4',oO1Q8JO!#4':!sQ,!s2$!#4'6!#NU$fn!#T?&8O!sE0!$81$fm!#3}%PO2S8!#gd&4AQ8!#gB2j!t>$fj!#3}-lQ!#4''!#gx$8NO2S8RQ13Q!$1=$!}e;!#Tn$!zS%\!z',]!}IG6!&cU,!#4`$LO2S8S!#4`%L!}?D!|>$!%4l$Q8T!w,2!}?+!&Nl$Q8I!}?4n!}?;Z!#Fw'lO!#Fw:k!}9@j!t8%!}6-o!}6&U!}6=l!#FwYL!}N7p!}PQ!#Fw/!#3A-8U!}P=l!}PKlO3S8V!}P3VO!}P'CO2!s$S!}a&d!}a&WQ2^Q!#}p$!#O5%!zv4!#O/$!x+%^!w_,_!#FiDXQ!#:83!#980[O3S8!'/3%8Y!zwD!sU$!$[-$Q8Z!z%&mO2S8[O!~A$\Q!{+2!z]0!se$!']8%8]!{=4p!{=;\O3S8!%%z$;fnO2S8_!#Fi-!$#e$!#:D,!{F>!$mP$8a!{I0q!{I&!&S'=n!#Fi-cQ1!#9\Jrfq!{8OOKS8d!#Fi:!$}{%!{G+!&Rr=!t}$S8e!{JGnO3S8f!{J3f!{J+!%Qb$8!#OJ;!x^1@fq!#9b,q!#9b;q!#9b,qO1Q!yX%!sL-!#9b+!sQ,!s2$!#9b6!#U{$fp!#9C%hO2S8i!sH0oO2S8jQ!%mS$!sK$kO2S8!#g%&4^Q8P!tN0Ufl!tD$fl!#9h-yQ!#9n'!#g_$!#z}$!#Qn%m!sD$!~'F!}P7p+01NO2S8n!#9?%N!#Fy-!|h$!{Q%!z>=!#6d7NQ8d!#Fy$!x}'8!#T^Q!uI'!uO:!u7'!$TT,!#Fs1_!|z,`!#<PG!$hX,!#4a2!~k$!$D\%8!%rgD!sU$!%rg%8pQ8_O!#<Z6!#i]$Q8^!#4C3q!#4C:]O3S8!$B`$;!yt%r!#<`9n!#4@?mO!yQ$s!#4@/r!#4@%t!#4@<o!#FsVs!#4?P!#Fs-!#61,8t!#4$<o!#<IJoO3S8u!#3}2uO!#3}&!&w/?Q2^Q7OQ7!%o@1@fs!#4',s!#4';s!#4',sO1Q8rO!#4':!sQ,!s2$!#4'6rO2S8vQ16fr!#3a%wO2S8x!sK0q!te$fq!sH&yO2S8!|L'4oQ8!#fm2!$Wy$fn!#4',!#TD$!#gK-!#u#$!#4'%{!sD$QQ!#G9'!}f5!#Qy$!zT%`!z+,a!}JH!#rw/p+01PO2S8|!#4[%P!}@D!|?$}!vk%8}!w:2!}@+!vF%Q8q!}@4r!}@;^!#Ft'pO!#Ft:o!}:@n!t8%!}7-s!}7&!'7o=p!#FtYP!}O7t!}QQ!#Ft0!#3B,8!'8^=p!}QKpO3S90!}Q29!vq$!}Q$!#qDC!s$5!}d$k!}m$!#Ns$!zf4!#Nt$!wt%b!wO,c!#FdC91Q!#:%3!#9%0_O3S9!xP$6Q9!#fOD!sU$!#fO%9!yq'qO2S9!#fO$9!#fO@!se$!#fO%9!#fO4t!{,;`O3S9!#fO&rO2S9!#fO-9!#fO0q!{6@!{n$S9!#fO0u!{9%9!#fO=r!#Fd,9!#fOMvfu!{$OOKS9!#fO;oO!}B09!#fO=!t}$S9!#fOGrO3S9!#fO29!#fO'7v!vQ%!#aK9!x\1@fu!#9],u!#9];u!#9],uO1Q9!#fK<!sQ,!s2$!#9]6t!t@$ft!#YF&9A!sE0!&`b$fs!#9W$9BO2S9!#fg&5;Q8!$O'2!#AJ$fp!#9W-!}K$!#f{-!#z?$!#9W$9DQ13Q!$/}$!}{A!}H7p+01RO2S9E!#9#%R!}>-!|`%!{I%9!#fWPRQ9!#fW$!xu+9!#fWR!uC&!uI4!u1'fdO2Q8W!v^&!}5$c!|e,d!#<'G!&2G-!#4L1!~V$!%+y%9F!#4LC!sU$G!yC%9GQ9!#fD79!#fD%9!#fD4u!#4-:aO3S9!%'$$;fsO2S9I!#<;9r!#4'?qO!yD$J!#4'/v!#4'%K!#4'<s!#FOVw!#4&P!#FO,!#5t-9K!#3k<s!#;|JsO3S9L!#3h2LO!#3h%8!#fD=Q2^Q7wQ7x!xe1@fw!#3n,w!#3n;w!#3n,wO1Q9IO!#3n:!sQ,!s2$!#3n6!'Ti$fv!#3n'M!sE0u!sE%u!#3n%NO2S9!#fX&5KQ9B!tH0Ufr!t>$fr!#3n-!|y$!#fl-!#t-$!#3n%PQ13Q!$/W$!#Sv%!#3z38!&DD,d!y|,!+6oG!$]{0p+01TO2S9Q!#4F%T!}8D!|7$!'=c%9R!w42!}8+!$Yj%9H!}84v!}8;b!#FG'tO!#FG:s!}2@!#Gz%!}/-w!}/&!'=c=t!#FGYT!}G7x!}IQ!#FG/!#3:-9!'=f=t!}IKtO3S9!'=f29!'=f'8!#f=V7wQ7u!}g$!z`4!#NA$!wn%f!wI,g!#FADUQ!#9l3!#8s0cO3S9!%y/%9!%y/D!sU$!%y/%9!%y/&uO2S9!%V+$9!%y/@!se$!%y/%9!%y/4x!{#;dO3S9!%y/&vO2S9!%y/-9!%y/0u!{0@!{h$S9!%y/0y!{3&!%y/=v!#FA-!%y/Mzfy!zzOOKS9!%y/;sO!}<09!%y/=!t}$S9!%y/GvO3S9!%y/29!%y/'8O!vQ%!%tj7!xZ1@fy!#9O,y!#9O;y!#9O,yO1Q9!%xw<!sQ,!s2$!#9O6x!t@$fx!#9O'e!sE0w!sE%w!#9O%fO2S9!%7J&5fQ9N!tH0U!#G6$4ft!#9O-!#e3$!#fS,!#yX$!#9O%h!sD$!#F#$!#YB$!}y:!}F7p+01VO2S9i!#8w%!}</!|^%!{G%9!%yqL!sm%9!%yt$!xs+9!%ytR!u=&!uC-!u''!$R4,!#ei1g!|d,h!#;|G!$ep,!#4K2!~U$!%mC%9j!#4KC!sU$k!yD%9kQ9!%xe79!$\E%9!%D>4y!#4,:eO3S9!%kJ$;fwO2S9m!#<49v!#4&?uO!yE$n!#4&/z!#4&%o!#4&<w!#F@V{!#4%P!#F@-!#5s,9o!#3j<w!#;uJwO3S9p!#3g2pO!#3g&!#ei;Q2^Q8AQ8!$%O/Q1@f{!#3m,{!#3m;{!#3m,{O1Q9mO!#3m:!sQ,!s2$!#3m6!'dF$fz!#3N%qO2S9r!sH0yO2S9sQ!%cE$!sK$!xH$!$kr&5vQ9f!tN0U!#G;$4fv!#3s,!#Sd$!#fC-!#sc$!#3s%!}D$!$-r$!#S^%!#4#3!#SX$!zP%h!z$,i!}FH!$xB/p+01XO2S9w!#4K%X!}<D!|;$x!vk%9x!w:2!}<+l!x,%9l!}<4z!}<;f!#FD'xO!#FD:w!}6@v!t8%!}3-{!}3&!+Sd<!t;$!#FDVX!}K7|!}MQ!#FD0!#3>,9!+T7<!u#4!}M<xO3S9z!}M3!{M$!}M$!$`1QO2O2!}d$P!}m$!zZ-!#N8$!wh%j!wC,k!#F>D!#n:$!$Y31!#8q-gO3S9|!yc&|!z[D!sU$!#mB%9!'l1$;!}m%~O2O2S:0!zh3!zA0gO3S:!#4$%:!&TM4|!zy;hO3S:!z8%;fzO2S:3!#F>,:4!{&0y!{&@!{b$S:5!{,0}!{,%:6!{,=z!#F>,:7!{0;!zp5~f}!ztOOKS:8!#F>:wO!}60:6!{'=!t}$S:9!{-GzO3S:!'@Q2:!'@Q'8!vQ&;!zm6!xX0@f}!#9M,}!#9M;}!#9M,}O1Q!yR%!sL-!#9M+!sQ,!s2$!#9M6!z{%f|!#F<&:<!sE0!&iz$f{!#9G$:=O2S:!%Q\&6CQ9!&TA2!#6x$fx!#9G-OQ!#9M'!#f3$!#y#$!#9G$:?Q13Q!$-T$!#Y7%!#9S3!}w%!}D7p+01ZO2S:@!#8o%!#O<+3Q!|\%!{E%!z2=!#6<7ZQ:8O5O4Q!xq+!x-7!s$?!u7'!#E6/!$0J$6fl!#F63k!|\,l!#;nG!$dg,!#4C2!~M$!+W_%:!+W_C!sU%!'Bs%:BQ:3O!#;x5:2!sv&2!#3}3}!#3}:iO3S:C!#3}%{O2S:D!#;~9z!#3z?yO!y?$E!#3z/~!#3z%!+V7<f{!#F6Up+01@!#3|P!#F9,!#5n-:!+VS<!th4!#3b;{O3S:!+V<2:!+V<'9!#[09Q2^Q8jQ8!&~g/Q1@!uT$!#3k+!s5&!#3n8!sR-4!s5,Q:DO!#3t9!sW1!s5'!#3z6~!tO$f~!#3z'H!sE0}!sE%}!#3z%IO2S:!&5o$3Q6PQ:!'5f2z!tA$fz!#3z-gQ!#4$'!#f?$!#sJ$!#3z%KQ13Q!$-H$!#Sb%!#4-3!#S\$!z]%l!z5,m!}SG8!#ea3\O2S:L!#4R%\!}ID!|H$!'85$Q:M!w:2!}I+!+ao%:!+ao3!|'%!}I7j!#FC'|O!#FC:{!}C@z!t8%!}@,!xV$!}C&N!}C=|!#FFY\!}[:A!}`T!#FL/!#3T-:N!}`=|!}`K|O3S:O!}`3OO!}`'!'|RV8jQ8h!~&$!z]$!#N:$!wk%n!zQ,o!#FFC:PQ!#:%3!#9%0kO3S:!'?~$Q:Q!z^D!sU$!#mA%:R!yh&}O2S:SO!|o$T!zk3!zD0!se$!+Y:%:U!z|3!xL$!{#;lO3S:V!t@&~O2S:W!#FI-X!{00}!{0@!'iR$:Y!{33B!{3&Z!{3=~!#FL-[!{6;!zv8C!t1$!{$UOKS:\!#FX:!+;P%!{7+Z!{7=!u1$S:]!{:G~O3S:^!{:3^!{:+!'A$$:_!zw4!xh0@!uh$!#9l0B!#9l>B!#9l0BO1Q!yn%!sR-!#9l/B!#9l0B!#9l7!w9$!tR$!yw&!#9r%`!sK3@!sK+!+C-$S:aO2S:!+U,&6lQ:I!tZ0U!#Gk$4f|!#9x-uQ!#9~'!#fh$!#yT$^O2S:cO2S:d!sG$AQ!#Yj+!#:/3!~P%!}u7p+0!sq%e!tz&^!#Fw-!}5$!{s%!z]=!#6m7^Q:\!#Fw$!y8'!xM5!s$AQ8!&2~0!$Q:+!#Fq1o!#4q+p!#<DG!$dW,!#4n2!~u$f!yx%:f!#4nC!sU$g!yJ%:gQ:!+-;7:!#tF%:V!#4P6B!#4P:mO3S:h!#4P$!ye&S:i!#<Z9~!#4P?!'8K$:j!#4P2C!#4P%k!#4P;!tG&!#F}WDp!#4U[!#G1-!#6V,:k!#4>;!tw7!#4>:!sR%3S:l!#4A2lO!#4A&!$Tq7Q2^Q8vQ8!$3t1@!ud$!#4G0D!#4G>D!#4G0DO1Q:iO!#4G=D!#4G0D!#4G;!#CQ$!xJ&!#4G%m!sK3B!sK+!'}7$S:nO2S:!'{,&6}Q:a!tZ0U!#H8$4f~!#4G,!#Tm$!#g<-!#tL$!#GA%p!sD$MQ!#Tg+!#4P3!#Ta$!{#%p!}{,q!}{H!#f^3`O2S:q!uO&`!}qD!|m$!$0K$Q:r!wF2!}q+!&kS%:h!}q7C!}q;n!#GD&p!#8z$!}k9!zE$!}n@!#Z/%!}k1D!}k&s!}k@A!#GMY`!~':Ep!~0_!#GY0!#46,:s!~0@A!~0NAO3S:!%@22:!%@2'9!%v\V8vQ9BQ2^Q!#OP$!zi%r!zi,s!#GYD!|-$8!$MT=oO3S:!+fN%:!+fND!sU$!&h%%:w!y},BO2S:!#aY%y!{-3!z\0!sh$!+X+%:z!{?7E!{?;pO3S:{!tC,CO2S:|!#G_-}!{H3B!{H?!xR'2S:~!{N3F!{N%;0!{N@C!#Gh,;1!{Q;!{98G!t4$p!{C`OKS;2!#Gt9p!#:1%!}x-;0!{U@!uC$S;!{XKCO3S;4!{X2;4!{X+!%vI$;5!{;2!y/0@!u{$!#:Z0F!#:Z>F!#:Z0FO1Q!z5%!sR-!#:Z/F!#:Z0F!#:Z;!+ti$!s0$!#:Z&;6!sK3D!sK+!+df%;7O2S;8!sN&7GQ:n!tZ0Up!#H~&4!s0$!#:`-JQ!#:f'!#hU$!#{9$!#:`$;!$ME$eQ!#[M+!#:l3!~u%!~B7p+01bO2S;:!t}&!'hg-!}W%!|:%!zs=!#7F7bQ;2O5O4Q!y<+!xN3!s$C!#4z/s!#4z+t!#<eG!$Gi1k!~{2;!+gc$Q;;!#4wC!sU$<!y1%;<Q:|O!#<o6!'XJ%:{!#4V6!+t6;qO3S;=!#4V+DO2S;>!#<u<C!#4SB!+t<$;?!#4S2!+t?%;@!#4S?D!#GhYHp!#4Ug!#Gt-!#6e,;@!#4;?D!#<jMDO3S;!&'[2;!&'[':!&h>5Q2^Q5fQ:c!y81@!un$!#4>0H!#4>>H!#4>0HO1Q;>O!#4>=H!#4>0H!#4>;!%=P$!s0$!#4>'B!sK3F!sK+!,&p$S;CO2S;!$-8$3Q7UQ;7O!#4>3!+r:$!s0$!#4>-bQ!#4D'!#hq$!#v0$!#4>%EQ13Q!$0y$!#Uk%!#4J3!#Ub$!~9%t!~9,u!~9G!#vW'!#4n'dO2S;!%Co&d!~/D!}'$!$Y0%;G!wL2!sX';!'U|%;=!~/7!+ph;r!#Gx-!,JA;p!#8e$!~%AC!tD%!}~1!+pk%;H!}~@E!#G{Yd!~>:Ip!~Ck!#H//!#4U-;H!~C@E!~CNEO3S;I!~C3IO!~C'<O2!s$S!#]e%v!{J$Q2^!zy&v!zy,w!#H0C;!|>$9!#Zs=sO3S;!,n9%;K!{-D!sU$!'R`%;L!z5,!~<$!#c1$;N!{>3!zl0!sh$!+5\%;O!{O7I!{O;tO3S;P!tC,GO2S;Q!#H0,;R!{X3F!{XC!|>$S;S!{[3J!{[&T!{[@G!#H0-U!{^;!{F8K!t4$p!{PlOKS;V!#H<=!+pz1;T!{b@!uO$S;W!{eJGO3S;!&#g2;!&#g':!+[5$;Y!{F0!y90@!v,$!#:z0J!#:z>J!#:z0JO1Q!z?%!sR-!#:z/J!#:z0J!#:z;!%F;$!s0$!#:z'Z!sK3H!sK+!+z;$S;[O2S;!%?'&7mQ;CO!#:z3!&{o$!s0$!#:z-oQ!#;$'!#is$!#}0$!#:z%]!sD$<Q!#\F+!#;-3!#\@$!~L7p+01f!tz+!#f4-!}^%!|A%!zz=!#7Z7fQ;V!#H7$!y7'!xI1!s$E!tz'!,#L1k!~L3!%53%;^!#4HC!sU$_!xP%;_Q;QO!#<P6!&a=$Q;P!#4#6!+oD;uO3S;`!#4#+HO2S;a!#<V<G!#3|B!yl&b!#3|2!+oY%;c!#3|?H!#GYYLp!#3~s!#Ge,!#6B-;c!#3d?H!#<HMHO3S;!&ly2;!&ly':b!yq42^!#rq+!yn6!x;$!,|\%;e!ynD!sU$!%to$Q;fQ;!&CK$;g!yq4!%|i%;`!yq7K!yq;vO3S;!#o0,IO2S;!#o0,S;j!yt3H!ytCG!tq%k!yt3L!yt&l!yt@I!#:r-m!ywPMp!y|wOKS;n!y},!|C-;l!y}@!u@$S;o!z$JIO3S;!$W%2;!$W%':!&Vo$;q!z%-!yL0@!ut$!#:a0L!#:a>L!#:a0LO1!yu&!sR-!#:a/L!#:a0L!#:a;!#CW$!s0$!#:a'r!sK3J!sK+!,&V%;sO2S;!,MT&7{Q;[O!#:a3!#L3$!s0$!#:a,!#\S$!#p5-!#}t'!#:d%u!sG$HQ!#\J+!#:p3!#\D$!#Fe$x!#Fe+y!#N`G!~P0p+01h!uU+!'[4-!}o%!|c%!{D=!#;<7hQ;n!#;<$!yh'!xz/!s$G!#4F?!~h$!#ib%;!#ibD!sU$!#ib%;wQ;!#qZ7;!#qZ%;!#qZ7!+x7;wO3S;x!#4C+JO2S;y!#;6<I!#4@B!#D-%z!#4@2!+x@%;{!#4@?J!#;6YNp!#4By!#;<-!#6d,;{!#4=?J!#;<MJO3S;|!#4:2|O!#4:&o!yo22^Q9sQ9t!yF1@p+01N!#4@0N!#4@>N!#4@0NO1Q;yO!#4@=N!#4@0N!#4@;M!}D+!,rE&S;}!sK3L!sK+!,+D$S;~O2S<!vM%3Q8FQ;sO!#4@3!&[9$!s0$!#4@-DQ!#4F'!#is$!t$%!+um&S<1Q13Q!$3a$!#\L%!#4L3!#\F$!#4@$z!#4@+{!#4@G!&SF3j!uU+!$ngDwO3S<!sH$4Q<2!wL2!~=+!$u,$Q;x!~=7!+uf;x!#[w-KO!#[w=J!~7C!%,V%!~41!+ui%<3!~4@K!#[wYj!~L:!z?%p!~Qx!#\10!#4u,<3!~Q@K!~QNKO3S<!#t`2<!#t`':mO2!s$S!~r$!'^o/!#9i0yO3S<!{0$6Q<!'Mr&S<6!zU=!sX$7!zU&7!y\,LO2S<8!se%9!ze3!z;0!sh$!,hU$Q<:!zv7O!zv;zO3S<;!tC,MO2S<<!#GR,<=!{#3L!{#C!{e$S<>!{&3P!{&&?!{&@M!#GR,<@!{,;!zm8Q!t4$p!zw~OKS<A!#[X=!+vI1<?!{1@!ua$S<B!{4JMO3S<!+;42<!+;4';!&y\$<D!zi+!yG0@p+01P!#:W0P!#:W>P!#:W0PO1Q<8O!#:W=P!#:W0P!#:W;!#c1$!s0$!#:W&<E!sK3N!sK+!,#%%<!s'$!'{`&8SQ;~O!#:W3KO!#:W&K!#:W-\Q!#:]'!#p4$!t$%!+E<&S<!#:E$mQ!#\%+!#:c3!#[{$!#:W$|!#:W+}!#:WF:!':@/p+01l!uU+!$w2+3Q!~G%!}&%!{c=!#7j7lQ<AO5O4Q!yf+!xx,!s$IQ!#4T>zO3S<!&rh%<IQ<<O!#<'5<!#|}%<;!#436!+uv;{O3S<J!#43+NO2S<K!#<1<M!#40B!&\S$<L!#402!+v#%<M!#40?N!#GBYRp!#42~!#42%!#GN,!#6`-<M!#3p?N!#;{MNO3S<!&sa2<!&sa';!yl0Q!,3?+k!x@3OO2S<P!x~$!#nS$!yt1@p+01R!#4?0R!#4?>R!#4?0RO1Q<!&s{;!sW1!s5'!#4?9Q!}C+Q!#4?'Q!sK3P!sK+!,&\$S<RO2S<!%8d&8nQ<FO!#4?3!$cT$!s0$!#4?-tQ!#4E'!#iQ$!t$%!+tb&S<T!sG$!}G$!#U_%!#4K3;!'UG,~!{N0!+tRG!#~7'!#4B'n!uX+!&^:D!xP$!+4/$Q<U!wO2!~n+!&t8%<J!~n7!+tH;|!#Gs-OO!#Gs=N!~hC!#n}%!~e1!+tK%<V!~e@O!#GsYn!~}:!#3&~!#3&-!#H#/!#5Z-<V!#3&?O!#3&MOO3S<W!#3&2WO!#3&&!'/qQO2O2Q!#31$!#3M/!xw$!,dW&!zE8}O3S<!'\Y%<X!yL,PO2S<!|}$S<!'\\@!sh$!%?D%<[!zf7S!zf;~O3S<\!tC,QO!+gn-<]!zl3P!zlC!%I%$<^!zo3T!zo&_!zo@Q!#G`-!%LZLp+0!#4Y$Tp!zd~!zd/OKS<a!#Gl=!#7J%!zv+_!zv@!um$S<b!zyJQO3S<!%MM2<!%MM';Z!wJ%!%HC%!yN1@p+01T!#:Q0T!#:Q>T!#:Q0TO1Q<YO!#:Q=T!#:Q0T!#:Q;!+s`$!s0$!#:Q'e!sK3R!sK+!+}\%<fO2S<!#d`&8|Q<!&tW1p!#Hm&4!s0$!#:Q,!#[y$!#iA-!t$%!+DQ&S<h!sG$BQ!#[p+!#:]3!#[g$!{w+A!{L0B!#:TG!->e-5p+020!u['2!+1U-!~T%!}:%<!%NAO20Q<!%NA$!yj+<!%NAR!#3z4<!'[z%<\!#3i6!+tY:p+!$a1$<i!#3l+RO2S<j!#;Z<Q!#3lB!+tb$<!#tz3!+te%<!#tz@R!#GDYVp!#3n~!#3n5!#GP-!#6P,<!#u7@R!#;LMRO3S<m!#3Q2mO!#3Q&t!y$-!#GN+o!xM6nO2S<oQ14Q<nQ<jO2S<!+Fn2p+01V!#4%0V!#4%>V!#4%0VO1!t#$O!#4%;V!#4%0V!#4%;U!}#'1U!#4%'q!sK3TO2S<r!sN&!,%U$S<sO2S<!#3H&9EQ<!%Mn1p!#HZ&4!s0$!#4+-GQ!#42'!#i,$!t$%!+sa&S<uQ13Q!$2s$!#UE%!#483!#U<$!|7+C!{d0!+s[G:!,dJ/p+0!-tJ$6!s0$!#GZ0<oQ<pO!#G94i!x0%<i!~f7U!~f>A!#G<-SO2S<v!~c=R!~cC!$1B%!~`1!+s9%<w!~`@S!#G?X22!~x:Wp!~}~!~}:!#GK0!#5a,<w!~}@S!~}NSO3S<x!~}3xO!~}'rO2!s$SQ!#3'$!#3J2AO3Q<v!#GN+!~h+!yY2BO3S<!-LV%<y!z?7W!z?>C!z?/UO!#Fj/z!z?3T!z?C!%/X$<{!zB3X!zB&|!zB@U!#Fj-}!zE;!z,8Y!t4$p!z7~!z75OKS<~!#Fp=!+s11<|!zC@!us$S=0!zFJUO3S=!'e^2=1!zF+!$|]$=!yw%1!#9k3X!#9k0X!#9k>X!#9k0!sR$!yH'TO2S=3O!#9x=X!#9x0X!#9x;WO2S=4!#8Q%!+r_%=5O2S=!$eW3!%$[$!s0$!sN&7O2S=!#zb&9QQ<!#{F5!-lc$!s0$!#9{-SQ!#:%'!#hQ$!t$%!+CD&S=9Q13Q!$25$!#[%%!#:/3<!'#P+p!$EK$!{c-F!#9{F!#|o'!#9{'4!u['2!'h4Cp!~e&=:!w1%=:Q!w[,!}}%!|^=!#7}74Q<~O5O4Q!zO+=!#4vC!s$1Q!#3E4U!#3EB!+rh$=;!#3E2!+rk%=<!#3E?V!#FCYZp!#3G~!#3G8!#FF-!#6+,=<!#3&?V!#:GMVO3S=!+R>2=!+R>'<!+[^'!#Y~0!#8m1DO3S=>!#31$=>!#{@&=?!xF0Y!#9V=E!#9V-WO!#9V'S=!'dQ/!#46%Z!#4E0Z!#4E>Z!#4E0Z!#4E-VO2S=AO!#4E=Z!#4E0Z!#4E;YO2S=B!~s&!+i-%=CO2S=D!sQ3XO2S=!&@J&!+uB$S=!s'$!#3d&9iQ=!$ea5U!#4H'!+rU-!#U%$!#hZ-!t$%!+rX&S=!#tq$!~8$!#Tx%!#4T3<!%Ny+p!$?2$!|f-!+rKG;!u^-!#4H$6!#4H'6!#4HF!yZ$!#sl%=IQ!w^0=?Q=@O!#Fh3V!#30B!,^/%!#3,0!+qL%=J!#3,?W!#FhY6!#3E9[p!#3J~!#3J8!#Fh/!#6--=J!#3G?W!#3GMWO3S=!-Wl2=!-Wl'<!'#XA!s$7Q!#3?1Z!#3?=FO3S=!$d$,!|k$M!#3E&Q2^!sp0X!yGCWO!|@$N!yJ3\!yJ&O!yJ@Y!#Ep,=P!yM;!y58]!t4$p!y?~!y?5OKS=Q!#Ep=!+pN1=O!yK@!us$S=R!yNJYO3S=!+MG2=!+MG'<!&s2$=TO!#En6\!#8O0\!#8O>\!#8O0\O1Q=!$bx?\!#8B0\!#8B;[O2S=!$+~&!+d`%=VO2S=W!sQ3ZO2S=X!sQ&!+y9%=YO2S=!#ad&9wQ=!#y:5!&<h$!s0$!#8B-tQ!#8H'!#fK$!t$%!+AF&S=[!sG$EQ!#F3'!#8N4<!#y:+p!$C4$!{W-J!#8BG\!t}-5p+0!/Kh$6!s0$!#8BF!}t$!'fE%=\!w^2!s['=!$E^$Q=L!#Ql6[!~{>G!#?<-!v[$!#Y&-!}X=!#8#78Q=Q!#Fj$!{I'=TO2!s$OQ!~rR^p!~w~!~w:!#EH,!#5\4!+ri$!~d@Z!#91MZO3S=!/-o2=!/-o'<!%K_%!#dn,!xN2HO3S=^O2S=_!y7$!$he$S=!+6V1@p+01^!#390^!#39>^!#390^!#Db-!~$$!$[]?^!#3F0^!#3F;]O2S=b!}q&!+cc%=cO2S=d!sQ3\!|f'1!+qr%=eO2S=!,:&&:@Q=YO!#3C3!+n{$!s0$!#3C,!#R_$!#eb-!t$%!+o%&S=!#E$$QQ!#E-'!#3O4=!$[c+p!$;x$!y>-!+ntG;!$R|/p+02:!u['2:!#3CF!xl$!'Iy$Q=hQ!w[13Q=_Q=`O!#330]!#33=IO3S=!#pz,!/:E;!xt$!#?/B!w4&!|N1!+nf%=j!#?+?[!#EPY:!#3M9_p!#3R~!#3R8!#EP/!v<5X!v<1=j!#3Z?[!#3ZM[O3S=k!#3Z2kO!#3Z&!%M1V!#3d%i!$,f+!#7hJap+01`p!wK~!wK5OKS=l!wB>!+k|3p!%VC$!zX$m!wO@]!#Ci$n!#Fa&o!wUD]O3S=!$l32=!$l3'<!&f`$=!-j2/!#7H%`!#7W0`!#7W>`!#7W0`!#7W-\O2S=!'&t;!sd1!s5'!#7W9!'~p$!s0$!tZ4!sH%^O2S=s!sK&!+t}$S=!vx$!$\m&:LQ=!-zy1p!{J%!#7Q%[!#7Q-GQ!#7W'!#c8$!t$%!+=?&S=vQ13Q!$++$<!#7]9=!#uQ0M!xg0N!#7QF!#vz'!#7Q'<!v$'2<!#7QFJO3S=!$j<%=wQ=!''77!#772!s[$!$_9%=!$_97_!#7u=K!#D&-]O!#7r=\!#7rB!+j41=m!#7e?]!#7eY<Q=l!#E6$!|n&Q=!$o6R!}GF^O3S=!,=^2=!,=^'=!$TT$2^!slA_O3S=zO3S={!so1!&Dy'=6O2S=!,pV1!~#$b!~61b!~6?b!~61b!~6/!|y$!,wB;!sd1!s5'!~6:a!{4'1a!~6:`O2S=~!sK&!+lj%>0O2S>!+k=&:eQ=!&=01!x|&!~6&]!~6/ZQ!~<+!#`~$!t$%!+j$$S>2O2S>!}1%qQ!#C3'!~E5!#OM$!{0+O!~90!+ivG<!-A6/p+0!/op%!s0$!~9GLO3S>4!w-%>4Q!wX1!~9;!s[$!$cp%>5!~97a!~9>M!~9/_O!~9>^!~9C!+1^%!#;S0!+j1%>6!~F@_!~FZ>!#>j9!y~$bp!#>t~!#>t3!#C,A\!v<1>6!#>\?!v/2={Q=|O2!s$QQ!#3W1!#4'6`O3O!#3l&G!#4[%!sV?aO3S>7!sY&S>8Q!#kY-!#4E'd!#4E0d!#4E>d!#4E0d!#4E-`O2S>9O!#4E=d!#4E0d!#4E;!+Xe$!s0$!#4E9b!sH+!+le%>:!sK+:qQ>0O!#4?3!%<B$!s0$!#4?-fQ!#4E'!#\{$!s}%!+5J-!#|O$!#PL%!#4E3!#PC$!}0+Q!|`0R!#49G!&jC22!&,,'2@!#49FNO3S>!0$d%>;Q!wL1!#49:!s[$!#@]$Q><!#496c!#49=O!#49-aO!#49=`!#49B!+a{1!vW%d!#49%=!#49?a!#49Y@!#499e!tI$p!#4C~!#4C3!#49A^!v<1>=!#49?a!#P@9>7!z%%!~c$O2!s$S!s^$ZQ2^Q=UQ=V!yn1@p+01f!#3L0f!#3L>f!#3L0f!#3L-bO2S>!%`j?f!#3L0f!#3L;e!|S'1e!#3L9d!sH+!+ew$S>!$eG+;:Q!#3Z,!#3L'aO!#3L&a!#3L-uQ!#3R'!#]+$!s}%!+bp-!#6{$!#LG%!#3X3=!&BN+p!$0P$!{s-!+b`G<!%9022!&+2'2B!#3LFPO3S>@!vz%>@Q>!%`j7!~f3!s[$!&UV%>A!#3L6e!#3L=Q!#3L-cO!#3L=b!#3LB!#^C%!#3L0!+bs%>B!#3L?c!#3LYB!#3L9g!tI$p!#3V~!#3V3!#3LA`!v<1>B!#3L?c!#\fMcO3S>!$|O2>!$|O'=WO2!s$SQ=UQ=eg00W^S>D!z:-@p+01hO1O2S>E!#3s+h!#3s%S>FO!#3v6!sX&G!#3y+h!#3y-dO2S>HO2S>IO2S>!$lP-!#4#/!sm&K!#4&+h!#4&%S>LO2S>!'=;/p+01gO2S>N!~j&!+Qm%>OO2S>P!sQ3fO2S>!#X4&!+ee%>RO2S>!#>[&;FQ>?O2S>T!to-U!wu&S>U!#4E%cQ1YO2S>VO2S>WQ13Q!#Nh$!#Y~-!t4%!+/?$S>XO2S>Y!sJ$!sV$!#Nb%!#4]3!#NV$!}H+U!|x0V!#4QBS>!$0>$!#is3DO2S>[!#4W%!+ed$S>\O2S>!-:?/!#4]3RO3S>!u7$_Q14Q>^Q!x3%`O2S>!/vD'!#4f:!sd$bO2S>cQ16Q>!%}Q$S>!x{$e!#4%/g!#4o%S>f!#4r6S!#4r-!+Oc$>!+Ti%S>hO2S>!&Ez$!sx-d!#4{%S>j!}h<!+[q1!w+%h!#4~%!&Bk@eO2O3S>l!tS'!%J=O2D!#5+9!tO%p!#56~!#563!#5+$S>n!vE<!+ix1>!&D+@!v8&!%Lf%S>!$[v$!#55>eO3S>qO3S>!%Q-$!#58'q!#58%S>sQ=!yL$!w`$uO2S>vO2S>wO2S>xO2S>yO2S>zO2S>{O2S>|O2S>}O2S>~O2S?0O2S?1O2S?2O2S?3O2S?4O2S?5O2S?6O2S?7O2S?8O2S?9O2S?:O2S?;O2Q>DQ>EQ>Fp!#j#'O4!s;$JQ?;!s/$GQ>!#{&-!sD%MQ?:!s/$KQ>!s]$!$Aj%!sD%PQ?9!s/$NQ>Op!$aM%!sA%SQ?8!s/$QQ>Rf{fz!s>&TQ?7Q>D!#4Q$fwfv!s>&WQ?6!s/$UQ>Vfsfr!s>&1Q?5Q>DQ=~Q>0fofn!s>%=uQ?!s/%sQ=tfkfj!sV&YQ?3Q>DQ:LQ>Xfgff!sV&WQ?!u{$=UQ=Vfcfb!s>&ZQ?1!s/$XQ=Yf_f^!s>&DQ?0!s/$BQ=Cf[fZ!s>&GQ>~!s/$EQ=FfWfV!s>&6Q>}!s/$4Q=5fSfR!t^&3Q>|Q>DQ9iQ>2fOfN!s>&ZQ>{fMQ>DQ<tQ>z!s/$rQ<sfIfH!sI&]Q>y!s/$[Q>!{w$!#W;$!sD&aQ>x!s/$_Q>`fAf@!s>&iQ>w!s/$eQ>h!s/$cQ>df9f8O4Q>ff=f0O1Q>gf0i223H50pB2122i233H48pB0123!sq&mQ>vQ>jf<!sY%lf!sR&!sK%!sI$pQ>uQ>nf8!sI%o!sI6rQ>tf!x2$!{e$f!s<$=bQ=cf1f0O4!s$Ui243H49!t2$4i253H47!s3$5f0O5!tI%i263H46!s3$6!s=+5i273H44!s3$7!s=+6i283H40!s3$8f2O5i293H4!sD%9i2:3H4!uJ%:f3!s[&7i2;3H33!s3$;!s[%<3H4!s7%<!sr&1!sT&:!sM/=3H41!s7$=i2>3H3!w>%>!sT+8!sT/?3H3!uc%?i2@3H3!uL%@!sT+>!sT/A3H3!v+%Ai2B3H3!sJ%B!sT+@!sT&!us'Bi2C2H!ur%C!sj%D3H3!vB%Di2E3H3!t{%E!sj+;!sT/F3H3!v;%Fi2G3H2!t{%G!sT+E!sT/H3H3!t;%Hi2I3H2!t{%I!sT+G!sT/J3H!v'&Ji2K3H2!sJ%K!sT+I!sT/L3H2!v;%Li2M3H2!wR%M!sT+K!sT/N3H2!u\%Ni2O3H2!u\%O!sT+M!sT/P3H!{=&Pi2Q3H1!u\%Q!sT+O!sT/R3H2!u\%Ri2S3H1!u\%S!sT+Q!sT/T3H1!u\%Ti2U3H1!sJ%U!sT+S!sT/V3H1!u\%Vi2W3H1!u\%W!sT+U!sT/X3H1!u\%Xi2Y3H1!u\%Y!sT+W!sT/Z3H1!u\%Zi2[2H!u[%[!sS+Y!sS/\3H1!u[%\i2]2H!uZ%]!sS+[!sS/^2H!uY%^i2_2H!sH%_!sR+]!sR/`2H!uW%`i2a2H!u$%a!sR+_!sR&4O5i2b2H!uU%bi2c2H!v&%cf3O5i2d2H!uC%d!s+$1fc!sh&a!sh&0O!/Se$!0-V31QfFO!#nu$QfE!s0%!0-^-1Qf?!sF+=!sF&!#As$Qf:!s@+9!s0+8!s0+7!s0+6!s^&s!s+$!#Fl$Qf3!s<%!0-b:3;!s+$3!s+$4Q1Qf<O!0?BU!%$Z,15!0Qq8Q39O4S?<O1S?!&6e%?=!#ZI8Q!sL%>!#Uh$?!%A/$!0Eu7!sz%?O2S?!-_U;!st&!&H4$Q?A!#ZS-!0Q#7!s{%B!vw'!0Q#639!0K&3?!-\d%??!uK5!0Q#7!t5%!&<[$Q?!0/p/!0Q#7!tB-!0Q#7!tb6!0Q#5!tD%!-#E%?!-k?/!0Q#7!tD1`!sFBa!sFBb!sFBc!uLHd!uL:!&Nb$Q?E!uL/!#I5$g!sY8!#LQ'!sZ$!#^$D!0Q#8!tq7!%:v,!0Nz6!t~%FO3S?!+Yy%?!+YyCQ!sV%!+Yz%?HQ?!-d+7!#P4-!sY&!+Os%?!+Os3Q?!&lO:!0djIdQ3JO5S?J!0PT@?JO4S?!%dW;!|B$!#_K<!0PT6!t@$!#Q^1!~&7?JO!0PT%?!+[J<Q?!%bE13:!tW:{!tWF?!+Zt<!t74!#Oh;!0P?6!y~$3S?!+[32?!+[3'!0P?8!z^%O2!s$Se!#;,$i2e6g_strm!s6$ei2f5g_msg!s5$fi2g5g_err!s5$gi2h6g_seek!s6$hi2i6g_skip!s6$ii2j7g_reset!s7$ji2k:!t,$ategy!s:$ki2l7g_level!s7$li2m6g_pas!s[%mi2n5g_eof!s5$ni2o7g_star!sF%oi2p7g_again!s7$pi2q5g_how!s5$qi2r6g_jun!tt%ri2s8g_direc!sh%si2t5g_ou!s5%ti2u4g_!st&ui2v6g_wan!sD%vi2w6g_siz!vQ%wi2x!t}$th!s6$xi2y4g_f!#>v$yi2z6g_mod!sT%zi2{3g_x!s3${i2|!v^$l!uQ%|!0ZpPf0OHi2}1gn3000112}0101H112|12{12z12y12x12w12v12u12t12s12r12q12p12o12n12m12l12k12j12i12h12g12f12ef1O1Q!1;94!~y72f3O5O4ei2~2H!#AX$~!s+$1i301!s7$!#I0%}o").
Qed.

Lemma gz_ok_pos_c3 : forall (g : G) p, gz_ok g -> - POS_MAX <= p <= POS_MAX -> gz_ok (set_pos p g).
Proof. ltac2:(KReplay.run1z (kr_t_PGzVprintf ()) [] "#1=9p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g00_ZS10p,3ptrp,2DSp,2ISO3g0000S11g00a7S12!sH3f1O4g000NS1!sR$iS14g00R_S15g00hIS16O1f1O2Q14f1Q16O2O2Q!t95Q13!s%$4g001ES17g00bXS18g00d5S19!tH40O4S1:O1S1;O2g001cS1<Q1;g002?S1=g002\S1>g003:S1?g003_S1@O1O1S1AQ!s@$4DS1BQ!s%,!sD$!sH%CO1O2S1D!u#%!tl&Q!tg$eOS1EQ!tK%F!uQ$Q1Fg004iS1GQ1Ag00flS1H!u&9IO2S1J!s}25Q16O1g00ilS1K!t&&L!t&&L!vV+3g00kHS1Mg00ljS1N!t19OO1!t#$Mg00nGS1P!sM7!sJ&!uM&Q1IO2Q1<Q1IQ!uk4>Q1?!s%'!vA&S1QO1S1Rg00obS1S!tW9T!u8&T!sj1!s%5BQ1CO1S1U!wG'!s$/S1V!t_+Mg011?S1W!uI>Mg012^S1X!umEg014:S1Y!u59Z!v1&ZQ1=Q!yJ$Q!tp$2S1[!t`05XS1\!t`B74S1]!sJB8QS1^!sJB9oS1_!sJB;PS1`!utH<nS1a!ut9b!ut&bQ!ud+g00Q:S1cQ11g01>KS1d!sb7g00P:S1e!sM%?hS1f!sm$7O2!z%$>!y]$n010!s#$20000O3!u4+@ES1g!u4HAaS1h!sJ,g01C=S1i!uF9jO3S1k!uK&k!xA-!zA%Q!z%%lO1S1mO2S1n!~Y51DZS1o!t#,Q!s{%p!{M&pQ!~71!s^,F7S1q!s^4r!t[&rQ!t;%g01GTS1sQ!w$$Q1Og01GmS1tO3O1!sr$!sj0!u^51O4O3Q1G!uP$H!sE7S1uO2O2pB1000!tx&!t>+IQ17!t9%!xP&IKS1v!s1%JfS1w!sx%g01LCS1x!tM8!uu$GQ!xk$Q1fQ!#4R51O4Q1tO2S1y!xz'Q1A!x}1Q!tv$3!tv%!z8$1M^S1z!xI7!u5'v!s+$!ts,O<S1{!tsFy!xw'!zS4!tT6PXS1|!s]$!zK%<Q17f!vh$<f0!#5=0l!#4q'2O2i201cpB0120S1}g01Q9S1~!tz'0AIS20Q11O1g01QVS21!{g83S22!|8&<!ug&2!uC$mO2!|K%S3S23!|K9O2!s$S!{+/Q18Q!#<v4g01\gS24!t@44f1O5S25O4S26O1S2!~[$<Q27!#9V47Q1EQ!sL%8!|Y%28!{+<Q!sz%9O2S2:O!#<56Q1K!st&;!st&;!#<0+Q1M!zR6!s{&<!#6B&Q!#;z4!sI$!#;{129!uK&9!uK5RQ!#;\4!t5&=!te&=Q!#:x-Q!#:s4!tB/MQ!#:o4!tb7!#:k4!tD&>!tz&>Q!#:\-Q!#:W4!tD2]!sFB^!sFB_!sFB`!uLHa!uL:?!uL&?!uL/!~n%d!sY8!#4I+2?!#:1HQ!#:+4!tq8!#:$,!#7C5!t~&@O3S2A!u'&AQ!#9\4Q!#9W/!sV%B!yG&BQ!{Y1!sY+q!sY4C!t1&C!t1+!#85&2<Q!#9HKQ!~865f2O5S2D!#9b?Q2DO4S2EO!#9c:29!#9c/!#7d1Q!#9T4!sx$O!#9UD!sN$!#9V$2F!#9V<!ti$!#8$+Q!#9Q4!yD&!tl8{!tlF2F!#9N<!tL4!#9I$}Q!#8a&Q!#8\%Q!#8W4!z:%3S2G!#8X2GO!#8X'Q!#8S4!zr&O2!s$Si211HpB1121f!s|&g01Uo!#;L$g01WK!u'1O2S2H!sD,kS2I!sG%O1Q!s1-1!s%Hg01YIQ2HO!s0$k!uF,O!#:=H[JS2J!{'4GfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OKS2KO4S2LO1S2M!|j&M!#:i:!sL$N!}k&N!|3>!sz$OO2S2PO!#:i;!st$Q!st&Q!#:iD!s{$R!#:i?K!#:i4O!uK&O!#:iJ!t5$S!te&S!#:iDK!#:iAK!#:iG!tD$T!tz&T!#:iDK!#:iAK!#:iAK!#:iAK!#:iAK!#:iG!uL$U!uL&U!#:iGK!#:i/U!#:i]K!#:iT!t~$VO3S2W!u'&W!#:iD!sV$X!yG&XQ!{Y1!#:i8!sY$Y!t1&Y!#:i4R!#:iN!~d5H!~fQOKS2Z!#;=AZO4S2!x,$!#;=8O!#;=SZ!#;=IZ!#;='\!#;==[!#;=DK!#;=N!tl42\!#;==[!#;=^K!#;=$]!#;=2]O!#;=@K!#;=Xg00X9S2^!zZ-8fGO1!zL%!s2%!#6&%S2_!{'1E!sO'4!s2&!yH%fCO2S2`!sY%a!sY-!#8<'!s^-!s2$!#8<-!sQ+DO1S2bfF!tX$fF!tS+c!sM,2bfE!sE%E!sE$S2dO2S2e!tu/!t\%fQ1<fC!sK&gO2S2h!sK-Rf!#ER$fB!#8/%S2i!t40!#HN$f?!tS+j!sE0=!sE%=!sE+k!tP0;!sE%;!#5H%S2l!sd0:!sE%:!sd+m!sE0!#N<$f!#N;&S2n!sE08!sE%8!sE+o!sE0!#QG$f!#QF&S2p!sE06!sE%6!sE+q!u005!sE%5!u0+r!sB$cQ11f!#7?+f5!#7>BS2s!tE03!s~%3!tE+t!tE/!#7@/f1O3S2u!sW$Q2u!#5t%S2v!sX1o!sX3w!x@$Q2wQ!zI'x!sX'!s[+q!s[3y!t5&y!#7'2fF!#7&9f2O3S2z!{`&!yu${!#5l+S2|!t=$!sl'C!#5n>fB!tv%}!#5[-fG!#5E%~!#5E;fD!#3v+S3!#5G;Z!#5G9fAO!#510~!#51;!t8%S31!#53EfDO3S3!sU$!w9%!#4x&3!t<$mO2S34!y$,<!y$%<!y$'35!s,%!~w$!s$KQ13Q!#4S$!#3~5fc!y$$fc!#3t%S37!sP$c!s+$e!s+$!~s$!~Z%!~A%!~$%!}g%!}N%!}5%!|t%!|[%!|B%!|%%!{N%!{5%!za%!z5%!xv%!wc=!#Q74cQ2ZO5S38O4S39Q!w:'S3:Q!v3QO2Q!#7_4H!#7_,HO1Q2{O!#7#3!#7R%!sQ,!s2$!#7R32bfG!x'%G!#6^$3;O2S3<!um$!#7S,17!|,$3=Q1<fD!sQ&>!tC0RfC!wj%C!#H7-!t4'@!t4%@!y9+?!sE0!#[@$f>!sE+@!tJ0!yw,!#4y$3A!sd0!#7J+!sd&BQ!xa>!s|+!#6>+!#FK0f5!}x,6!#F4G!tW'4!sx%4!tW&!t</!#5n0!|i$!#XO%3C!#EoB!sU%D!v}$Q3D!x_2!sX'2z!sv%2z!#5W3G!#5W:3O3S3E!#5W%EO2S3F!#DE8fD!#5T?C!w>%G!#5T/H!#5T$3H!#5T<!#X1E!#G:4I!#G<POKS3I!#6>'!#7H-3H!#6+<!#XMJfEO3S3J!#Cx13JO!#Cx%2kO2!s$QQ2^!}|-feO2S3KQ14fe!}u$S3L!y?18fI!#Cy,I!#Cy'!sL1E!sL'4!s2&Q3F!sL-3KQ3LO!}j1H!{4%H!|e+M!sP$<!t#/!yK%NQ2d!t?0Rf!zl%fD!~k7!#b;$fA!t#+OQ1!#7[&!t#+!#Bv+!~R&P!tL$5!s+$!~?:!sc+!#Ap+!~926!z],7!~9P!#B++!~9B!|a$Q!wV%3Q!~9D!sU$R!w_%3R!w[1!sX+3!#GP$Q3E!~94H!~9;!#Ok'f!sy$!~38E!~3@!u_&!~0-I!~0&S!~0=F!~0E!#;v4e!~E7J!~GQOKO!#d<+!#48-3S!~D=F!~DKFO3S3T!~D3TO!~D&3@O2!s$SQ!~4%f!~4$!~S'!~-$KO1O2S3U!~1&K!~1&S3V!y+&3UQ3V!yl3E!s^%!~@&K!#O8'GO2S3WO!zD1!#3c%g!sV$fg!#>W6J!{X%J!tJ&XO2S3Y!sH0!$0_$f!$0^$S3ZO2S3[!tc/!tJ%\Q3;!tK0R!#P#$4fF!~|7CO2Q2gO2S3]!ub$O!sx0!#O4+!~u&^!sK$@Q1!#Cw&!#3%4!sc+!#NM+!~u28!{J,9!~uG!#?00!~_15O3S3_!t8$Q3_!~_D!sU$`!w~%3`Q!wp1!sX+q!sX3a!t/&a!~p4J!~p;6!~p+HO!~p;G!~p@!#4K%!~p-K!~p&b!~p=H!~pWg!~p7LfK!~tO!~p0!u@2E!u@13b!#3&<H!#3&JHO3S3c!#3&2cO!#3&&?O2!s$SQ!~c+L!~c&Q!#[5/EfM!~R-M!~R+IO2S3dO!|/$!#YH-!#J8+!s^,!s2$!~_7L!|<%L!#=='f!sE0K!sE%K!~\&!}h$!#Z7-7!tT%iQ!~w%!#=t-R!#?B$4fH!#ZR&3!#Nj$!tz$!~V%!sl+!#>l+!~P&l!sK$?Q!#>r'!~\5!#ZD%!{9$:!zl,;!#X:C3!#?:,1!~=87O3S3n!}4&n!#Wy&3!#?f/!~@1!sX$!$6@%3pQ!w^'!#ZL'!~C8!s[$!$6=%3r!~C4L!~C;8O3S3s!xu&JO2S3t!#Wy,3u!t=$!sl'I!~L@H!tv%v!~O0M!~O&w!~O=J!#Wy-!#ZW$!#INGNfM!~AOOKS3y!~>;GO!~>1w!~>=!t}$S3z!~AGJO3S3{!~A3{!~A'1!|&'B!zr%B!|I+|!s,%}O2!s$K!y118!}g'<!s2&!#E^,!~@6fi!|n%i!~6-!}u%!}Y%!}D%!}'5!|jM!|7/!{c%!{7%!yx%!xe=!#894iQ3yO5O4Q!wI+!vEOO2O2Q!#5:9N!#5:,N!#5:8!#{o$f!#{n$S3~O2S4!xr$!#5C-17!|X$41Q3X!w_0R!#A9$4fI!#@W,!#i[1DO2Q3>O2S4!xA0!y9-!#?r'!#@y$!wD<!#XC$!}o$;!}G,<!#@>G!#A>/!#5#08O3S4!#fS$Q43!#@>C!sU$4!vv%44Q3tO!#@>53s!sv%3s!#4h3M!#4h:9O3S45!#4h%KO2S46!#@39J!#4e?IO2O2S47!#4e/N!#4e$48!#4e<K!#W2VO!#4dPO!#th+!#6V-48!#4M<K!#?eJKO3S49!#4J149O!#?e&]O2!s$O!#KX,EfOO1O2S4:!s8$!s5$Q46O2S4;!y?18!sP%!#4U%OO!#W214:Q4!#J%0!#4]%k!|U%k!}Y7N!|7%N!}Y%4<O2S4=!st$0!tK/!yI%>Q3g!t/0R!#L6$4fJ!}Y-!#cg%!#3<&!#sh'!#?G$4!}7$3!#ft$!}I:!#W4$!zM%<!y},=!}CG!#Ka$1!}C8!{k$!#d[$Q4@!}CD!sU$A!uW$Q4A!wZ$O!}C44!#Wb$Q45!}C4N!}C;:!#JJ'LO2S4B!}@:K!}@@!$P9%!}=-O!}=&C!}==L!#JMVk!}R7P!}TQ!#JM/!#3E-4C!}T=L!}TKLO3S4D!}T3DO!}T&4!}HF!s$3Q!}F+PO1Q4B!#J;/!#;L+Q!#;L,Q!#;L'S4E!y;,2bfP!|t%P!#@@&4F!sE0!$6:$f!$69$S4GO2S4H!y|/fMO2S4IQ!#<1$J!sA-R!#Jg$4fL!#Ic&4KQ13Q!#V%$!#b,'3NQ!#~J$!};&LQ13Q!#;z$!#@&%!}G4!#UR$!zH%>!y{,!$FsCS4MQ!#<E'1!}>8;O3S4!#4$$Q4N!#I\&4!#W2/!}A1!sX$P!}A&P!|K&!v3$Q!sb%R!sb'!se+q!se3S!t?&S!}_4P!}_;<O3S4T!t=&NO2S4U!#If,4!#[x$!#<j,!}e>L!tv%W!}h0Q!}h&X!}h=N!#If,4!#[h$!#<&GRfQ!}ZOOKS4!#{N;KO!#3q/4X!}i=!t}$S4[!}lGNO3S4\!}l3\!}l'2c!vQ%!#<IK!xn18!}R'<!s2&!#h'7E!}x-!s2$Q!yh%!sL-!#<4%m!|v%m!#<4,!}}%!}a%!}L%!}35!|yM!|F/!{r%!{<%!y}%!xj=!#7W4mQ4ZO5O4Q!wN+4!#@-R!#4o1!#k9$fQ!#4P%^O2S4_Q!uy+!vn'!|2%`Q4<!v`0R!#J$$4fM!#>e-!uG$!#o]$!sf+!$4B+!#I-'!#?/$!v_;!s`+!#{J+!#b\1?!|},@!#?#G!#{d/!#4g0!~n$!#aS%4a!#?#C!sU$b!yt%4bQ4UO!#?#6!$Ed%4T!#4F3Q!#4F:=O3S4c!#4F%OO2S4d!#?&9N!#4C?MO!|p$e!#4C/R!#4C%f!#4C<O!#IDV!#4BQ!#ID,!#64-4f!#4'<O!#>nJOO3S4g!#4$2gO!#ID&<O2!s$M!#yI0Q1KfS!#IG$h!s=$!s5$!#nE$!y?08!sM%!#4N%S!#4N;S!#4N,SO1Q4dO!#4N7o!sL$fo!#I\6R!t6$fR!}u&iO2S4jQ13Q4!$-~/!ya%kQ4G!t/0R!#JD$4fN!}u/!#X9$!#nP&3\Q!$-f$!#?G%!$26$!$2`,!}w6!#a},@!z=,A!#SyG!#zm/!}[1!|'$m!|c&m!}[D!sU$n!w%%4n!v}2!}[+c!sv&c!}[4!$Jb:f>!#I\'PO!#m$:!$IE?fN!t8%!}R-S!}R&o!}R=P!#IYVo!}g7T!}iQ!#IY0!#3Z,4o!}i=P!}iKPO3S4p!}i3pO!}i'MO2!s$SQ!}X+T!}X'!#IY'2bf!#7>$fT!#I''!$CH,2bf!#D}$fS!|b&rO2S4!$Bj,17fQO2S4tQ!#;t$u!sA-R!#J/$4fP!#I''vQ1!#Sz&!#lV'3iQ!#xO$!|b&wQ!#;w'!$8S-!|n/!#Sd$!yr%B!yM,C!#I'DxQ!#<B3!|e1?O3S4!$CM%4!$CM&S4z!sX1o!sX3{!|h&{!{r&!v3$!#f/$4}!sb'!se+q!se3~!t?&~!}-4T!}-;@O3S50!t=&RO2S51!#I',5!}71Q!}7@!}o$S53!}:0U!}:%54!}:=R!#I',55!t?$!#;iGVfU!}+OOKS56!#I':OO!#3C/54!};=!t}$S57!}>GRO3S58!}>258!}>+Y!vQ%9O!}7FO!#;Y3U!#;Y,U!#;Y;U!#;Y,UO1Q!yf%!sL-!#;Y%q!|t%q!#I%-!}{$!}_%!}J%!}15!|wM!|D/!{p%!{:%!y{%!xh=!#7#4qQ56O5O4Q!wL+!vaK!s$'!uQ'!$Pv0!{f$:Q4i!v>0R!#IG$4fQ!#=h,!#a-$!#ka'41Q!$,w$!#j`+!#LE$!v6:13Q!$EX'!#HQ1C!|K,D!#HQG|Q1!#45:!~<$!$E&$Q5;!#=tC!sU$<!yD%5<Q51O!#=t55!%&_$Q50!#3l3U!#3l:AO3S5=!#3l%SO2S5>!#=z9R!#3i?!#Wf$5?!#3i/V!#3i%@!#3i<S!#HQVW!#3hP!#HQ,!#5Z-5@!#3Q<S!#=fJSO3S5A!#3N2AO!#3N&hO2!s$K!#HO%2bfVO2S5BQ1<fV!#=,$5C!y118fW!#3h,W!#3h;W!#3h,WO1Q5>O!#3h7s!sL$fs!#HC05BQ5CO2S5D!sX,2bf!$kg$fU!ti&EO2S5!#SE0!y^$GQ4r!t:0R!#I6$4fR!}d/!#Vt$!#kl&4>Q!$+]$!#>j$5!sD$!#Si%!}m:!#W@$!zb%D!z:,E!}XH!$+t/!}X1!|$$!%CU%5I!}XD!sU$!#m]$Q5J!w02!}X+!$EG$Q5=!}X4V!}X;B!#HN'TO!#HN:S!}R@R!t8%!}O-W!}O&K!}O=T!#HNVs!}d7X!}fQ!#HN/!#3W-5K!}f=T!}fKTO3S5L!}f3LO!}f'fO2!s$SQ!}a%W!{v&M!#HL/WO2Q5MO2S5N!xx/fUO2S5OQ!|L%P!sA-R!#I#$4fT!#G{&5QQ1!#RA&!#jn'4IQ!$#y$!|7&RQ1!$'D1!|C44!#Q_,F!xz,G!#G{C5SQ!#;e-!|:6CO3S5!#[G%5!#[G&S5U!sX1o!sX3V!|=&V!{G&!v3$W!sb%X!sb'!se+q!se3!$uh%5!$uh3fX!|[;DO3S5Z!t=&VO2S5[!#G{-\!t=$!#;{,!|d>!}D$S5]!|g0Y!|g&^!|g=V!#G{-!#W^$!#;;GZfY!|YOOKS5`!#G{:SO!~p05^!|h=!t}$S5a!|kGVO3S5b!|k3b!|k'4=!vQ%cO!|dG!xj08fY!#;7,Y!#;7;Y!#;7,YO1Q5!$KZ9u!|r%u!#\T6X!t6$fX!#S7&5dQ13Q!}v%!}a%!}H5!}6M!|[/!|/%!{Q%!z:%!y#=!#6k4uQ5`!#H:$!wc'!vxI!s$,Q!#4C1!{w$eQ5C!vQ0R!#>0$4fU!#=N-!#_^$!#>6&4`Q!$&]$!#GY'!$58-!v05!tA+!$[F+!#H;1!|c-H!#_1G!$gp/!#4M0!~T$f!yU%5f!#=aC!sU$!$Ql$Q5gQ5[O!#=a6!%W}%5Z!#4+3Y!#4+:EO3S5h!#4+%WO2S5i!#=g9V!#4%?UO!zV$j!#4%/Z!#4%%k!#4%<W!#H;V[!#4$P!#H;-!#5r,5k!#3i<W!#=SJWO3S5l!#3f2lO!#3f&HO2!s$I!#H9+YO2S5mQ1<fY!#=V%!$He18f[!#4$,[!#4$;[!#4$,[O1Q5iO!#4$7!$ym$fw!#4$6!yi%fZ!tX&oO2S5!$U[&5mQ5nO2S5!#Rw0!y\$rQ5M!t:0Rf!#<I$fV!}i/!#V+$!#jI&4kQ!$'3$!#?$%!sD%!$5K,!}r5!#VP$!z`%H!z8,I!#H9G!$fQ/!}V1!{~$t!|^&t!}VD!sU$!#7h$Q5u!w02!}V+h!sv&h!}V4Z!}V;F!#H9'XO!#H9:W!}P@!w3&!}M-[!}M&v!}M=X!#H9Vw!}b7\!}dQ!#H90!#3U,5v!}d=X!}dKXO3S5w!}d3!{f$!}d$FO2!s$S!{l$o!$WE-!}w%x!|&&y!xq-R!#=_$4fX!#Go'zQ13Q!#Qb$!#iZ'4tQ!#~P$!{m&{Q1!$%H1!{y4!#QL$!x}%J!xX,K!#GoD!#s7$!#;H/!{p1GO3S5}!zx&}!#Go'~Q!{s<GO3S6!zc$4Q6!#gU&YO2S61!sb$6!|$4!{Y0!se$!$Hg%63!|94\!|9;HO3S64!t=&ZO2S65!#Go,66Q!|B/Y!|B@!|z$S6!$Gr0]!|E%6!$Gr=Z!#Go,69Q1!#:oJ^f]!|7OOKS6:!#Go:!#E5%!u/'6!$H2=!t}$S6;!|IGZO3S6<!|I26<!|I+j!vQ%=O!|@E!xh08f]!#:k,]!#:k;]!#:k,]O1Q61O!#:k7y!|p%y!#:k6\!t6$f\!#:k$6>O2S6!%&o0[!sH%[!sH&@O2S6AQ13Q!}~%!}e5!}SM!|x/!|L%!{n%!zW%!yD=!#6f4yQ6:O5O4Q!x$+!w=G!s$/Q!#4E1Y!vS%Y!#=1,!#_H$!#ij'5:Q!$$u$!#Gt+!$3l,!up5!x%'!$d|,!#Gt1K!|h,L!#=DG!$q;,!#4R2!~Y$!$VX$Q6B!#=DC!sU$!%1,$Q6CQ65O!#=D56!%-T$Q64!#413]!#41:IO3S6D!#41%[O2S6E!#=J9Z!#4-?!#rI$6F!#4-/^!#4-%G!#4-<[!#GtV_!#4,P!#Gt,!#5w-6G!#3n<[!#=6J[O3S6H!#3k2HO!#3k&sO!{CF!$Tr,!wJ%IQ6!$9018f_!#3{,_!#3{;_!#3{,_O1Q6EO!#3{7!#|y$f{!#3{6^!t6$f^!#Tj&6J!sE0]!sE%]!#3x%KO2S6!%-h&!u0$!t>0R!#H_$4fZ!}a/!#U^$!#RW&5GQ!$%t$!#>}$6!#U@$!$3[,!}j5!#V&$!zX%L!z0,M!}NH!$oc/!}N1!{v$!$Jm%6N!}ND!sU$O!w8%6O!w42!}N+D!sv&D!}N4^!}N;J!#Gl'\O!#Gl:[!}H@Z!t8%!}E-_!}E&P!}E=\!#GlV{!}Z7`!}\Q!#Gl/!#3M-6P!}\=\!}\K\O3S6Q!}\3QO!}\'qO2!s$S!{Q$>!#Gl,R!#=C$4f\!#GQ&6!zb$!#Pz$!#[k'5OQ!#rV$!{R&SQ1!$#p1!{^4!#Pd$!xb%N!x=,O!#GQC6TQ!#:}3!{U1KO3S6!%`{%6U!#GQ&6VQ!{X<!sX$W!{X&!$B&$Af]O2S6!#EY%!#;;'!se+q!se3!#[<%6!#[<4`!{v;LO3S6[!t=&^O2S6\!#GQ-!#t1$!#;4,!|#>!|_$S6^!|&0a!|&&_!|&=^!#GQ-`Q1!#:LJbfa!{tOOKS6a!#GQ:!#?x%!|'+_!|'=!t}$S6b!|-G^O3S6!%%G26!%%G'5!#8V%dO!{{C!xf08fa!#:R,a!#:R;a!#:R,aO1Q!y`%!sL-!#:R%}!|n%}!#:R6`!t6$f`!#:3%eO2S6!%%<0_O2S6gQ1<f_!sK&hO2S6!%\1,17!{/%jQ6K!t,%!}x5!}fM!}3/!|_%!|%%!zj%!yW=!#6^4}Q6a!#Gd$!x;'!wPE!s$1!u?'p!s+$d!tI$3Q5eQ!$%T$!#Ff'!#JF%!uT:!vD+!$ba+!#GH1O!|_,P!#<xF!#=b$1!#4I7!~P$!&;&%6k!#<xC!sU$l!y^%6lQ6\O!#<x6!#MD$Q6[!#4$3a!#4$:MO3S6m!#4$%!y[$n!#<~9^!#3}?]O!|R$o!#3}/b!#3}%p!#3}<_!#GHVc!#3|P!#GH-!#5n,6p!#3e<_!#<jJ_O3S6q!#3b2qO!#3b&NO!{#G!#GF%R!#8J$rQ14f^Q1VO2S6!$GO/Q18fc!#3|,c!#3|;c!#3|,cO1Q6!yw3!#3|$p+01@!sO$!s0$!#4&6!&E4$fb!#3]%!x?$u!sH0aO2S6vQ1<fa!sK&wO2S6x!tb/!yr%yQ6h!t,+6rQ6s!s4%!#U&%!#R;'rQ!$%d$!#?+%!#U<$DQ!}z>!#UN$!zh%P!z@,Q!}^H!$mX/!}^1!|-${!|f&{!}^D!sU$|!w@%6|!w<2!}^+!$Sy%6m!}^4b!}^;N!#GX'`O!#GX:_!}X@^!t8%!}U-c!}U&}!}U=`!#GXU!y`%!}m6d!}oQ!#G[0!#3`,6}!}o=`!}oK`O3S6~!}o3~O!}o'!#9zQO2O2Q!}p%_!}p$Q2^Q!#PG$6!%`t&5xQ!#sK$!{=%7!tp$!#~y/!{I4!#P;$!xM%R!x$,S!#GCC71Q!#:x3!{@1OO3S7!y%$<Q72!#GC&7!zi1!{C0!sX$!%0A%7!#fW&aO2S7!%jG$76Q!{P2!{%0!se$7!t?&7!{a4d!{a;PO3S7!&E=%fbO2S79!#GC,7:Q!{j/a!{j@!%q<$7;!{m0e!{m%7<!{m=b!#GC,7!#=l$!#:GGffe!{\OOKS7>!#GC:_O!}v07<!{k=!t}$S7?!{nGbO3S7@!{n27@!{n+p!vQ%AO!{aA!xd08fe!#:C,e!#:C;e!#:C,eO1Q75O!#:C:!%{c$!s0$!#:C6d!t<$fd!#Zs&7B!sE0!$br$fc!#:=$7CO2S7!$EH,17!{,%EQ6w!tN0R!#HH$4f`!#Z},!~4/!}zM!}G/!|s%!|=%!z~%!yk=!#6]7BQ7>O5O4Q!xR+!wgC!s$3!u<'!#k5,17!$#D,!#G[+!#J=$!uX:!s`+!$a9+!#G[1S!|w,T!#<{G!$h~=!~h$!$uO$Q7F!#<{C!sU$G!yx%7GQ79O!#<{57!&$K$Q78!#4@3e!#4@:QO3S7H!#4@%cO2S7I!#=%9b!#4=?aO!zj$J!#4=/f!#4=%!$G_=c!#G[Vg!#4<P!#G[,!#6--7!$GH=c!#<jJcO3S7!$GH27!$GH'6!{2FQ2^Q6gQ6!#cs18fg!#4$,g!#4$;g!#4$,gO1Q7IO!#4$:!%lp$!s0$!#4$6fO2S7MQ1<ff!#3d%NO2S7O!sK0e!ta$fe!sH&PO2S7Q!tb/!y\%RQ7!$;^2!${Z$fb!#4--iQ!#44'13Q6IQ!#ux$!#?<%SQ1!#Rj'!}r:!#U=$!z`%T!z8,!&@%G!$l$0!}V1!{~$!$Hr%7T!}VD!sU$!$>7$Q7U!wJ2!}V+!$=U$Q7H!}V4f!}V;R!#GS'dO!#GS:c!}P@b!t8%!}M-g!}M&V!}M=d!#GSYD!}e7h!}gQ!#GS/!#3X-7V!}g=d!}gKdO3S7W!}g3WO!}g'!%aIV6gQ6e!}}$!#];&6jQ!#q0$!{0&XQ!#:@'!#P/%!{<4!#P%$!x@%V!ws,W!#GFDYQ!#:c3!{31SO3S7!#fJ%7!#fJ&S7!$0h1o!sX3!#jE$Q7\!z@&eO2S7!#Xl$7^Q!{C2!zt0!se$!%k7%7_!{T4h!{T;TO3S7`!t=&fO2S7a!#GF-bQ!{]/e!{]@!%`a$7c!{`0i!{`&d!{`=f!#GF-!$Ts$!#:2Gjfi!{OOOKS7f!#GF:cO!}i07d!{^=!t}$S7g!{aGfO3S7h!{a3h!{a+J!vQ%iO!{R?!xb08fi!#:B,i!#:B;i!#:B,iO1Q!y\%!sL-!#:B+!%t6$!s0$!#:B6!$@6$fh!#GD'j!sE0g!sE%g!#:<%kO2S7!&Ce,17!{'%mQ7P!tN0R!#HE$4fd!#:<-xQ!#:B'!}xM!}E/!|q%!|;%!z|%!yi=!#6N7FQ7f!#GD$!xP'!weA!s$5Q!#jW1!#~r+!#F\'!#Gf-!uR5!s`+!$U@+!#G>1W!|o,X!#<fF!$j@-!#4Y2!~`$!%l:%7n!#<fC!sU$!%4s$Q7oQ7aO!#<f6!#n2$Q7`!#483i!#48:UO3S7p!#48%gO2S7q!#<l9f!#45?eO!zd$r!#45/j!#45%s!#45<g!#G>Vk!#44P!#G>-!#5~,7s!#3u<g!#<UJgO3S7t!#3r2tO!#3r&!{+DQ2^Q6vQ6w!xk18fk!#3x,k!#3x;k!#3x,kO1Q7qO!#3x:!%uO$!s0$!#3x6j!t<$fj!#3Y%uO2S7v!sH0iO2S7wQ1<fi!sK&xO2S7!$:f-7!yZ%zQ7k!tT0Rff!tL$ff!#3~,!#T~$!#hC'6yQ!#ub$!#?2%{!s;$JQ!}p>!#Tz$!z^%X!z6,Y!}TH!$]|/!}T1!{|$|!|\&|!}TD!sU$!#x[$Q7}!wJ2!}T+p!sv&p!}T4j!}T;V!#G<'hO!#G<:g!}N@f!t8%!}K-k!}K&!&O@=h!#G<YH!}c7l!}eQ!#G<0!#3V,7!&P/=h!}eKhO3S80!}e28!vq$!}e$!$rGV6vQ6t!$0F%7EQ!#pb$!{&%81Q13Q!#~6$!#Oj%!{647!#O@,Z!wm,[!#G6C8!xv$!#:[0!{,1WO3S8!$O,%8!$O,&S84Q!{0<!sX$5!{0%8!%ox&iO2S8!%`I$87Q!{=2!zn0!se$!#Z<%8!#Z<4l!{N;XO3S89!t=&jO2S8:!#G6,8!%lY$!#:j,!{W>!|7$S8<!{Z0m!{Z%8=!{Z=j!#G6,8>Q1!#:&Jnfm!{IOOKS8?!#G6:gO!}c08=!{X=!t}$S8@!{[GjO3S8!%,d28!%,d'6u!vQ%BO!{J=!x`08fm!#::,m!#::;m!#::,mO1Q8!#9k1!#::,!%%Y$!s0$!#::6lO2S8CQ1<fl!#9p$8!s'$!%Y}0!$&y$fk!sH&FO2S8G!tb/!{/%HQ7x!tT0R!#H;$4fh!#::-QQ!#:@'!}|M!}I/!|u%!|?%!{$%!ym=!#6L7JQ8?O5O4Q!xT+!wi?!s$7!u0'x!u6?!v<+!$TI+!#Fv1[!|W,\!#<HG!&?I=!~H$!%/f%8!%/fD!sU$!%/f%8JQ8!'0p78!'88%89!#3x3m!#3x:YO3S8K!#3x%kO2S8L!#<N9j!#3u?iO!|J$M!#3u/n!#3u%N!#3u<k!#FvVo!#3tP!#Fv,!#5f-8N!#3]<k!#<7JkO3S8O!#3Z2OO!#3Z%7DO!zXA2^Q7RQ!#r?$[O2S8P!xs18fo!#3j,o!#3j;o!#3j,oO1Q8LO!#3j:!%rj$!s0$!#3j6!#NK$fn!#Sx&8Q!sE0!$+/$fm!#3d%RO2S8S!t\/!y\%TQ8F!tN0R!#H#$4fj!#3d-lQ!#3j'13Q7RQ8PO2S8UQ13Q!$0y$!}k;!#TO$!zY%\!z1,]!}OG6!&b[,!}O3!{w$V!|W&V!}OD!sU$!$G\%8W!w=2!}O+!&BG$Q8K!}O4n!}O;Z!#Fq'lO!#Fq:k!}I@j!t8%!}F-o!}F&!%sP=l!#FqYL!}^7p!}`Q!#Fq/!#3Q-8!%sR=l!}`KlO3S8Y!}`3YO!}`'!#9JQO2O2!}q&d!}q&Z!~+$BQ!#O9+!{$47!$7R,^!w_,_!#FcD[Q!#:H3!zw1[O3S8!#:Z$Q8\!#Fc'!%Bb1o!sX3^!zz&!$>\$AfmO2S8_!sb%`Q!{/2!z`0!se$!%oN%8!&Q{4p!{@;\O3S8b!t=&nO2S8c!#Fc-!$FC$!#:W,!{I>!|%$S8!%nY0q!{L&!%nY=n!#Fc-gQ1!#9oJrfq!{;OOKS8h!#Fc:kO!}U08!%nq=!t}$S8i!{MGnO3S8j!{M3j!{M+O!vQ%!&iJ;!x^18fq!#9u,q!#9u;q!#9u,qO1Q!yX%!sL-!#9u+!%m=$!s0$!#9u6!#Ut$fp!#9V%lO2S8!'&p0oO2S8nQ1<fo!sK&!s8$!&rx0!{,$qQ8R!tT0Rf!$Jg$fl!#9{-yQ!#:%'13Q7mQ!#{6$!#Qq%r!s;$!~4F!}Y/!},%!|O%!{8%!y}=!#6N7NQ8h!#Fs$!xd'8!&nEQ!u&'!u0:!vH+!$Sg+!#Fm1_!|a,`!#<DG!&39-!#4K1!~R$!&E$%8s!#<DC!sU$t!yh%8tQ8cO!#<D6!'f{%8b!#4&3q!#4&:]O3S8u!#4&%!yM$v!#<J9n!#4#?mO!y2$w!#4#/r!#4#%x!#4#<o!#FmVs!#3~P!#Fm-!#5p,8x!#3g<o!#<3JoO3S8y!#3d2yO!#3d&lO!zP?2^Q7MQ7!#bO18fs!#3j,s!#3j;s!#3j,sO1Q8vO!#3j:!%pH$!s0$!#3j6rO2S8zQ1<fr!#3H%{O2S8|!sK0q!ta$fq!sH&}O2S8!%,@/!yV$90Q8o!tT0R!#Gh$4fn!#3j,!#T/$!#gI'7!tK$g!#3j&91!s;$OQ!#G3'!}l5!#Qy$!zZ%`!z2,a!}PH!#rq/!}P1]O3S9!tt$<Q92!}PD!sU$3!wN%93!wJ2!}P+!'8>%8u!}P4r!}P;^!#Fn'pO!#Fn:o!}J@!t8&!}G-s!}G%9!%q;=p!#FnYP!}_7t!}aQ!#Fn0!#3R,9!%q==p!}aKpO3S95!}a295O!}a'jO2!s$S!}t$k!}}$!#Nw$!zp4!#Nx$!wt%b!wO,c!#F^C9!%,Q$!#:9/!zg1_O3S9!$MZ%9!$MZ&S98Q!zj<!sX$9!zj&!#e+&qO2S9:!sb%!&RY'!se+q!se3!'3~$Q9<!{04t!{0;`O3S9!%lc&rO2S9!%lc,S9!$EM$!#:H,!{9>!$KH$9@!{<0u!{<&A!{<=r!#F^,9!$J-$!#9`Gvfu!{'OOKS9C!#F^:oO!}E09A!{:=!t}$S9D!{=GrO3S9E!{=3E!{=+v!vQ%!%A59!x\18fu!#9p,u!#9p;u!#9p,uO1Q9!'r28p+01!%kK$!s0$!#9p6!%HU$ft!#YS&9G!sE0!#AX$fs!#9j$9HO2S9I!t\/!z}%JQ8}!tN0R!#G]$4fp!#9j-!#ea$!t0'8HQ!#zP$!#9j%KQ13Q!$/u$!~+A!}Q/!|}%!|G%!{0%!yu=!#667RQ9CO5O4Q!x\+9!%F$Q!t|'!u&4!vB+dO2Q8Z!v?&!|t$c!|L,d!#;wG!&0W-!#461!~=$!%8Y$Q9L!#;wC!sU$!&Ep$Q9MQ9!%nx79!%nx%9!%nx4u!#3m:aO3S9!'f6%fsO2S9O!#;}9r!#3j?qO!x}$P!#3j/v!#3j%Q!#3j<s!#FIVw!#3iP!#FI,!#5[-9Q!#3R<s!#;fJsO3S9R!#3O2!}v$mO2Q8G!zA>2^Q7wQ7!#:L18fw!#3U,w!#3U;w!#3U,wO1Q9OO!#3U:!%nl$!s0$!#3U6v!t<$fv!#3U'S!sE0!#Be$fu!#3U%TO2S9!%mL/!yN%VQ9H!tN0Rfr!tF$fr!#3U-pQ!#3['13Q8TQ!#sk$!#3U%WQ13Q!$/O$!#SW%!#3a38!'V},d!z&,e!}HG7!$8R=!{p$!$9d$Q9X!}HD!sU$!%DU$Q9Y!wD2!}H+!%89%9N!}H4v!}H;b!#FA'tO!#FA:s!}B@r!t8%!}?-w!}?&Z!}?=t!#FAYT!}W7x!}YQ!#FA/!#3J-9Z!}Y=t!}YKtO3S9[!}Y3[O!}Y'EO2!s$S!}n$u!}w$!zj49!#My,f!wI,g!#F;D\Q!#9|3!za1cO3S9!%AV$Q9]!#F;'^!zd=!sX$_!zd&_!yn&uO2S9!$l8$9a!zq3!zJ0!se$!#Xo%9!#Xo4x!{&;dO3S9!&UK&vO2S9!&UK,S9e!{30u!{3@!{k$S9f!{60y!{6&g!{6=v!#F;-h!{9;!zy5zfy!z}OOKS9i!#F;:sO!}?09g!{4=!t}$S9j!{7GvO3S9k!{73k!{7+!&7N$9!#Y<7!xZ18fy!#9b,y!#9b;y!#9b,yO1Q!yT%!sL-!#9b+!%iK$!s0$!#9b6x!t<$fx!#9b'!#el0w!sE%w!#9b%nO2S9!'NP0!z{$pQ9T!tN0R!#G:$4ft!#9b-~Q!#9h'13Q8qQ!#yi$!#9b%!$,-$EQ!#YO+!~&:!}O/!|{%!|E%!{-%!ys=!#6-7VQ9i!#F9$!xZ'9!#^,?!s$5!tv'!t|-!v<+!$Q_+!#e]1g!|K,h!#;pG!&Mu=!~<$!'9I%9r!#;pC!sU$!&9t$Q9sQ9!&W\79!&W\%9!&W\4y!#3l:eO3S9t!#3l%wO2S9u!#;v9v!#3i?!$6p$9!':>0z!#3i%!':>=w!#F:V{!#3hP!#F:-!#5Z,9!'9~=w!#;_JwO3S9x!#3N2!}X$mO2Q8p!z@<2^Q8CQ8!#B+18f{!#3T,{!#3T;{!#3T,{O1Q9uO!#3T:!%m5$!s0$!#3T6!'c0$fz!#35%yO2S9z!sH0!s9${Q1<fy!sK&|O2S9}!tb/!yR%~Q9n!tT0R!#G?$4fv!#3Z,!#SO$!#fA'90Q!#sH$!#3Z$:!w8$!$-j$!#S?%!#3f3!#S9$!zV%h!z-,i!}LH!$\D/!}L1eO3S:!wE&:1!}LD!sU$!sH$4Q:2!wJ2!}L+!%x?%9t!}L4z!}L;f!#F>'xO!#F>:w!}F@!#g4%!}C-{!}C%:3!}C=x!#F>YX!}[7|!}]Q!#F>0!#3N,:3!}]=x!}]KxO3S:4!}]2:4O!}]'mO2!s$S!}t$R!}}$!zd-!#N<$!wh%j!wC,k!#F8C:5Q!#:%3!z[1gO3S:!'p6$Q:6!#F8&:7!z^=!sX$!+RB%:!%4'&yO2S:9!sb%:!zk3!zD0!se$!&T&%:;!z|4|!z|;hO3S:!$=5$AfzO2S:=!#F8,:>!{,0y!{,@!{e$S:!&S50}!{0&!&S5=z!#F8,:A!{3;!zs5~f}!zwOOKS:B!#F8:wO!}90:!&SM=!t}$S:C!{1GzO3S:!'4k2:!'4k'8!&eC$:!#NP5!xX18f}!#9`,}!#9`;}!#9`,}O1Q:9O!#9`:!%gm$!s0$!#9`6!$\m$f|!#F6&:F!sE0!%Ew$f{!#9Z$:GO2S:!'5,0!zy$IQ9|!tN0R!#G7$4fx!#9Z-!#d_$!#f1&9JQ!#y8$!#9Z%JQ13Q!$-L$!#YD%!#9f3!~$%!}M/!|y%!|C%!{+%!yq=!#5~7ZQ:BO5O4Q!xX+:!#S?Q!tp'!$C-0l!vX%l!#F03k!|C,l!#;bG!+2'1h!~43!$A5%:K!#;bC!sU$!+sZ%:LQ:=O!#;b5:!#r3%:!#r34}!#3d:iO3S:!$?9$Af{O2S:N!#;h9z!#3a?yO!xx$O!#3a/~!#3a%!%kF={!#F0Up+01@!#3cP!#F3,!#5U-:!%k2={!#;TJ{O3S:!%k22:!%k2'9I!z;:2^Q8nQ8!'_E18!uT$!#3R+!s5&!#3U8!sR-4!s5,Q:NO!#3[:!%$Z$!s0$!#3[6!&s8$f~!#3['R!sE0!&3&$f}!#3[%SO2S:T!tb/!yY%UQ:!'%;2z!tF$fz!#3[-!up$!#f7'9VQ!#s%$!#3[%VQ13Q!$-:$!#S=%!#3g3!#S7$!z]%l!z5,m!}SG!$[A0!}S1!{{$!+M3%:!+M3C!sU%!+M2%:X!wD2!}S+!+Vw%:M!}S4~!}S;j!#F7'|O!#F7:{!}M@z!t8%!}J,!y9$!}M&Y!}M=|!#F:Y\!}e:A!}jT!#F@/!#3^-:Y!}j=|!}jK|O3S:Z!}j3ZO!}j'!#p3=!s$;!~'$l!~4$!zg$!#N8$!wk%n!z[,o!#F:D[Q!#:33!z^1kO3S:!$LA%:!$LA':!$LA=!sX$!$LA%:!$LA&}O2S:!$LA$:!$LA@!se$!$LA%:!$LA3!xO$!{&;lO3S:!$LD&~O2S:!$LD-:!$LD0}!{3@!#Bj%e!{63B!{6&!$LG=~!#F@-!$LGLp+01C!t1$!{'UOKS:!$LS;!+:E%!{:+!$LS=!u1$S:!$LSG~O3S:!$LS2:!$LS'9S!v`%!$GX3!xh18!uh$!#9y0B!#9y>B!#9y0BO1Q:!$LW<!zE%!s0$!#9y5!w/$!tH$!ym&!#:#%l!sK3@!sK+!+Aq$S:mO2S:!&SO/!{I%oQ:!+h?0R!#Gc$4f|!#:,-}Q!#:3'13Q9p!#yY%[O2S:pO2S:q!s>$GQ!#Yk+!#:<3!~S%!}x/!}L%!|n%!{T%:!$L`P^Q:!$L`$!xq+:!$L`R8!++Z0!$PY+!#F_1o!#4U+p!#<2G!#rx=!~V$!#ei%:!#eiD!sU$!#ei%:sQ:!$LH7:!#rW%:b!#416B!#41:mO3S:!#el%!yP&S:!#eo:~!#41?}O!zK$v!#412C!#41%!#er<!tG&!#FkWDp!#46[!#Fw-!#67,:!#f+<!tw7!#3w:!sR%3S:!#f22:!#f2'9o!zQ82^Q8zQ8{!y$18!ud$!#4$0D!#4$>D!#4$0DO1Q:!#f:<!%`H$!s0$!#4$9!+K?$!x@&!#4$%y!sK3B!sK+!'{L$S:zO2S:!uB0!vd&S:|Q:m!t]0R!#H3$4f~!#4',!#TI$!#g''9~!#sz%!#G2%!#4I$SQ!#T9+!#443!#T3$!{&%p!}~,q!}~H!$w7=!|K$!'>G%:~!}~DmO3S;!|b$4Q;0!wS2!}~+!#fC%:t!}~7C!}~;n!#G5&!{k$O!#G89!w@$!}{@~!tA%!}x1D!}x%;1!}x@A!#G>Y`!~8:!zt%p!~=Z!#GJ0!#4C,;1!~=@A!~=NAO3S;!,9n2;!v_$!~=$!#fjWzQ9HQ2^Q!#OK$!zs%r!zs,s!#GJC;!zv%~!zv=oO3S;!&OF%;!&OF&S;5!zy=!sX$6!zy&6!z$,BO2S;7!se%8!{13!z_0!sh$!%#S%;9!{B7E!{B;pO3S;:!tC,CO2S;;!#GP,;<!{K3B!{K?!xU'2S;=!{Q3F!{Q&>!{Q@C!#GY,;?!{T;!{<8G!t4$p!{F`OKS;@!#Ge9p!#:A%!}{-;>!{X@!uC$S;A!{[JCO3S;B!{[3B!{[+z!vx%C!{>2!y/08!u{$!#:j0F!#:j>F!#:j0FO1Q!z5%!sR-!#:j+!%g+$!s0$!#:j9!+Rx$!s0$!#:j&;D!sK3D!sK+!+cB%;EO2S;!%^C/p!{k'GQ:z!t]0Rp!#H|&!tX$A!#:p-TQ!#:v'13Q:I!#{8%!#:p$;!#;6$mQ!#[N+!#:|3!~{%!~H/!}t%!};%!{v%!zW=!#7,7bQ;@O5O4Q!xx+!x23!s$C!#4a/s!#4a+t!#<VG!'H%=!~_$!%4g%;!%4gD!sU$!%4g%;JQ;;O!#<V5;!+w&$Q;:!#4:6!+rZ;qO3S;K!#4:+!y,$L!#<\<C!#47B!+r`$;M!#472!+rc%;N!#47?D!#G\YHp!#49g!#Gh,!#6I-;N!#3w?D!#<QMDO3S;!%5B2;!%5B':!'#G5Q2^Q9pQ:!#C?18!un$!#3z0H!#3z>H!#3z0HO1Q;!%58<d!~H+d!#3z9!+pA$!s0$!#3z'P!sK3F!sK+!,%5$S;QO2S;!#h9,!#3z$!sA$SQ;EO!#3z3C!tX+!+pb-!#US$!#h`':U!#uX%!#3z%!s>$!$0\$!#UC%!#4-3:!#gx,t!~<,u!~<G!$]$0!~<1!|a$!&V5%;U!~<D!sU$!'?N%;V!wY2!~<+!#sE%;K!~<7!+o?;r!#Gl-!,Hr;!wF$!~6CC!tD%!~31!+oB%;W!~3@E!#GoYd!~K:Ip!~Pk!#G{/!#4b-;W!~P@E!~PNEO3S;X!~P3XO!~P'!'$3V!#]G$v!{T$Q2^!{'&v!{',w!#G|DYQ1!#qH,!{-6sO3S;!%uX%;!%uX';!%uX=!sX$!%uX%;\!z8,FO2S;!%u[$;!%u[@!sh$!%u[%;_!{R7I!{R;tO3S;`!tC,GO2S;!%ua-;b!{[3F!{[C!|A$S;c!{^3J!{^&d!{^@G!#G|-!%umLp+01K!t4$p!{SlOKS;f!#H0=!#9&%!{e+d!{e@!uO$S;g!{hJGO3S;!%vB2;!%vB':R!w+%!%iU/!y918!v,$!#;20J!#;2>J!#;20JO1Q;!%v><!%gv$!s0$!#;29!#C3$!s0$!#;2'j!sK3H!sK+!+x{$S;kO2S;!$A+/p!{u'mQ;QO!#;23E!tX+E!#;2-{Q!#;8'13Q:o!#}/%!#;2%!#;P$FQ!#\J+!#;>3!#\D$!~R/!}~%!}E%!|$%;!%vePfQ;!%ve$!xv+;!%veR!t^&!#uT=!~3$o!~n&o!#<:C!sU$!+bB%;pQ;!%u17;!%u1%;`!#3f6!+mN;uO3S;q!#3f+HO2S;r!#<@<G!#3cBFO!x+$s!#3c2!+mc%;t!#3c?H!#GPYLp!#3es!#G\-!#6%,;t!#3K?H!#<2MHO3S;u!#3H2uO!#3H&n!yq42^Q!$Yq0!yn1!x;$!$mP$Q;v!#:z'w!yq=!sX$!$;5$Q;xQ;r!sX%y!yt4!%5J$Q;q!yt7K!yt;vO3S;z!yt,IO2S;!,A}-;|!yw3H!ywCG!tq%}!yw3L!yw&~!yw@I!#:\,<!yzQMp!z#wOKS<1!z$,!|F-;~!z$@!u@$S<2!z'JIO3S<3!z'2<3!z'+!%MG$<4!z+-!yL08!ut$!#:K0L!#:K>L!#:K0LO1!yu&!sR-!#:K+!%h/$!s0$!#:K9!#JJ$!s0$!#:K&<5!sK3J!sK+!,$i%<6O2S<!$LB/p!#5=%<8Q;!%|r1p!#Og&!tX$G!#:K,!#\>$!#p0':|!#}P+!#:N$<9!s>$RQ!#N~'!#:Z4;!'F?,x!#FU+y!#NZG!~V$!~&%!}V%!|J%<!#KDPhQ<1O5O4Q!yO+!xa/!s$G!#40?vO3S<!#ZR%<:!#:xC!sU$!,{,%<;Q;!,@J7;!,@J%;z!#4&6!+v';wO3S<<!#4&+JO2S<=!#:x<I!#4#B!+v1$<>!#4#2!+v4%<?!#4#?J!#:xYNp!#4%y!#:~-!#6K,<?!#3|?J!#:~MJO3S<!&_+2<!&_+':{!yo22^Q9{Q9!#bA18p+01N!#4#0N!#4#>N!#4#0NO1Q<=O!#4#:j!~M+j!#4#9!$@E$!s0$!#4#'A!sK3L!sK+!,&1$S<BO2S<!'~~/!v^&S<DQ<!+H^0Rp!#H\&!tX$!+sx-!#\C$!#iE';G!#}O+!#4#%EQ13Q!$2|$!#\,%!#433!#\#$!#4#$z!#4#+{!#4#G!$en/!~M1!|r$!&\j%<!&\jD!sU$!&\j%<G!w\2!sX'<!$O&%<<!~M7!+sh;x!#[[-KO!#[[=J!~GC!&Sy%!~D1!+sk%<H!~D@K!#[[Yj!~\:Op!~a}!#[m/!#5,-<H!~a@K!~aNKO3S<I!~a3!{P$!~a$yO2!s$SQ9{Q9yQ!,5A/!zR/yO3S<!#>F$Q<J!#G'&<K!zU=!sX$!$VY%<L!y\,LO2S<!+WJ$<N!ze3!z;0!sh$!,yy%<O!zv7O!zv;zO3S<P!tC,MO2S<Q!#GI,<R!{#3L!{#C!{e$S<S!{&3P!{&&T!{&@M!#GI-U!{,;!zm8Q!t4$p!zw~OKS<V!#[9=!+tE1<T!{1@!ua$S<W!{4JMO3S<!#c{2<!#c{';!#8k%Y!zi+!yG08p+01P!#:g0P!#:g>P!#:g0PO1Q!zM%!sR-!#:g+!%i6$!s0$!#:g9!z_%!s0$!#:g'Z!sK3N!sK+!+}'%<[O2S<\!tn/p!|'']Q<BO!#:g3K!tX+K!#:g-lQ!#:m'13Q;S!#}L+!#:g%!~0$!$9c$!#[b%!#:s3!#[\$!#:g$|!#:g+}!#:gF!#HX$!~g%!~-%!|i%!{J=!#7Q7lQ<V!#Gh$!yM'!x_,!s$IQ!#4;>!~n$!%8+%<_Q<!+l}/!#;j'!'<=$Q<P!#3r6!+sV;{O3S<!#gs,NO2S<a!#;p<M!#3oB!+s\$<b!#3o2!+s_%<c!#3o?N!#G9Y!y{$!#3q~f{fz!#GE,!#6G-<c!#3W?N!#;bMNO3S<d!#3T2dO!#3T&R!yJ0!,1$+h!x@3eO2S<f!x~$e!x~$S<g!yw18p+01R!#4%0R!#4%>R!#4%0RO1Q<aO!#4%:n!~O+n!#4%9!+qw$!s0$!#4%'h!sK3P!sK+!,$8$S<iO2S<!&{B/!w'&S<kQ<[O!#4%3M!tX+!+rJ-!#UV$!#i%';m!#}S+!#4%%!#4J$DQ!#U@+!#453!#U7$!#4%$~!{T0!+r6G!#}j'<fQ<gO!#GL=!xB$m!wE%<m!w>2!~`+!#fm%<!#fm7!+qp;|!#GL-OO!#GL=N!~ZC!#:$%!~W1!+qs%<n!~W@O!#GLYn!~o:!~t~!~t0!#GX0!#5L,<n!~t@O!~tNOO3S<o!~t3oO!~t'PO2!s$SQ!~{%!#3?/!xw$n!#3^%!zE8}O3S<!#n4%<p!yL,PO2S<!%[a$<r!zU3!z'0!sh$!%}q%<s!zf7S!zf;~O3S<!$WW,QO!zi-S<u!zl3P!zlC!&-[$<!$W]3T!zo&!$W]@Q!#G9-!,QlLp+01U!t4$p!zd~!zd/OKS<y!#GE=!+r11<!$XS@!um$S<z!zyJQO3S<!,R_2<!,R_';!'|+$<|!zT&!yN08p+01T!#:@0T!#:@>T!#:@0TO1Q<!&ep;2!$T>$!s0$!#:@9!+p^$!s0$!#:@'}!sK3R!sK+!+zj%<~O2S=0!tn/p!|2&=1Q<!+c}1p!#HS&4!s0$!#:@-CQ!#:F'13Q<8!#|a+!#:@$=!sM$!$9@$!#[Y%!#:L3!#[P$!{z+A!{O0B!#:CG!,]r=}O3S=!&^%%=!,Oq-!~d%!}J%<!,U2L!wS%<!,U5$!yz+!y4'!s$KQ!#424<!$YR%<!$YR7!+qn:p+!$`W$=4!#3|+RO2S=5!#;j<Q!#3|B!+qw$=6!#3|2!+qz%=7!#3|?R!#GFYVp!#3~~!#3~5!#GR-!#6`,=7!#3d?R!#;\MRO3S=!+rU2=!+rU'<7!y$-!#GP+o!xM69O2S=:Q14Q=9Q=5O2S=!,Q^2p+01V!#490V!#49>V!#490VO1!t#$O!#4982!~_'22!#499!$A\$!s0$!#49&=<!sK3TO2S==!sN&!+~c$S=>O2S=!'ET/!w/&S=@Q<~O!#4<3Q!t['1!+qA-!#UD$!#i3'<D!#vR+!#4<%AQ13Q!$2J$!#U-%!#4H3<!,HO+p!$E|$!{g-!+q>G!$gv0!#4</!x=+!+/6%=!+/61=:Q=!,VK,!si'=!$^M%=4!~y7U!~y>A!#G_-SO2S=C!~v=R!~vC!#U'%!~s1!+q+%=D!~s@S!#GbX22!#339Wp!#38~!#388!#Gn/!#5t-=D!#38?S!#38MSO3S=!&+<2=!&+<'<5O2!s$SQ!#3>$!#3]2AO3Q=C!#Gq+!zn+!yY2BO3S=!#p;%=F!z?7W!z?>C!z?/UO!#G5-=G!z?3T!z?C!%%=$=H!zB3X!zB&I!zB@U!#G5,=J!zE;!z,8Y!t4$p!z7~!z75OKS=K!#G;=!+pv1=I!zC@!us$S=L!zFJUO3S=M!zF3M!zF+!$hq$=!%?V2!#9~&X!#9~0X!#9~>X!#9~0!sR$!yH'TO2S=!&#4;2!'b_$!s0$!#:39WO2S=P!#8W%!+pB%=QO2S=R!sQ3!&cj$!s0$!sN&SO2S=!%@u/!tb+UQ=!-Ib1p!#H\&4!s0$!#:6-jQ!#:<'13Q<]!#|a+!#:6%V!s>$5Q!#Gs'!#:B4!#[2$!|9+E!{f0F!#:6F;!'F_<p!~F'!%A2%=!%A2C!sX+!%A5%=XQ!wn,!~8%!|q=!#8874Q=!#6^$!zb+=!'v/G!s$,Q!#3X4U!#3XB!+pe$=Y!#3X2!+ph%=Z!#3X?V!#FiYZp!#3Z~!#3Z8!#Fl,!#6?-=Z!#3=?V!#:ZMVO3S=!&$l2=!&$l'<\!wo+!#Z\/!#9$1DO3S=!%@r%=!%@r'=]!xF0Y!#9i=E!#9i-WO!#9i'S=!#;/18p+01Z!#4X0Z!#4X>Z!#4X0Z!#4X-VO2S=!%;B;26!~x'26!#4X9YO2S=`!~y&!+gD%=aO2S=b!sQ3XO2S=c!sQ&!+s?$S=dO2S=!+{{/!te+fQ=S!#4[4U!#4['!+px-!#Ul$!#i4'<k!#vU+!#4[%g!s>$AQ!#H:'!#4g4!#UM$!wt+!|i1!+pnG!$g{0!#4[3!y;$!+eI%=h!#4[F!sX$!-+q$Q=iQ!wq0=]Q=^!s4&!y{-V!#3CB!,\H%!uU1!+p#%=j!#3@?W!#G6Y6!#3X9[p!#3]~!#3]8!#G60!#6A,=j!#3Z?W!#3ZMWO3S=!&,72=!&,7'<ZO2!s$SQ!#3R1Z!#3R=FO3S=l!~D,!}0$m!#3X&Q2^!sp0X!yGC!,,C$=n!yJ3\!yJ&o!yJ@Y!#F>-p!yM;!y58]!t4$p!y?~!y?5OKS=q!#F>=!#3y%!yK+o!yK@!us$S=r!yNJYO3S=s!yN3s!yN+!'=d$=t!#3<28p+01\!#8b0\!#8b>\!#8b0\O1Q=mO!#8U:!%sL$!s0$!#8U9[O2S=u!#6s%!+c2%=vO2S=w!sQ3ZO2S=x!sQ&!+wl%=yO2S=!,Uu/p!zv'{Q=!-]%1p!zR%!#8U%W!#8U-?Q!#8['13Q=1!#{%+!#8U%!$NE$ZQ!#FY'!#8a4=!-7E+p!$Cf$!{Z-J!#8UG!&#L<p!}U'!+n~%=}!#8UF!sX$!%Bf$Q=~!wq2!s['=!%lx$Q=l!#RM6[!#36=G!#?b-YO!#zG1!}k=!#8:78Q=q!#G8$!{\'=tO2!s$OQ!#3,Q^p!#32~!#328!#En-!#5o3!+qN$!~w@Z!#9DMZO3S>0!~t2>!wd$mO2Q=0!vU&!#eb+!xN2HO3S>1O2S>!y7$>!&-[$S>!yV1!#3=$^!#3L0^!#3L>^!#3L0^!#E0-ZO2S>4O!#3Y::!}v'2:!#3Y9]O2S>5!}w&!+bk%>6O2S>7!sQ3!#HF$!s0$!sN&8O2S>9!u%/!tb+:Q=yO!#3V3Y!t^'1!+n1-!#SM$!#fc'=@!#t?+!#3V$>;Q13Q!$0+$!#S7%!#3b3=!%7%+p!$<U$!yA-!+n#G!$^Q0!#3V3!xM$!$NG%><!#3VF!sX$!/U1%>=Q!wn13Q>2Q>3O!#3F0]!#3F=IO3S>>!xj,!v:$!#3I-!#@G1!#?U@YO!#<P/!vF%!+n%%>!$ZV@[!#EvY:!#3`9_p!#3e~!#3e8!#Ev/!v<5X!v<1>!$[H@[!#3mM[O3S>!$[H2>!$[H'<!-O2QO2O2Q!#3w%>!$-}+!#7{Jap+01`p!wK~!wK5OKS>A!wB>!+k93p!%Z:$!zX$B!wO@]O2O3S>!&+%%S>D!wUD]O3S>!#jr2>!#jr'=<O2O2S>!#^]18!ta$!#7j0`!#7j>`!#7j0`!#7j-\O2S>GO!#7j:!,dY$!s0$!#7j9!%/m$!s0$!tP4!sH%^O2S>H!sK&!+t@$S>IO2S>!'3M/!t\+KQ>8O!#7d3[!tX'1[!#7d-eQ!#7j'13Q=U!#wg+!#7d%LQ13Q!$,P$!#V@%!#7p3!#V7$!#4l'M!xj0N!#7dG!,b61!#7d1JO3S>!%|\%>M!#7dF!sX$!/Ta%>NQ!wh1!s[+q!s[6!$XD%>!$XD7_!#80=K!#DP-]O!#8,=\!#8,B[!|S1>B!#7x?]!#7xY<Q>AO5O4Q!}%'Q>!&tOR!}ZF^O3S>P!}Z3PO!}Z'T!so$2^!slA_O3S>QO3S>R!so1!&0c'=RO2S>!%,{1!~:$b!~I1b!~I?b!~I1b!~I/!}>$TO!~I;>O!~I'>!~I:!%|]$!s0$!~I:`O2S>!}:'!+l7%>VO2S>W!t{/!t\&Q>IO!~F4]!tU'1]!~F/zQ!~L+13Q=f!#ow+[O2S>XO2S>Y!sA$<Q!#CV'!~U5!#P'$!{0+O!~I0!+ifG!$Yp0!~I4LO3S>!%?u%>Z!~IG!sX$!#54$Q>[Q!wh1!~I;!s[$!#hZ%>\!~I7a!~I>M!~I/_O!~I>^!~IC!%:M%!#;v0!+j1%>]!~V@_!~VZ>!#?59c!tI$p!#??~!#??3!#CPA\!v<1>]!#?#?!v/2>RQ>SO2!s$QQ!#3g1!#4;6`O!%,='=e!#4k%!sV?aO3S>^!sY&S>_Q!#lg-!#4U'd!#4U0d!#4U>d!#4U0d!#4U-`O2S>!&ir;2!+l7'2@!#4U9!&cl$!s0$!#4U9b!sH+!+l_%>a!tu1!tV&Q>!/1/0R!wl&!#4O%_!#4O,!#Q@$!#]v'={!#ok+!#;T%3Q!#}p$!#Q#%!#4U3!#Pv$!}0+Q!|`0R!#4IG!+VT<p+!$]v$>!&$>%>b!#4IF!sX$!/NL$Q>cQ!w\1!#4I:!s[$!+]A$Q>d!#4I6c!#4I=O!#4I-aO!#4I=`!#4IB!+b&1!vg%d!#4I%e!#4I?a!#4IY@!#4I9e!tI$p!#4S~!#4S3!#4IA!+p81>e!#4I?a!#Ps9>^!z9%!~s$O2!s$S!s^$zQ2^Q=uQ=!&Pk18p+01f!#3\0f!#3\>f!#3\0f!#3\-bO2S>fO!#3\:!+eP'2B!#3\9!+X+$!s0$!#3\9d!sH+!+ex$S>!$b51!tV&Q!#3t1R!w#&!#3\%a!#3\-JQ!#3b'13Q>:!#jr+!#3\+bQ!#AQ'!#3h4>!-'\+p!$1t$!{s-!+c2G!$ST0!#3\3PO3S>!#{7%>!#{7G!sX$!#{7%>iQ!w\1!#3\:!s[$!+<_$Q>j!#3\6e!#3\=Q!#3\-cO!#3\=b!#3\B!$f|%!#3\0!+cU%>k!#3\?c!#3\YB!#3\9g!tI$p!#3f~!#3f3!#3\A`!v<1>k!#3\?c!#]QMcO3S>!,nr2>!,nr'=wO2!s$SQ=uQ>8g00W^S>m!z:-8p+01hO1O2S>n!#4'+h!#4'%S>oO!#4-6!sX&p!#41+h!#41-dO2S>qO2S>rO2S>!+bA-!#47+!t,$t!#4:%!+eb$S>uO2S>!+E0/p+01gO2S>w!~p&!+R6%>xO2S>!&8-3fO2S>z!sQ&!+fA%>{O2S>!%=3/!tt+}Q>!t+$!&-L-R!wx&S?0!#4X%cQ1VO2S?1O2S?!#4^$WQ!#4d'13Q>K!#kz+[O2S?3O2S?4Q13Q!#y'$!#O=%!#4p3!#O1$!}K+U!|{0V!#4dBS?!#x3$!$T#/!#4g3RO3S?6O2S?7Q1<Q?!&p@$S?8O2S?!#mn/!#4p3!sa$:O2S?;Q14Q?:Q!xF$?<O2S?!,:n'!#4y:!sd$>O2S??!tG$!#dh$S?@O2S?A!#4</g!#5&%S?B!#5,6S!#5,-!+P^$?!#b]&?DO2S?!$b`$!sx-d!#56%S?F!}{<!+\S1!w<%h!#59$?G!#59?eO2O3S?H!tS'!%t/$!#5?JD!#5?9i!tO$p!#5I~!#5I3!#5?$S?J!vE<!+j]1?G!#5B?!v8&K!v8'!#=-$!#5H>eO3S?MO3S?!%:K$!#5K&?!$Ks&S?OQ>7O2S?PO2S?QO2S?RO2S?SO2S?TO2S?UO2S?!}[$WO2S?XO2S?YO2S?ZO2S?!}J$\O2S?]O2S?^O2S?_O2S?`O2S?aO2S?bO2S?!~T$dO2S?eO2S?fO2Q>mQ>nQ>op!#j}'O4!s;$sQ?f!s/$pQ>!vE$!#|;%!sD%vQ?e!s/$tQ>up!#SR'!sD&yQ?d!s/$wQ>xp!$cR%!sA%|Q?c!s/$zQ>{f{fz!s>&~Q?b!s/$}Q>gfwfv!s>%?2Q?a!s/$0Q?1fsfr!sV&WQ?`!s/$UQ>Vfofn!s>&JQ?_!s/$HQ>Ifkfj!sn&4Q?^!s>$KQ?3fgff!s>%=wQ?]!s/$uQ=vfcfb!s>&zQ?\!s/$xQ=yf_f^!s>&bQ?[!s/$`Q=af[fZ!s>&eQ?Z!s/$cQ=dfWfV!s>&RQ?Y!s/$PQ=QfSfR!tv&YQ?X!s>$fQ>XfOfN!tv&5Q?WfM!s@$?Q?V!s/$=Q=>fIfH!sI&9Q?U!s/$7Q?8fEfD!s>&=Q?T!s/$;Q?<fAf@!s>&EQ?S!s/$AQ?D!s/$?Q?@f9f8O4Q?Bf=f0O1Q?Cf0i223H50pB2122i233H48pB0123!sq&IQ?RQ?Ff<!sY%Hf!sR&!sK%!sI$LQ?QQ?Jf8!sI%K!sI6NQ?Pf5!s1$OQ>7f!s<$>5Q>6f1f0O4!s$Ui243H49!t2$4i253H47!s3$5f0O5!tI%i263H46!s3$6!s=+5i273H44!s3$7!s=+6i283H40!s3$8f2O5i293H4!sD%9i2:3H4!uJ%:f3!s[&7i2;3H33!s3$;!s[%<3H4!s7%<!sr&1!sT&:!sM/=3H41!s7$=i2>3H3!w>%>!sT+8!sT/?3H3!uc%?i2@3H3!uL%@!sT+>!sT/A3H3!v+%Ai2B3H3!sJ%B!sT+@!sT&!us'Bi2C2H!ur%C!sj%D3H3!vB%Di2E3H3!t{%E!sj+;!sT/F3H3!v;%Fi2G3H2!t{%G!sT+E!sT/H3H3!t;%Hi2I3H2!t{%I!sT+G!sT/J3H!v'&Ji2K3H2!sJ%K!sT+I!sT/L3H2!v;%Li2M3H2!wR%M!sT+K!sT/N3H2!u\%Ni2O3H2!u\%O!sT+M!sT/P3H!{=&Pi2Q3H1!u\%Q!sT+O!sT/R3H2!u\%Ri2S3H1!u\%S!sT+Q!sT/T3H1!u\%Ti2U3H1!sJ%U!sT+S!sT/V3H1!u\%Vi2W3H1!u\%W!sT+U!sT/X3H1!u\%Xi2Y3H1!u\%Y!sT+W!sT/Z3H1!u\%Zi2[2H!u[%[!sS+Y!sS/\3H1!u[%\i2]2H!uZ%]!sS+[!sS/^2H!uY%^i2_2H!sH%_!sR+]!sR/`2H!uW%`i2a2H!u$%a!sR+_!sR&4O5i2b2H!uU%bi2c2H!v&%cf3O5i2d2H!uC%d!s+$1fc!sh&a!sh&0O!/S6$!0-S,!0-5$1MfFO!0Gy%fE!s0%!0-=-1Mf?!sF+=!sF&!$>[$Mf:!s@+9!s0+8!s0+7!s0+6!s^&!0-Y,1Mf3!s<&!0-]93:!s+$3!s+$4Q1Mf<O!0??U!-QE1!0Qn6Q38O4S?gO1S?!#V%%?h!#Zf8Q!sL%!#Uu%?i!#F^$!0Er6!sz%jO2S?kO!#Zv6Q1K!st&!,[Z%?!%M_/!0P|7!s{%m!vw'!0P|638!0K#3?!#W?%?j!uK5!0P|7!t5%!-~d%?!++m-!0P|8!tB-!0P|7!tb6!0P|5!tD%!&$6%?o!#\2,!0P|8!tD1]!sFB^!sFB_!sFB`!uLHa!uL:!+mA%?!&lq3!0P|638O!0P|,?!&m0G!0P|8!tq7!#Pv,!0Nw6!t~%qO3S?!&mc%?!&mcCQ!sV%!&md%?sQ!{Y1!#Px6!sY&!%0J%?!%0J3Q?!+[0:!0dgIdQ3IO5S?u!0PQ@?uO4S?vO!#_Z9!|B$!#_X<!0PQ6!t@$!#QX1!~&7?uO!0PQ%?!%>L<Q?v!#\s039!tW:{!tWF?!%<n<!t74!#Ob;!0P<6!y~$3S?!&nT2?!&nT'!0P<8!z^%O2!s$Se!#;,$i2e6g_strm!s6$ei2f5g_msg!s5$fi2g5g_err!s5$gi2h6g_seek!s6$hi2i6g_skip!s6$ii2j7g_reset!s7$ji2k:!t,$ategy!s:$ki2l7g_level!s7$li2m6g_pas!s[%mi2n5g_eof!s5$ni2o7g_star!sF%oi2p7g_again!s7$pi2q5g_how!s5$qi2r6g_jun!tt%ri2s8g_direc!sh%si2t5g_ou!s5%ti2u4g_!st&ui2v6g_wan!sD%vi2w6g_siz!vQ%wi2x!t}$th!s6$xi2y4g_f!#>v$yi2z6g_mod!sT%zi2{3g_x!s3${i2|!v^$l!uQ%|!0ZmPf0OHi2}1gn3000112}0101H112|12{12z12y12x12w12v12u12t12s12r12q12p12o12n12m12l12k12j12i12h12g12f12ef1O1Q!1;;4!~y72f3O5O4ei2~2H!xk%~!s+$1i301!s7$!#I0%}o").
Qed.

Lemma gz_ok_src_c3 : forall (g : G) v, gz_ok g -> gz_ok (set_src v g).
Proof. intros g v H. unfold gz_ok in *. destruct g; cbn in *. exact H. Qed.

(** [wr_c3] for a handle whose pending input starts at [in] itself and fits in [size], when the fields
    [wr_api] reads otherwise are a handle's with [wr_c3] and buffers. *)
Lemma wr_c3_in0_c3 : forall (g g' : G), wr_c3 g -> g_size g <> 0 ->
  g_mode g' = g_mode g -> g_size g' = g_size g -> g_want g' = g_want g -> g_direct g' = g_direct g ->
  b_ptr (g_out g') = b_ptr (g_out g) ->
  s_z (g_strm g') = s_z (g_strm g) -> g_err g' = g_err g -> g_msg g' = g_msg g -> x_next (g_x g') = x_next (g_x g) ->
  s_nout (g_strm g') = s_nout (g_strm g) -> s_aout (g_strm g') = s_aout (g_strm g) ->
  s_src (g_strm g') = SrcIn 0 -> 0 <= s_ain (g_strm g') <= g_size g' -> wr_c3 g'.
Proof.
  intros g g' (Hs & Hw & Hf) Hsz Em Esz Ewt Ed Eo Ez Ee Emsg Ex En Ea Esrc Hain.
  assert (Eoff : in_off g' = 0) by (unfold in_off; rewrite Esrc; reflexivity).
  split; [intros _; exists 0; exact Esrc|]. split; [| intros _ _; exact Eoff].
  intros Hm'. rewrite Em in Hm'. destruct (Hw Hm') as (Hfr & Hroom & Hsrc & Hmsg & Hout & _ & Hszw).
  split; [split; [intros E; exfalso; apply Hsz; rewrite <- Esz; exact E | rewrite Ed, Eo, Ez; exact (proj2 Hfr)]|].
  split; [intros _ _; rewrite Eoff; lia|].
  split; [exists 0; exact Esrc|].
  split; [unfold msg_ok; rewrite Ee, Emsg; exact Hmsg|].
  split; [unfold out_ok, comp_live; rewrite Ex, En, Ea, Esz, Em, Ed; exact Hout|].
  split; [intros _; exact Eoff|].
  rewrite Esz, Ewt. exact Hszw.
Qed.

Lemma pin_in0_c3 : forall (g : G) inp, s_src (g_strm g) = SrcIn 0 -> s_ain (g_strm g) = 0 ->
  g_mode g = GZ_WRITE ->
  (g_size g <> 0 ->
     match s_src (g_strm g) with
     | SrcIn off => (inp = inp + off /\ 0 <= off <= zlen (b_data (g_in g)))
                    \/ (inp = 0 /\ off = 0 /\ s_ain (g_strm g) = 0)
     | SrcUser _ _ => True
     end)
  /\ (g_size g = 0 -> s_src (g_strm g) = SrcIn 0 /\ s_ain (g_strm g) = 0).
Proof.
  intros g inp Es Ea _. split.
  - intros _. rewrite Es. left. split; [lia|]. split; [lia|]. unfold zlen. lia.
  - intros _. split; assumption.
Qed.

Lemma ni_pin_of_fields_c3 : forall (g : G) inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> ni_pin g inp ni.
Proof.
  intros g inp outp nxt start skip ni no how eof past rst ao (_ & _ & _ & _ & _ & _ & _ & _ & H9) Hm Hs.
  exact (proj1 (H9 Hm) Hs).
Qed.

(** gz_ok's 26th conjunct (r59 gzok26). *)
Lemma again_of_ok_c3 : forall g : G, gz_ok g -> in_int (g_again g).
Proof.
  intros g H. destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                             & _ & _ & H). exact H.
Qed.

Lemma srcin_of_c3 : forall g : G, wr_c3 g -> g_mode g = GZ_WRITE -> exists off, s_src (g_strm g) = SrcIn off.
Proof. intros g (_ & Hw & _) Hm. destruct (Hw Hm) as (_ & _ & Hs & _). exact Hs. Qed.

Lemma szw_of_c3 : forall g : G, wr_c3 g -> g_mode g = GZ_WRITE -> g_size g = 0 \/ g_size g = g_want g.
Proof. intros g (_ & Hw & _) Hm. destruct (Hw Hm) as (_ & _ & _ & _ & _ & _ & Hz). exact Hz. Qed.

(** [wr_c3] back from an internal write call ([w_back], [res_w]'s invariants), with the flat clause. *)
Lemma wr_c3_back_c3 : forall (g g' : G), w_back g g' -> wr_c3 g -> room_ok g -> fresh_ok g' -> msg_ok g' ->
  out_ok g' -> flat_in g' -> wr_c3 g'.
Proof.
  intros g g' (Em & _ & Hsr & Hsi & Hsw) (Hs & Hw & _) Hr Hfr Hmsg Hout Hfl. destruct (Hsr Hs Hr) as [Hs' Hr'].
  split; [exact Hs'|]. split; [| exact Hfl].
  intros Hm. assert (Hm0 : g_mode g = GZ_WRITE) by (rewrite <- Em; exact Hm).
  destruct (Hw Hm0) as (_ & _ & Hsrc0 & _ & _ & _ & Hsz0).
  split; [exact Hfr|]. split; [exact Hr'|]. split; [exact (Hsi Hsrc0)|].
  split; [exact Hmsg | split; [exact Hout| split; [exact (Hfl Hm) | exact (Hsw Hsz0)]]].
Qed.

(** The z_stream's [next_in] (at [file + 128]) is [in + next_in - in]: C sets it to [in] when nothing is
    pending, which [GzRel.gz_fields] does not record then. *)
Definition ni_at (file : Z) (g : G) (ms : machine_state) : Prop :=
  rw_cells psegs (ms_mem ms) (file + 136) [C8 (Z_to_bv 64 (in_addr g + in_off g))].

(** A va_list at or above [sp], in memory unchanged at and above [sp], is still there, and above a lower sp. *)
Lemma vargs_agree_c3 : forall (m m' : mem) sp sp' VA slots args,
  vargs psegs m sp VA slots args -> (forall x : word, sp <= bv_unsigned x -> m' x = m x) -> sp' <= sp ->
  vargs psegs m' sp' VA slots args.
Proof.
  intros m m' sp sp' VA slots args (BY & HVA & HA) Hab Hsp. split; [|split; [lia|]].
  - eapply bytes_at_agree; [exact BY|]. intros x Hx. apply Hab. lia.
  - clear BY. revert slots HA. induction args as [|a args IH]; intros slots HA; [exact I|].
    destruct slots as [|w slots]; [destruct HA|]. destruct HA as [H1 H2]. split; [|apply IH; exact H2].
    destruct a as [v|b|str]; cbn in H1 |- *; try exact H1.
    destruct H1 as (slack & BS & HF & PAD & HSP). exists slack. split; [|split; [exact HF|split; [exact PAD|lia]]].
    eapply bytes_at_agree; [exact BS|]. intros x Hx. apply Hab. lia.
Qed.

Lemma zx32_wz_c3 : forall v, 0 <= v < 2 ^ 32 -> zx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof.
  intros v Hv. unfold zx32. rewrite unsigned_lit_wrap. rewrite (Z.mod_small v) by lia.
  rewrite Z.mod_small by lia. reflexivity.
Qed.

(** [in]'s bytes replaced by as many: the handle owns the same, its fields keep their ranges. *)
Lemma owned_set_inb_c3 : forall (g : G) l, zlen l = zlen (b_data (g_in g)) ->
  owned dblocks iblocks (Some (set_inb l g)) = owned dblocks iblocks (Some g).
Proof. intros g l E. unfold owned, gz_allocs, gz_owned, buf_allocs, set_inb, set_in. cbn. rewrite E. reflexivity. Qed.

Lemma gz_ok_set_inb_c3 : forall (g : G) l, gz_ok g -> zlen l = zlen (b_data (g_in g)) -> gz_ok (set_inb l g).
Proof. intros g l H E. unfold gz_ok in *. unfold set_inb, set_in. cbn. rewrite E. exact H. Qed.

Lemma fields_set_inb_c3 : forall (g : G) l inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> zlen l = zlen (b_data (g_in g)) ->
  gz_fields addr (set_inb l g) inp outp nxt start skip ni no how eof past rst ao.
Proof.
  intros g l inp outp nxt start skip ni no how eof past rst ao (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9) El.
  refine (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj F7 (conj F8 _)))))))).
  intros Hm. destruct (F9 Hm) as [Fa Fb]. split; [|exact Fb].
  intros Hs. specialize (Fa Hs). unfold set_inb, set_in. cbn [g_in b_data g_strm]. rewrite El. exact Fa.
Qed.

(** What a callee keeps: cells and byte arrays inside one kept interval. *)
Lemma rw_cells_keeps_c3 : forall K (m m' : mem) A cs lo hi, keeps psegs K m m' -> In (lo, hi) K -> lo <= A ->
  A + Z.of_nat (cells_size cs) <= hi -> rw_cells psegs m A cs -> rw_cells psegs m' A cs.
Proof. intros K m m' A cs lo hi HK Hin H1 H2 H. eapply rw_cells_agree; [exact H|]. eapply keeps_agree_iv; eassumption. Qed.

Lemma u8arr_keeps_c3 : forall K (m m' : mem) A bs lo hi, keeps psegs K m m' -> In (lo, hi) K -> lo <= A ->
  A + Z.of_nat (length bs) <= hi -> u8arr psegs m A bs -> u8arr psegs m' A bs.
Proof. intros K m m' A bs lo hi HK Hin H1 H2 H. eapply u8arr_agree; [exact H|]. eapply keeps_agree_iv; eassumption. Qed.

Lemma owned_ain_src_inb_c3 : forall (g : G) a v l, zlen l = zlen (b_data (g_in g)) ->
  owned dblocks iblocks (Some (set_ain a (set_src v (set_inb l g)))) = owned dblocks iblocks (Some g).
Proof. intros g a v l E. rewrite <- (owned_set_inb_c3 g l E). reflexivity. Qed.


(** [wr_c3] and [vp_rel] give the API's post for a write handle. *)
Lemma vp_res_api : forall gE g' (file v : Z) (s' : St) (m' : mem) (a0' : word),
  g_mode gE = GZ_WRITE -> wr_c3 g' -> vp_rel gE g' -> - 2 ^ 63 <= v < 2 ^ 63 ->
  res_file psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks file (Some g', v) s' m' a0' ->
  res_api psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks (Some gE) SN_TEXT_MAX file (Some g', v) s' m' a0'.
Proof.
  intros gE g' file v s' m' a0' Hm Hwi (Em & Efd & Hu & Hx) Hv Hres.
  assert (Hm' : g_mode g' = GZ_WRITE) by (rewrite Em; exact Hm).
  pose proof (proj1 (wr_c3_api g' Hm') Hwi) as Ha.
  split; [exact Hres|]. split; [exact Hv|]. split; [| exact Ha].
  split; [intros E; discriminate|].
  intros g1 g2 E1 E2. injection E1 as <-. injection E2 as <-.
  split; [exact Em|]. split; [exact Efd|]. split; lia.
Qed.

(** A handle gzvprintf returns unchanged: the API's post with its own invariant. *)
Lemma vp_res_same : forall (f : option G) (file v : Z) (s' : St) (m' : mem) (a0' : word),
  api_ok f -> - 2 ^ 63 <= v < 2 ^ 63 ->
  res_file psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks file (f, v) s' m' a0' ->
  res_api psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks f SN_TEXT_MAX file (f, v) s' m' a0'.
Proof.
  intros f file v s' m' a0' Ha Hv Hres.
  split; [exact Hres|]. split; [exact Hv|]. split; [| exact Ha].
  split; [intros E; exact E|]. intros g g' E1 E2. rewrite E1 in E2. injection E2 as <-.
  split; [reflexivity|]. split; [reflexivity|]. unfold SN_TEXT_MAX. split; lia.
Qed.

(** The API invariant of a handle is its [wr_c3], in either mode. *)
Lemma wr_c3_of_api : forall g : G, api_ok (Some g) -> wr_c3 g.
Proof.
  intros g Ha. destruct (Ha g eq_refl) as (Hs & Hw & _). split; [exact Hs|]. split; [exact Hw|].
  intros Hm. destruct (Hw Hm) as (_ & _ & _ & _ & _ & Hfl & _). exact Hfl.
Qed.

(** The epilogue (0x18150, zlib 1.4): restore ra and s0..s4, return; a0 already set. *)
Lemma vp_epi0 : forall {A : Type} (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) c s m lo
    (O0 : list (ptr * Z)) (rr : A) (O' : A -> list (ptr * Z)) (R : A -> St -> mem -> word -> Prop) s' ms',
  env c s m O0 sp tp lo -> lo <= bv_unsigned sp - 48 -> 0 <= lo ->
  (exists (ra' t0 t1 t2 r8 r9 a0 a1 a2 a3 a4 a5 a6 a7 r18 r19 r20 t3 t4 t5 t6 : word) (F' : bvmap 5 word)
          (fc' : bv 32) (m' : mem),
     ms' = MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 r8 r9 a0 a1 a2 a3 a4 a5 a6 a7
                   r18 r19 r20 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F' (Z_to_bv 64 0x18254) fc' None m' (seg_rom psegs)
     /\ frm0 fc' /\ env c s' m' (O' rr) (Z_to_bv 64 (bv_unsigned sp + -48)) tp lo /\ frame c s s' m m' sp []
     /\ rw_cells psegs m' (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] /\ R rr s' m' a0) ->
  evt psegs (gz_post psegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] [] O' R rr s') ms'.
Proof.
  intros until ms'. intros Henv Hlo Hlo0 H.
  destruct H as (ra' & t0 & t1 & t2 & r8 & r9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & r18 & r19 & r20 & t3 & t4 & t5
                 & t6 & F' & fc' & m' & -> & Hfc & Henv' & Hfr & FR & HR).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  destruct Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                     & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv') as Hmi.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply sp_minus_c3; lia).
  assert (Hpop : env c s' m' (O' rr) sp tp lo).
  { eapply (Lpop c s' m' _ sp _ tp lo s m _ Henv' Henv).
    - rewrite Esp. lia.
    - rewrite Esp. pose proof (stk_of_rw_cells psegs _ _ _ FR) as Hs2. cbn [cells_size csize Nat.add Z.of_nat] in Hs2.
      change (Z.of_nat 48) with 48 in Hs2. replace (bv_unsigned sp + -48 + 48) with (bv_unsigned sp) in Hs2 by lia.
      exact Hs2. }
  do 8 zstep.
  apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
  split; [exact Hfc|]. split; [exact Hpop|]. split; [exact Hfr|]. split; [apply keeps_nil| exact HR].
Qed.

(** The epilogue with a write handle: return [v] with the handle [g']. *)
Lemma vp_epi : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE (O0 : list (ptr * Z)) v g'
                      s' ms',
  env c s m O0 sp tp lo -> lo <= bv_unsigned sp - 48 -> 0 <= lo ->
  g_mode gE = GZ_WRITE -> - 2 ^ 63 <= v < 2 ^ 63 ->
  vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x18254
        (fun _ _ _ _ _ a0 _ _ => a0 = gzw v) g' s' ms' ->
  evt psegs (vp_Q gE ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (Some g', v) s') ms'.
Proof.
  intros until ms'. intros Henv Hlo Hlo0 HmE Hv H.
  destruct H as (ra' & t0 & t1 & t2 & r8 & r9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & r18 & r19 & r20 & t3 & t4 & t5
                 & t6 & F' & fc' & m' & -> & Ha0 & Hfc & Henv' & Hfr & FR & Hf & Hwi & Hvr & Hab).
  unfold vp_Q. eapply vp_epi0; [exact Henv | exact Hlo | exact Hlo0 |].
  do 24 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
  split; [exact FR|]. apply (vp_res_api gE g' file v s' _ _ HmE Hwi Hvr Hv). split; [exact Ha0 | exact Hf].
Qed.

(** The epilogue with the entry's handle unchanged (any mode). *)
Lemma vp_epi_same : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g (O0 : list (ptr * Z)) v
                           s' ms',
  env c s m O0 sp tp lo -> lo <= bv_unsigned sp - 48 -> 0 <= lo ->
  api_ok (Some g) -> - 2 ^ 63 <= v < 2 ^ 63 ->
  vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g 0x18254
        (fun _ _ _ _ _ a0 _ _ => a0 = gzw v) g s' ms' ->
  evt psegs (vp_Q g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (Some g, v) s') ms'.
Proof.
  intros until ms'. intros Henv Hlo Hlo0 Hapi Hv H.
  destruct H as (ra' & t0 & t1 & t2 & r8 & r9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & r18 & r19 & r20 & t3 & t4 & t5
                 & t6 & F' & fc' & m' & -> & Ha0 & Hfc & Henv' & Hfr & FR & Hf & Hwi & Hvr & Hab).
  unfold vp_Q. eapply vp_epi0; [exact Henv | exact Hlo | exact Hlo0 |].
  do 24 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
  split; [exact FR|]. apply (vp_res_same (Some g) file v s' _ _ Hapi Hv). split; [exact Ha0 | exact Hf].
Qed.

(** A write inside what the gz layer owns, inside the frame: [env] at the frame's sp kept, the client framed
    from the entry, the saved registers and the memory at and above the entry sp unchanged. *)
Lemma vp_own_step : forall c s s' (m0 m m' : mem) (O : list (ptr * Z)) (sp tp : word) lo W (ra s0 s1 s2 s3 s4 : word),
  env c s' m O (Z_to_bv 64 (bv_unsigned sp + -48)) tp lo -> frame c s s' m0 m sp [] ->
  rw_cells psegs m (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  (forall x : word, bv_unsigned sp <= bv_unsigned x -> m x = m0 x) ->
  bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48 ->
  munch W m m' -> sub_fp W (fp_of addr O) -> wmono psegs m m' -> mem_inv psegs m' ->
  env c s' m' O (Z_to_bv 64 (bv_unsigned sp + -48)) tp lo /\ frame c s s' m0 m' sp []
  /\ rw_cells psegs m' (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
  /\ (forall x : word, bv_unsigned sp <= bv_unsigned x -> m' x = m0 x).
Proof.
  intros until s4. intros Henv Hfr FR Hab Esp MU Hsub WM MI.
  destruct Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                     & Lcsep & Lcw).
  destruct (Lown c s' m m' O _ tp lo Henv) as [Henv' Hfr'].
  { eapply munch_weaken; [| exact MU]. intros x Hx. destruct Hx as [_ Hx]. apply Hsub. exact Hx. }
  { exact WM. }
  { exact MI. }
  split; [exact Henv'|].
  split; [eapply Ltrans; [exact Hfr | eapply Lmono; [exact Hfr' | rewrite Esp; lia | intros x Hx; exact Hx]]|].
  split.
  { apply (rw_cells_agree psegs _ m' _ _ FR). intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
    apply (Labove _ _ _ _ _ _ _ x Hfr'); [rewrite Esp; lia | exact I]. }
  intros x Hx. rewrite (Labove _ _ _ _ _ _ _ x Hfr'); [apply Hab; exact Hx | rewrite Esp; lia | exact I].
Qed.

(** Back from a callee called at the frame's sp. *)
Lemma vp_call_step : forall c s s' s'' (m0 m m' : mem) (sp : word) (ra s0 s1 s2 s3 s4 : word),
  frame c s s' m0 m sp [] -> frame c s' s'' m m' (Z_to_bv 64 (bv_unsigned sp + -48)) [] ->
  rw_cells psegs m (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  (forall x : word, bv_unsigned sp <= bv_unsigned x -> m x = m0 x) ->
  bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48 ->
  frame c s s'' m0 m' sp []
  /\ rw_cells psegs m' (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
  /\ (forall x : word, bv_unsigned sp <= bv_unsigned x -> m' x = m0 x).
Proof.
  intros until s4. intros Hfr Hfr' FR Hab Esp.
  destruct Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                     & Lcsep & Lcw).
  split; [eapply Ltrans; [exact Hfr | eapply Lmono; [exact Hfr' | rewrite Esp; lia | intros x Hx; exact Hx]]|].
  split.
  { apply (rw_cells_agree psegs _ m' _ _ FR). intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
    apply (Labove _ _ _ _ _ _ _ x Hfr'); [rewrite Esp; lia | exact I]. }
  intros x Hx. rewrite (Labove _ _ _ _ _ _ _ x Hfr'); [apply Hab; exact Hx | rewrite Esp; lia | exact I].
Qed.

(** The handle's err (0x1814c, zlib 1.4: lw a0,120(s0)), then the epilogue. *)
Lemma vp_err_exit : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE (O0 : list (ptr * Z)) g'
                           s' ms',
  env c s m O0 sp tp lo -> lo <= bv_unsigned sp - 48 -> 0 <= lo -> g_mode gE = GZ_WRITE ->
  vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x18250
        (fun r8 _ _ _ _ _ _ _ => r8 = Z_to_bv 64 file) g' s' ms' ->
  evt psegs (vp_Q gE ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (Some g', g_err g') s') ms'.
Proof.
  intros until ms'. intros Henv Hlo Hlo0 HmE H.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  destruct H as (ra' & t0 & t1 & t2 & r8 & r9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & r18 & r19 & r20 & t3 & t4 & t5
                 & t6 & F' & fc' & m' & -> & Hr8 & Hfc & Henv' & Hfr & FR & Hf & Hwi & Hvr & Hab).
  subst r8.
  pose proof Hf as Hf0. destruct Hf0 as [[Hfile Hrel] Hok]. destruct (Hok g' eq_refl) as [Hgok _].
  gz_ok_parts Hgok.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1
                    & p1 & p2 & Hhead & _).
  unfold gz_head in Hhead.
  zstep. rewrite sx32_wz by lia.
  eapply vp_epi; [exact Henv | exact Hlo | exact Hlo0 | exact HmE | lia |].
  unfold vp_at. do 24 eexists. split; [reflexivity|].
  split; [rewrite gzw_wz; reflexivity|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
  split; [exact FR|]. split; [exact Hf|]. split; [exact Hwi|]. split; [exact Hvr|]. exact Hab.
Qed.


(** The handle of a [vp_at] state is [gz_ok]. *)
Lemma vp_at_gzok : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE pc Rr g' s' ms',
  vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE pc Rr g' s' ms' -> gz_ok g'.
Proof.
  intros until ms'. intros H.
  destruct H as (ra' & t0 & t1 & t2 & r8 & r9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & r18 & r19 & r20 & t3 & t4 & t5
                 & t6 & F' & fc' & m' & _ & _ & _ & _ & _ & _ & Hf & _).
  exact (proj1 (proj2 Hf g' eq_refl)).
Qed.

(** gz_ok's [in] length for a write handle with its buffers. *)
Lemma gz_ok_inlen_w : forall g : G, gz_ok g -> g_size g <> 0 -> g_mode g = GZ_WRITE -> zlen (b_data (g_in g)) = 2 * g_size g.
Proof.
  intros g H Hs Hm.
  pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hil & _).
  rewrite (Hil Hs), Hm. reflexivity.
Qed.

(** After the first vacate (zlib 1.4), the error / retry tests: a set error with no retry pending returns it
    (0x18150, a0 the error); otherwise on to 0x180c8 with s3 as it was ([   ]). *)
Definition vp_V1 (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo file Fm VA : Z) (gE g' : G) (R19 : word) (s' : St) (ms' : machine_state) : Prop :=
  if negb (g_err g' =? Z_OK) && (g_again g' =? 0)
  then vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x18254
         (fun _ _ _ _ _ a0 _ _ => a0 = gzw (g_err g')) g' s' ms'
  else vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x181cc
         (fun r8 r9 r18 r19 _ _ _ _ => r8 = Z_to_bv 64 file /\ r9 = Z_to_bv 64 VA /\ r18 = Z_to_bv 64 Fm /\ r19 = R19)
         g' s' ms'.

(** The first vacate's result (zlib 1.4, base: no stall): the handle's size, mode, position kept, and either the
    handle unchanged or nothing pending from [in]'s start; then the tests ([vp_V1]), s3 the old next_in when input
    is pending. *)
Definition vp_JV (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo file Fm VA : Z) (gE g1 : G) (r : G * bool) (s' : St) (ms' : machine_state) : Prop :=
  snd r = false /\ g_size (fst r) = g_size g1 /\ g_mode (fst r) = g_mode g1 /\ gz_used (fst r) = gz_used g1
  /\ x_pos (g_x (fst r)) = x_pos (g_x g1)
  /\ (fst r = g1 \/ (s_ain (g_strm (fst r)) = 0 /\ s_src (g_strm (fst r)) = SrcIn 0))
  /\ exists R19 : word, (s_ain (g_strm (fst r)) <> 0 -> R19 = Z_to_bv 64 (in_addr (fst r) + in_off (fst r)))
       /\ vp_V1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA gE (fst r) R19 s' ms'.

(** 0x180bc: a set error; [again] (lw a1,76(s0)); s4 = 1, so no stall; [again] 0 returns the error. *)
Lemma vp_tBC : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA gE g' s' ms' (R19 : word),
  (forall g : G, gz_ok g -> in_int (g_again g)) -> g_err g' <> Z_OK ->
  vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x181c0
        (fun r8 r9 r18 r19 r20 a0 _ _ => r8 = Z_to_bv 64 file /\ r9 = Z_to_bv 64 VA /\ r18 = Z_to_bv 64 Fm
                                          /\ r19 = R19 /\ r20 = Z_to_bv 64 1 /\ a0 = Z_to_bv 64 (g_err g'))
        g' s' ms' ->
  evt psegs (vp_V1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA gE g' R19 s') ms'.
Proof.
  intros until R19. intros Hag Herr H.
  destruct H as (ra' & t0 & t1 & t2 & r8 & r9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & r18 & r19 & r20 & t3 & t4 & t5
                 & t6 & F' & fc' & m' & -> & (Er8 & Er9 & Er18 & Er19 & Er20 & Ea0) & Hfc & Henv' & Hfr & FR & Hf & Hwi
                 & Hvr & Hab).
  subst r8 r9 r18 r19 r20 a0.
  pose proof Hf as Hf0. destruct Hf0 as [[Hfile Hrel] Hok]. destruct (Hok g' eq_refl) as [Hgok _].
  pose proof (Hag g' Hgok) as Hag0. unfold in_int in Hag0.
  gz_ok_parts Hgok.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1
                    & p1 & p2 & Hhead & _).
  apply head_again_c4 in Hhead.
  (* lw a1,76(s0); beqz s4; beqz a1 *)
  zstep. rewrite sx32_wz by lia. zstep. first [if_lit | brf K4]. zstep. brf K5.
  - (* again = 0: return the error *)
    apply evt_done. unfold vp_V1.
    replace (negb (g_err g' =? Z_OK) && (g_again g' =? 0)) with true.
    2:{ symmetry. apply andb_true_intro. split.
        - apply negb_true_iff. apply Z.eqb_neq. exact Herr.
        - apply Z.eqb_eq. change 18446744073709551615 with (Z.ones 64) in K5. rewrite Z.land_ones in K5 by lia.
          apply (mod64_int_eq_l _ _ K5); lia. }
    unfold vp_at. do 24 eexists. split; [reflexivity|].
    split; [rewrite gzw_wz; reflexivity|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
    split; [exact FR|]. split; [exact Hf|]. split; [exact Hwi|]. split; [exact Hvr| exact Hab].
  - (* a retry pending: on *)
    apply evt_done. unfold vp_V1.
    replace (negb (g_err g' =? Z_OK) && (g_again g' =? 0)) with false.
    2:{ symmetry. apply andb_false_intro2. apply Z.eqb_neq. intros E. apply K5. rewrite E. reflexivity. }
    unfold vp_at. do 24 eexists. split; [reflexivity|].
    split; [repeat split|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
    split; [exact FR|]. split; [exact Hf|]. split; [exact Hwi|]. split; [exact Hvr| exact Hab].
Qed.

(** 0x180b4 (lw a0,120(s0); beqz a0): no error goes on to 0x180c8, an error to the retry test. *)
Lemma vp_tB4 : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA gE g' s' ms' (R19 : word),
  (forall g : G, gz_ok g -> in_int (g_again g)) ->
  vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x181b8
        (fun r8 r9 r18 r19 r20 _ _ _ => r8 = Z_to_bv 64 file /\ r9 = Z_to_bv 64 VA /\ r18 = Z_to_bv 64 Fm
                                          /\ r19 = R19 /\ r20 = Z_to_bv 64 1)
        g' s' ms' ->
  evt psegs (vp_V1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA gE g' R19 s') ms'.
Proof.
  intros until R19. intros Hag H.
  destruct H as (ra' & t0 & t1 & t2 & r8 & r9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & r18 & r19 & r20 & t3 & t4 & t5
                 & t6 & F' & fc' & m' & -> & (Er8 & Er9 & Er18 & Er19 & Er20) & Hfc & Henv' & Hfr & FR & Hf & Hwi
                 & Hvr & Hab).
  subst r8 r9 r18 r19 r20.
  pose proof Hf as Hf0. destruct Hf0 as [[Hfile Hrel] Hok]. destruct (Hok g' eq_refl) as [Hgok _].
  gz_ok_parts Hgok.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1
                    & p1 & p2 & Hhead & _).
  pose proof (keep_intro _ Hhead) as KHhead.
  unfold gz_head in Hhead.
  (* lw a0,120(s0); beqz a0 *)
  zstep. rewrite sx32_wz by lia. zstep. brf K3.
  - (* no error *)
    assert (Hew : g_err g' = Z_OK).
    { change 18446744073709551615 with (Z.ones 64) in K3. rewrite Z.land_ones in K3 by lia.
      unfold Z_OK. apply (mod64_int_eq_l _ _ K3); lia. }
    apply evt_done. unfold vp_V1. rewrite Hew. change (negb (Z_OK =? Z_OK)) with false. cbn [andb].
    unfold vp_at. do 24 eexists. split; [reflexivity|].
    split; [repeat split|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
    split; [exact FR|]. split; [exact Hf|]. split; [exact Hwi|]. split; [exact Hvr| exact Hab].
  - (* an error: 0x180bc *)
    assert (Hne : g_err g' <> Z_OK) by (unfold Z_OK; intros E; apply K3; rewrite E; reflexivity).
    apply (vp_tBC ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA gE g' s' _ R19 Hag Hne).
    unfold vp_at. do 24 eexists. split; [reflexivity|].
    split; [repeat split|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
    split; [exact FR|]. split; [exact Hf|]. split; [exact Hwi|]. split; [exact Hvr| exact Hab].
Qed.

(** 0x18174 (lw a0,120(s0); bnez a0; j 0x180c8), after the vacate's gz_comp and next_in = in. *)
Lemma vp_t174 : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA gE g' s' ms' (R19 : word),
  (forall g : G, gz_ok g -> in_int (g_again g)) ->
  vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x18278
        (fun r8 r9 r18 r19 r20 _ _ _ => r8 = Z_to_bv 64 file /\ r9 = Z_to_bv 64 VA /\ r18 = Z_to_bv 64 Fm
                                          /\ r19 = R19 /\ r20 = Z_to_bv 64 1)
        g' s' ms' ->
  evt psegs (vp_V1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA gE g' R19 s') ms'.
Proof.
  intros until R19. intros Hag H.
  destruct H as (ra' & t0 & t1 & t2 & r8 & r9 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & r18 & r19 & r20 & t3 & t4 & t5
                 & t6 & F' & fc' & m' & -> & (Er8 & Er9 & Er18 & Er19 & Er20) & Hfc & Henv' & Hfr & FR & Hf & Hwi
                 & Hvr & Hab).
  subst r8 r9 r18 r19 r20.
  pose proof Hf as Hf0. destruct Hf0 as [[Hfile Hrel] Hok]. destruct (Hok g' eq_refl) as [Hgok _].
  gz_ok_parts Hgok.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1
                    & p1 & p2 & Hhead & _).
  unfold gz_head in Hhead.
  (* lw a0,120(s0); bnez a0 *)
  zstep. rewrite sx32_wz by lia. zstep. brf K3.
  - (* an error: 0x180bc *)
    assert (Hne : g_err g' <> Z_OK) by (unfold Z_OK; intros E; apply K3; rewrite E; reflexivity).
    apply (vp_tBC ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA gE g' s' _ R19 Hag Hne).
    unfold vp_at. do 24 eexists. split; [reflexivity|].
    split; [repeat split|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
    split; [exact FR|]. split; [exact Hf|]. split; [exact Hwi|]. split; [exact Hvr| exact Hab].
  - (* no error: j 0x180c8 *)
    assert (Hew : g_err g' = Z_OK).
    { change 18446744073709551615 with (Z.ones 64) in K3. rewrite Z.land_ones in K3 by lia.
      unfold Z_OK. apply (mod64_int_eq_l _ _ K3); lia. }
    zstep.
    apply evt_done. unfold vp_V1. rewrite Hew. change (negb (Z_OK =? Z_OK)) with false. cbn [andb].
    unfold vp_at. do 24 eexists. split; [reflexivity|].
    split; [repeat split|]. split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr|].
    split; [exact FR|]. split; [exact Hf|]. split; [exact Hwi|]. split; [exact Hvr| exact Hab].
Qed.


(** GzWrite.gzvprintf (zlib 1.4) from [next] on, for the handle [g2] (next_in set). *)
Definition vp_body14 (fmt : list Z) (args : list gz_arg) (g2 : G) : M St (option G * Z) :=
  let nx := in_off g2 + s_ain (g_strm g2) in
  let sz := g_size g2 in
  let inb1 := lset1 (lset1 (b_data (g_in g2)) (nx + sz - 1) 0) nx 0 in
  let '(inb2, len) :=
    match gvsnprintf gops fmt args with
    | None => (inb1, -1)
    | Some out => (lput inb1 nx (firstn (Z.to_nat (Z.min (zlen out) (sz - 1))) out ++ [0]), zlen out)
    end in
  let g3 := set_inb inb2 g2 in
  if (len =? 0) || (len <? 0) || (len >=? sz) || negb (lget inb2 (nx + sz - 1) =? 0) then
    gret gops (Some g3, 0)
  else
    let g4 := set_pos (x_pos (g_x g3) + len) (set_ain (s_ain (g_strm g3) + len) g3) in
    gbind gops (gz_vacate gops gfuel g4) (fun x => let (g5, vr5) := x in
      if vr5 then
        gbind gops
          (if negb (g_again (set_pos (x_pos (g_x g5) - len) (set_ain (s_ain (g_strm g5) - len) g5)) =? 0)
           then gz_error gops (set_pos (x_pos (g_x g5) - len) (set_ain (s_ain (g_strm g5) - len) g5))
                  Z_BUF_ERROR (Some msg_stalled_printf)
           else gret gops (set_pos (x_pos (g_x g5) - len) (set_ain (s_ain (g_strm g5) - len) g5)))
          (fun g7 => gret gops (Some g7, g_err g7))
      else if negb (g_err g5 =? Z_OK) && (g_again g5 =? 0) then gret gops (Some g5, g_err g5)
      else gret gops (Some g5, len)).

(** The same after vsnprintf, for the handle [g3] ([in] holding the text) and the text's length. *)
Definition vp_tail14 (g3 : G) (len : Z) : M St (option G * Z) :=
  let nx := in_off g3 + s_ain (g_strm g3) in
  let sz := g_size g3 in
  if (len =? 0) || (len <? 0) || (len >=? sz) || negb (lget (b_data (g_in g3)) (nx + sz - 1) =? 0) then
    gret gops (Some g3, 0)
  else
    let g4 := set_pos (x_pos (g_x g3) + len) (set_ain (s_ain (g_strm g3) + len) g3) in
    gbind gops (gz_vacate gops gfuel g4) (fun x => let (g5, vr5) := x in
      if vr5 then
        gbind gops
          (if negb (g_again (set_pos (x_pos (g_x g5) - len) (set_ain (s_ain (g_strm g5) - len) g5)) =? 0)
           then gz_error gops (set_pos (x_pos (g_x g5) - len) (set_ain (s_ain (g_strm g5) - len) g5))
                  Z_BUF_ERROR (Some msg_stalled_printf)
           else gret gops (set_pos (x_pos (g_x g5) - len) (set_ain (s_ain (g_strm g5) - len) g5)))
          (fun g7 => gret gops (Some g7, g_err g7))
      else if negb (g_err g5 =? Z_OK) && (g_again g5 =? 0) then gret gops (Some g5, g_err g5)
      else gret gops (Some g5, len)).

Lemma vp_body_tail14 : forall fmt args g2 out, gvsnprintf gops fmt args = Some out ->
  vp_body14 fmt args g2
  = vp_tail14 (set_inb (lput (lset1 (lset1 (b_data (g_in g2)) (in_off g2 + s_ain (g_strm g2) + g_size g2 - 1) 0)
                                    (in_off g2 + s_ain (g_strm g2)) 0)
                             (in_off g2 + s_ain (g_strm g2))
                             (firstn (Z.to_nat (Z.min (zlen out) (g_size g2 - 1))) out ++ [0])) g2) (zlen out).
Proof. intros fmt args g2 out H. unfold vp_body14, vp_tail14. rewrite H. reflexivity. Qed.

(** From 0x18108 (zlib 1.4: vsnprintf's length in a0, [next] in s3) to the return: a zero or truncated text
    returns 0; otherwise [avail_in] and [x.pos] grow by the length, gz_vacate (no stall: base), the error / retry
    tests, the length. *)
Lemma vp_j4 : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE (O0 : list (ptr * Z)) g3 len
                     st ms,
  (forall g : G, gz_ok g -> in_int (g_again g)) ->
  env c s m O0 sp tp lo -> lo <= bv_unsigned sp - stack_of FGzvprintf -> 0 <= lo -> bv_unsigned sp mod 16 = 0 ->
  0 <= len <= SN_TEXT_MAX ->
  vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x1820c
        (fun r8 _ _ r19 _ a0 _ _ => r8 = Z_to_bv 64 file /\ a0 = Z_to_bv 64 len
                                    /\ r19 = Z_to_bv 64 (in_addr g3 + (in_off g3 + s_ain (g_strm g3))))
        g3 st ms ->
  g_size g3 <> 0 -> g_mode g3 = GZ_WRITE -> gz_used g3 <= gz_used gE -> x_pos (g_x g3) + SN_TEXT_MAX <= POS_MAX ->
  s_src (g_strm g3) = SrcIn 0 -> g_size g3 <= 32256 -> ni_at file g3 ms ->
  (len < g_size g3 -> lget (b_data (g_in g3)) (in_off g3 + s_ain (g_strm g3) + g_size g3 - 1) = 0) ->
  wr_ok s (g_fd gE) ->
  implM psegs (vp_tail14 g3 len) st (vp_Q gE ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file) ms.
Proof.
  intros until ms. intros Hag Henv Hlo Hlo0 Hsp Hlen HJ Hsz Hmd Hus Hps Hs0 Hszb Hni Hlast Hwok.
  assert (Hoff : in_off g3 = 0) by (unfold in_off; rewrite Hs0; reflexivity).
  pose proof Hlaws as Hlaws0.
  destruct Hlaws0 as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                      & Lcsep & Lcw).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof (Hstk_nn FGzvprintf) as Hvn.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply sp_minus_c3; lia).
  assert (Hlo48 : lo <= bv_unsigned sp - 48) by lia.
  destruct HJ as (ra1 & u0 & u1 & u2 & r8 & r9 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & r18 & r19 & r20 & u3 & u4 & u5
                  & u6 & F1 & fc1 & m1 & -> & (Er8 & Eb0 & Er19) & Hfc1 & Henv1 & Hfr1 & FR1 & Hf1 & Hwi1 & Hvr1 & Hab1).
  subst r8 b0 r19.
  assert (HmE : g_mode gE = GZ_WRITE) by (destruct Hvr1 as (E & _); rewrite <- E; exact Hmd).
  pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
  pose proof Hf1 as Hf1c. destruct Hf1c as [[Hfile1 Hrel1] Hok1]. destruct (Hok1 g3 eq_refl) as [Hgok1 [Hnz1 Hhi1]].
  pose proof Hgok1 as Hgo1. gz_ok_parts Hgo1.
  destruct Hrel1 as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 & ao1
                     & pad01 & pad11 & p11 & p21 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
  pose proof Hfields1 as Hfd1. destruct Hfd1 as (Hfin1 & _).
  destruct (Hfin1 Hsz) as (pin & Epin & Einp).
  pose proof Hwi1 as Hwi1c. destruct Hwi1c as (Hsrcw & Hwa & _).
  destruct (Hwa Hmd) as (Hfrs3 & Hroomw0 & _ & Hmsg3 & Hout3 & _).
  assert (Hroomw : in_off g3 + s_ain (g_strm g3) <= g_size g3).
  { destruct (Z.eq_dec (s_ain (g_strm g3)) 0) as [Ea|Ea]; [rewrite Hoff, Ea; lia | exact (Hroomw0 Hsz Ea)]. }
  clear Hroomw0.
  assert (Hdl : zlen (b_data (g_in g3)) = 2 * g_size g3) by exact (gz_ok_inlen_w g3 Hgok1 Hsz Hmd).
  assert (Eia : in_addr g3 = inp1) by (unfold in_addr; rewrite Epin; symmetry; exact Einp).
  rewrite Eia.
  (* [in] apart from the state block *)
  assert (Hsep_in : file + 248 <= inp1 \/ inp1 + 2 * g_size g3 <= file).
  { pose proof Hdisj1 as D. unfold gz_fp, gz_allocs, fp_of in D. rewrite (owned_split_c3 dblocks iblocks g3 pin Hsz Epin) in D.
    cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
    rewrite <- Hfile1, <- Einp in D1. unfold GZ_STATE_SIZE in D1. rewrite Hdl in D1. lia. }
  pose proof (keep_intro _ Hfields1) as Kfields1. pose proof (keep_intro _ Hmem1) as Kmem1.
  pose proof (keep_intro _ Hz1) as Kz1.
  clear Hfields1 Hmem1 Hz1.
  unfold gz_head in Hhead1. unfold zs_head, GZ_OFF_STRM in Hzs1.
  (* next_in is [in] *)
  unfold ni_at in Hni. cbn [ms_mem MS] in Hni. rewrite Eia, Hoff, Z.add_0_r in Hni.
  pose proof (rw_cells_C8_same_c3 m1 (file + 136) _ _ _ Hzs1 Hni) as Eni. rewrite Eni in Hzs1. clear Hni.
  rewrite Hoff in Hroomw.
  unfold vp_tail14. cbv zeta.
  unfold implM. apply impl_from_evt.
  unfold SN_TEXT_MAX in Hlen, Hps.
  (* beqz a0: vsnprintf's 0 returns 0 *)
  zstep. brf K0.
  { assert (E0 : len = 0) by (first [lia | kclean K0; lia]). subst len.
    ileave. cbn [orb Z.eqb]. rewrite gret_mret. apply implM_ret.
    eapply vp_epi; [exact Henv | exact Hlo48 | exact Hlo0 | exact HmE | lia |].
    unfold vp_at. do 24 eexists. split; [reflexivity|].
    split; [rewrite gzw_wz; reflexivity|]. split; [exact Hfc1|]. split; [exact Henv1|]. split; [exact Hfr1|].
    split; [exact FR1|]. split; [exact Hf1|]. split; [exact Hwi1|]. split; [exact Hvr1|]. exact Hab1. }
  assert (E0 : len <> 0) by (first [lia | kclean K0; lia]). clear K0.
  (* lw a1,40(s0); bgeu a0,a1: a truncated text returns 0 *)
  zstep. rewrite sx32_wz by lia. zstep. brf K1.
  { (* size <= len: li a0,0; j 0x18150 *)
    zstep. zstep.
    ileave. replace (len =? 0) with false by (symmetry; apply Z.eqb_neq; exact E0).
    replace (len <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
    replace (len >=? g_size g3) with true by (symmetry; apply Z.geb_le; first [lia | kclean K1; lia]).
    cbn [orb]. rewrite gret_mret. apply implM_ret.
    eapply vp_epi; [exact Henv | exact Hlo48 | exact Hlo0 | exact HmE | lia |].
    unfold vp_at. do 24 eexists. split; [reflexivity|].
    split; [rewrite gzw_wz; reflexivity|]. split; [exact Hfc1|]. split; [exact Henv1|]. split; [exact Hfr1|].
    split; [exact FR1|]. split; [exact Hf1|]. split; [exact Hwi1|]. split; [exact Hvr1|]. exact Hab1. }
  assert (K1' : len < g_size g3) by (first [lia | kclean K1; lia]). clear K1. rename K1' into K1.
  (* len < size: next[size - 1], the NUL either way *)
  pose proof Kmem1 as Hm. unfold keep in Hm. destruct Hm as (Hin & _). specialize (Hin Hsz).
  rewrite (split3_c3 (b_data (g_in g3)) (in_off g3 + s_ain (g_strm g3) + g_size g3 - 1) 1) in Hin by lia.
  rewrite !gz_bytes_app_c3 in Hin.
  apply u8arr_app_c3 in Hin. destruct Hin as [_ Hin].
  apply u8arr_app_c3 in Hin. destruct Hin as [HB _].
  rewrite lsub1_c3 in HB by lia. rewrite (Hlast K1) in HB.
  rewrite gz_bytes_length_c3, length_firstn in HB.
  replace (inp1 + Z.of_nat (Init.Nat.min (Z.to_nat (in_off g3 + s_ain (g_strm g3) + g_size g3 - 1))
                                         (length (b_data (g_in g3)))))
    with (inp1 + (in_off g3 + s_ain (g_strm g3) + g_size g3 - 1)) in HB by (unfold zlen in Hdl; lia).
  cbn [gz_bytes map] in HB. apply rw_C1_of_u8arr_c3 in HB.
  (* add a1,a1,-1; sll; srl; add a1,s3,a1 *)
  zstep. zstep. zstep. zstep.
  lazymatch goal with |- context [Z_to_bv 64 (?e + Z.land (g_size g3 + -1) 4294967295)] =>
    replace (e + Z.land (g_size g3 + -1) 4294967295) with (inp1 + (in_off g3 + s_ain (g_strm g3) + g_size g3 - 1))
      by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; rewrite Z.mod_small by lia; lia)
  end.
  remember (inp1 + (in_off g3 + s_ain (g_strm g3) + g_size g3 - 1)) as Ab2 eqn:EAb2.
  (* lbu a1,0(a1); beqz a1: on to 0x18180 *)
  zstep. zstep. first [if_lit | br Kz].
  (* lw a1,144(s0); ld a2,16(s0); add a1,a1,a0 *)
  zstep. rewrite sx32_wz by lia. zstep. zstep.
  pose proof (keep_intro _ FR1) as KFR1. pose proof (keep_intro _ Hab1) as KHab1. pose proof (keep_intro _ Hf1) as KHf1.
  clear FR1 Hab1 Hf1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (munch_refl [(file, file + 184)] mm) as MUh; pose proof (wmono_refl psegs mm) as WMh end.
  (* sw a1,144(s0); mv s1,a0; add a0,a2,a0; sd a0,16(s0): avail_in += len, x.pos += len *)
  zstep. zstep. zstep. zstep.
  set (g4 := set_pos (x_pos (g_x g3) + len) (set_ain (s_ain (g_strm g3) + len) g3)).
  unfold keep in Kfields1, Kmem1, Kz1, KFR1, KHab1.
  pose proof Kmem1 as Hm0. destruct Hm0 as (Hin0 & _). specialize (Hin0 Hsz).
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (Hin4 : u8arr psegs mm inp1 (gz_bytes (b_data (g_in g3))))
  end.
  { eapply u8arr_transport; [exact Hin0 | exact MUh | exact WMh |]. rewrite gz_bytes_length_c3. cbn.
    split; [| exact I]. unfold zlen in Hdl. lia. }
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (Hrel4 : gz_rel psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks mm (addr (g_self g3)) g4)
  end.
  { eapply (gz_rel_hzin_c3 psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_frame Hzri_frame
              m1 _ g3 g4 nxt1 inp1 outp1 start1 skip1 ni1 inp1 no1 ti1 to1 how1 eof1 past1 rst1 ao1 pad01 pad11 p11 p21
              nxt1 start1 skip1 no1 how1 eof1 past1 rst1 ao1).
    - exact Hsz.
    - exact Kfields1.
    - exact Kmem1.
    - rewrite <- Hfile1. exact Kz1.
    - exact Hdisj1.
    - exact Hrng1.
    - rewrite <- Hfile1. eapply munch_weaken; [| exact MUh]. intros x Hx. cbn in Hx |- *.
      unfold GZ_OFF_STRM, ZSTREAM_PUB in Hx. split; [lia | exact I].
    - exact WMh.
    - rewrite <- Hfile1. unfold gz_head. exact Hhead1.
    - rewrite <- Hfile1. unfold zs_head, GZ_OFF_STRM. exact Hzs1.
    - destruct Kfields1 as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9).
      refine (conj Q1 (conj Q2 (conj Q3 (conj Q4 (conj Q5 (conj Q6 (conj _ (conj Q8 _)))))))).
      + intros _. change (s_src (g_strm g4)) with (s_src (g_strm g3)). rewrite Hs0. lia.
      +
        intros _. split.
        * intros _. change (s_src (g_strm g4)) with (s_src (g_strm g3)). rewrite Hs0. left.
          split; [lia|]. split; [lia|]. unfold zlen. lia.
        * intros E. exfalso. exact (Hsz E).
    - exact Hin4.
    - intros _. exists 0. split; [exact Hs0|]. change (s_ain (g_strm g4)) with (s_ain (g_strm g3) + len).
      change (b_data (g_in g4)) with (b_data (g_in g3)). lia.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity. }
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (Hf4 : gzf' st mm file (Some g4))
  end.
  { split; [split; [exact Hfile1 | rewrite Hfile1; exact Hrel4] |].
    intros g' E. injection E as E. subst g'.
    split; [apply gz_ok_pos_c3; [apply gz_ok_ain_c3; [exact Hgok1 | lia] | cbn; lia] | split; [exact Hnz1 | exact Hhi1]]. }
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    destruct (vp_own_step c s st m m1 mm (owned dblocks iblocks (Some g3)) sp tp lo [(file, file + 184)]
                ra s0 s1 s2 s3 s4 Henv1 Hfr1 KFR1 KHab1 Esp MUh) as (Henv2 & Hfr2 & FR2 & Hab2);
    [ intros x Hx; cbn [owned gz_allocs fp_of map fst snd outside] in Hx; destruct Hx as [Hx _];
      rewrite <- Hfile1 in Hx; unfold GZ_STATE_SIZE in Hx; cbn; split; [lia | exact I]
    | exact WMh | assumption | ]
  end.
  (* mv a0,s0; jal gz_vacate *)
  zstep. zstep. ileave.
  replace (len =? 0) with false by (symmetry; apply Z.eqb_neq; exact E0).
  replace (len <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (len >=? g_size g3) with false by (symmetry; rewrite Z.geb_leb; apply Z.leb_gt; lia).
  rewrite (Hlast K1).
  cbn [orb negb Z.eqb].
  rewrite gbind_mbind.
  eapply implM_bind.
  { pose proof (Hvac g4 file) as HV. unfold call_contract, GZ_VACATE_PC in HV.
    eapply HV.
    - exact Hmd.
    - exact Hsz.
    - cbn. lia.
    - cbn. lia.
    - split; [intros E; exfalso; exact (Hsz E) | exact (proj2 Hfrs3)].
    - exact Hmsg3.
    - exact Hout3.
    - intros _. exists 0. exact Hs0.
    - exact Henv2.
    - split; [exact Hf4|]. split; [reflexivity|].
      destruct Hvr1 as (_ & Efd & _). change (g_fd g4) with (g_fd g3). rewrite Efd.
      exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr2 Hwok).
    - rewrite Esp. lia.
    - rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc1. }
  intros [g5 vr5] st5 ms5 Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F5 & fc5 & m5 & Ems &
                     Hfc5 & Henv5 & Hfr5 & Hkp5 & HR5).
  subst ms5.
  destruct HR5 as (Ea0 & Evr & Hf5 & Hfrs5 & Hmsg5 & Hout5 & Hwb5 & Hus5 & Hsz5 & Hxp5 & Hdir5 & Hg5).
  cbn [fst snd] in *. subst e0 vr5.
  replace (ret_pc (Z_to_bv 64 98984)) with (Z_to_bv 64 98984) by (apply bv_eq; vm_compute; reflexivity).
  destruct (vp_call_step c s st st5 m _ m5 sp ra s0 s1 s2 s3 s4 Hfr2 Hfr5 FR2 Hab2 Esp) as (Hfr6 & FR6 & Hab6).
  assert (Hwi5 : wr_c3 g5).
  { destruct Hg5 as [(-> & Hrm4) | (A0 & Es5)].
    - apply (wr_c3_in0_c3 g3 g4 Hwi1 Hsz); try reflexivity.
      + exact Hs0.
      + unfold in_off in Hrm4. change (s_src (g_strm g4)) with (s_src (g_strm g3)) in Hrm4. rewrite Hs0 in Hrm4.
        change (g_size g4) with (g_size g3) in Hrm4 |- *.
        change (s_ain (g_strm g4)) with (s_ain (g_strm g3) + len) in Hrm4 |- *.
        pose proof Hgok1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HA3 & _).
        clear - Hrm4 Hlen HA3. lia.
    - split; [intros Ha; exfalso; exact (Ha A0)|]. split; [| intros _ Ha; exfalso; exact (Ha A0)].
      intros Hm5. split; [exact Hfrs5|]. split; [intros _ Ha; exfalso; exact (Ha A0)|].
      split; [exists 0; exact Es5|].
      split; [exact Hmsg5 | split; [exact Hout5| split; [intros Ha; exfalso; exact (Ha A0)|]]].
      pose proof Hwb5 as (Em5' & _ & _ & _ & Hsw5). refine (Hsw5 _).
      assert (Hm3 : g_mode g3 = GZ_WRITE) by (change (g_mode g3) with (g_mode g4); rewrite <- Em5'; exact Hm5).
      exact (szw_of_c3 g3 Hwi1 Hm3). }
  assert (Hvr5 : vp_rel gE g5).
  { destruct Hwb5 as (Em5 & Efd5 & _). destruct Hvr1 as (V1 & V2 & V3 & V4).
    split; [rewrite Em5; exact V1|]. split; [rewrite Efd5; exact V2|].
    split; [rewrite Hus5; unfold g4, gz_used in *; cbn; unfold SN_TEXT_MAX; lia|].
    rewrite Hxp5. unfold g4. cbn. lia. }
  cbv beta iota.
  pose proof Hf5 as Hf5c. destruct Hf5c as [[Hfile5 Hrel5] Hok5]. destruct (Hok5 g5 eq_refl) as [Hgok5 _].
  pose proof (Hag g5 Hgok5) as Hag5. unfold in_int in Hag5.
  pose proof Hgok5 as Hgo5. gz_ok_parts Hgo5.
  destruct Hrel5 as (nxt5 & inp5 & outp5 & start5 & skip5 & ni5 & no5 & ti5 & to5 & how5 & eof5 & past5 & rst5 & ao5
                     & pad05 & pad15 & p15 & p25 & Hhead5 & _).
  apply head_again_c4 in Hhead5.
  unfold implM. apply impl_from_evt.
  (* beqz a0: no stall, 0x181d4 *)
  zstep. first [if_lit | brf Kv].
  (* lw a0,120(s0); beqz a0 *)
  zstep. rewrite sx32_wz by lia. zstep. brf Ke.
  - (* no error: 0x181e4, mv a0,s1; j 0x18150: the length *)
    assert (Hew : g_err g5 = Z_OK).
    { change 18446744073709551615 with (Z.ones 64) in Ke. rewrite Z.land_ones in Ke by lia.
      unfold Z_OK. apply (mod64_int_eq_l _ _ Ke); lia. }
    zstep. zstep. ileave.
    rewrite Hew. change (negb (Z_OK =? Z_OK)) with false. cbn [andb].
    rewrite gret_mret. apply implM_ret.
    eapply vp_epi; [exact Henv | exact Hlo48 | exact Hlo0 | exact HmE | lia |].
    unfold vp_at. do 24 eexists. split; [reflexivity|].
    split; [rewrite gzw_wz; reflexivity|]. split; [exact Hfc5|]. split; [exact Henv5|]. split; [exact Hfr6|].
    split; [exact FR6|]. split; [exact Hf5|]. split; [exact Hwi5|]. split; [exact Hvr5|]. exact Hab6.
  - (* an error: lw a1,76(s0); beqz a1 *)
    assert (Hne : g_err g5 <> Z_OK) by (unfold Z_OK; intros E; apply Ke; rewrite E; reflexivity).
    zstep. rewrite sx32_wz by lia. zstep. brf Kg.
    + (* no retry: the error *)
      ileave.
      replace (negb (g_err g5 =? Z_OK) && (g_again g5 =? 0)) with true.
      2:{ symmetry. apply andb_true_intro. split.
          - apply negb_true_iff. apply Z.eqb_neq. exact Hne.
          - apply Z.eqb_eq. change 18446744073709551615 with (Z.ones 64) in Kg. rewrite Z.land_ones in Kg by lia.
            apply (mod64_int_eq_l _ _ Kg); lia. }
      rewrite gret_mret. apply implM_ret.
      eapply vp_epi; [exact Henv | exact Hlo48 | exact Hlo0 | exact HmE | lia |].
      unfold vp_at. do 24 eexists. split; [reflexivity|].
      split; [rewrite gzw_wz; reflexivity|]. split; [exact Hfc5|]. split; [exact Henv5|]. split; [exact Hfr6|].
      split; [exact FR6|]. split; [exact Hf5|]. split; [exact Hwi5|]. split; [exact Hvr5|]. exact Hab6.
    + (* a retry pending: the length *)
      zstep. zstep. ileave.
      replace (negb (g_err g5 =? Z_OK) && (g_again g5 =? 0)) with false.
      2:{ symmetry. apply andb_false_intro2. apply Z.eqb_neq. intros E. apply Kg. rewrite E. reflexivity. }
      rewrite gret_mret. apply implM_ret.
      eapply vp_epi; [exact Henv | exact Hlo48 | exact Hlo0 | exact HmE | lia |].
      unfold vp_at. do 24 eexists. split; [reflexivity|].
      split; [rewrite gzw_wz; reflexivity|]. split; [exact Hfc5|]. split; [exact Henv5|]. split; [exact Hfr6|].
      split; [exact FR6|]. split; [exact Hf5|]. split; [exact Hwi5|]. split; [exact Hvr5|]. exact Hab6.
Qed.

(** From 0x180d8 (zlib 1.4: [next_in] in s3, [avail_in] in a0) to the return. *)
Lemma vp_j3 : forall ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE Fm VA slots fmt args out
                     (O0 : list (ptr * Z)) g2 st ms,
  (forall g : G, gz_ok g -> in_int (g_again g)) ->
  env c s m O0 sp tp lo -> lo <= bv_unsigned sp - stack_of FGzvprintf -> 0 <= lo -> bv_unsigned sp mod 16 = 0 ->
  fmt_in psegs m Fm VA fmt -> vargs psegs m (bv_unsigned sp) VA slots args ->
  gvsnprintf gops fmt args = Some out -> vsn_shape fmt args -> zlen out <= SN_TEXT_MAX ->
  vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x181dc
        (fun r8 r9 r18 r19 _ a0 _ _ => r8 = Z_to_bv 64 file /\ r9 = Z_to_bv 64 VA /\ r18 = Z_to_bv 64 Fm
                                       /\ r19 = Z_to_bv 64 (in_addr g2 + in_off g2)
                                       /\ a0 = Z_to_bv 64 (s_ain (g_strm g2)))
        g2 st ms ->
  g_size g2 <> 0 -> g_mode g2 = GZ_WRITE -> gz_used g2 <= gz_used gE -> x_pos (g_x g2) + SN_TEXT_MAX <= POS_MAX ->
  s_src (g_strm g2) = SrcIn 0 -> g_size g2 <= 32256 -> ni_at file g2 ms -> wr_ok s (g_fd gE) ->
  implM psegs (vp_body14 fmt args g2) st (vp_Q gE ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file) ms.
Proof.
  intros until ms. intros Hag Henv Hlo Hlo0 Hsp Hfmt Hva Hgv Hsh Hlen HJ Hsz Hmd Hus Hps Hs0 Hszb Hni Hwok.
  assert (Hoff : in_off g2 = 0) by (unfold in_off; rewrite Hs0; reflexivity).
  pose proof Hlaws as Hlaws0.
  destruct Hlaws0 as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                      & Lcsep & Lcw).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof (Hstk_nn FGzvprintf) as Hvn.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply sp_minus_c3; lia).
  destruct HJ as (ra1 & u0 & u1 & u2 & r8 & r9 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & r18 & r19 & r20 & u3 & u4 & u5
                  & u6 & F1 & fc1 & m1 & -> & (Er8 & Er9 & Er18 & Er19 & Eb0) & Hfc1 & Henv1 & Hfr1 & FR1 & Hf1 & Hwi1
                  & Hvr1 & Hab1).
  subst r8 r9 r18 r19 b0.
  pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
  pose proof Hf1 as Hf1c. destruct Hf1c as [[Hfile1 Hrel1] Hok1]. destruct (Hok1 g2 eq_refl) as [Hgok1 [Hnz1 Hhi1]].
  pose proof Hgok1 as Hgo1. gz_ok_parts Hgo1.
  destruct Hrel1 as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 & ao1
                     & pad01 & pad11 & p11 & p21 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
  pose proof Hfields1 as Hfd1. destruct Hfd1 as (Hfin1 & _).
  destruct (Hfin1 Hsz) as (pin & Epin & Einp).
  pose proof Hmem1 as Hmm1. destruct Hmm1 as (Hin1 & _). specialize (Hin1 Hsz).
  pose proof Hwi1 as Hwi1c. destruct Hwi1c as (Hsrcw & Hwa & _). destruct (Hwa Hmd) as (_ & Hroomw0 & _).
  assert (Hroomw : in_off g2 + s_ain (g_strm g2) <= g_size g2).
  { destruct (Z.eq_dec (s_ain (g_strm g2)) 0) as [Ea|Ea]; [rewrite Hoff, Ea; lia | exact (Hroomw0 Hsz Ea)]. }
  clear Hroomw0.
  assert (Hdl : zlen (b_data (g_in g2)) = 2 * g_size g2) by (rewrite (Hinlen Hsz), Hmd; reflexivity).
  assert (Eia : in_addr g2 = inp1) by (unfold in_addr; rewrite Epin; symmetry; exact Einp).
  unfold ni_at in Hni. cbn [ms_mem MS] in Hni. pose proof (keep_intro _ Hni) as KHni. clear Hni.
  pose proof (keep_intro _ Hfields1) as Kfields1. pose proof (keep_intro _ Hmem1) as Kmem1.
  pose proof (keep_intro _ Hz1) as Kz1. pose proof (keep_intro _ FR1) as KFR1. pose proof (keep_intro _ Hab1) as KHab1.
  pose proof Hva as Hva0. destruct Hva0 as (_ & HVA & _).
  pose proof (keep_intro _ Hva) as Kva. pose proof (keep_intro _ Hzs1) as KZs1. pose proof (keep_intro _ Hhead1) as KHead1.
  pose proof (keep_intro _ Hfmt) as Kfmt.
  clear Hfields1 Hmem1 Hz1 FR1 Hab1 Hva Hfmt.
  unfold gz_head in Hhead1. unfold zs_head, GZ_OFF_STRM in Hzs1.
  (* the byte next[size - 1] of [in] apart *)
  set (data := b_data (g_in g2)) in *. set (sz := g_size g2) in *. set (nx := in_off g2 + s_ain (g_strm g2)) in *.
  assert (Hk : 0 <= nx + sz - 1 < zlen data) by (unfold nx in *; lia).
  (* [in] in four: before next, next's window but its last byte, that byte, after the window *)
  rewrite (split4_c3 data nx sz) in Hin1 by (unfold nx in *; lia).
  rewrite !gz_bytes_app_c3 in Hin1.
  apply u8arr_app_c3 in Hin1. destruct Hin1 as [HinA Hin1].
  apply u8arr_app_c3 in Hin1. destruct Hin1 as [HinW Hin1].
  apply u8arr_app_c3 in Hin1. destruct Hin1 as [HinB HinC].
  rewrite !gz_bytes_length_c3 in HinW, HinB, HinC.
  assert (L1 : Z.of_nat (length (firstn (Z.to_nat nx) data)) = nx) by (rewrite length_firstn; unfold zlen in *; lia).
  assert (L2 : Z.of_nat (length (lsub data nx (sz - 1))) = sz - 1).
  { pose proof (zlen_lsub_c3 data nx (sz - 1) ltac:(lia) ltac:(lia) ltac:(lia)) as Z2. unfold zlen in Z2. exact Z2. }
  assert (L3 : length (lsub data (nx + sz - 1) 1) = 1%nat).
  { pose proof (zlen_lsub_c3 data (nx + sz - 1) 1 ltac:(lia) ltac:(lia) ltac:(lia)) as Z3. unfold zlen in Z3. lia. }
  repeat rewrite gz_bytes_length_c3 in HinW. repeat rewrite gz_bytes_length_c3 in HinB. repeat rewrite gz_bytes_length_c3 in HinC.
  rewrite L1 in HinW, HinB, HinC. rewrite L2 in HinB, HinC. rewrite L3 in HinC. change (Z.of_nat 1) with 1 in HinC.
  replace (inp1 + nx + (sz - 1)) with (inp1 + (nx + sz - 1)) in HinB by lia.
  replace (inp1 + nx + (sz - 1) + 1) with (inp1 + (nx + sz)) in HinC by lia.
  apply rw_cells_of_u8arr in HinB. rewrite gz_bytes_length_c3, L3 in HinB.
  pose proof (keep_intro _ HinA) as KHinA. pose proof (keep_intro _ HinW) as KHinW. pose proof (keep_intro _ HinC) as KHinC.
  clear HinA HinW HinC.
  unfold implM. apply impl_from_evt.
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. zstep. zstep.
  (* next = in + nx; next + size - 1 *)
  replace (in_addr g2 + in_off g2 + s_ain (g_strm g2) + Z.land (sz + -1) 4294967295) with (inp1 + (nx + sz - 1)).
  2:{ rewrite Eia. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. rewrite Z.mod_small by lia.
      unfold nx. lia. }
  replace (in_addr g2 + in_off g2 + s_ain (g_strm g2)) with (inp1 + nx) by (rewrite Eia; unfold nx; lia).
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (munch_refl [(inp1 + (nx + sz - 1), inp1 + (nx + sz - 1) + 1)] mm) as MUb;
    pose proof (wmono_refl psegs mm) as WMb end.
  (* [in] apart from the state block *)
  assert (Hsep_in : file + 248 <= inp1 \/ inp1 + 2 * sz <= file).
  { pose proof Hdisj1 as D. unfold gz_fp, gz_allocs, fp_of in D. rewrite (owned_split_c3 dblocks iblocks g2 pin Hsz Epin) in D.
    cbn [map ivs_disjoint fst snd] in D. destruct D as [D1 _]. apply Forall_inv in D1. cbn [fst snd] in D1.
    rewrite <- Hfile1, <- Einp in D1. unfold GZ_STATE_SIZE in D1. fold data in D1. rewrite Hdl in D1. lia. }
  (* the byte's address as a variable, for the store tactics' address matching, with its value for their
     prover *)
  remember (inp1 + (nx + sz - 1)) as Ab eqn:EAb.
  zstep.
  (* the rest of [in] across the byte's store *)
  unfold keep in KHinA, KHinW, KHinC.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (HinA : u8arr psegs mm inp1 (gz_bytes (firstn (Z.to_nat nx) data)));
    [ eapply u8arr_transport; [exact KHinA | exact MUb | exact WMb |];
      rewrite gz_bytes_length_c3, L1; cbn; split; [lia | exact I] | ];
    assert (HinW : u8arr psegs mm (inp1 + nx) (gz_bytes (lsub data nx (sz - 1))));
    [ eapply u8arr_transport; [exact KHinW | exact MUb | exact WMb |];
      rewrite gz_bytes_length_c3, L2; cbn; split; [lia | exact I] | ];
    assert (HinC : u8arr psegs mm (inp1 + (nx + sz)) (gz_bytes (skipn (Z.to_nat (nx + sz)) data)));
    [ eapply u8arr_transport; [exact KHinC | exact MUb | exact WMb |];
      cbn; split; [lia | exact I] | ]
  end.
  clear KHinA KHinW KHinC.
  (* vsnprintf(next, size, format, va) *)
  zstep. rewrite zx32_wz_c3 by lia. zstep. zstep. zstep. zstep.
  (* the world after the byte's store, still the gz layer's own write *)
  assert (Hin_own : In (inp1, inp1 + zlen data) (fp_of addr (owned dblocks iblocks (Some g2)))).
  { cbn [owned gz_allocs fp_of map]. right. fold (fp_of addr (gz_owned dblocks iblocks g2)).
    rewrite (owned_split_c3 dblocks iblocks g2 pin Hsz Epin). cbn [fp_of map fst snd]. left. rewrite <- Einp. reflexivity. }
  unfold keep in KFR1, KHab1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    destruct (vp_own_step c s st m m1 mm (owned dblocks iblocks (Some g2)) sp tp lo [(Ab, Ab + 1)]
                ra s0 s1 s2 s3 s4 Henv1 Hfr1 KFR1 KHab1 Esp MUb) as (Henv2 & Hfr2 & FR2 & Hab2);
    [ intros x Hx; cbn; split; [| exact I]; pose proof (outside_mem _ _ _ x Hin_own Hx); lia
    | exact WMb | assumption | ]
  end.
  (* the window vsnprintf fills: its first size - 1 bytes and the NUL just stored *)
  set (bsW := lsub data nx (sz - 1) ++ [0]).
  lazymatch goal with HB : rw_cells _ ?mm Ab [C1 (Z_to_bv 8 0)] |- _ =>
    assert (HD : u8arr psegs mm (inp1 + nx) (gz_bytes bsW));
    [ unfold bsW; rewrite gz_bytes_app_c3; apply (proj2 (u8arr_app_c3 psegs _ _ _ _)); split; [exact HinW|];
      rewrite gz_bytes_length_c3, L2; replace (inp1 + nx + (sz - 1)) with Ab by lia; exact (u8arr_of_C1_c3 _ _ _ HB)
    | clear HB HinW ] end.
  assert (LW : zlen bsW = sz) by (unfold bsW; rewrite zlen_app_c3; unfold zlen at 2; cbn [length]; unfold zlen in *; lia).
  set (Kx := (file, file + 248) :: fp_of addr (rest_allocs dblocks iblocks g2)
             ++ [(inp1, inp1 + nx); (inp1 + nx + sz, inp1 + 2 * sz)]).
  assert (Hnx : 0 <= nx) by (unfold nx; lia).
  (* what vsnprintf keeps misses the window: the state block, the allocations after [in], [in] around the
     window *)
  assert (DJ : disj_all [(inp1 + nx, inp1 + nx + sz)] Kx).
  { unfold disj_all, Kx. apply Forall_cons; [cbn; split; [lia | exact I] |].
    apply Forall_app. split.
    - apply Forall_forall. intros iv Hiv.
      pose proof (rest_sep_c3 addr dblocks iblocks g2 pin iv Hsz Epin Hdisj1 Hiv) as D.
      rewrite <- Einp in D. change (b_data (g_in g2)) with data in D. rewrite Hdl in D.
      cbn [disjoint_from] in D |- *. split; [lia | exact I].
    - apply Forall_cons; [cbn; split; [lia | exact I] |]. apply Forall_cons; [cbn; split; [lia | exact I] |].
      apply Forall_nil. }
  ileave.
  eapply implM_evt.
  { eapply implM_mret_evt_c3. rewrite <- gret_mret.
    pose proof (Hvsn (owned dblocks iblocks (Some g2)) (inp1 + nx) sz Fm VA bsW fmt slots args out Kx) as HV.
    unfold call_contract in HV.
    eapply HV.
    - lia.
    - exact LW.
    - exact Hgv.
    - exact Hsh.
    - exact Hlen.
    - exists pin, (zlen data). split.
      + cbn [owned gz_allocs]. right. rewrite (owned_split_c3 dblocks iblocks g2 pin Hsz Epin). left. reflexivity.
      + rewrite <- Einp. lia.
    - exact DJ.
    - (* what vsnprintf keeps lies in the owned blocks: the state block, the other allocations, [in] *)
      unfold Kx. apply Forall_cons.
      + exists (g_self g2), GZ_STATE_SIZE. split; [cbn [owned gz_allocs]; left; reflexivity|].
        cbn [fst snd]. rewrite <- Hfile1. unfold GZ_STATE_SIZE. lia.
      + apply Forall_app. split.
        * apply Forall_forall. intros iv Hiv. unfold fp_of in Hiv. apply in_map_iff in Hiv as ([p k] & <- & Hin).
          exists p, k. split; [| cbn [fst snd]; lia].
          cbn [owned gz_allocs]. right. rewrite (owned_split_c3 dblocks iblocks g2 pin Hsz Epin). right. exact Hin.
        * apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]];
            exists pin, (zlen data);
            (split; [cbn [owned gz_allocs]; right; rewrite (owned_split_c3 dblocks iblocks g2 pin Hsz Epin); left;
                     reflexivity|]);
            cbn [fst snd]; rewrite <- Einp; lia.
    - exact Henv2.
    - split; [exact HD|]. split; [reflexivity|]. split; [reflexivity|].
      split; [unfold keep in Kfmt; eapply fmt_in_agree_c3; [exact Kfmt | lia | intros x Hx; apply Hab2; lia]|].
      split; [reflexivity|]. split; [reflexivity|].
      unfold keep in Kva. eapply vargs_agree_c3; [exact Kva | exact Hab2 | rewrite Esp; lia].
    - rewrite Esp. lia.
    - rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp.
    - exact Hfc1. }
  intros ms' Hpost.
  destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F3 & fc3 & m3 & Ems &
                     Hfc3 & Henv3 & Hfr3 & Hkp3 & Hc0 & HY).
  subst ms'. rewrite gzw_wz in Hc0. subst e0.
  replace (ret_pc (Z_to_bv 64 98828)) with (Z_to_bv 64 98828) by (apply bv_eq; vm_compute; reflexivity).
  destruct (vp_call_step c s st st m _ m3 sp ra s0 s1 s2 s3 s4 Hfr2 Hfr3 FR2 Hab2 Esp) as (Hfr4 & FR4 & Hab4).
  (* from the entry of 0x17f08 on, only the window changed *)
  assert (KK : keeps psegs Kx m1 m3).
  { eapply keeps_trans; [| exact Hkp3].
    eapply disj_all_keeps; [exact MUb | exact WMb |]. eapply disj_all_shrink; [exact DJ | lia | lia]. }
  (* the model's [in] after vsnprintf *)
  set (X := firstn (Z.to_nat (Z.min (zlen out) (sz - 1))) out ++ [0]) in *.
  assert (Hout0 : 0 <= zlen out) by (unfold zlen; lia).
  assert (LX : zlen X = Z.min (zlen out) (sz - 1) + 1).
  { unfold X. rewrite zlen_app_c3, zlen_firstn_c3 by (unfold zlen in *; lia). reflexivity. }
  replace (vp_body14 fmt args g2)
    with (vp_tail14 (set_inb (lput (lset1 (lset1 data (nx + sz - 1) 0) nx 0) nx X) g2) (zlen out))
    by (symmetry; apply vp_body_tail14; exact Hgv).
  set (inb2 := lput (lset1 (lset1 data (nx + sz - 1) 0) nx 0) nx X).
  assert (Einb : inb2 = firstn (Z.to_nat nx) data ++ lput bsW 0 X ++ skipn (Z.to_nat (nx + sz)) data).
  { unfold inb2, bsW. apply inb2_split_c3; lia. }
  assert (Zinb : zlen inb2 = zlen data).
  { rewrite Einb, !zlen_app_c3, zlen_firstn_c3, zlen_skipn_c3, zlen_lput_c3 by (try rewrite LW; lia).
    rewrite LW. lia. }
  assert (HinAll : u8arr psegs m3 inp1 (gz_bytes inb2)).
  { rewrite Einb, !gz_bytes_app_c3.
    apply (proj2 (u8arr_app_c3 psegs _ _ _ _)). split.
    { eapply u8arr_keeps_c3; [exact Hkp3 | unfold Kx; right; apply in_or_app; right; left; reflexivity | lia
                             | rewrite gz_bytes_length_c3, L1; lia | exact HinA]. }
    rewrite gz_bytes_length_c3, L1.
    apply (proj2 (u8arr_app_c3 psegs _ _ _ _)). split; [exact HY|].
    rewrite gz_bytes_length_c3.
    replace (inp1 + nx + Z.of_nat (length (lput bsW 0 X))) with (inp1 + (nx + sz)).
    2:{ pose proof (zlen_lput_c3 bsW X 0 ltac:(lia) ltac:(lia)) as Z1. unfold zlen in Z1, LW. lia. }
    eapply u8arr_keeps_c3; [exact Hkp3 | unfold Kx; right; apply in_or_app; right; right; left; reflexivity | lia
                           | rewrite gz_bytes_length_c3, length_skipn; unfold zlen in Hdl, Hk; lia | exact HinC]. }
  (* the handle with that [in] *)
  unfold keep in Kfields1, Kmem1, Kz1, KHead1, KZs1.
  assert (Hrel3 : gz_rel psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m3 (addr (g_self g2))
                    (set_inb inb2 g2)).
  { eapply (gz_rel_hzin_keeps_c3 psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_keeps Hzri_keeps
              m1 m3 g2 (set_inb inb2 g2) nxt1 inp1 outp1 start1 skip1 ni1 ni1 no1 ti1 to1 how1 eof1 past1 rst1 ao1
              pad01 pad11 p11 p21 nxt1 start1 skip1 no1 how1 eof1 past1 rst1 ao1).
    - exact Hsz.
    - exact Kfields1.
    - exact Kmem1.
    - rewrite <- Hfile1. exact Kz1.
    - exact Hdisj1.
    - exact Hrng1.
    - eapply keeps_sub; [exact KK|]. apply not_outside_sub. unfold rest_ivs. apply Forall_cons.
      + exists (file, file + 248). split; [unfold Kx; left; reflexivity|]. cbn [fst snd]. rewrite <- Hfile1.
        unfold GZ_OFF_STRM, ZSTREAM_PUB, GZ_STATE_SIZE. lia.
      + apply Forall_forall. intros iv Hiv. exists iv. split; [|lia]. unfold Kx. right. apply in_or_app. left. exact Hiv.
    - rewrite <- Hfile1.
      eapply rw_cells_keeps_c3; [exact KK | unfold Kx; left; reflexivity | lia
                                | rewrite gz_head_size; change (Z.of_nat 136) with 136; lia | exact KHead1].
    - rewrite <- Hfile1.
      eapply rw_cells_keeps_c3; [exact KK | unfold Kx; left; reflexivity | unfold GZ_OFF_STRM; lia
                                | rewrite zs_head_size; unfold GZ_OFF_STRM, ZSTREAM_PUB; cbn; lia | exact KZs1].
    -
      exact (fields_set_inb_c3 g2 inb2 _ _ _ _ _ _ _ _ _ _ _ _ Kfields1 Zinb).
    - exact HinAll.
    - intros Ha. destruct (Hsrcw Ha) as [off Eo]. exists off. split; [exact Eo|].
      assert (Eio : in_off g2 = off) by (unfold in_off; rewrite Eo; reflexivity).
      change (zlen (b_data (g_in (set_inb inb2 g2)))) with (zlen inb2). rewrite Zinb.
      change (s_ain (g_strm (set_inb inb2 g2))) with (s_ain (g_strm g2)).
      assert (Enx : nx = in_off g2 + s_ain (g_strm g2)) by reflexivity. lia.
    - reflexivity.
    - reflexivity.
    - exact Zinb.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity. }
  assert (Hf3 : gzf' st m3 file (Some (set_inb inb2 g2))).
  { split; [split; [exact Hfile1 | rewrite Hfile1; exact Hrel3] |].
    intros g' E. injection E as E. subst g'.
    split; [apply gz_ok_set_inb_c3; [exact Hgok1 | exact Zinb] | split; [exact Hnz1 | exact Hhi1]]. }
  eapply (vp_j4 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE O0 (set_inb inb2 g2) (zlen out) st
            _ Hag Henv Hlo Hlo0 Hsp).
  - unfold SN_TEXT_MAX in *. lia.
  - unfold vp_at. do 24 eexists. split; [reflexivity|].
    split; [split; [reflexivity | split; [reflexivity | rewrite <- Eia; reflexivity]]|].
    split; [exact Hfc3|].
    split; [rewrite owned_set_inb_c3 by exact Zinb; exact Henv3|].
    split; [exact Hfr4|]. split; [exact FR4|]. split; [exact Hf3|]. split; [exact Hwi1|]. split; [exact Hvr1|].
    exact Hab4.
  - exact Hsz.
  - exact Hmd.
  - exact Hus.
  - exact Hps.
  - exact Hs0.
  - exact Hszb.
  - unfold ni_at. cbn [ms_mem MS]. unfold keep in KHni.
    eapply rw_cells_keeps_c3; [exact KK | unfold Kx; left; reflexivity | lia | cbn; lia | exact KHni].
  - (* the window's last byte: the text's NUL when it fills the window, else the NUL stored first *)
    intros Hl. change (zlen out < sz) in Hl. change (lget inb2 (nx + sz - 1) = 0).
    rewrite Einb. rewrite lget_app_r_c3 by (rewrite zlen_firstn_c3; lia).
    rewrite zlen_firstn_c3 by lia. replace (nx + sz - 1 - nx) with (sz - 1) by lia.
    rewrite lget_app_l_c3 by (rewrite zlen_lput_c3 by lia; lia).
    apply win_last_c3; [exact LW | lia | | lia | ].
    + unfold bsW. pose proof (lget_last_c3 (lsub data nx (sz - 1)) 0) as E. unfold zlen in E. rewrite L2 in E. exact E.
    + intros EX. unfold X.
      transitivity (lget (firstn (Z.to_nat (Z.min (zlen out) (sz - 1))) out ++ [0])
                         (zlen (firstn (Z.to_nat (Z.min (zlen out) (sz - 1))) out))).
      * f_equal. rewrite zlen_firstn_c3 by lia. lia.
      * apply lget_last_c3.
  - exact Hwok.
Qed.

(** After gz_error(state, Z_OK, NULL) (zlib 1.4): at 0x18024, s0 the handle, s1 the va_list, s2 the format; the
    fields gz_init and gz_zero read kept. *)
Definition vp_E (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo file Fm VA : Z) (gE : G) (g' : G) (s' : St) (ms' : machine_state) : Prop :=
  vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x18128
    (fun r8 r9 r18 _ _ _ _ _ => r8 = Z_to_bv 64 file /\ r9 = Z_to_bv 64 VA /\ r18 = Z_to_bv 64 Fm) g' s' ms'
  /\ g_size g' = g_size gE /\ keeps_hd gE g'.

(** After [size]'s check (and gz_init): at 0x1803c with the handle, or at 0x1814c with gz_init's error. *)
Definition vp_J1 (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo file Fm VA : Z) (gE : G) (r : G * Z) (s' : St) (ms' : machine_state) : Prop :=
  if snd r =? -1 then vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x18250
                        (fun r8 _ _ _ _ _ _ _ => r8 = Z_to_bv 64 file) (fst r) s' ms'
  else vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x18140
         (fun r8 r9 r18 _ _ _ _ _ => r8 = Z_to_bv 64 file /\ r9 = Z_to_bv 64 VA /\ r18 = Z_to_bv 64 Fm)
         (fst r) s' ms'
       /\ g_size (fst r) <> 0 /\ keeps_hd gE (fst r).

(** After the skip check (and gz_zero): at 0x18054 with the handle, or at 0x1814c with gz_zero's error; on
    success, the position used not grown yet. *)
Definition vp_J2 (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo file Fm VA : Z) (gE : G) (r : G * Z) (s' : St) (ms' : machine_state) : Prop :=
  if snd r =? -1 then vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x18250
                        (fun r8 _ _ _ _ _ _ _ => r8 = Z_to_bv 64 file) (fst r) s' ms'
  else vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file gE 0x18158
         (fun r8 r9 r18 _ _ _ _ _ => r8 = Z_to_bv 64 file /\ r9 = Z_to_bv 64 VA /\ r18 = Z_to_bv 64 Fm)
         (fst r) s' ms'
       /\ g_size (fst r) <> 0 /\ g_mode (fst r) = GZ_WRITE /\ gz_used (fst r) <= gz_used gE
       /\ x_pos (g_x (fst r)) + SN_TEXT_MAX <= POS_MAX.

(** From 0x1800c (zlib 1.4: the frame pushed, the entry tests passed: writing, and no error or a retryable one):
    gz_error(state, Z_OK, NULL), gz_init, gz_zero, the first vacate, the text, the second vacate. *)
Lemma vp_main : forall (g : G) (file Fm VA : Z) (fmt : list Z) (args : list gz_arg) (slots : list word) (out : list Z)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo : Z) ms,
  (forall g : G, gz_ok g -> in_int (g_again g)) ->
  (forall (g : G) inp outp nxt start skip ni no how eof past rst ao,
     gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> ni_pin g inp ni) ->
  (forall g : G, wr_c3 g -> g_mode g = GZ_WRITE -> exists off, s_src (g_strm g) = SrcIn off) ->
  (forall g : G, wr_c3 g -> g_mode g = GZ_WRITE -> g_size g = 0 \/ g_size g = g_want g) ->
  gvsnprintf gops fmt args = Some out -> vsn_shape fmt args -> zlen out <= SN_TEXT_MAX -> gz_room (Some g) SN_TEXT_MAX ->
  api_ok (Some g) -> g_mode g = GZ_WRITE -> not_writing g = false ->
  env c s m (owned dblocks iblocks (Some g)) sp tp lo ->
  fmt_in psegs m Fm VA fmt -> vargs psegs m (bv_unsigned sp) VA slots args -> wr_okf wr_ok s (Some g) ->
  lo <= bv_unsigned sp - stack_of FGzvprintf -> bv_unsigned sp mod 16 = 0 ->
  vp_at ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g 0x18110
        (fun r8 _ _ _ _ _ a1 a2 => r8 = Z_to_bv 64 file /\ a1 = Z_to_bv 64 Fm /\ a2 = Z_to_bv 64 VA) g s ms ->
  implM psegs (gzvprintf gops gfuel (Some g) fmt args) s
    (vp_Q g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file) ms.
Proof.
  intros g file Fm VA fmt args slots out ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo ms
         Hag Hpin Hsrcin Hszw Hgv Hsh Hlen Hroom Hapi Hmw Hnw Henv Hfmt Hva Hwok Hlo Hsp HJ.
  pose proof Hlaws as Hlaws0.
  destruct Hlaws0 as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                      & Lcsep & Lcw).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst. pose proof Hst as (Hlo0 & _ & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof (Hstk_nn FGz_error) as Hsn_e. pose proof (Hstk_nn FGz_init) as Hsn_i.
  pose proof (Hstk_nn FGz_zero) as Hsn_z. pose proof (Hstk_nn FGz_comp) as Hsn_c.
  assert (Hlo48 : lo <= bv_unsigned sp - 48) by lia.
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply sp_minus_c3; lia).
  pose proof (Hwok g eq_refl Hmw) as Hwok0.
  destruct HJ as (ra1 & u0 & u1 & u2 & r8 & r9 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & r18 & r19 & r20 & u3 & u4 & u5
                  & u6 & F1 & fc1 & m1 & -> & (Er8 & Eb1 & Eb2) & Hfc1 & Henv1 & Hfr1 & FR1 & Hf1 & Hwi1 & Hvr1 & Hab1).
  subst r8 b1 b2.
  pose proof (Lmi _ _ _ _ _ _ _ Henv1) as Hmi1.
  destruct (proj2 Hf1 g eq_refl) as [Hgok [Hnz Hhi]]. unfold GZ_STATE_SIZE in Hhi.
  pose proof Hgok as Hgok0. gz_ok_parts Hgok0.
  destruct (Hapi g eq_refl) as (Hsrc & Hwa & _).
  pose proof Hf1 as Hf1c. destruct Hf1c as [[Hfile1 Hrel1] _].
  destruct Hrel1 as (nxt1 & inp1 & outp1 & start1 & skip1 & ni1 & no1 & ti1 & to1 & how1 & eof1 & past1 & rst1 & ao1
                     & pad01 & pad11 & p11 & p21 & Hhead1 & Hzs1 & Hfields1 & Hmem1 & Hz1 & Hdisj1 & Hrng1).
  pose proof (keep_intro _ Hhead1) as Khead1. pose proof (keep_intro _ Hzs1) as Kzs1.
  pose proof (keep_intro _ Hfields1) as Kfields1. pose proof (keep_intro _ Hmem1) as Kmem1.
  pose proof (keep_intro _ Hz1) as Kz1. clear Hhead1 Hzs1 Hfields1 Hmem1 Hz1.
  pose proof (keep_intro _ Hfmt) as Kfmt. pose proof (keep_intro _ Hva) as Kva. clear Hfmt Hva.
  unfold implM. apply impl_from_evt.
  (* mv s2,a1; mv s1,a2; mv a0,s0; li a1,0; li a2,0; jal gz_error *)
  do 6 zstep. ileave.
  unfold gzvprintf. rewrite Hnw. cbv iota.
  rewrite gbind_mbind.
  eapply implM_bind with (Q1 := vp_E ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA g).
  { (* gz_error(state, Z_OK, NULL) by gz_error_stmt2, over [own_nomsg] *)
    unfold keep in Khead1, Kzs1, Kfields1, Kmem1, Kz1.
    pose proof Kmem1 as (_ & _ & _ & Hpth1 & _).
    assert (HA0 : 0 < addr (g_self g)) by lia.
    assert (HAhi : addr (g_self g) + GZ_STATE_SIZE < 2 ^ 63) by (unfold GZ_STATE_SIZE; lia).
    rewrite Hfile1 in Kzs1, Kz1.
    destruct (Hwa Hmw) as (_ & _ & _ & Hmsgok & _ & _).
    pose proof (ERR g Z_OK None 0 (own_nomsg dblocks iblocks g) nxt1 inp1 outp1 start1 skip1 how1 eof1 past1 rst1
                  pad01 pad11 ltac:(unfold in_int, Z_OK; lia) ltac:(unfold in_int; lia) HA0 HAhi Hplen
                  (path_in_nomsg dblocks iblocks g) (nomsg_apart addr dblocks iblocks g Hdisj1) Hmsgok
                  (msg_rng addr dblocks iblocks g Hrng1)) as EC.
    cbv zeta in EC. unfold call_contract in EC.
    pose proof (Lperm _ _ _ _ _ _ _ _ (owned_nomsg_perm dblocks iblocks g) Henv1) as Henv1'.
    eapply implM_mono.
    { change (Z_to_bv 64 96308) with (Z_to_bv 64 (gzio_pc FGz_error)).
      eapply EC; [exact Henv1'| | rewrite Esp; lia | | exact Hfc1].
      - cbv beta iota. split; [rewrite <- Hfile1; exact Khead1|]. split; [exact (conj (proj1 Hpth1) Hpath)|].
        split; [rewrite <- Hfile1; reflexivity|]. split; [rewrite gzw_wz; reflexivity| reflexivity].
      - rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
        rewrite Z.mod_add by lia. exact Hsp. }
    intros g' st2 ms2 Hpost. unfold gz_post in Hpost.
    destruct Hpost as (w0 & w1 & w2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & w3 & w4 & w5 & w6 & F2 & fc2 & m2 &
                       -> & Hfc2 & Henv2 & Hfr2 & Hk2 & Herr' & Hmo' & Hnone & GH2 & Hmsg2).
    destruct Herr' as (have' & err' & msg' & -> & Herr1 & Hhave1).
    pose proof (Hnone eq_refl) as En. change (msg' = None) in En. subst msg'.
    replace (ret_pc (Z_to_bv 64 98600)) with (Z_to_bv 64 98600) by (apply bv_eq; vm_compute; reflexivity).
    destruct (vp_call_step c s s st2 m m1 m2 sp ra s0 s1 s2 s3 s4 Hfr1 Hfr2 FR1 Hab1 Esp) as (Hfr3 & FR3 & Hab3).
    pose proof (rel_err0_w psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_keeps Hzri_keeps
                  _ m2 g have' err' nxt1 inp1 outp1 start1 skip1 ni1 no1 ti1 to1 how1 eof1 past1 rst1 ao1
                  pad01 pad11 p11 p21 Hmw Hsrc Kzs1 Kfields1 Kmem1 Kz1 Hdisj1 Hrng1 Hk2 GH2) as Hrel2.
    rewrite <- Hfile1 in Hrel2.
    assert (Hf2 : gzf' st2 m2 file (Some (set_msg None (set_err err' (set_have have' g))))).
    { split; [split; [exact Hfile1 | exact Hrel2] |]. intros g0 E. injection E as <-.
      split; [exact (gz_ok_err0 g Z_OK have' err' Hgok ltac:(unfold in_int, Z_OK; lia) Herr1 Hhave1)|].
      unfold GZ_STATE_SIZE. split; lia. }
    assert (Hwi2 : wr_c3 (set_msg None (set_err err' (set_have have' g))))
      by exact (wr_c3_of_api _ (api_ok_err0 g have' err' Hmw Hapi)).
    unfold vp_E. split; [| split; [reflexivity | repeat split]].
    unfold vp_at. do 24 eexists. split; [reflexivity|].
    split; [split; [reflexivity | split; reflexivity]|]. split; [exact Hfc2|]. split; [exact Henv2|].
    split; [exact Hfr3|]. split; [exact FR3|]. split; [exact Hf2|]. split; [exact Hwi2|].
    split; [| exact Hab3].
    split; [reflexivity|]. split; [reflexivity|]. split; [unfold gz_used; cbn; unfold SN_TEXT_MAX; lia | cbn; lia]. }
  intros gE1 st1 ms1 HE. destruct HE as (HE & EszE & HkE).
  pose proof (gz_room_ok g SN_TEXT_MAX Hgok Hroom) as Hrm.
  assert (HmE1 : g_mode gE1 = GZ_WRITE) by (destruct HkE as (E & _); rewrite E; exact Hmw).
  rewrite gbind_mbind.
  (* gz_init when size is 0: at 0x1803c with the handle, or at 0x1814c with gz_init's error *)
  eapply implM_bind with (Q1 := vp_J1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA g).
  { destruct HE as (ra2 & v0 & v1 & v2 & q8 & q9 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & q18 & q19 & q20 & v3 & v4
                    & v5 & v6 & F2 & fc2 & m2 & -> & (Eq8 & Eq9 & Eq18) & Hfc2 & Henv2 & Hfr2 & FR2 & Hf2 & Hwi2 & Hvr2
                    & Hab2).
    subst q8 q9 q18.
    pose proof (Lmi _ _ _ _ _ _ _ Henv2) as Hmi2.
    destruct (proj2 Hf2 gE1 eq_refl) as [HgokE _].
    pose proof HgokE as HgE. gz_ok_parts HgE.
    pose proof Hf2 as Hf2c. destruct Hf2c as [[Hfile2 Hrel2] _].
    destruct Hrel2 as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 & past2 & rst2
                       & ao2 & pad02 & pad12 & p12 & p22 & Hhead2 & Hzs2 & Hfields2 & Hmem2 & Hz2 & Hdisj2 & Hrng2).
    clear Hzs2 Hfields2 Hmem2 Hz2.
    unfold gz_head in Hhead2.
    unfold implM. apply impl_from_evt.
    (* lw a0,40(s0); bnez a0 *)
    zstep. rewrite sx32_wz by lia. zstep. brf Ks.
    - (* size <> 0 *)
      ileave. replace (g_size gE1 =? 0) with false.
      2:{ symmetry. apply Z.eqb_neq. intros E. apply Ks. rewrite E. reflexivity. }
      rewrite gret_mret. apply implM_ret. apply evt_done. unfold vp_J1. cbn [fst snd]. change (0 =? -1) with false.
      cbv iota.
      split; [| split; [intros E; apply Ks; rewrite E; reflexivity | exact HkE]].
      unfold vp_at. do 24 eexists. split; [reflexivity|].
      split; [repeat split|]. split; [exact Hfc2|]. split; [exact Henv2|]. split; [exact Hfr2|].
      split; [exact FR2|]. split; [exact Hf2|]. split; [exact Hwi2|]. split; [exact Hvr2|]. exact Hab2.
    - (* size = 0: gz_init *)
      rename Ks into Hs0.
      pose proof Hwi2 as (Hsrc2 & Hwa2 & _).
      destruct (Hwa2 HmE1) as (Hfs0 & _ & _ & Hmsg0 & _).
      destruct (proj1 Hfs0 Hs0) as (HainZ & HzZ).
      assert (Hout0 : g_direct gE1 <> 0 -> b_ptr (g_out gE1) = None) by (intros D; exact (proj1 (proj2 Hfs0 D))).
      (* mv a0,s0; jal gz_init *)
      zstep. zstep. ileave.
      replace (g_size gE1 =? 0) with true by (symmetry; apply Z.eqb_eq; exact Hs0).
      eapply implM_post_evt_c3.
      { pose proof (Hinit gE1 file Hs0 HmE1 HainZ HzZ Hout0 Hmsg0) as HI. unfold gz_contract, call_contract in HI.
        cbn [gzio_pc] in HI.
        eapply HI.
        - exact Henv2.
        - split; [exact Hf2 | reflexivity].
        - rewrite Esp. lia.
        - rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
          rewrite Z.mod_add by lia. exact Hsp.
        - exact Hfc2. }
      intros r st' ms' Hpost.
      destruct Hpost as (y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & F3 & fc3 & m3 & Ems &
                         Hfc3 & Henv3 & Hfr3 & Hkp3 & HR3).
      subst ms'.
      destruct HR3 as (((He0 & Hf3) & Hfs3 & Hmsg3 & Hout3) & Hr01 & Efd3 & Emd3 & Eain3 & Exp3 & Esk3 & Eskp3 & Esrc3
                       & _ & Hszw3).
      (* nothing is pending after gz_init: the write invariant; the position used kept *)
      assert (A0 : s_ain (g_strm (fst r)) = 0) by (rewrite Eain3; exact HainZ).
      assert (Hwi3 : wr_c3 (fst r)).
      { split; [intros Ha; exfalso; exact (Ha A0)|]. split; [| intros _ Ha; exfalso; exact (Ha A0)].
        intros _. split; [exact Hfs3|]. split; [intros _ Ha; exfalso; exact (Ha A0)|].
        split; [destruct (srcin_of_c3 gE1 Hwi2 HmE1) as (off & Eo); exists off; rewrite Esrc3; exact Eo|].
        split; [exact Hmsg3 | split; [exact Hout3| split; [intros Ha; exfalso; exact (Ha A0)| exact Hszw3]]]. }
      assert (Hvr3 : vp_rel g (fst r)).
      { destruct Hvr2 as (E1 & E2 & E3 & E4). split; [rewrite Emd3; exact E1|]. split; [rewrite Efd3; exact E2|].
        split; [unfold gz_used in *; rewrite Exp3, Esk3, Eskp3; lia | rewrite Exp3; exact E4]. }
      assert (Hkh3 : keeps_hd g (fst r)).
      { destruct HkE as (K1 & K2 & K3 & K4 & K5). split; [rewrite Emd3; exact K1|]. split; [rewrite Efd3; exact K2|].
        split; [rewrite Esk3; exact K3|]. split; [rewrite Eskp3; exact K4 | rewrite Exp3; exact K5]. }
      replace (ret_pc (Z_to_bv 64 98616)) with (Z_to_bv 64 98616) by (apply bv_eq; vm_compute; reflexivity).
      destruct (vp_call_step c s st1 st' m m2 m3 sp ra s0 s1 s2 s3 s4 Hfr2 Hfr3 FR2 Hab2 Esp) as (Hfr4 & FR4 & Hab4).
      destruct Hr01 as [[Er Hsz3]|Er]; rewrite Er in He0; subst e0.
      + (* gz_init gave the buffers: 0x1803c *)
        zstep. zstep. first [if_lit | brf Kr].
        apply evt_done. unfold vp_J1. rewrite Er. change (0 =? -1) with false. cbv iota.
        split; [| split; [exact Hsz3 | exact Hkh3]].
        unfold vp_at. do 24 eexists. split; [reflexivity|].
        split; [repeat split|]. split; [exact Hfc3|]. split; [exact Henv3|]. split; [exact Hfr4|].
        split; [exact FR4|]. split; [exact Hf3|]. split; [exact Hwi3|]. split; [exact Hvr3|]. exact Hab4.
      + (* gz_init failed: 0x1814c *)
        zstep. zstep. first [if_lit | brf Kr].
        apply evt_done. unfold vp_J1. rewrite Er. change (-1 =? -1) with true. cbv iota.
        unfold vp_at. do 24 eexists. split; [reflexivity|].
        split; [reflexivity|]. split; [exact Hfc3|]. split; [exact Henv3|]. split; [exact Hfr4|].
        split; [exact FR4|]. split; [exact Hf3|]. split; [exact Hwi3|]. split; [exact Hvr3|]. exact Hab4. }
  intros [g0 r0] st2 ms2 HJ1. unfold vp_J1 in HJ1. cbn [fst snd] in HJ1. cbv beta iota.
  destruct (r0 =? -1) eqn:E0.
  { (* gz_init's error *)
    rewrite gret_mret. apply implM_ret.
    exact (vp_err_exit ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g _ g0 st2 ms2 Henv Hlo48 Hlo0 Hmw
             HJ1). }
  destruct HJ1 as (HJ1 & Hsz0 & Hkh0). destruct Hkh0 as (Ekm & Ekf & Eks & Eksk & Ekp).
  assert (Hmw0 : g_mode g0 = GZ_WRITE) by (rewrite Ekm; exact Hmw).
  rewrite gbind_mbind.
  eapply implM_bind with (Q1 := vp_J2 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA g).
  { (* the pending skip: gz_zero *)
    destruct HJ1 as (ra2 & v0 & v1 & v2 & q8 & q9 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & q18 & q19 & q20 & v3 & v4
                     & v5 & v6 & F2 & fc2 & m2 & -> & (Eq8 & Eq9 & Eq18) & Hfc2 & Henv2 & Hfr2 & FR2 & Hf2 & Hwi2 & Hvr2
                     & Hab2).
    subst q8 q9 q18.
    pose proof (Lmi _ _ _ _ _ _ _ Henv2) as Hmi2.
    destruct (proj2 Hf2 g0 eq_refl) as [Hgok2 _].
    pose proof Hgok2 as Hgo2. gz_ok_parts Hgo2.
    pose proof Hf2 as Hf2c. destruct Hf2c as [[Hfile2 Hrel2] _].
    destruct Hrel2 as (nxt2 & inp2 & outp2 & start2 & skip2 & ni2 & no2 & ti2 & to2 & how2 & eof2 & past2 & rst2
                       & ao2 & pad02 & pad12 & p12 & p22 & Hhead2 & Hzs2 & Hfields2 & Hmem2 & Hz2 & Hdisj2 & Hrng2).
    pose proof Hfields2 as Hfs2. destruct Hfs2 as (_ & _ & _ & _ & _ & Hfskip & _). subst skip2.
    clear Hzs2 Hfields2 Hmem2 Hz2.
    unfold gz_head in Hhead2.
    unfold implM. apply impl_from_evt.
    (* ld a0,112(s0); beqz a0 *)
    zstep. zstep. brf Kk.
    - (* no skip: 0x18054 *)
      ileave. unfold gz_seek_pending.
      replace (negb (g_skip g0 =? 0)) with false by (rewrite Kk; reflexivity).
      rewrite gret_mret. apply implM_ret. apply evt_done.
      unfold vp_J2. cbn [fst snd]. change (0 =? -1) with false. cbv iota.
      split.
      + unfold vp_at. do 24 eexists. split; [reflexivity|].
        split; [repeat split|]. split; [exact Hfc2|]. split; [exact Henv2|]. split; [exact Hfr2|].
        split; [exact FR2|]. split; [exact Hf2|]. split; [exact Hwi2|]. split; [exact Hvr2|]. exact Hab2.
      + split; [exact Hsz0|]. split; [exact Hmw0|].
        split; [rewrite (gz_used_ok g0 Hgok2), (gz_used_ok g Hgok); lia|]. lia.
    - (* a skip pending: gz_zero(state) *)
      zstep. zstep. ileave.
      unfold gz_seek_pending.
      replace (negb (g_skip g0 =? 0)) with true by (symmetry; apply negb_true_iff; apply Z.eqb_neq; exact Kk).
      destruct (proj1 (proj2 Hwi2) Hmw0) as (Hfs1 & Hroom1 & _ & Hmsg1 & Hout1 & _).
      eapply implM_post_evt_c3.
      { pose proof (Hzero g0 file) as HZ. unfold gz_contract, call_contract in HZ. cbn [gzio_pc] in HZ.
        eapply HZ.
        - lia.
        - exact Hmw0.
        - clear HZ. unfold SN_TEXT_MAX in Hrm. rewrite Ekp, Eksk. lia.
        - exact Hfs1.
        - exact Hmsg1.
        - exact Hout1.
        - exact (proj1 Hwi2).
        - exact Hroom1.
        - exact Henv2.
        - split; [split; [exact Hf2 | reflexivity] |].
          rewrite Ekf. exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr2 Hwok0).
        - rewrite Esp. lia.
        - rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
          rewrite Z.mod_add by lia. exact Hsp.
        - exact Hfc2. }
      intros r st' ms' Hpost.
      destruct Hpost as (y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & F3 & fc3 & m3 & Ems &
                         Hfc3 & Henv3 & Hfr3 & Hkp3 & HR3).
      subst ms'.
      destruct HR3 as (((He0 & Hf3) & Hfs3 & Hmsg3 & Hout3) & Hwb3 & Hus3 & Hr01 & _ & Hxl3 & Hxp3 & Hsz3 & Hai3
                       & Hok3 & _).
      replace (ret_pc (Z_to_bv 64 98640)) with (Z_to_bv 64 98640) by (apply bv_eq; vm_compute; reflexivity).
      destruct (vp_call_step c s st2 st' m m2 m3 sp ra s0 s1 s2 s3 s4 Hfr2 Hfr3 FR2 Hab2 Esp) as (Hfr4 & FR4 & Hab4).
      (* with the buffers there, gz_zero succeeds and leaves nothing pending *)
      pose proof (Hok3 Hsz0) as Er. rewrite Er in He0. rewrite gzw_wz in He0. subst e0.
      assert (Hwi3 : wr_c3 (fst r)).
      { apply (wr_c3_back_c3 g0 (fst r) Hwb3 Hwi2 Hroom1 Hfs3 Hmsg3 Hout3).
        intros _ Ha. exfalso. exact (Ha (Hai3 Er)). }
      destruct (Hxp3 Er) as (Exr & Esr).
      assert (Hgok3 : gz_ok (fst r)) by exact (proj1 (proj2 Hf3 (fst r) eq_refl)).
      assert (Hur : gz_used (fst r) = x_pos (g_x g0) + g_skip g0) by (rewrite (gz_used_ok _ Hgok3), Exr, Esr; lia).
      assert (Hvr3 : vp_rel g (fst r)).
      { destruct Hwb3 as (Em3 & Efd3 & _). destruct Hvr2 as (E1 & E2 & _ & E4).
        split; [rewrite Em3; exact E1|]. split; [rewrite Efd3; exact E2|].
        split; [rewrite Hur, (gz_used_ok g Hgok); unfold SN_TEXT_MAX; lia|]. rewrite Exr. lia. }
      (* li a1,-1; beq a0,a1 *)
      zstep. zstep. first [if_lit | brf Kr].
      apply evt_done. unfold vp_J2. rewrite Er. change (0 =? -1) with false. cbv iota.
      split.
      * unfold vp_at. do 24 eexists. split; [reflexivity|].
        split; [repeat split|]. split; [exact Hfc3|]. split; [exact Henv3|]. split; [exact Hfr4|].
        split; [exact FR4|]. split; [exact Hf3|]. split; [exact Hwi3|]. split; [exact Hvr3|]. exact Hab4.
      * split; [rewrite (Hsz3 Hsz0); exact Hsz0|].
        split; [destruct Hwb3 as (Em3 & _); rewrite Em3; exact Hmw0|].
        split; [rewrite Hur, (gz_used_ok g Hgok); lia|].
        rewrite Exr. lia. }
  intros [g1 r1] st3 ms3 HJ2. unfold vp_J2 in HJ2. cbn [fst snd] in HJ2. cbv beta iota.
  destruct (r1 =? -1) eqn:E1.
  { (* gz_zero's error *)
    rewrite gret_mret. apply implM_ret.
    exact (vp_err_exit ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g _ g1 st3 ms3 Henv Hlo48 Hlo0 Hmw
             HJ2). }
  destruct HJ2 as (HJ2 & Hsz1 & Hmd1 & Hus1 & Hps1).
  rewrite gbind_mbind.
  (* the first vacate, inlined (0x18054 .. 0x180c4) *)
  eapply implM_bind with (Q1 := vp_JV ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA g g1).
  { destruct HJ2 as (ra3 & v0 & v1 & v2 & q8 & q9 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & q18 & q19 & q20 & v3 & v4
                     & v5 & v6 & F3 & fc3 & m3 & -> & (Eq8 & Eq9 & Eq18) & Hfc3 & Henv3 & Hfr3 & FR3 & Hf3 & Hwi3 & Hvr3
                     & Hab3).
    subst q8 q9 q18.
    pose proof (Lmi _ _ _ _ _ _ _ Henv3) as Hmi3.
    destruct (proj2 Hf3 g1 eq_refl) as [Hgok3 _].
    pose proof (gz_ok_inlen_w g1 Hgok3 Hsz1 Hmd1) as Hlen3.
    pose proof Hgok3 as Hgo3. gz_ok_parts Hgo3.
    pose proof Hf3 as Hf3c. destruct Hf3c as [[Hfile3 Hrel3] _].
    destruct Hrel3 as (nxt3 & inp3 & outp3 & start3 & skip3 & ni3 & no3 & ti3 & to3 & how3 & eof3 & past3 & rst3 & ao3
                       & pad03 & pad13 & p13 & p23 & Hhead3 & Hzs3 & Hfields3 & Hmem3 & Hz3 & Hdisj3 & Hrng3).
    pose proof (Hpin _ _ _ _ _ _ _ _ _ _ _ _ _ Hfields3 Hmd1 Hsz1) as Hni.
    destruct (Hsrcin g1 Hwi3 Hmd1) as (off & Eoff). rewrite Eoff in Hni.
    pose proof Hfields3 as (Hfi3 & _). destruct (Hfi3 Hsz1) as (pin & Epin & Einp).
    assert (Hrin : 0 < addr pin /\ addr pin + zlen (b_data (g_in g1)) < 2 ^ 63).
    { rewrite Forall_forall in Hrng3.
      assert (Hin : In (addr pin, addr pin + zlen (b_data (g_in g1))) (gz_fp addr dblocks iblocks g1)).
      { unfold gz_fp, gz_allocs, gz_owned, fp_of. right. apply in_map_iff. exists (pin, zlen (b_data (g_in g1))).
        split; [reflexivity|]. apply in_or_app. left. rewrite (proj2 (Z.eqb_neq _ _) Hsz1). apply in_or_app. left.
        unfold buf_allocs. rewrite Epin. left. reflexivity. }
      pose proof (Hrng3 _ Hin) as R. cbn [fst snd] in R. exact R. }
    assert (Eio : in_off g1 = off) by (unfold in_off; rewrite Eoff; reflexivity).
    assert (Eia : in_addr g1 = addr pin) by (unfold in_addr; rewrite Epin; reflexivity).
    destruct (proj1 (proj2 Hwi3) Hmd1) as (Hfs3 & Hroom3 & _ & Hmsg3 & Hout3 & Hflat3 & Hszw3).
    assert (Ha31 : s_ain (g_strm g1) < 2 ^ 31).
    { destruct (Z.eq_dec (s_ain (g_strm g1)) 0) as [Ea|Ea]; [lia|].
      specialize (Hroom3 Hsz1 Ea). rewrite Eio in Hroom3. lia. }
    pose proof (keep_intro _ Hfields3) as Kfields3. pose proof (keep_intro _ Hmem3) as Kmem3.
    pose proof (keep_intro _ Hz3) as Kz3. clear Hfields3 Hmem3 Hz3.
    unfold gz_head in Hhead3. unfold zs_head, GZ_OFF_STRM in Hzs3.
    subst inp3.
    unfold implM. apply impl_from_evt.
    (* ld s3,136(s0); li s4,1; beqz s3 *)
    zstep. zstep. zstep. brf K0.
    - (* next_in NULL *)
      destruct Hni as [(Eni & Hoff) | (Eni & Eo & Ea)].
      { exfalso. subst ni3. kclean K0. lia. }
      subst ni3 off.
      ileave. unfold gz_vacate.
      replace (in_off g1 + s_ain (g_strm g1) <=? g_size g1) with true
        by (symmetry; apply Z.leb_le; rewrite Eio, Ea; lia).
      rewrite gret_mret. apply implM_ret.
      eapply evt_mono.
      { apply (vp_tB4 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA g g1 st3 _
                 (Z_to_bv 64 0) Hag).
        unfold vp_at. do 24 eexists. split; [reflexivity|].
        split; [repeat split|]. split; [exact Hfc3|]. split; [exact Henv3|]. split; [exact Hfr3|].
        split; [exact FR3|]. split; [exact Hf3|]. split; [exact Hwi3|]. split; [exact Hvr3| exact Hab3]. }
      intros ms' HV. unfold vp_JV. cbn [fst snd].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. split; [left; reflexivity|].
      exists (Z_to_bv 64 0). split; [intros C; exfalso; exact (C Ea) | exact HV].
    - destruct Hni as [(Eni & Hoff) | (Eni & Eo & Ea)].
      2:{ exfalso. subst ni3. apply K0. reflexivity. }
      subst ni3.
      (* lwu a0,144(s0); lwu a1,40(s0); ld a2,48(s0); add; add; bgeu a1,a0 *)
      zstep. rewrite zx32_wz_c3 by lia. zstep. rewrite zx32_wz_c3 by lia. zstep. zstep. zstep. zstep. brf K1;
        rewrite ?unsigned_lit_wrap in K1;
        change 18446744073709551615 with (Z.ones 64) in K1; rewrite ?Z.land_ones in K1 by lia;
        repeat (rewrite Z.mod_small in K1 by lia).
      + (* the input ends inside the first half: nothing to do *)
        ileave. unfold gz_vacate.
        replace (in_off g1 + s_ain (g_strm g1) <=? g_size g1) with true
          by (symmetry; apply Z.leb_le; rewrite Eio; lia).
        rewrite gret_mret. apply implM_ret.
        eapply evt_mono.
        { apply (vp_tB4 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA g g1 st3 _
                   (Z_to_bv 64 (addr pin + off)) Hag).
          unfold vp_at. do 24 eexists. split; [reflexivity|].
          split; [repeat split|]. split; [exact Hfc3|]. split; [exact Henv3|]. split; [exact Hfr3|].
          split; [exact FR3|]. split; [exact Hf3|]. split; [exact Hwi3|]. split; [exact Hvr3| exact Hab3]. }
        intros ms' HV. unfold vp_JV. cbn [fst snd].
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [reflexivity|]. split; [left; reflexivity|].
        exists (Z_to_bv 64 (addr pin + off)). split; [intros _; rewrite Eia, Eio; reflexivity | exact HV].
      + (* the input reaches into the second half: gz_comp(state, Z_NO_FLUSH) *)
        (* mv a0,s0; li a1,0; jal gz_comp *)
        zstep. zstep. zstep. ileave. unfold gz_vacate.
        replace (in_off g1 + s_ain (g_strm g1) <=? g_size g1) with false
          by (symmetry; apply Z.leb_gt; rewrite Eio; lia).
        rewrite gbind_mbind.
        eapply implM_bind.
        { pose proof (Hcomp g1 file Z_NO_FLUSH) as HC. unfold gz_contract, call_contract in HC. cbn [gzio_pc] in HC.
          eapply HC.
          - unfold Z_NO_FLUSH, Z_BLOCK. lia.
          - exact Hmd1.
          - exact Hfs3.
          - exact Hmsg3.
          - exact Hout3.
          - exact Ha31.
          - exact Henv3.
          - split; [split; [exact Hf3 | reflexivity] |].
            split; [first [reflexivity | rewrite gzw_wz; reflexivity | apply bv_eq; vm_compute; reflexivity]|].
            split; [destruct Hvr3 as (_ & Efd & _); rewrite Efd; exact (Hwr_frame _ _ _ _ _ _ _ _ Hfr3 Hwok0)|].
            intros bs off' ua Eu _. rewrite Eoff in Eu. discriminate.
          - rewrite Esp. lia.
          - rewrite Esp. replace (bv_unsigned sp + -48) with (bv_unsigned sp + (-3) * 16) by lia.
            rewrite Z.mod_add by lia. exact Hsp.
          - exact Hfc3. }
        intros [g4 r4] st5 ms5 Hpost.
        destruct Hpost as (y0 & y1 & y2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & y3 & y4 & y5 & y6 & F4 & fc4 & m4 & Ems &
                           Hfc4 & Henv4 & Hfr4 & Hkp4 & HR4).
        subst ms5. destruct HR4 as (((He0 & Hf4) & Hfr4' & Hmsg4 & Hout4) & Hwb4 & Hused4 & Hr014 & Hsz4 & Hxp4 & Hai4
                                    & Hdir4 & Hr04 & Hs04).
        cbn [fst snd] in *.
        replace (ret_pc (Z_to_bv 64 98696)) with (Z_to_bv 64 98696) by (apply bv_eq; vm_compute; reflexivity).
        destruct (vp_call_step c s st3 st5 m m3 m4 sp ra s0 s1 s2 s3 s4 Hfr3 Hfr4 FR3 Hab3 Esp) as (Hfr5 & FR5 & Hab5).
        cbv beta iota. rewrite Hs04. change (0 =? 0) with true. cbv iota. rewrite gret_mret. apply implM_ret.
        pose proof (Lmi _ _ _ _ _ _ _ Henv4) as Hmi4.
        pose proof Hf4 as Hf4c. destruct Hf4c as [[Hfile4 Hrel4] Hok4]. destruct (Hok4 g4 eq_refl) as [Hgok4 [Hnz4 Hhi4]].
        pose proof Hgok4 as Hgo4. gz_ok_parts Hgo4.
        destruct Hrel4 as (nxt4 & inp4 & outp4 & start4 & skip4 & ni4 & no4 & ti4 & to4 & how4 & eof4 & past4 & rst4
                           & ao4 & pad04 & pad14 & p14 & p24 & Hhead4 & Hzs4 & Hfields4 & Hmem4 & Hz4 & Hdisj4 & Hrng4).
        pose proof (keep_intro _ Hfields4) as Kfields4. pose proof (keep_intro _ Hmem4) as Kmem4.
        pose proof (keep_intro _ Hz4) as Kz4. pose proof (keep_intro _ FR5) as KFR5.
        pose proof (keep_intro _ Hab5) as KHab5. pose proof (keep_intro _ Hfr5) as KHfr5.
        pose proof (keep_intro _ Henv4) as KHenv4.
        clear Hfields4 Hmem4 Hz4 FR5 Hab5 Hfr5.
        unfold gz_head in Hhead4. unfold zs_head, GZ_OFF_STRM in Hzs4.
        (* lwu a2,144(s0); ld s3,48(s0); beqz a2: nothing left, 0x18170 *)
        zstep. rewrite Hs04, (zx32_wz_c3 0) by lia. zstep. zstep. first [if_lit | brf Kz].
        (* sd s3,136(s0): next_in = in *)
        lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
          pose proof (munch_refl [(file + 136, file + 184)] mm) as MUz; pose proof (wmono_refl psegs mm) as WMz end.
        zstep.
        set (g2 := set_src (SrcIn 0) g4).
        unfold keep in Kfields4, Kmem4, Kz4, KFR5, KHab5, KHfr5, KHenv4.
        lazymatch type of MUz with munch _ _ ?mm =>
          assert (Hrel5 : gz_rel psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks mm (addr (g_self g4)) g2);
          [ eapply (gz_rel_hz psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_frame Hzri_frame
                      m4 mm g4 g2 nxt4 inp4 outp4 start4 skip4 ni4 inp4 no4 ti4 to4 how4 eof4 past4 rst4 ao4 pad04 pad14
                      p14 p24 nxt4 start4 skip4 no4 how4 eof4 past4 rst4 ao4);
              [ exact Kfields4 | exact Kmem4 | rewrite <- Hfile4; exact Kz4 | exact Hdisj4 | exact Hrng4
              | unfold hz_iv, GZ_OFF_STRM, ZSTREAM_PUB; rewrite <- Hfile4; eapply munch_weaken; [| exact MUz];
                intros x Hx; cbn in Hx |- *; split; [lia | exact I]
              | exact WMz
              | rewrite <- Hfile4; unfold gz_head; exact Hhead4
              | rewrite <- Hfile4; unfold zs_head, GZ_OFF_STRM; exact Hzs4
              | destruct Kfields4 as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9);
                refine (conj Q1 (conj Q2 (conj Q3 (conj Q4 (conj Q5 (conj Q6 (conj _ (conj Q8 _)))))))); cbn;
                [ intros C; exfalso; apply C; exact Hs04
                |
                  intros Hm; exact (pin_in0_c3 g2 inp4 eq_refl Hs04 Hm) ]
              | exact Hs04
              | .. ]; reflexivity
          | ];
          assert (Hf5 : gzf' st5 mm file (Some g2));
          [ split; [split; [exact Hfile4 | rewrite Hfile4; exact Hrel5] |];
            intros g' E; inversion E; subst g'; split; [exact Hgok4 | split; [exact Hnz4 | exact Hhi4]]
          | ];
          destruct (vp_own_step c s st5 m m4 mm (owned dblocks iblocks (Some g4)) sp tp lo [(file + 136, file + 184)]
                      ra s0 s1 s2 s3 s4 KHenv4 KHfr5 KFR5 KHab5 Esp MUz) as (Henv6 & Hfr6 & FR6 & Hab6);
            [ intros x Hx; cbn [owned gz_allocs fp_of map fst snd outside] in Hx; destruct Hx as [Hx _];
              rewrite <- Hfile4 in Hx; unfold GZ_STATE_SIZE in Hx; cbn; split; [lia | exact I]
            | exact WMz | assumption | ]
        end.
        assert (A0 : s_ain (g_strm g2) = 0) by exact Hs04.
        assert (Hwi5 : wr_c3 g2).
        { split; [intros Ha; exfalso; exact (Ha A0)|]. split; [| intros _ Ha; exfalso; exact (Ha A0)].
          intros _. split; [exact Hfr4'|]. split; [intros _ Ha; exfalso; exact (Ha A0)|].
          split; [exists 0; reflexivity|].
          split; [exact Hmsg4 | split; [exact Hout4| split; [intros Ha; exfalso; exact (Ha A0)|]]].
          pose proof Hwb4 as (_ & _ & _ & _ & Hsw4). exact (Hsw4 Hszw3). }
        assert (Hvr5 : vp_rel g g2).
        { destruct Hwb4 as (Em4 & Efd4 & _). destruct Hvr3 as (V1 & V2 & V3 & V4).
          split; [change (g_mode g4 = g_mode g); rewrite Em4; exact V1|].
          split; [change (g_fd g4 = g_fd g); rewrite Efd4; exact V2|].
          split; [change (gz_used g4 <= gz_used g + SN_TEXT_MAX); rewrite Hused4; exact V3|].
          change (x_pos (g_x g) <= x_pos (g_x g4)). rewrite Hxp4. exact V4. }
        eapply evt_mono.
        { apply (vp_t174 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file Fm VA g g2 st5 _
                   (Z_to_bv 64 inp4) Hag).
          unfold vp_at. do 24 eexists. split; [reflexivity|].
          split; [repeat split|]. split; [exact Hfc4|]. split; [exact Henv6|]. split; [exact Hfr6|].
          split; [exact FR6|]. split; [exact Hf5|]. split; [exact Hwi5|]. split; [exact Hvr5| exact Hab6]. }
        intros ms' HV. unfold vp_JV. cbn [fst snd].
        split; [reflexivity|].
        split; [change (g_size g4 = g_size g1); exact (Hsz4 Hsz1)|].
        split; [change (g_mode g4 = g_mode g1); destruct Hwb4 as (Em4 & _); exact Em4|].
        split; [exact Hused4|]. split; [exact Hxp4|].
        split; [right; split; [exact Hs04 | reflexivity]|].
        exists (Z_to_bv 64 inp4). split; [intros C; exfalso; exact (C Hs04) | exact HV]. }
  intros [gv vr] st4 ms4 HV.
  destruct HV as (Evr & Eszv & Emdv & Eusv & Expv & Hgv1 & R19 & HR19 & HV). cbn [fst snd] in *. subst vr.
  cbv beta iota.
  rewrite andb_false_r. cbn [andb].
  unfold vp_V1 in HV.
  assert (Hgokv : gz_ok gv) by (destruct (negb (g_err gv =? Z_OK) && (g_again gv =? 0)); eapply vp_at_gzok; exact HV).
  destruct (negb (g_err gv =? Z_OK) && (g_again gv =? 0)) eqn:Eea.
  { (* a set error with no retry: return it *)
    rewrite gret_mret. apply implM_ret.
    pose proof Hgokv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HErrv & _).
    unfold in_int in HErrv.
    eapply vp_epi; [exact Henv | exact Hlo48 | exact Hlo0 | exact Hmw | lia | exact HV]. }
  (* 0x180c8: lwu a0,144(s0); bnez a0 *)
  assert (Hszv : g_size gv <> 0) by (rewrite Eszv; exact Hsz1).
  assert (Hmdv : g_mode gv = GZ_WRITE) by (rewrite Emdv; exact Hmd1).
  assert (Hszb : g_size gv <= 32256).
  { pose proof HV as HV0. destruct HV0 as (ra4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                           & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hwi4 & _).
    destruct (Hszw gv Hwi4 Hmdv) as [E|E]; [exfalso; exact (Hszv E)|].
    pose proof Hgokv as (_ & _ & _ & _ & _ & _ & HW & _). lia. }
  destruct HV as (ra4 & w0 & w1 & w2 & q8 & q9 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & q18 & q19 & q20 & w3 & w4 & w5
                  & w6 & F4 & fc4 & m4 & -> & (Eq8 & Eq9 & Eq18 & Eq19) & Hfc4 & Henv4 & Hfr4 & FR4 & Hf4 & Hwi4 & Hvr4
                  & Hab4).
  subst q8 q9 q18 q19.
  pose proof (Lmi _ _ _ _ _ _ _ Henv4) as Hmi4.
  pose proof Hf4 as Hf4c. destruct Hf4c as [[Hfile4 Hrel4] Hok4]. destruct (Hok4 gv eq_refl) as [Hgok4 [Hnz4 Hhi4]].
  pose proof Hgok4 as Hgo4. gz_ok_parts Hgo4.
  destruct Hrel4 as (nxt4 & inp4 & outp4 & start4 & skip4 & ni4 & no4 & ti4 & to4 & how4 & eof4 & past4 & rst4 & ao4
                     & pad04 & pad14 & p14 & p24 & Hhead4 & Hzs4 & Hfields4 & Hmem4 & Hz4 & Hdisj4 & Hrng4).
  pose proof Hfields4 as Hfd4. destruct Hfd4 as (Hfin4 & _ & _ & _ & _ & _ & Hfni4 & _).
  destruct (Hfin4 Hszv) as (pin4 & Epin4 & Einp4).
  pose proof Hwi4 as (Hsrc4 & Hwa4 & Hflat4).
  assert (Eia4 : in_addr gv = inp4) by (unfold in_addr; rewrite Epin4; symmetry; exact Einp4).
  pose proof (keep_intro _ Hfields4) as Kfields4. pose proof (keep_intro _ Hmem4) as Kmem4.
  pose proof (keep_intro _ Hz4) as Kz4. pose proof (keep_intro _ FR4) as KFR4. pose proof (keep_intro _ Hab4) as KHab4.
  pose proof (keep_intro _ Hzs4) as KZs4.
  clear Hfields4 Hmem4 Hz4 FR4 Hab4.
  unfold gz_head in Hhead4. unfold zs_head, GZ_OFF_STRM in Hzs4.
  assert (Husv : gz_used gv <= gz_used g) by (rewrite Eusv; exact Hus1).
  assert (Hpsv : x_pos (g_x gv) + SN_TEXT_MAX <= POS_MAX) by (rewrite Expv; exact Hps1).
  unfold implM. apply impl_from_evt.
  zstep. rewrite zx32_wz_c3 by lia. zstep. brf Ka.
  - (* input pending: next = next_in + avail_in, from [in]'s start (flat) *)
    assert (Ka' : s_ain (g_strm gv) <> 0) by (intros E; apply Ka; rewrite E; reflexivity).
    destruct (Hsrc4 Ka') as [off Eoff].
    assert (Eo0 : in_off gv = 0) by exact (Hflat4 Hmdv Ka').
    assert (Ezo : off = 0) by (unfold in_off in Eo0; rewrite Eoff in Eo0; exact Eo0). subst off.
    specialize (Hfni4 Ka'). rewrite Eoff in Hfni4.
    ileave.
    replace (s_ain (g_strm gv) =? 0) with false by (symmetry; apply Z.eqb_neq; exact Ka').
    cbv iota.
    lazymatch goal with |- implM _ _ _ _ ?ms =>
      change (implM psegs (vp_body14 fmt args gv) st4
                (vp_Q g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file) ms) end.
    unfold keep in Kva, Kfmt, KFR4, KHab4, KZs4.
    apply (vp_j3 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g Fm VA slots fmt args out _ gv st4 _
             Hag Henv Hlo Hlo0 Hsp Kfmt Kva Hgv Hsh Hlen).
    + unfold vp_at. do 24 eexists. split; [reflexivity|].
      split; [repeat split; rewrite (HR19 Ka'); reflexivity|].
      split; [exact Hfc4|]. split; [exact Henv4|]. split; [exact Hfr4|]. split; [exact KFR4|]. split; [exact Hf4|].
      split; [exact Hwi4|]. split; [exact Hvr4|]. exact KHab4.
    + exact Hszv.
    + exact Hmdv.
    + exact Husv.
    + exact Hpsv.
    + exact Eoff.
    + exact Hszb.
    + unfold ni_at. cbn [ms_mem MS]. pose proof (rw_cells_hd_c3 _ _ _ _ KZs4) as Hz1'.
      replace (in_addr gv + in_off gv) with ni4; [exact Hz1'|].
      rewrite Eia4, Eo0, Hfni4. lia.
    + exact Hwok0.
  - (* nothing pending: ld s3,48(s0); sd s3,136(s0): next_in = in *)
    assert (Ka' : s_ain (g_strm gv) = 0) by (first [exact Ka | kclean Ka; lia]).
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      pose proof (munch_refl [(file + 136, file + 184)] mm) as MUz; pose proof (wmono_refl psegs mm) as WMz end.
    zstep. zstep.
    set (g2 := set_src (SrcIn 0) gv).
    unfold keep in Kfields4, Kmem4, Kz4, KFR4, KHab4, KZs4.
    lazymatch type of MUz with munch _ _ ?mm =>
      assert (Hrel5 : gz_rel psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks mm (addr (g_self gv)) g2);
      [ eapply (gz_rel_hz psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd_frame Hzri_frame
                  m4 mm gv g2 nxt4 inp4 outp4 start4 skip4 ni4 inp4 no4 ti4 to4 how4 eof4 past4 rst4 ao4 pad04 pad14
                  p14 p24 nxt4 start4 skip4 no4 how4 eof4 past4 rst4 ao4);
          [ exact Kfields4 | exact Kmem4 | rewrite <- Hfile4; exact Kz4 | exact Hdisj4 | exact Hrng4
          | unfold hz_iv, GZ_OFF_STRM, ZSTREAM_PUB; rewrite <- Hfile4; eapply munch_weaken; [| exact MUz];
            intros x Hx; cbn in Hx |- *; split; [lia | exact I]
          | exact WMz
          | rewrite <- Hfile4; unfold gz_head; exact Hhead4
          | rewrite <- Hfile4; unfold zs_head, GZ_OFF_STRM; exact Hzs4
          | destruct Kfields4 as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9);
            refine (conj Q1 (conj Q2 (conj Q3 (conj Q4 (conj Q5 (conj Q6 (conj _ (conj Q8 _)))))))); cbn;
            [ intros C; exfalso; apply C; exact Ka'
            |
              intros Hm; exact (pin_in0_c3 g2 inp4 eq_refl Ka' Hm) ]
          | exact Ka'
          | .. ]; reflexivity
      | ];
      assert (Hf5 : gzf' st4 mm file (Some g2));
      [ split; [split; [exact Hfile4 | rewrite Hfile4; exact Hrel5] |];
        intros g' E; inversion E; subst g'; split; [exact Hgok4 | split; [exact Hnz4 | exact Hhi4]]
      | ];
      destruct (vp_own_step c s st4 m m4 mm (owned dblocks iblocks (Some gv)) sp tp lo [(file + 136, file + 184)]
                  ra s0 s1 s2 s3 s4 Henv4 Hfr4 KFR4 KHab4 Esp MUz) as (Henv5 & Hfr5 & FR5 & Hab5);
        [ intros x Hx; cbn [owned gz_allocs fp_of map fst snd outside] in Hx; destruct Hx as [Hx _];
          rewrite <- Hfile4 in Hx; unfold GZ_STATE_SIZE in Hx; cbn; split; [lia | exact I]
        | exact WMz | assumption | ]
    end.
    ileave.
    replace (s_ain (g_strm gv) =? 0) with true by (rewrite Ka'; reflexivity).
    cbv iota.
    lazymatch goal with |- implM _ _ _ _ ?ms =>
      change (implM psegs (vp_body14 fmt args g2) st4
                (vp_Q g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file) ms) end.
    unfold keep in Kva, Kfmt.
    apply (vp_j3 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file g Fm VA slots fmt args out _ g2 st4 _
             Hag Henv Hlo Hlo0 Hsp Kfmt Kva Hgv Hsh Hlen).
    + unfold vp_at. do 24 eexists. split; [reflexivity|].
      split; [repeat split; unfold in_addr, in_off; cbn; rewrite Epin4, Einp4; f_equal; lia|].
      split; [exact Hfc4|]. split; [exact Henv5|]. split; [exact Hfr5|]. split; [exact FR5|]. split; [exact Hf5|].
      split; [| split; [exact Hvr4 | exact Hab5]].
      apply (wr_c3_in0_c3 gv g2 Hwi4 Hszv); try reflexivity.
      change (s_ain (g_strm g2)) with (s_ain (g_strm gv)). change (g_size g2) with (g_size gv). rewrite Ka'. lia.
    + exact Hszv.
    + exact Hmdv.
    + exact Husv.
    + exact Hpsv.
    + reflexivity.
    + exact Hszb.
    + unfold ni_at. cbn [ms_mem MS].
      lazymatch goal with Hz' : rw_cells _ ?mm (file + 136) (C8 (Z_to_bv 64 inp4) :: _) |- rw_cells _ ?mm _ _ =>
        pose proof (rw_cells_hd_c3 _ _ _ _ Hz') as Hz1' end.
      replace (in_addr g2 + in_off g2) with inp4; [exact Hz1'|].
      unfold in_addr, in_off. cbn. rewrite Epin4. cbn. lia.
    + exact Hwok0.
Qed.

(** gzvprintf's statement at zlib 1.4, given that a handle's [again] word is a C int (gz_ok's 26th conjunct) and the next_in pin of write handles (gz_fields' last conjunct); each premise
    closes by its conjunct. *)
Theorem gzvprintf_ok_if :
  (forall g : G, gz_ok g -> in_int (g_again g)) ->
  (forall (g : G) inp outp nxt start skip ni no how eof past rst ao,
     gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> ni_pin g inp ni) ->
  (forall g : G, wr_c3 g -> g_mode g = GZ_WRITE -> exists off, s_src (g_strm g) = SrcIn off) ->
  (forall g : G, wr_c3 g -> g_mode g = GZ_WRITE -> g_size g = 0 \/ g_size g = g_want g) ->
  gzvprintf_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok.
Proof.
  ltac2:(KReplay.run1z (kr_t_PGzVprintf ()) [] "#W[np%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp%Sp%Tp%Up%Vp%Wp%Xp%Yp%Zp%[p%\p%]p%^p%_p%`p%ap%bp%cp'2p'3p'4p'5g00_Zp,3ptrp,2DSp,2ISO3S10g00a7S11!sC3f0O4g00kHS12g01S3S13!sJ41O4S14O1pB1000i201gpB1120Q!t#$00S15Q!s%Cg01^ES16!t+3p,4addrf<f;f:f9f8f7f6f5f4f3f2f1f0OAg01_d!td4=f<f7O6!tc'12ao!td$1i223rst!s3$2i234pa!s4&3i243eof!s3$4i253how!s3$5i262n!sg%6i272ni!s2$7i284skip!s4$8i295star!su%9i2:3nx!s3%:i2;4out!sP%;i2<3in!s3%<!vL-1aOS17!wM7S18g00Q:S19!vM$0ljS1:!wS7g01c7S1;O3S1<g00TjS1=!w/'9g01dVg01f5!s\,g01C=S1>!st43O4S1?O3g01gQS1@f0O1O3i2=3offpB012=O2!w%%!s++!uA%Q18Q1<g01i0S1AQ!u''flS1B!t542O4S1Cg001ES1DO3!sU%Q!s9$obS1E!sX7O3!tI7g01YIS1FQ10O1S1G!yw-0AIS1HQ15O1Q1Hg01iJ!s0&0UDS1Ig00MBS1Jg003:S1KQ!s%1g003_S1LO1O1S1MO1S1NO1S1OO1S1PO1S1QO1S1RO1S1S!t#$!t9&9Q1F!s4'O1g01jhS1Tg01lHS1Up,2StO1!{^6gopsf3f2O7g01maS1V!sl'f0O2!w[$nCf4f3O2g000iS1Wg01IKS1XQ15f2O2g01ooS1YO2g021]S1!~\4f:Q1YO5g023@S1[!sE4;O4Q1S!s%}g024bQ!w:$4DS1\!w1$!w%&]O1S1^Q1SO2S1_Q1IQ1JQ!w0%`O1S1a!si$F!s?'N!s\%bO1S1c!y%%S1dp,2Cl!w&$Q15p,3envf2f1f3g025NS1e!w?57dblocksp,7i!s0%faO6fSfQf0O7g000NS1fg026oS1gg028RS1h!t2$!#4l9p,3zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&!tP6bfaf2f4fLOCQ!tK$9nS1iQ1hf4f`f_f^O5Q1f!z'$SfKg00UgS1jQ1Rf`O2O3S1k!sE,JQ!s@%_O2O3!st%;WS1l!st$g02=?S1mQ1RfTO2f_f\f]O6g02=iS1n!uX5!um$5wr_okf2fbO7O2!s$'!tA$gQ!v;~!v;%cfbf3f5fM!v;$Q!v6%5faf`f_!v6/L!uo&aO2S1o!ur$Q!v7&!us$5Q!un%UO2f`f]f^O6Q!uiC3fc!ui,Q1Wf3g007=S1p!ss&VO2p,8stack_ofg02?KS1qO1!sV%!#5n%\=S1r!sW&W!~-$2\S1sQ!#3d$tO2Q1DO3g02@nS1uf9O1g02BFS1v!{B&hg01WKS1wQ1GQ15O2S1xg02CcS1yQ!#3lBp,5gfuelfgfcfbO9f7g02EDS1z!x&4Cl!|S%p,5frameQ1xfZfYfXfWfSfRfIfHfGfFfEfDfCfBfAf@f8f7f9f6g00@iS1{Q1w!#79$O2S1|O1S1}Q1}Q1xQ!}DIg02FgS1~!u`%f0O3O6i2>1rpB012>S20Q1x!v5&d!#3j$GDS21!zF~!zF&kQ1Yfj!#@$'Ei2?3a0'!tf$?i2@2m!s2%@i2A2s!s2%A!u+%OOg02HgS22g02JAS23!vu+VfUfT!v{$QfPfOfNfMfLfKfJ!w38?f>f=f<OOf;!{T%g02K[S24Q!z3%S25f:g00IHS26Q1SO1S27f9g02M>S28Q1hO1O7O7!#<I1000f0!~'~!~',efdf5f7fO!~'/8fd!zY$!~'-O!~'&dO2O3S29!s@,N!s@&c!#56%!~<&8!|n&XO2fcf`fa!~<F6ff!~</!t]'9!tt$c!t]/P!tC&eO2S2:!tF%!tc&!tL$9!tL&YO2fdfafb!tLF7fg!tL'Q1Wf7Q!#3['Z!#3[/Q!#3V0Q!#3Q'[O2Q!#3D'Q1uf=O1Q!#3:+!}&$!~}NkfgffO9f;Q!~xJ^f]f\f[!{'$!zs7<f;f=f:!~]$}Q!}o3Q!}j~!}j+oQ1Yfn!}j,!}c%!}]%!}W1Q22Q23!uJ+!}UXOOf?Q25f>Q27f=Q!|~D!z+$;fgfffe!z+/S!z+&hO2S2;O3S2<!sC,R!sC&g!{f1<!y'&\O2fgfdfe!z@F:fj!z@,!t-'T!t-&iO2S2=!{Q&<!t7,=!t7&]O2fhfeff!t7F;fk!t7%Q1Wf;!{O,^!{OI_!{O3A!{O`ofkfjO9f?!{OKb!#?S$!y,$!xu7@f?fAf>!{O~!{ODsQ1Yfr!{ON!uJ'!{WXOOfCQ25fBQ27fA!{OE!yo$V!yo&k!#7y$>!yo$>!yo,@!x\&`O2fkfhfi!yoF>fn!yo'!z~'W!t5&lO2S2?!|1/A!t/&aO2flfifj!t/F?foO7!zv%?!zv,b!zvIc!zv3E!zv`sfofnO9fC!zvKf!#:g$!xT$!xD7DfCfEfB!zv~!zvDwQ1Yfv!zvN!uJ'!z~XOOfGQ25fFQ27fE!zvJY!yg&n!#6o0D!xS&dO2foflfm!ydFBfr!yd%!sk'E!sk&eO2fpfmfn!skFCfsO7Q1WfC!zO,f!zOIgO2S2@!zR1I!zR`wfsfrO9fG!zRKjfifh!#KQ$!wx8HfGfIfF!zR~!zRD{Q1Yfz!zRN!uJ'!zZXOOfKQ25fJQ27fI!zRE!yN$GQ2@frfofp!yGFFfv!yG%F!yG,i!yGIj!#4p2LO1g00W@S2AQ1!#@6&xO2S2B!s6$!y_\{fwfvO9S2CfK!ybKnfmf!#F6%!w08LfKfMfJ!yb~!ybCp+01@Q1Yf~!yeGS2D!yh&!uP'!yp/0!ypKOOfOQ25fNQ27fM!yh/i2B2a1!t=$BQ!x0/wO2S2E!x05!wT$!td?!sf&yO2S2Ff0!toeC2a2!to$Cp,5Hlawsg02Nb!x~8!wk'!y,-p,6clientO8!#^:$PD!ya<O5S2G!sL%Qi!sL@H!sL%SJ!tR@O5S2I!sP%U1!ss:4S2J!sI%VS!uJKO7S2K!s[%X:!s[CO6S2L!sS%Y\!uK@M!sL%[=!|zDO6S2N!sT%\f!sQ&!sK$!sE&3S2O!sE%^N!sE9P!sE%`7!sE9Q!sE%a_!sE9R!sE%cH!vMB!xi'6S2Sg02e0!uPD!sZ,7S2TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2ZO2S2[O2S2\O2S2]O2S2^O2S2_O2S2`!#5Q]|fxfwO9fL!#5NJo!}@&hfg!|w8MfLfNfK!#5N~!#5NEAQ1Yp+01@!#<8Mo!#3j4!#3h%zO2Q2F!#5YHOO!#ZO&Q1s!#rD,\!s/-\Q!#rb3!sA'!#n`$2aO1S2bO1S2cO1S2dO1S2eO1S2fO1!sH%gO1S2h!s2%i!s;%!#_k$jfOQ27fN!#51-f0Q2GQ2`Q1fQ2HQ2_!yH]!v|$f|f{O9fP!yKKsfrfqfp!v{$!vb7QfPfRfO!yK~!yKGE!yK&D!yKN!uP'!yS-!yK&~O2S2k!s3&}O2S2l!#C,HOOfTQ2jfSQ27fR!x53!x+%fQ2IQ2^!x5aE!x:$!|5$O9fT!x;Kwfvfuft!uk$!uE7UfTfVfS!x;~!x;GI!x;&H!x;N!uP'!xC-!x-%p+01CO2S2m!s6,BO2S2n!#A^1!xI:OOfXQ2jfWQ27fV!xA3!x8%fQ2JQ2]!xAaI!xF+DO9fX!xAK{fzfyfx!uq$!uE7YfXfZfW!xA~!xAGM!xA&L!xAN!uP'!xI-!x1,GO2S2o!s6,FO2S2p!#8W6!xI5OOf\Q2jf[Q27fZ!xA3!x8%fQ2KQ2\!xAaM!xF+HO9f\!xAJ!~4$f~f}!#=x$!uH8]f\f^f[!xD~!xDGQ!xD&P!xDM!uS/!xO-!x7,KO2S2q!s6,JO2S2r!#7S6!xO5OOf`Q2jf_Q27f^!xG3!x>%fQ2LQ2[!xGaQ!xL+LO9f`!xGNDp+01Cp+01Bp!#<}&!uQ8af`fbf_!xP~!xPGU!xP&T!xPQ!u\3!xd2!xL,OO2!s3,NO2S2s!#7q6!xa5OOfdQ2jfcQ27fb!xY3!xP%fQ2MQ2Z!xYaUp!x^'PO9fd!xYNHp+01Gp+01Fp!#=I0!uW8efdfffc!x_~!x_GY!x_&X!x_Q!ub7!xs:!x^,S!xk/RO2!#8@6!xp5OOfhQ2jfgQ27ff!xh3!x_%fQ2NQ2Y!xha!u~$!xm$TO9fh!xhNLp+01Kp+01Jp!#=p0!uW8ifhfjfg!xh~!xhG]!xh&\!xhQ!ub7!x|=!x^,W!xk/VO2S2tp!#8j8!xy5OOflQ2jfkQ27fj!xq3!xh%fQ2OQ2X!xqa]p!xv'XO9fl!xqNPp+01Op+01Np!#>H0!uW8mflfnfk!xq~!xqGa!xq&`!xqQ!ub7!y,=!xd,[!xq/ZO2S2up!#93D!y,5OOfpQ2jfoQ27fn!x}3!xt%fQ2PQ2W!x}aap!y&'\O9fp!x}NTp+01Sp+0!uc%!#>~,!ucDqfpfrfo!y1~!y1Ge!y1&d!y1Q!un7!yE=!x|,_O2S2!#DD,^O2S2wp!#9`P!yH5OOftQ2jfsQ27fr!y@3!y7%fQ2QQ2V!y@aep!yE'`O9ft!y@NXp+01Wp+01Vp!#?e0p!uoOuftfvfs!yL~!yLGi!yL&h!yLQ!uz7!y`=!y<,cO2S2x!s6,bO2S2yp!#:DSp!y`=OOfxQ2jfwQ27fv!yX3!yO%fQ2RQ2U!yXaip!y]'dO9fx!yXN\p+01[p+01Zp!#@U0p!u{T!|I$zfw!y^~!y^Gm!y^&l!y^Q!v$7!yr=!yN,gO2S2!#Kl,fO2S2{p!#;1Sp!yrIOOf|Q2jf{Q27fz!yj3!ya%fQ2SQ2T!yjamp!yo'hO9f|!yjN`p+01_p+01^p!#AN0p!v/T!|[$~f{!yj~!yjF21!yj%20!yjQ!v$7!y~=!yZ,kO2S2|!s6,jO2p!#;gSp!y{OO!si$AQ2jp+01@Q27f~!ys3SQ2Tfap!zM+!s_$!$S9I!v[$O6p+01bp+01`!{2$8g02fZS2}Q1h!tU%2f!vH$!{[,C!t/N1!t/%cp!#<>&@f~!t2$h6S2~!t2&!uf$!$=^%!sT$O2O4f[p!|~0D!tDN2O6S30p+01d!uU+!#k4%8g01PXS31Q1|!s%$AQ1Wg01Q9S32!$W%$f0O3S3!yD$BO2Q1W!th,eO2S34Q1~!sP/5O2O2i2D2iv!z-$Dg02iPS3!$nv'!{\$Q30O3O3g02jk!st,Q1f!t/$DQ34O2g001cS37Q34g02k^Q1R!$0o&fg02lGS38!#7W~!#7W'!zE$Fp+0!|C$24OB!$:t$p+01^!{k+23O2S39O3!#5,_25!y?$!zM%9p!#rl$!#50K!yW$gp+01fp!#C?0p!#?kNp!}d'!}A,!}P$D!#5<~!#5<E9!#5<%8!#5<P!v47!{q$!}?$!{v$!vC,_Q39!xB,2!#5/$!#<jPp!#5WN!#5/$I!#5/%HQ27p+01G!#52/}Q!{P~!{P/!x^$H!zE+6!{P/a!v4,6O2S3:O3!$5U-p+027O2S3;Q!$:b^!xU$!tO+4!{i%I!{iNlp+01kp+01!vo$!#EP,p!x2X!#:@+!wv$H!{i~!{iG=!{i&<!{iQ!v47!{}8f0Q3;Q3:p!#>\Sp!{pO!{\%M!{\&L!{\&K!$:e0E2a0!uA$Ep,7Hstk_nng02mfS3<O1!#8x$!$B_-3<O1O2g02oIS3=!#:F+kO2S3>!$Bb%!#9U$>!s1+1tO2S3?!s4'r!s],mO2S3!$I_$!$|60g007ZS3A!$0#&!$/R$3B!s6$QO1S3CO2S3DQ37!t;$BO2S3E!tI'!sB$F!sB%g002?S3GQ3B!s?&H!t9'S3I!s/'J!sa'!so$Kg008BS3Lg008^S3M!sc%f1O3pB0000i2F2Ha!vW$FS3NQ3KQ3L!si'HO2S3O!uD+!sI$Pf1g009BS3Qg009\g00:B!t?'O2Q3EeS3RO1S3SQ3Ip-0!%,m00:cS3Tg00;CS3Ug00;oS3Vg00<[S3W!sI%=DS3X!s1&mS3YQ!s%$g00>LS3Z!v^%[O1S3\O2S3]Q!s^$Q!sY$Q3[O2S3^!s:1YQ!s]$2!s6'ZO2S3_O3!#?<$0@=S3`O2Q1{Q3UO1O3Q1H!s0$g00AiS3a!s[$a!t`%BGS3bQ15f3O2f2g00BeS3c!%#t$4f1Q!sT-Q!sO%4O2f4Q!sJ,!s2-O4g00CCS3d!s7$g00CaS3eg00DES3f!s;'E0S3gg00EOS3hQ3hg00EoS3ig00KWS3jQ!sQ&Q3gQ!sG$Q!sB$FOS3k!sB:G3S3l!uH%K4S3m!wf$DO2S3ng00HAS3og00G^S3p!sA$!zx&2S3q!u'$HhS3rO7g00L;S3s!t47f6O6O7Q26Q3hO1Q3e!sK7Q!tp9Q!tk$Q!tK&LO2S3tQ!ta$NCS3u!sB$q!sE'MO2S3vO3O4Q3r!t@cnQ3o!t#'\Q1MO1S3wO2S3x!t,fg00ZWS3y!t8$!w:%sQ2dO1S3zO2S3{Q3xO3!tP$v!t=4!u,@t!s[$!v7+{!v++S3|O8!s$%g00Nf!sk,iO2S3}g00OHf0f2Q!~/$P:S3~g00PZS40O2S41Q19Q!s9$QTf0f2O2Q40O3dg00R@!yL%f1O3O4S42i2G4__ffpB212Gi2H8__varmap!s8$Hi2I5__wit!s5$Ii2J4__x!$M5$Ji2K4__x!$KR$Ki2L4__x3!s4$Li2M4__x4!s4$Mi2N4__p!s^%N!#3i1!#J5'f1O2S43f4O2Q1Wf1Q1pf2f3!$j3%Q1Df5!s0$g00XVS44Q3zf6O2!s<&f4Q1pf5Q3z!#7w2!s+212J!s+$K!s+$L!s+$M!s+$Nf0Q37!#8q'2!vm$5Q3HO2p,7vac_stk!$Uj2Q45p+01Mf:fup,7Hvac_nnp,8Hstk_vacO9i2O7__arith!vf$Oi2P7__sat13!s7$Pi2Q!s7&2!s7$Q!s='R!s=&4!s7$RQ!#<w$HQ1pQ3>!ub&f8Q!#Pm'Lp!#B/$!#;+&lO2O4!w$+p!$,{$!s6&3@!uQ$!wI+p+01Kf0O2Q37f0!sj,n!$of'g01GTS46Q19Q1cg030:S47!tI&Og0317S48f1O1O3Q26Q1bO1S49O3O1Q1=Q1b!s%$!sb&2NS4:!sb&PQ48f2!#7p$VQ1bf!wA$;O3i2S1b!yM$S!xE,i2T1a!wx$TO2!#Ec`<p+028!#F\$9!#@;$!#EcLo!v<$p!#]D&lp!#BU/!#B4T!#J[+Np!#mz$!#Ec~!#EcC@!#Ec%?!#EcP!v47!#Er7!#Jx+;!#v\,2:!s3/9!#N`$!#O17p!#F9g!#F&$P!#F&%O!#F&%!$K^2!|M+L!|M+!~x&!|M0N!|M521O2S4<!$q8&!|K'Q!|F+RQ!|A+!|98Q!|4+S!|4,4;O3!{}3!{x,!tn%<!tn5O!tn6!%'c,!tk5S!tkLT!tkG!}ca@!}h+;!}c%P!}cM!#Z{$2p!#Yu'p!zZ0!yrU!#Lb+!y^$!$O|~!$O|E2D!}c&C!}cP!v48!}w8!}I,?!}V/>!s3/=!}c%!#Z&Kp!}wT!}c%T!}c&S!}c&R!}c6!{D'3O2!{m5R!{m65!{m?V!{mLW!{mGg033fS4=!#[?~!#[?-Sp!#5T%2B!y:$OBS4>f<O2g035HS4?Q4>O1Q4=!$pJ$!uh%!v8+6!xE$2A!x^$!xp%6S4@f}O2Q4?Q4@!sa&i!uy'!t2$!t<+AO5S4Ap!$Fn$!sW$A!sW$!}\&!xO0X!#ioMFO6p!#=S&6!y4%7S4B!y7$!t7&BO1g036dQ3TQ1|g038ES4C!#EM$!u[29!#A_$}O3S4Dp+0!%O[$38eS4EQ!s8&!s=%3g03:A!ub&Z!sL$;bS4F!s8'!s=%3g03=>!s:&[!uR&m!#;6+S4GQ!#S/&!s%~!s%H\O1S4H!$`+&S4I!s1,J!s1,K!$`M'!s9+L!s95M!s95N!s95OfGg03>^S4P!}I&XQ1pQ4Gg03?IS4QQ4OO1S4RO2S4SO2!sK1Q3zO2S4T!wB$?iS4U!#Jh&WQ15f0i2U1x!}0$U!s9%Q15g03@NQ1Wf1!#E2$VO1i2V1y!sM$V!sS%S4!t4%!t9%3Q!y<&XO2Q4SQ4Tg03@lS4X!#L+0!s%%p!tH$!tC'!s19!#QZ$5!t$%g03ARS4Y!tm+B5S4ZQ1p!tp%O4O2i2W1m!sc$Wi2X1n!s1$XQ4G!uz$QQ15Q4GO2Q4RQ3zg03BYS4[g03C>S4\!tj,4QQ4Q!tb:4\!so'Qf0O1O2!v$']Q4OQ3z!sD&!w7%^O<S4_OBO<Q3=Q4G!#_Z-!tW$!#_O62=O2S4`!#_O5Q3DQ3JQ3NQ3PQ3SQ3I!u&'!#Zu$!#Zs&!#Z:/2O2S4af1!#Z1+S4bQ!#Z,%!#U8;|!#TC+|O8Q3}Q4!#N#$G!#RF$!#R=$!ur$J!s+$K!tY'Wf0!wZ$!#N&%!#QO+!#Pw2!#Pe'!#9K-@O2S4cp+01]fDO3!#Od&Y!#O<$50!s7$Yi2Z!s7%49!s7$Z!s='[!sN&1!s7$[O4O7Q1f!#OT+!#3^%4SO4Q1=Q1H!#N0%dQ4dg03C]S4e!sQ&\!%$g'p+02<!yL$O2S4fQ3Tg03E;S4gg03FXS4hQ4!#DV$1{Q4gO1O3S4iO4i2\4junk!v>$\!#;r&!tZ+\p+01YQ4f!tZ%!tR$Q!tM+]!}p$`!tC$Q4iO4!sl'!#D@`Kp+02G!#8\$9!v0$!#D@M>!z\$p!#E&'p+027!#9D'!#L'Ap!#@r4!#@O+]p+01Z!#D@~!#D@EO!#D@%N!#D@P!v47:p!#qn&8!vC,!#C~+J!#D3-I!s3/H!#>y$!#E7F!w'J!#Dw2!#D@$_!#D@%^!#D@%]!$+k2!zd'^p!y;%!{r->!{r&!zv8`!zv$c!zv7!sR4a!s}0A!s}&!s\-!{RaOp!{W'J!{R%_!{RN!#Bh$p!#M[&?p!xI0!waU!#I7+!wM$^!{R~!{RGS!{R&R!{RQ!v47!{f8!{8,N!{E/M!s3/L!{R%6p!#z}'p!#MwNp!{fE!{R%c!{R&b!{R&a!{R2!zQ/c!zQ0C!zQ/Q!#vB,2DO2S4j!#=f/j!#=f:FO2S4k!#=fL!#=c2bQ15!#fi$l!#=N+!#jI?!#kD$t!#kG$g03H5S4m!#kL$4nO2S4oO3S4pg00[:S4q!#jt&t!#jt-!#>2@!tw$9Q15Q44f0Q!s|%rQ1pf0!#=~$3!#=x$!#=r-IO2S4sO!#=2$O!#=I$!#=U-!#=J$!s}+Q4j!s~$Q1pQ4j!s|&Q2AQ!#Dl%!s}'EO2S4t!sF$!s_$!x9'ff0Q3TQ4gQ!#=7$3!#=7-O4i2]1z!uC$]f1!t=$t!u=&uf0O6!sn,eQ4u!so02!so1!ta,4k!tT+!#6>'!zQ$df0!#5%%]f7!t:$k!t:&vf1O6!sT,!zz$cQ4v!s}/!u`+GO2S4w!t2+!#IY$ef0!#E[%]fK!t&$w!t&&xf2O6!sL&dQ4xO2g03HS!t9&hQ44!t%,HO2!s\&y!uR'Q4Of5!s3+3TQ4\Q4I!s/Q1{Q4\!vE$!s$+S4zf2Q3Q!sH$OO2O:!w1,hQ4yg03J9S4{Q4g!tX,{Q4gg03JVQ4z!#n}$!wF+3O4g03L6g03M\S4|Q1hg03O9S4}!~C$g03PWQ1w!#6f&O2S4~O1S50!#9FRWp+02Sp+02R!xH$O:g03R7S51Q4~Q4~!#9TM!#:4$!{{$!wD$p+02Dp!#U\&!#>|7p!#5|=!#5Y,j!ti$!#9T~!#9TE\!#9T%[!#9TDQ1~!tr'f0O3S52Q32!s813OQi2^1p!sW$^O2!#:,+!v`2!#FV$p+02Ep!vo0B!#9k+VO2S54!s6,UO2S55!s6,T!#:3$!#C[Kp!#:[S!#:3$k!#:3%j!#:3%i!#:3+S56!$8X$g03SSS5!t7$Ig03U6S58Q1JQ2bO1S59g03U^S5:Q59!%9K0!%9N'\!s%1!$0h$5;O1S5<O1S5=O1S5>O1S5?!#Vl,5@O1S5Ag03VAS5BQ59Q5AO2O3S5C!#L5$S!%W-%0!vW%!#3Q/JO2S5D!#3T$5EO2S5F!#`e&Q3Q!$;#'Q44Q4s!sM$O2S5GO!%OO$SQ5GQ5GO3eg03W4S5Hg03W\S5I!u|'XHS5J!ui$RQ5CO3S5KO3S5Lg03Y3S5M!sN$!u&$CO3O6!s|'LQ5GQ1SeO3g03ZXS5N!#30$\=S5Og03]DS5PQ4|Q1hQ!#3A%Q!#3&T!{]$Up+02T!xD$O:Q!~}V!u:$Lp!#3//!{>,!zPT!#Ab,l!z&%!~}~!~}F^!~}&]!~}F52Q53OQ!~Z'f0O7i2_3m!%zk%_S5Q!~k&!#6R6!~p8!~K,WO2S5RQ54Q5!vP$!#FN<p!~Yc!~T%l!~T&k!~T&!$tN'Q5:Q1`!}|$\!%DC0K!s27K!s>95@!}|/S!#a}35T!s95UQ5BQ1`Q5U!~@%Vg03^_S5WQ5I!td$^Q3B!sJ$^Q1sQ!si$2O3!sA7S!sA'CO4S5X!uD$MO1S5YQ22g03_KS5Z!}C$!s+?g03`8!%~f$5[Q1V!$GV%mO2Q5[O4!s8+2=O2S5\!s;2EO2S5]!sv'!sf,25!sf&S5^!sV/IO2S5_!tT1!s\-9!tD0Q54O2!sL61!sL&O4S5`!t+/KO2S5a!u`7!sd-;!th+b!s;,CO2S5c!sT63!sT+d!t8/GO2S5e!t2<7!v\4?!u@71o!u@-fO4O4Q27!wu=!t/-<!t/4DO2S5g!sQ64!t2-h!s=,HO2S5i!t/<8!un+j!wS'5!wS80!sO+k!u7$!sS&F!sS,!t0::!xZ2R!t,82!u4-l!s=,FO2S5m!t&<6!tc+n!s;,>O2S5o!wL6n!sT+pO4!s$%S5q!#3G$!#<'$!#>,+\Q!%ON/5r!#3f7O7Q3QQ1FQ1aO1S5s!t:$aQ5VO2S5t!#<j$5sg03`eS5uQ1hQ2jO2Q5tO3dQ3QQ3~g03agS5vO2S5w!$;8&3bGS5xQ5VO1Q5v!sR&1FQ1wg03cGS5yQ15O2S5zO1S5{Q1VQ5zQ4CQ!s?$Q5XQ5YO4O2S5|!tR&{g03d3S5}!s{&|O3dg03ddS5~Q!&B`%3fFS60Q5OQ22!z[=!s+%pQ5o!xD%5mQ5n!z_/JO2S61Q5l!s;/LO2S6!s|+hQ!zP,j!sK,@O2S63Q!yw%O4S6!|5C!#4U&5]Q5^O4Q5_Q5`O4S65!s{%f0O2S66!s]1!~l&!#:M+XO!z;$dO4Q5eQ5fO4S67O4O4p+01mQ!xi%l!xi&k!#X4,2i2`1tpB012`Q5HQ!#B'$JQ5KO3Q5Ff0O5Q5NQ1hQ5QQ!z#'!y`:!#:H9!#:?4!#EX-!sG5\!&>h$68!#:&,69!#:=2!s$3S6:!#:M%6:O2O3S6;g03gNS6<g03h:S6=!#:75!s~$!#:R+1sQ1LO1!sF-8!sF,!#Gq2]O1S6>O1S6?O1S6@O1S6AQ!#G;$6!#G;$6BO4S6CQ5Y!zN$!}^:!}d+hO1S6DO1S6E!uO+2S6F!w4'g03hfS6G!w<%48Q44Q5EQ4QQ4NO1S6HO2S6IO1g03ijS6Jp+02KO1O3S6!$UG,S6LQ3QQ!~H+6;O2S6M!~H'Q!~C%5rO2Q6MO3dQ!~3'Q5xQ6;!~-/!}n5!uc$!}n$6N!}n'Q5}!s^%6N!}i%kBS6OQ1h!tb'!uF$g03llS6PQ1RQ5FQ!#I?'6BO3O3S6QQ4Ig03mQS6RQ4!$B6+2KO2S6SO2Q6KQ1dQ60!#3j$nNS6TQ1dO2S6UQ4CQ!s4$g03o7S6V!|X&!}U/!}$'!#KK+6S!#Kr$6W!|m$!|`/!tv&!%P%%Q5YO2S6XO3!|v'O5f0O4!#xR&Q!#4B$6LO2S6Yg03o`S6Z!#X%%jQ5E!#\4,Ig041JS6[Q1bQ4If7O3O2!sF/Q!sA'g041iS6\!sO,S6]!sT<Q!sO'Q6]O3S6^!sPG^O3S6_!sPG_O3S6`!sPG`O3O3O2S6a!#ZJ/!#[K&6bQ4NQ6aQ6Q!xL$f1!#90%4gO1Q1VQ4gQ6a!wW$!#[q%IO2S6cg042GS6dQ6Q!{~$DQ4mQ1!{~$eO2S6fQ6Ig043nS6g!x]$Q!xW,5E!}h$S6hO2S6i!s?&6fO2Q!sS5!z7$!#>t$!~E$2Q6ig044LS6j!zx$9!zr$g0462S6k!t''O6g047\S6lQ15!y}+O1S6mQ6h!u%'4Q4n!s}&S6ng0489S6o!|h$nQ6hg048US6p!sR$!sO$3O4O6!t&$98S6qQ5DQ6eQ4nQ4N!$#W%6eO2O5O5O<g04:XS6rQ6YO1O;g04<9S6sQ1H!v{%6bO2!s3+4^g04=VS6t!sF,Wf0Q4Qg04?1f0!#6t$uQ3zO5g04@R!{6&l!#UJ/L!#au&6vf1f3!sQ$B6S6w!$t1+6v!#jI$44Q6v!#jt$3HO2O2O1f0!sM,!s|/M!s|+x!sb,x!sb/S6yeQ6yg04CPS6z!tj&n!#64%!sr/N!sr+{Q6HO2O1S6|g04E:S6}p+02OO1f[g04FWS6~g04G3S70!sw+6{f3Q4N!{V=!s/Ef;!{h/O2S71g04HZS72Q!tQ+O1f5!{p571!{p-72Q71O1O2O:O7Q2}Q1hQ!#8|$nQ!uI$J6S73!sy/O3O2g04KSS74!uH&o!v;0O!v;'75f4!u]c<!u]36!tZ&PO1f6!uS66!|m%cQ6~O;!#g3$!uG&o!x7&75!wz&Q!uO+P!uO%Q75g04M7S77!u0%!sD,3O4Q!{]-77f5!sG,Q!v4%!{n-Q!{i-!v:/Q!v:&f0Q!{m&Q!y6$NVS78!sP0R!sP&Q3z!}j$S79eQ79Q4P!{B,!sV/S!w<+:!uU$S7;O2S7<!sT,7:!#4`$7=O2Q!$6s2!#9k%1WQ4!#sy$D!~i&1DO2S7>Q7;Q7=Q!$6<744!$6<D!sJ$Q!$6<&Q!$67&Q4ZQ44!$62+!sT$W!s+$XS7?Q7:Q7:!sZ&7:O2S7@Q6HQ6AQ4[Q!$5|K]!wq$A!#53&AO2O<S7AOBO<g04P0S7B!#3:+!t5%C!#3$%7:!$0x$7!$ke%7EO2Q1fQ!sG/3z!#3I+7Fg04PWS7GQ7CQ7E!sO0!tb-3zO1S7!sx$I!sb$g04Q@S7J!s]$CQ3Qp-0Q7CO2Q19!s1%Q7CO3eO3!x&A7DQ7I!wn`!w=+7@Q4RQ7HQ4_OBQ3H!s%$!$9G$!u/$K!#v\%!s@$O3eS7LO<O6f5O4Q7F!#{$/TO2S7M!#{$-7M!#{$:VO2S7N!#{$G!$bj&!#{'1!#zy-!$9I9j!$hyZ4p!#zq'!$kL83O6S7OO7S7P!$grI!$iy$y!wi$p!$hv%!#J+%7Q!t<&!$;=G!$er'!#;F'rO2f1O2S7R!#3<-f1!#31%S!~p&T!$;P5N!$NI$!#3m1YO2S7U!se&V!{a,Q7Uf5!$;i&!#||:i2a3HB!$;}$aO4Q7<Q2A!#x'%4\!t<,!t?/UO2S7W!t?&X!#51%Y!$A#'!$f]$B!$B8$P!si07M!s\&Z!s\&[Q4QQ4IO1S7\O2S7]!{-&^!s],7Z!v0&_Q1s!#D9$7`O2S7a!u\%!}1A]Q7a!}1d[Q7_!skdZQ7Z!#65&ZO2S7b!#65%7AOBQ7\Q7`!#6@RIQ7`!sy'`!#6@$c!~u+7KO<Q7B!~:'[!~E,_O2S7d!#9fF7>Q7[!wK&!sI-6AO1S7eO2!v3i!v$%7e!v$$O<f0O4Q7dQ!#8P/XO2S7!$_l$4Q7X!#8P%g!yE&h!#8P%!sG-!#8P/iQ7GQ7fQ7h!sJ0!#8;$j!|<&J!sH$f!#86&f!#86+fQ7f!#86FgQ7j!v1dX!u4$!xC%XO2!#8>4!#7y%7O4Q7iQ3=Q!#7@%!vI'N!#7l:!vb$k!#7l~!#7l;7O!$wcBg00IjS7lg00L_S7mQ!$xn'3BO2S7nQ1RO3S7o!$w{&7pO7S7q!#7wIy!vn$Q!sy&!#3G$r!$y^$!sy+!#7wQf1!$^/$!y{'s!yo'T!t-$!#5]%!#7i81D!w],[O2S7tO2Q7tfe!#7VB!#7O$i2b4dHa!#7]$bO4Q7^eg04QfS7uQ1bQ!#[{$U!%1U$4RFS7v!s7'6!tt'[Q4QQ!sU%!#HC'U!#]C$!#7l'S7weQ7wQ!#Qr$44Q7!#7<$n!#H}$2Q7YQ6p!s<$!s9$3O4Q6w!#?j%7Y!sX&6eO2O3O1Q26Q1|O1S7xQ1F!s1&yg04SeS7zQ!#9\1WO2S7{!#H?$!#8{$|!u$6XO1O1S7}O2O1S7~Q7{g04UIS80Q1VQ!#S>%S81!s4&1DO2!tU$5!t]&5O1Q7xO5S82f3f2g00W^S8!'1f&7|!u9${!sl&4!&YB%!$9w&7|Q7~O2S8!s4%{!t,$O3S86Q1fQ3L!s+&3LO2S87O2S88O2f1Q83Q86Q88Q6g!sp-`O2Q44Q84!z]%89!s{&44Q6e!#8/$2S8:Q!#Vy%!#3^%f0!sA$!zZ$`S8;Q7|Q84f1O6!w|&8:Q89!wl${!sn&3O4O6Q83Q3LQ87Q6~!s2&3LQ6~Q6~O4O4S8<!%0j$4VdS8=Q7{!t#$5Q82O4eO7g04X>S8>!uz%Q7{!s?$!#9f%!#>-+!$:e%8?!x1%8@!x16Y!x1$8A!x1$8BO2S8C!#79$!sq+8?Q6AO2Q8B!zW'8D!#72@8C!sa,7!x'$E!sK/8BO1S8F!#:`d8@Q8E!skd!s%$!#8B$8?!{V$!#;U&Q8BQ8F!sB'FO!&X<&!s=$O3e!#8d/f3O4Q8D!#>4+44Q7V!wA&G!#8p'!s<&!#]5$8H!#>GI8G!s_&!#>7gVQ7V!#;+&V!uh0O<f5O4Q8H!#>?/!~x/Z!#S^&8IO2S8J!y>&8I!#>T$8K!y9&!$yP%!sG/!#>T-8MQ7GQ8JQ8L!sJ07!sc$N!#>T'8!s%$!#>T$8J!#>T'!s=$!#>TE8KQ8N!y8dI!u4$!xt%I!#>T=<O4Q8Mg04Y\!|v3\!|v%OO2S8P!%CV&Q4QQ8P!#8?$!#P',\O2S8Q!#?=-8Q!#?=:^O2S8R!#?=O!#?@5!$bQD!%7cE!$LF$qQ4oO3S8S!#>i&8T!#>d&g04ZA!#@GN8T!#??F8SQ3{!%9l%q!#?4&!#QE;4O6S8U!#?VIK!s+$!%7I-Wf0Q7SO2S8VQ1A!|1%f1Q44f!{}'WO2S8X!{8'W!{\$f2O2O2f3!$e76!#@$&g04ZeS8Y!xJ,aO2S8Zp+02>fIO4!#@&@i2c4cstr!s4$c!#@8$!#@0$i2d4dHl!#@>$d!u++p+02!#5H%!tz&?!}X%7kO2O2Q8YO2S8[eQ8[eg04[B!$s}$Q!$sx,25Q7k!$sn&8\!sh&3eg04\_Q!s7,S8]eQ8]g04^8S8^!so66Q7U!so+_p!$7v&9Q8G!|R,!%Ga$8`Q7UQ82f1fOg04_ZS8aQ8_Q7V!#aQ$Q7`f0Q41O7O:Q4EQ!su&!#c{$29Q48Q8GO1Q8`O3O3g04a9S8b!#f8$!$9A$:!#dG%8I!#iC&8c!tT,[!tT%dfOO6Q!$u~&2:!t-&:Q8cQ8d!t%&b[S8!$MU%!$:I$!#eG$!$R&%8f!t4$f!#8r%gQ8OQ7tQ82f3fDO:!$Q/$!s~&;!u-$gO1Q8OO3!sq%8fO4!sE&<!#k[+8Q!#C=+!#fR-]!#fR%1d!$#t&OQ!$B2e!s'$!uW$g!tW$!$B2X`p+02!wo$^!tz$p!$C4&Xp!$ab&Np!$BZ9!$?76!$>e+?p!v=$!$B2~!$B2C3!%np%30!$B2X!s2$_!$0[B!$/5&63!$8:1PO2S8h!s;2XO2S8i!$/k,i!$5'$8j!sL/\O2S8k!t04!$71/!$/h'iO2!$7;-5g!$71&8!$1{/^O2S8m!u29!sK+N!$6c&8!$79,VO2S8!$79,5m!sJ&p!t-/ZO2S8q!u&41!uw2RO2S8r!tI6B!$9:+8s!$<TNO!u&+t!s;,WO2S8u!u&-e!t'+v!sL,[O2S8w!t$35a!sv&x!w13h!w12c!sO&y!$<C,!$Oc4]O2S8z!#4'%{O2S8|!$<fCMO!x[9j!tP2]!uM+}!sc,YO2S8~!uM4_!t|%90!sP,QO2S91!tN6A!vs'92!$<\'93p+02?Q6!~J%Q27f0!$5XS!s;+!$5X66@O1S94O1S95O1S96O1O1S97O1!s$AS98!$5Y%98O2O3S99Q6<Q!$5O7!st$!$5O+7`!sA&!#ia$!$5E,PO1S9:!$5,%9!$6Y$9;O4S9<!$5,%!v/'!$?e4!$4u/9=!vN'Q6Gf0!#;,&{Q4QQ4MO1S9>O2S9?O1!#Wk%WO1O3S9@!$4h,9AQ!$4h-99O2S9BO!$4h06FO2Q9B!$4h299!$4h@!uF$O4O2S9!#rG$!$4h%!s^$9CO3dQ!$4c/f0!$2c%8|!$4[+9;O3O3S9DQ4IQ!$4V$7{O2Q9@!$4I%!$49,Q!$44'!s+;92Q9!#3@%8~Q90!#3H-]O2S9EQ8}!s;/_O2S9F!sd&8vQ!~4+!}{'p!#z;$S9GQ!}e%!#3gC!#7b%S9HQ8iQ8jO4Q8kQ!#6S+!~H,8R!~;%9I!}T/!tM%n!}x3!#Cm%pO4Q8qQ!#5A$O4p+02@!vu&6FQ!$6O%2?!$6O:9AO2S9JQ6ZQ1hf0Q8{f<Q4M!$$sUfJ!$$h/9KQ9D!zC$f=!$$f49KO!$$f&dQ9D!us$zQ4m!$@G$9LO2S9MQ9?!$3C%9D!vC-{!|S$S9NO2S9!&9;%Q9M!$3p'!sS/1m!yv%O2!}0%2Q9OQ6j!z0$9!z&$Q6k!sy'O6!#[f&SQ6mQ9N!te'4Q4n!sf&S9P!#[b%9PQ9NQ6p!sH$!sE$!$3O%Q6qQ8zQ9LQ4nQ4M!#Q0%9L!$3J&Q6rQ9JO1O;f@!#TS+8{!#I@+{!$1=/9QeQ9QQ6zQ1hf1!~T&9IQ9>O2O1S9R!#`]+f?Q6~Q70!sP%9If=!x:ZK!x:1SQ!$0V'XO1O1f>!xA6SO!$0V/9S!$0V3f1Q9RQ7}O3O2Q74Q1hf2!#;$/_!#WD&9Tf>!u1ZL!u11U!#^h+f?!u+6UO!$0/6f2!w-'T!w-&Q8AO3Q9TQ77!ti%!#_g+!$/s4?!sG,Z!$/sB8Z!$/i4Q!$/d1b!$/d,9:O3S9VeQ9V!$/d;c!vf+W!u5$S9XO2S9Y!sT,9W!|T&Z!$/dH7>Q9XQ9Z!#Z'b9WQ9W!{y'WO2S9[Q9>Q9:!#wfRMQ9!$/p&!}P$<S9\OB!#w]%!|c'!t0%]!|f&9W!#]{$9^!#]{$9_!#]{$!sG/!#]{-9`Q7GQ9]Q9_!sJ07!sc$a!#]{'9]Q9]!#]{%9]!#]{'!s=$!#]{E9^Q9a!vvi9[!#]s;5O4Q9`!#]?/dO2S9b!#]?-9b!#]?:fO2S9c!#uV~iQ!$,8_!#B7&d!#t?V!$+~-7S!|$&e!$+tKiO2S9f!}$&g!$+t,9f!$+tD!#[2$O4Q9Y!$+mDeO2S9h!t8&i!~:&j!$+mF9b!s\&k!s\&lQ7\O2S9m!{s&n!sU,9k!uy&o!#p]$9p!uE%!{,AmQ9p!{,dlQ9o!skdkQ9k!~z'kO2S9q!#3j%9\!$+]'!$'t;9l!{u,oO2S9r!#5vJl!vZ&!sI-9:O1S9s!#lcd!uJ%!u?&s!u?$!$'t%9r!#5I0!zK$t!x;&9i!#5I%u!xT&v!#5I%!sG-!#5I/wQ7GQ9tQ9v!sJ0!#5I$x!#5I+tQ9t!#5I&t!#5I+tQ9t!#5IFuQ9x!v1di!u4$!xU%i!$'tA9wQ3=Q!#4p%!vI'c!#5D:hO2S9y!#5D~iQ!$&]P9dQ!$&R`!$&A'9e!$&AP!|O$zO2Q9zfu!#4{H!s+$bO4Q9neQ!$&4-^O1O2Q!$&/$^!$&/,9l!#zz5^!#RU$!$&/+9{eQ9{!$&/+9hQ!#Hi%>!#IQ$jQ6p!s<$!s9$!$&//9j!sX&9L!$&/%7xQ7yQ!$%r4gO2S9|!#BM$!#6$$}!tk6a!tk'S9~Q9|Q!$%j'9LO2S:0Q81!$%b8:1f3f2Q!$%]'9}!tg$|!s_&2!$%]19}Q9~O2S:3!sM&!$+?$S:4Q!$%G+!s3$!$%G+9}!$%G':2!#7h$:!s?%|!s+$L!$%G&:!#L_'5Q8;Q9}Q:2!$%4,:6Q:5!vq$|!s[&!$%4%<O4O4Q8=!s?$}Q:3Q:1O4eO7Q8>!u$%Q9|!s:$Q!#mE7EQ9y!#mE&:7p+02Hf;!wN&9y!#:F$:8!wD%:9!w;,bO1O1S::Q9yQ:1f0f>Q8aQ:7Q:8!#G@$Q7`f?!#mS,!t'&Q6Gf;Q48Q:9O1Q::O3O3Q!#mK'If!#kE&9g!#Mk&:;!tD,c!tD%<f>!#mH-IQ6Gf<Q:;Q:<!sv%eQ1hf=p+02G!yg0jO2S:=!uL&>!w\$>!uR&?!t4,d!t4%@Q:=Q:1f2f>!#mY,f=!u4$?O1Q:@!#U$$GQ:>O4Q6Gf>!#mS+9z!zv,!#mS-e!zl$!#mSr3;p+037p+036p+02K!#mSXop+02np+02mp!#nP4!#mg+\p+02[p+02Zp!#mv/Wp+02Vp!%2;&!#m{+Np+02!&#_~!&#_E3!&#_%3?!#mS}8tQ9F!#j?1gO2S:A!#\u,u!#\u$:B!sL/kO2S:C!#]I3w!#g[638!#g[09G!#g[&:D!sz/mO2S:E!#^K89E!tT&F!sV,eO2S:G!sJ,!s?+U!#gc&:H!t-/iO2S:I!u&4~!uw2aO2S:J!tI-1!t}+K!#`EF!#n\%:L!sy,fO2S:M!sJ-o!sy+N!sL,!~O$O!sv4q!sv&P!vu37!vu18r!sO&Q!#l|?lO2S:!#ag%:SO2S:T!#l|:8k!x=89!tF1!u6+T!#pP+:U!s=,hO2S:V!t&4!#t#%:W!sP,`O2S:XQ9H!#la':!%`K$Q!#i9$M!#laX!%Ad-!sG43wO1S:!$#J$:!#}{$:\O1!s$AS:]!#l^%:]!#<E$^!#l^;!st$!${//!tA%_!sI&:_!#lf02cO1S:`!#lf%:!+Ao$:aO4S:b!#lf%!v4'!#lf2!#li$DO1S:c!t{+2S:d!v['!#ln-:SQ4QQ4LO1S:!|X$f!#ln'eO1O3S:g!#ln,:h!#ln/:^O2S:i!#ln19=O2Q:i!#ln2:^!#ln@!uN$O4O2S:j!#ln-!s^$:j!#ln<:T!#ln+:aO3S:kO3S:lQ!#lq'9hO2Q:g!#lqWHQ:X!{f%:VQ:W!#3%-!|R$mQ:U!s;/!|_$n!sd&:NQ!~%+!}p'p!#_x$S:oQ!}Z%!#3RC!#7C%S:pQ:AQ:BO4Q:CQ!#64+!~=6m!#`Q&:qO!#l{2!#6;&!~%,!#iR$:HO4Q:IQ!#56$!#l{$O!w&&9=!#l{'N!#l{::!~A$r!#l{':Sf;Q4L!#e\LfY!#eQ,:sQ:l!zE$f<!#eO4:s!#eO'dQ:l!{0$RQ4m!|F&tO2S:uQ:f!#lC%:l!vB,:S!|]$S:vO2S:w!s?&:u!#lp'!sS/!#lp$:TO2!}:%2Q:wQ6j!z2$9!z+$Q6k!sy'!#lp1:v!te'4Q4n!sf&S:x!#GF&xQ:vQ6p!sH$!sE$!#lp,:RQ:tQ4nQ4L!#QZ%:t!#lp-:rO1O;fO!#Th+:S!#lp':S!#lp/:yeQ:y!#lp1:qQ:e!#F'$z!#Cm%fO1f>!#lp-:qf<!x/QZ!x//{!#le+fO1O1!#r$6:{O!#le/:{!#le6:z!#Ec+!'d=$!#lq:n!{^+|f=!u2Q[!u2/}!t<&g!#nl8:}O!#lf?:|!v|&!u-,g!u-%Q:|Q77!tj%!s?,!#lr4>!sG,h!$ugJ30O2!#l|C31!#l|,:`O3S:~eQ:~!#l|:32!vq';0!uK$S;1O2S;!$KY,;0!|`%;3!#l|K;1Q;3!#Zab;0Q;0!|,&;0O2S;4Q:eQ:!$edSLQ:!$ed&!}\$<S;5!#l|3!t0%!#Vr&;0!#^Y$;7!#V\$;8!#^Y$!sG/!#^Y-;9Q7GQ;6Q;8!sJ07!sc$:!#^Y';6Q;6!#^Y%;6!#^Y'!s=$!#^YE;7Q;:!vvi;4!#l|?;9!#l|-33O2S;;!#^^-;;!#^^935O2S;<!#l|~!#l|a!#BM%;=!#l|e!|$%>!#l|J38O2S;?!}$&@!#l|,;?!#l|M;2!#l|C34O2S;A!t8&B!~:&C!#l|F;;!s\&D!s\&E!#l|$;F!{s&G!sU,;D!uy&H!#\:$;I!#l|E;FQ;!$|fc;EQ;H!skdDQ;!%'D&;DO2S;J!#3j%;5!#l|D;E!{u,!v7$K!#5vJE!vZ&!sI-:`O1S;L!#l|d!uJ%!u?%;L!u?$!#l|%;K!#5I0BO2S;M!x;&;B!#5I%!$YW$S;O!#5I%!sG-!#5I/PQ7GQ;MQ;O!sJ0!#5I$Q!#5I+MQ;M!#5I&M!#5I+MQ;M!#5IFNQ;Q!v1dB!u4$!xU%B!#l|A;PQ3=Q!#4p%!vI'<!#5D:7O2S;R!#l|~!#l|R;=!#l|j;>!#l|O3:O2S;SO2Q;Sp+01E!#m#Q;G!#m#0l!#m#,l!#m#,;E!#k:5lO1O1S;T!#m&-;UeQ;U!#m&+;AQ!#H{%eO2O2Q;CQ6p!s<$!s9$!#m&/;C!sX&:t!#m&@36O2S;V!#BS$!#6-$W!tn6o!#TV$O1S;XQ;V!#m&+:tO2S;YQ:0!#m&8;Z!#m&0;!uz%V!s_&[!#m&1;WQ;XO2S;\!sM&!#o:$S;]!#m&,!s3$!#m&+;W!#m&';[!#7n%^!se&44Q:t!#m&&;_!#m&/;WQ;[!#m&,;_Q;^!vq$V!s[&!#m&2;V!s[$\Q;Z!#m&'!u$$!s@$Z!#m&:TQ;R!#m&&;`p+02W!#m&';!#]}%;a!wD&!w;,3!%G'$;cQ;RQ;Z!#m&&;`Q;a!#GF$Q7`fN!#m&,!t'&!#m&';bO1Q;c!#m&0X!#m&';@!#M}&;d!tD,!#\+$;e!#m&0X!#m&$;dQ;e!#m&2V!yg09O2S;!$+`%;g!t6$g!uR&h!t4,2!t4%iQ;fQ;Z!#m&7;hO1Q;i!#U/$VQ;g!#m&3;S!zv,!#L=,33!#L=%!#m&qJp+03Fp+03Ep+02Z!#m&W3>p+03=p+03<p!#n#4!#m>+kp+02jp+02ip!#mM/fp+02ep+02dp!#mR/]!td$!#m&~!#m&E!&Ed%3N!#m&}:LQ:n!#j10!#4v$j!#]-+:M!#]-$;k!sL/:O2S;l!#]Z2:O!#gk7G!#gk0:!#j0';m!sz/<O2S;n!#^\8:!#k0%;o!sV,4O2S;p!sJ,!#__'d!#m&&;q!t-/8O2S;r!t$4V!uw20O2S;s!sG-X!t}+t!#`VE:!#n|%;u!sy,5O2S;v!sJ-!#o|';w!sL,!~O$x!sv4I!sv&y!vu3F!vu2J!sO&z!#m&>3;O2S;!%'>$S;|O2S;}!#m&::C!x=8HO!#m&8c!#m&+;~!uM,7O2S<0!t&4A!t|%<1!sg,oO2S<2Q:!%pC+<3!}F$Q!#iM$\!$Ze[!#m&6!#lp$O1S<4O1!s$AS<5!#lr%<5O2O3S<6!#lr;!st$!#lr/:ZO1S<7!sI&<7!#lr-t!#lj%1t!s~%8O4S<9!#lj%!ut'!#lj2\Q!#lb/<:!v;'!#lb-;|Q4QQ4KO1S<;O2S<<!#lb'kO1O3S<!+rl,S<>!#lb/<6O2S<?!#lb1:dO2Q<?!#lb2<6!#lb@!uF$O4O2S<@!#lb-!s^$<@!#lb<;}!#lb+<8O3O3S<A!#l_,zO2Q<=!#l_V:pQ<!$c;%<0Q<1!~^/!vK$BQ;~!s;/=O2S<!#{J&;wQ!}^+!}M'p!#_[$S<DQ!}7%!#3/D!#6x$S<EQ;jQ;kO4Q;lQ!#5i+!}r6<!#`4&<!~Z0!tW%o!}^3!$[$$;qO4Q;rQ!#4k$!#l_$^!#pc&d!#l_']!#l_:<>O2S<G!#l_';|f;Q4K!#eJCfh!#e?'<HQ<A!z7$!#lT6<H!#e='dQ<A!zz${Q4m!$c\$<IO2S<JQ<<!#l#%<A!v7,;|!|G$S<KO2S<!,6'%Q<J!#lT'!sS/!#lT$;}O!+au$O2Q<LQ6j!y|$9!yv$Q6k!sy'!#lT1<K!te'4Q4n!sf&S<M!#Fp%<MQ<KQ6p!sH$!sE$!#lT,;{Q<IQ4nQ4K!#Q2%<I!#lT-<GO1O;f^!#T@,|!#lT';|!#lT/<NeQ<N!#lT1<FQ<;O2O1S<O!#Lu+!#lT0<Ff<!w|Hi!w|,P!#lI+lO!#lI9<PO!#lI/<P!#lI6<OQ;T!#l=:3=!{<+Qf=!tsHj!ts,!$]0&m!#l28<RO!#l2?<Q!vZ&!#Na+mO1O1O3Q<Q!#l2%K!s?-!#l27!sG'n!#l2K?!#l2F@!#l2,1tO3S<SeQ<S!#l2;A!vf+T!uK$S<UO2S<V!sT,<T!|>&W!#l2K<UQ<W!#Yob<TQ<T!{c'TO2S<XQ<;Q1t!#l2RKQ1t!sn&!}:$<S<Y!#l23!t0%Z!|P&<T!#]g$<[!#Ud$<\!#]g$!sG/!#]g-<]Q7GQ<ZQ<\!sJ07!sc$^!#]g'<ZQ<Z!#]g%<Z!#]g'!s=$!#]gE<[Q<^!vvi<X!#l2?<]!#l2/BO2S<_!#]l-<_!#]l:DO2S<`!#l2~!#l2a!#Am&a!#l2e!|$%b!#l2KGO2S<c!}$&d!#l2,<c!#l2M<V!#l2DCO2S<e!t8&f!~:&g!#l2F<_!s\&h!s\&i!#l2$<!%Xc$S<k!sU,<h!uy&l!#[B$<m!#l2E<jQ<m!{,diQ<l!skdhQ<h!#3j&hO2S<n!#3j%<Y!#l2D<i!{u,lO2S<o!#5vJi!vZ'!sI-tO1S<p!#l2d!uJ%!u?%<p!u?$!#l2%<o!#5I0fO2S<q!x;&<f!#5I%r!xT&s!#5I%!sG-!#5I/tQ7GQ<qQ<s!sJ0!#5I$u!#5I+qQ<q!#5I&q!#5I+qQ<q!#5IFrQ<u!v1df!u4$!xU%f!#l2A<tQ3=Q!#4p%!vI'`!#5D:FO2S<vQ!#l2~!#l2Q<a!#l2j<b!#l2PIO2S<wO2Q<wp+01T!#l2Q<k!#l2/32!#l2+!s2$!#l2&<i!#jB+;i!#k{-<xeQ<x!#k{+<eQ!#HJ$<;!#I2$gQ6p!s<$!s9$!#k{/<g!sX&<I!#k{AEO2S<!$Ud$!#5w%z!#k{435!#So$O1S<{Q<y!#k{+!#Kc$|Q;Y!#k{8<}!#k{0<!tO$<y!s_&~!#k{1<zQ<{O2S=0!sM&!#n3$S=1!#k{,!s3$!#k{+<z!#k{'<~!#7_$=!s4%y!s+$I!#k{&=3!#k{/<zQ<~!#k{,=3Q=2!vq$y!s[&!#k{2<yQ<zQ=0Q<}!#k{'!u$$!s@$}!#k{:cQ<v!#k{&=4p+02f!#k{'<v!#:=$=5!wD%=6!w;,!%5f$=7Q<vQ<}!#k{&=4Q=5!#G7$Q7`f]!#k{,!t'&!#k{'=6O1Q=7!#k{0g!#k{'<d!#ML&=8!tD,7!tD%9!#k{0g!#k{$=8Q=9!#k{2e!yg0HO2S=:!uL&!u]$=;!uR&<!t4,8!t4%=Q=:Q<}!#k{7=<O1Q==!#TK$eQ=;!#k{3<w!zv,!#k{-!&Gk$!#k{sYp+03Up+03Tp+02!&c`X3Mp+03Lp+03Kp!#lx3!#l7,:!u@$!vJ$p!#lF-35p+034p+03!v8$!#lK+l!td$!#k{~!#k{E!&c`%3]!#k{};uQ<C!#i&1EO2S=>!#\J+;v!#\J$=?!sL/IO2S=@!#\v2;x!#fd7V!#fd0<D!#fZ&=A!sz/KO2S=B!#]x8<B!tT&C!sV,CO2S=D!sJ,!s?+!&]n'=E!t-/GO2S=F!t$40!uw2?O2S=!$Z~,<!#hY'=H!#_rE;!#_r%=I!sy,DO2S=!$Zz,;p!sy+K!sL,!~O$L!sv4!$YV%=M!vu3U!vu1;s!sO&N!#k{?JO2S=O!#3]%PO2S=Q!#k{:;l!x=8WO!#k{732!#k{+=R!s=,FO2S=!t&5j!t|&T!sP,>O2S=UQ<E!#k{'=V!}F$Q!#hf$k!$Z#[!%Gb<1\!$Xg$=WO1S=XO1S=Y!#kp%=ZO1S=[O1!s$?S=\!#l>%=\!#<P$]!#l>;=Z!#l>2!tD%^!sI&=^!#l>,7!$Z&&7!$>[$=_O4S=`!#l>%!v7'!#l>2!uM-2gO1S=aO1S=bO1S=!#lV-=d!vn'!#lV-=P!#O9$=e!#lN&39O1O3S=!+i6,S=g!#lN/=]O2S=h!#lN1<:O2Q=h!#lN2=]!#lN@!uV$O4O2S=i!#lN-!s^$=i!#lN<=Q!#lN+=_O3O3S=j!#lN+;fO2Q=f!#lNV<EQ=U!{n%=SQ=T!#31-!|Z$kQ=R!s;/LO2S=!#zn&=KQ!~1+!}x'p!#_w$S=mQ!}b%!#3ZC!#7K%S=nQ=>Q=?O4Q=@Q!#6<+!~E6K!#`P&=oO!#lN2!#6C&!~1,!&aE$=EO4Q=FQ!#5>$!#lN$!&W`&<:!#lN'!&WU;=gO2S=p!#lN'=Pf;Q4I!#e[:fw!#eP%=qQ=j!z+$!#lC6=q!#eN'dQ=j!zg$OQ4m!%RU$=rO2S=sQ=e!#kn%=j!v+,=P!#FE%tO2S=u!s?&=s!#lC'!sS/!#lC$=QO!$y{$O2Q=uQ6j!yq$9!yk$Q6k!sy'!#lC1=t!te'4Q4n!tC&vO2S=!&%H&=wQ=tQ6p!sK$n!#G;'!#lF$=OQ=rQ4nQ4!%qp&=r!#lF-=pO1O;fm!#TT+=P!#lF'=P!#lF/=xeQ=x!#lF1=o!~8$O1S=y!#Cb%:!#lF2=of<!wt?x!wt'z!#l;'3:O!#l;9=z!#l;0=z!#l;6=y!#EB+!sq$!#lG;!&Ul'={f=!tt?y!tt'|!s~&;!#l<8=|!#l<@={!vP&!tp,;!tp%!sA$7!tT%!s?,!#l<7!sG'<!#l<KN!#l<FO!#l<,7`O3S=}eQ=}!#l<;P!v[+~!#8/$>0O2S>!%w~'4Q=!#OV%>2!#l<K>0Q>!#]+c=~Q=~!{Y'~O2S>3!#_E,!#kS1!sG%4!{]'~!#]0$>!&KW%>6!#]0$!sG/!#]0->7Q7GQ>4Q>6!sJ07!sc$8!#]0'>4Q>4!#]0%>4!#]0'!s=$!#]0E>5Q>8!v5i>3!#kS?>7!#kS/QO2S>9!#]5->9!#]5:SO2S>:!#kS~!#kS[7rO3S>;!#kKe!{7%<!#kKKVO2S>!%-w%>>!#kK,>=!#kKM>1!#kKD!zu$!$Yi%>@!}I&A!#kKF>9!s\&B!s\&C!s-&!&WG%>E!sU,>B!uy&F!s-&G!#kKE>DQ>G!z}c>CQ>F!skdBQ>!$S$&>BO2S>H!#k@-!#kKA>C!{m,FO2S>I!#5,JC!vZ&!sI-7`O1S>J!#kKd!uJ%!u?%>J!#5:%f0O4Q>I!#5A/>@O2S>K!x;&>@!#5A%L!xT&M!#5A%!sG-!#5A/NQ7GQ>KQ>M!sJ0!#5A$O!#5A+KQ>K!#5A&K!#5A+KQ>K!#5AFLQ>O!v1d@!u4$!xU%@!#kKA>NQ3=Q!#4h%!vI':!#5<:UO2S>P!#kK~!#kKR>;!#kKj><Q!#kKOXO2S>QO2Q>Qp+01c!#kKQ>E!#kK0@!#kK,@!#kK,>C!#ij5!'>H$!#kW,>ReQ>R!#kW+>?Q!#G^%!'nY$>AQ6p!s<$!s9$!#kW/>A!sX&=r!#kWATO2S>!$P\%!#5{$T!tk6C!tk'S>UQ>S!#kW+=rO2S>VQ<|!#kW8>W!#kW0>T!tg$S!s_&X!#kW1>TQ>!zO$Y!sM&!#mg$S>Z!#kW,!s3$!#kW+>!&OE%44Q>X!#7k%[!se&44Q=r!#Ko%S>\!#kW/>TQ>X!#kW,>\Q>[!vq$S!s[&!#kW2>S!s[$YQ>W!#kW'!u$$!s@$W!#kW932Q>P!#kW&>]p+035!#kW'>P!#:I%^!wD&_!w;,DO1O1S>`Q>PQ>W!#kW&>]Q>^!#FR$Q7`fl!#kW,!t'&!#kW'>_O1Q>`!#kW/36!#kW'>>!#L]&>a!tD,E!tD%b!#kW/36!#kW$>aQ>b!#kW13!yg1WO2S>!$'+%>d!t6$d!uR&e!t4,F!t4%fQ>cQ>W!#kW7>eO1Q>fO3!t2%>d!#kW3>Q!zv,!#KI-G!#KI%!#kWq!v#$dp+03cp+038!#kWX\p+03[p+03Zp!#lT3!#kk,Ip+03H!uE$p!#kz/Dp+03Cp+03Bp!#l#/;p+038!#kW~!#kWE!,'c%3l!#kW}=IQ=l!#h^1TO2S>!'F;,=!$Sc%>h!sL/XO2S>!'F13=L!#f@7e!#f@0=m!#f6&>!&5f-3ZO2S>k!#]%8=!%BC$S>!'EO+3!'E|73!&3h&S>!$YY/VO2S>n!s}4S!ut2N!tw0U!tw+o!#^uE=B!ss2S!ss0!#nE'>p!sI,!~C$!&6N3=!%:p%>r!vi3d!vi2!$YE$S>s!#kK?YO2S>!&AO%>uO2S>v!#kK:=@!x18f!#kK9A!#kK+>!$Zo,UO2S>!$Zo3=>!t|&!$PH,MO2S>zQ=n!#kK'>{p+03;Q=dp+03:!&4/l95!#6&$|O1S>}O1!s$?S>~!#k-%>~O2O3S?0!#k-;>|!#k-26?O1S?!'BF&?1!$XF-D!$XF&!&_8$?2O4S?3!#k-%!ur'!#k-2\Q!#jn/?4!v9'!#jn->uQ4Q!+iD%S?5!#js'GO1O3S?6!#js,?7!#js/?0O2S?8!#js1=dO2Q?8!#js2?0!#js@!uC$O4O2S?9!#js-!s^$?9!#js<>v!#js+?!v:$:O3S?;!#jv+<cO2Q?6!#jvV=nQ>z!{A%>xQ>y!}^/YO2S?<Q>w!s;/[O2S?=!sd&>pQ!}\+!}K'p!#^Y%!}2%!~|E!#6g%>gQ>hO4Q>iQ!#5U+!}j6!&[R'?>!#jp3!#5\&!}V,g!#FH$mO4Q>nQ!#4]$O!y<$<!#nq&!$X@'3;!#jp:?7O2S??!#jp'>uf;Q3Z!#d+1p+01GO3O2S?@Q?;!yy$!#jh6?@!#jh,?;Q>uQ?5!#j$%?;!ui,>u!'1o$?AO2S?BQ>v!sK6!#jM$>vO2!|H%2Q?BQ6j!yK$9!yE$Q6k!sq'!#jM1?!#I;$tQ!#Im$!sf%S?C!#F-%?CQ?!#Iy$t!sE&!#jJ,!s:%4nQ3!&{&&4n!#jJ-??O1O;f|!#SS,u!#jJ'>u!#jJ/?DeQ?D!#jJ1?>!}l,O1S?E!#BZ%H!#jO2?>f<!wS9H!wS%F!#jG+HO!#jG9?!$^}$!#jG'?F!#jG6?E!#D2+!+H{$!#jG:[!zd+Gf=!tl9I!tl%H!sv&I!#j?8?!$^J+!#j?7?G!vE/!tm,!+J_$3Q?G!#jD$3Z!s?-!#jD6!sG+J!#jDK]!#jDF^!#jD,1DO3S?IeQ?I!#jD;!&6L'?J!#7]-KO2S?L!sY,?J!|'&M!#jIK?KQ?M!#Xwb?JQ?J!{X&?JO2S?N!tu'!th$!$WdO3Z!ti%O<S?O!#k/3!t,%!#bX&?J!#\l$?!%5X$S?R!#\l$!sG/!#\l-?SQ7GQ?PQ?R!sJ07!sc$T!#\l'?PQ?P!#\l%?P!#\l'!s=$!#\lE?QQ?T!vsi?N!#k/??S!#k//`O2S?U!#\q-?U!#\q:bO2S?V!$W\~!$W\\nO3S?W!$WTf!{u$X!#k/KeO2S?Y!|z&Z!#k/,?Y!#k/M?L!#k/DaO2S?[!t8&\!~4/]!#k4F?!':I%?^!sa/_!#UJ$?`!{u&a!sZ,?^!v'&!$LQ$S?c!#k9E?`Q?c!{/d_Q?b!skd^Q?^!#3i&^O2S?d!#3i-?O!#k>D?_!{|,!{c$e!#5zJ_!v_'!sI-DO1S?f!#k>d!uO%!uD-?f!uD$!#kC%?e!#5U0!xM$g!xE&?\!#5U%h!x^&i!#5U%!sG-!#5U/jQ7GQ?gQ?i!sJ0!#5U$k!#5U+gQ?g!#5U&g!#5U+gQ?g!#5UFhQ?k!v6d\!u4$!x_%\!#kCA?jQ3=Q!#4|%!vI'V!#5P:dO2S?l!#kC~!#kCR?W!#kCj?X!#kCPgO2S?mO2Q?mp+022!#kCQ?a!#kC0N!#kC,N!#kC,?_!#iV5!+eW$!#kC,?neQ?n!#kC+?[Q!#HT$!#CT+2Q?]Q6p!sA$!s>,!#kM/?]Q?\!#kE?cO2S?o!#6?%p!#6?-q!tu6Q!tu'S?rQ?o!#kM+4nO2Q>V!#kJ8?s!#kJ0?qQ?p!#k?1?qQ?rO2S?t!s4$o!#mO%S?u!#k?,!s3$!#k?+?q!#k?'?p!#7q%v!se'vO2S?w!#k7/!tF$!#k7,?wQ?v!v`$o!$7S-!#k7,?o!s[$tQ?s!#k7'!tx$!s@$s!#k7:AQ?l!#k7&?xp+03D!#k7'?l!w3&y!w3/!%hX+3RO1O1S?{Q?lQ?s!#k<&?xQ?y!#GJ$Q7`f{!#k<,!t0&!#k<'?zO1Q?{!#k<0E!#k<'?Z!#MO0|!tI,S!tI%}!#kA0E!#kA$?|Q?}!#kA2C!yc0fO2S?~!uV%@0Q44Q@0!u\-@!#KF,T!t9$@2Q?~Q?s!#kF7@1O1Q@2!#T&$CQ@0!#kF3?m!z7%!#LP7!'?a$3Q1dg04d;p+03hQ4n!#DS/hO2S@3!#6%-@3!#6%:jO2S@4!#6%O5Q3TQ3UQ3V!,Fz&!,G?'^Q!,Fk$Q!,Fd8!+jo&!+j`$f!s632!s6&4af2!,F8-O4!'/[`!,BG1]O1S@5O2S@6!#70%Q!,BG]Q@6!'YS0!srC!'Z^[3t!'1_&@7Q8U!t9/!szUg00M`S@8!t,$tO2!u:$!#:8&!t\A4o!t\$n!'1w'!,Cz$!'1[V43Q1Wf2Q7S!#@f$!z^$f2O2S@9!,B,$f!,An$R_S@:f3O!'[E$Q1W!#ZY+!zs/!#;W3!'1j'!,AV-3mO2S@;!#<1$+03JQ@;p!+?H&Vp+028O6!#;l@O!/Qa'mQ1R!#]/+@3!#3-%!,66$@<!$K<$Up!#s|/If1!,#VL47O6S@=p+03i!#aP5iO2S@>!tD&?O2S@@p+03gp!#u4%1a!+XP%@?!t~$f!'3W$3G!+px$Wf0Q@4!vf%012]Q3=Q@!,W;/@>!#3B:kO2S@A!#3BG!x^&!':mT!':2+!'9qZ8S!'9f1!+w-O8VQ1fQ!'8t$8W!'8l$!y|5!+`,,3n!yk%Kp+01W!#BLB!yV&@@O2f0O6g04ej!#<i5FQ@>O4S@B!#<l$@C!sJ&@BQ!,o$2@=O3O3S@D!z#+5g04gMS@E!t#6GQ@4O4!sk4!z[M8O6S@FO3O3!yf%!,43$!y{'Hf1O2Q37f1Q@AO2O2O1Q@E!t=^9O6S@GO3!s~$!uH8!+/R+3lO2S@H!#@A%f2O2f0!tl0Jf3!tl%3Q@;!tlg<O6O!,Om$83!t80Lf5!t8%5!tl,oO2S@I!tE,1}f5O2f1Q6~O4i2e2_H!zH$ei2f3H!,Qr%f!'sw$n20010!s#$12!s/&i2g2H!,,T$g!#N#$g04hkQ@CQ@DO2ef4O6f3f>O>!,4o'!#4A%f1Q@=Q!#3>-O7p!&Hb%!$%g,Jf!{?$jQ1!$+=$f5f4g00VfS@JQ1HQ1w!vF%Q15O2O1S@KQ@KQ1=Q1!/[:$!/bi'f!tO,!$oi+M!t+%m!uW$7Q1Wf0!tC$O2O2i2h2lo!uK$hO2i2i2t!+]\$iO2i2j1O!s3$jQ@FQ@J!t=?!$+6+L!xEN:O6p+03l!ti2I!#64'h!s-&ip+03h!tR$!tI4!$,T+KQ@Gp+03kp+03i!sy0H!sy,p!}T$83!sh,!wP-Q@Fp+03jp!$/f&G!sk$p!#9W&G!,@_$bQ3=Q!#Cd%!#7t&4!#7t1@H!#7gL!#S'=!#@M?t!#@M/!#6|@S@L!t:$Wf0!+kX$1!s;$M!v?%L!+o]B!#~w&O:!$2?&!vY1!{03O7!yC$W!u~$mQ!,B@$S@NO2S@Of8!#N`$!#3;/!sM&1O2S@P!~4$Q@P!#3G+3L!w;$!&'d/@!&'d2@I!#H@Q!wA3!#GO%lf2Q4a!#GFb!#G@'!,eN$@Q!#;w/Q!'Oz+jH!#FQN8U!tFBqQ7lQ@!'xv'7O6!#DtYVQ1ff3Q37f1!#=8$Q8Y!#D?C!x=%O!x=&6O2S@RO2!#7F'42O2S@SQ@Rf5!'O8BQ6~O4!#:,8JQ@;!#9x%Q@PO2e!~>&!#7I%Q1SQ@OQ19Q1cf5f1O1p+03M!,I%$!u3-UQ1FQ10Q!/l750Q1YO5Q!/l251O4!#3D+Np!%#]&O!#5QIf2!#5N$op+03m!}4%7!/9HB!t9$f3O7Q!-140Q33p!$%Y%1WQ@SQ!-0`$!u|$D!#<aYf4O6!#P|$8!$<3~!$<3'Pp+03!y2$?f5OB!vz,Rp+03Qp+03S!u1K6!vz$43p+04!xb$PO7!sw,!$:0$f<!stK7O6!#J9444!#yK%O2!{6$!ts$O7g04jlS@T!$B`hf9p+04@!v3$p+03T!$B]W48p+047p+04!v5$5!v5'40p!#?{&fp+03ep!$Cs/bp+03ap+03`p+03_p+03^p+03Vp!$CF&!~D$T!$B]~!$B]Af>!$BZ$4H!$BZ_!+ZAD!$2z&>i!$>x1hO2S@U!s;140O2S@!$5>'!$<s,`!$A%&@!&T--44O2S@X!t:3!s\+!%s2'@Y!$3T14!+Im$!sY5\!sY+Z!$?V+!xq$O2S@[!uS9!sd+f!sd+\!s;,nO2S@!+i+53^!sT+^O4S@_!t;,2O2S@`!t5<b!s_+a!s;,jO2S@b!w8-!$D~$!$7`G!sk+g!t$+c!s;,oO2S@d!sT6_!sT+eO4S@f!u7,3O2S@g!t5<!%sT&S@h!w_3@!w_1?=!sO&iO!$D,=45!#3\'S@j!$D#:!tM+e!tM+k!tM3B!y-:]!sY+!'W3-41O2S@!+g@;3a!s\+!'W,+!#Xk$!'W,,?<!wo-!$:p$WQ!$A6$VQ!/eo0S@pO3i2k5Henv1pB112ki2l5KHenv!s5$li2m2K!02S$mi2n5Hsse!01P$ni2o4Hwok!s4$oi2p4!s]+pi2q4Hap!02g$qi2r5Hroom!s5$rp+04:!#>$8!uM$0!#Ev$q!#>3:!sK&!vK$r!#>>-Op!#>C&P!#9LI!sq&2O!#>F$!#71$np+03M!#>FHO!sh&3O2!#>N:!$~H%!ys+!{3$s!#>[f!tJ&4O2!#>c~!#>c4!#>E$!|m$!tQ&5O2!#>k-!zW$Rp!#:4$!uAO6!wO'4p!#=e,!t#,T!t+$f=!s|Q7O2O6Q@jp!#?t%3RO7g04lEg04l`S@t!vT$!vO~Vp+04!%1K$0f8O2S@uO@!{h$9Q1G!s>&9O2Q@q!#v\%!#?z3f1O4S@vQ1f!-9v$p+04E!#NY$!vK%Eg04n=S@wO2Q!-:5$1sQ5>O1S@xO2S@yO!#`g20f2f8Q3QQ1GQ@uO2!/q:%!tI58O4!tF0C!tF/CQ!tA$!t-%S@z!#iH%!sl59!sl2D!sl/D!sl/Q!#C@j!vx&;!#DL$Cp+04Bp+03W!#CHX;p+04:p+049p!#CW&4!yk+jp+03!#Xm$p!#CWHYp+03Xp!$_w&!/:{~!/:{B!vH&@O2!#CP%K!#CP~SQ@i!#:`+kO2S@{!#CB$@gQ@!$^v-47O2S@|!s\'!#?,%!#<O+!$LH$!#>o$!'^8-49O2S@~!#=P8@!&8d$SA0Q@mQ@nO4SA!&2z+45O2SA!u7'!#=j&p!#pb%A3Q@lO4SA!$Yr$A5!#ABA@b!t:&6Q@`Q@aO4SA7Q!#D%'!#C`&!uH,!,;=$@^!t,%8!sE/!#@2/8!#@2'O2SA9!tL:!#G9$SA:!t53EO2SA;O2Q@WO4SA<Q!#Fw'!#F\&p!#h,%A=Q@ZO4SA>!#?8+Z!#?8%YQ27f!'eg,O3f0!~Z7;!~Z2G!~Z/G!~Z0!sM/H!sM/H!sM,!#3#r?!#3#$Gp+04Fp+03[!#3#X?p+04>p+04=p+04<p!#O]-!#?>$m!vu$p!#dJ&!#3;@]p!$k}&^!td$!#3#~!#3#HD!#3#'O!#3#~SQ@eQ@d!~r&|Q@c!~:/;O2SA?!{R4!#3I$SA@!{R3HO2SAAO2Q@hO4SA!'38-4=O2SAC!|L9A!'zZ$SADQA2Q@kO4SAEQ@~QA1!}T%F!~[C!'t6$SAGQ@[Q@\O4SAH!tJ,:O2SA!'2X&A6!u,3GO2SAJO2!#3<%K!#Kw=<O2SAL!#{h$AMO2SANO2SAO!uN:!#Lt%A!'1r24IO2SAQO2Q@YO4SA!%U<+48O2SA!sj'A:Q@V!#3@%T!~t,^!~t&]Q27fD!~t2!~3+J!~3/K!~3,p+04QfA!,Sz$2Q!0YC5AO4O1f6!#3g6BO4!#4$8C!#4$$!$&W&g00bXSAUg00d5SAV!sV4DO4SAWO1SAX!tv%AX!#B,,=O1SAYO2SAZ!#4[&!t$-eOSA[Q!sd%\!#Il$A\g004iSA]!si$B!t>9^O2SA_!sx1@:g00hISA`O1g00ilSAa!t&&b!t&&bQA`!s[+2Q!0X@5!t+$cO1!sH%g00nGSAd!sM7!sJ&!$H2&A^!ut&^Q!ua37`Q!0Vs5!t8$e!tg&e!%WX6!s%'!,Of-!s$'SAf!u?,g011?SAg!tu>2g012^SAh!uAEg014:SAi!u$9j!u]&j!#9u,!t+$5XSAk!tPB74SAl!sJB8QSAm!sJB9oSAn!sJB;PSAo!udH<nSAp!ud9q!ud&q!ud/9Q15g01>KSAr!s]7Q3~!sH%?hSAsQAq!+RY$1DQ!,54%n!#}>&20000!#L/%2g01@ESAt!u&HAaSAu!sJ,Q!0_U5!u7$vO3SAw!u<&w!}O&9:O2SAx!}G51DZSAy!s}-!sf%z!zd&zQ!}&1!s^,F7SA{!s^4|!tF&|Q!t;&!-9B%5QAcg01GmSA}!-96$WQ!se0!uD6EO4O3Q!~t<EO4SA~O!#Nn'O!$,M'!t>%^!$k;$1!$6`&X!wh%JfSB0!ss%g01LCSB1!tH82O2!tJ$~!ss$s!#3@6EO4QA}O2SB2!xV'Q3B!xY1Q!tq$!#qz%!-PQ$M^SB3!y\8!tx-Q!ts-O<SB4!tsEB2!#7%%!z/5!tT3Q31!#yH&!#Dy%!->P,!#4E'QO1O1SB5!$Mg$i2s1cpB012sSB6Q32!t`%Q!0b2%g01QVSB7!{283SB8!{[%37!uV'8!'}8%!#:g9!{i$O2!s$Q!#FsrF!#<a$Np+04Mp+03b!#FsXFp+04Ep+04!#Us$p!#G//5p!#S'-4!tA$!#o\+op!#G>4!#S0+e!td$!#Fs~!#FsHKO!#Fs&V!#Fs~SQ@\Q@[!#Fs$!#BW'>O2SB9QAG!s;/BO2SB:!#EE3`!#C^$B;!#C^2OO2SB<O2QA6O4SB=!sr/DO2SB>!#F?9!&bo$SB?!sV,<O2SB@QAPO4SBA!s>,@O2SBB!sh4!&cz$SBCQASQA:O4SBDO4O4SBE!#GdAA!#id%BFQACQADO4SBG!t>,AO2SBH!t>4!&f<%BI!uz3NO2SBJO2QA0O4SB!#Gu>C!$sq&BLO2SBMO2SBN!v@:!+DF$SBO!t>3PO2SBPO2QA@O4SBQ!u0,?O2SBR!sp4!#L]$SBS!#L`&SB!#H',e!#H'%dQ27fK!#Sy2!#C>'UQ!#FS5FO4O1SBU!#:_$BU!#CZ31DQA[!s`7GO4SBVO1SBW!#;|$BW!#:T<!sS$XO2SBY!t,1@:QA`O1QAaQ!ss%Z!ss&Z!#F@C!sz$[!#A?&Q!#F;5G!#F;3B!#I1%BX!#F;I!t3$!#I$%B\Q!#Ec-Q!#E^5!t@,2Q!#EY5!t_5!#ET5!tA$]!tv&]!#ET/Q!#EO5!tA0l!sEAm!sEAn!sEAo!uFGp!uF9!#JS%B^!#E62Q!#E15G!#E1&QAsQB^!#E+HQ!#E#5!tn6!#DzA!t{$_O3SB`!u$&`Q!#Do4Q!#Dj/!sV%a!y;&aQ!{J1!sY+{!sY4b!t1&b!#De3B[Q!#D`LHO4SBcO3SBd!}8=!sK$eO2SBf!#Di9BX!#Di5!#Bo'Q!#D_5H!#D_H!tI$g!#Db%h!#Db<Be!#C40!#D]5G!#D]9Q!#DX5!tl4Bh!#DX<!tJ3!#DX$!#Cw5Q!#Cr5G!#Cr$i!#Cr2i!#Cr@G!#CrW1!#7@C!w6$jO1SBk!zR&kQBfO!#6v;!sQ$!++;%Bl!#6v0Bg!#6_>H!#6_4e!{:&e!#6_I!t{$m!tK&m!#6_CH!#6_@H!#6_F!tA$n!tv&n!#6_CH!#6_@H!#6_@H!#6_@H!#6_@H!#6_F!uF$o!uF&o!#6_FH!#6_/o!#6_\H!#6_@!#4D$p!ti&p!#6HD!sV$q!x|&q!zt2!yz+d!sw&d!#664g!#66MI!#Sp@IO4SBrO!#Sp:Be!#6,RI!#6,HI!#Sf's!#6&=r!#6&CH!#6&M!ti4Bs!#6&=r!#6&]H!#6&$t!#6&2t!#6&@H!#6&T!#RtrJ!#Rt$Rp+04Qp+03f!#RtXJp+04Ip+04Hp!#sa&!$#g'!#~~,!$CW1!#S0;!#r}+i!td$!#Rt~!#RtHOO!#Rt&Z!#Rt~SQA6QA!'3`$QB:QB;!#Qs-FO2SBu!#Ma3!#SK$SBv!#NS2SO2SBwO2QAGO4SBx!sr/HO2SBy!#OM8AS!sx&zQBBQBCO4SB{QB>QBA!#R'$|!#riB!'}f$SB}QBHQBIO4SB!'4$+4EO2SC!'4$&B!'ow24RO2SC1O2!#Rd$C2!#Qr=G!#Qr&C3O2SC4O2SC5!tb:|!tb%C!#t%3TO2SC7O2QBSO4SC8!tw,CO2SC!$#T&BOQA?!#R>$C:!#Qa+i!#Qa%hQ27fO!#Qa;!#@e7JO4O1SC;!#8l$C;!#7`<J!#4|$!#@~9!t%6K!t%%<!t%&<!#Q2CKO4SC=!#AQ>K!#;`3!tw6!sm$>!#:l$C>!#AhI!s[$!,$]%C?!#AhCK!#Ah@K!#AhF!tA$@!tv&@!#AhCK!#Ah@K!#Ah@K!#Ah@K!#Ah@K!#AhF!uF$A!uF&A!#AhFK!#Ah-CA!#Ah\K!#Ah@!#@55!t{$BO3SC!$;d%CC!#B#C!sV%D!y;&D!|9&C>!{}1!sa+{!sa4!$>?%CE!#BA3C=!#BAMLO4SCFO3SCG!}e=!sK$HO2SCI!#BJ9C>!#BJRL!#BJH!tI$J!#BM$CK!#BM<CH!#BMCK!#BMM!tl4CK!#BM<!tJ3!#BMOKO4O3SCL!#BM1CL!#BM@K!#BMU1!#6jHL!#6j$M!zZ&M!#6j0CJ!#6S>L!|K4C!$7o%CH!#6<I!x`$N!tK&N!#6<CL!#6<@L!#6<F!tA$O!tv&O!#6<CL!#6<@L!#6<@L!#6<@L!#6<@L!#6<F!uF$!$qs%CP!#6<FL!#6</P!#6<\L!#6<@!#3q$Q!ti&Q!#5}D!sV$R!x|&RQCIO!#5u5C!$?:%CG!#5c4J!#5cMM!#P~@MO4SC!/8C,!#5Z2H!#5ZRM!#5ZHM!#P~&CT!#5W=S!#5WCL!#5WM!ti4CT!#5W=S!#5W]L!#5W$U!#5W2U!#5W@L!#5WR!#P|rN!#P|$Vp+04Up+03j!#P|X!#}['4Lp+04Kp!$Ed-!$D{,!$Q86!#Q85!$E7,mp!$~D%!#P|~!#P|ESO!#P|&^!#P|~SQAGQB9!#P|%uQBv!#P0-JO2SC!+Ij3!#QS%SCW!#M]2!&op$B;O4SCX!so/LO2SCY!#NT8B!&+?$SCZQB>QB?O4SC[QByQB{O4O4SC\!#{~B!&g4%C]QC0QBFO4SC^!tJ,IO2SC!&3o&B}!u&3VO2SC`O2!#QZ$Ca!#Py=!&gj'CbO2SCcO2SCd!tb:?!tb&e!t>3!&h%$BOO4SC!$ky,GO2SC!$ky&C6QBR!#QB%h!#Pv+m!#Pv%lQ27fS!#Pv7!#@4@N!#@4$!'<?%Ci!#OxC!tt$j!#@K>O!#:Z3!#8S5!sm$k!#9f%k!#@bI!s[$!#l/%Cl!#@bCO!#@b@O!#@bF!tA$m!tv&m!#@bCO!#@b@O!#@b@O!#@b@O!#@b@O!#@bF!uF$!#m&%Cn!#@bFO!#@b/n!#@b\O!#@b@!#?/5!t{$oO3SC!#jy%C!#jyD!sV%!#jy%Cq!#Ox&k!#:\%1!#A%0!#Ox0!sa$r!t9&r!#A;4j!#A;MPO4SCsO3SCt!#AA<!sK$uO2SCv!#AD:k!#ADRP!#ADH!tI$w!#AG%x!#AG=u!#AGCO!#AGM!tl4Cx!#AG=u!#AG]O!#AG$y!#AG2y!#AG@O!#AGS!{W%Cw!#5j>P!{b4Cu!y~&u!#5SI!ww$!$HG%Cz!#5SCP!#5S@P!#5SF!tA${!tv&{!#5SCP!#5S@P!#5S@P!#5S@P!#5S@P!#5SF!uF$!$KJ%C|!#5SFP!#5S/|!#5S\P!#5S@!#30$}!ti&}!#5<D!sV$~!x|&~QCvO!#545Ct!sw&t!#4z4w!#4zMQ!#O7@QO4SD0O!#O7;u!#4qRQ!#4qHQ!#O7&D1!#4n<!tg$!#4n@P!#4nM!ti4D1!#4n<!tJ3!#4nOPO4O3SD2!#4n1D2!#4n@P!#4nP!#O5rR!#O5$Zp+04Yp+03n!#O5X!#yt'4Pp+04Op!#O:&Jp+04Ap!%>M-!$mF2!#OI6!$MB'!%A>$n!#O5~!#O5HWO!#O5&b!#O5~SQB;QB:!#O5$CVQC!%<^/NO2SD3!#N>3!#Od$SD4!#Kq2[!yJ$BvO4SD5!so/PO2SD6!#Lh8B!'E0%D7QByQBzO4SD8QCYQC!&T4$D9!#O5ABH!sg&:QC_QB}O4SD;!tJ,MO2SD<!#M?&]!u&3!#<L$BFO4SD=!#O2=!-YN'D>O2SD?O2SD@!t_:R!t_&A!t;3!&ke$C6O4SDB!tq,KO2SD!$p2&CeQC9!#OV$DD!#O2'41!#O2$40Q27fW!#O22!#NK7R!#;[-!#?\4S!#9k3!#7d5SO4SD!#om%DE!#?sI!s[$F!#9u$DF!#?sCS!#?s@S!#?sF!tA$!#c$%DG!#?sCS!#?s@S!#?s@S!#?s@S!#?s@S!#?sF!uF$!#lD%DH!#?sFS!#?s-DH!#?s\S!#?s@!#>@5!t{$IO3SD!$t&%DJ!#@2C!sV%K!y;&K!#>~%DE!#9o%1!#NH=!sa%L!t9&L!#@L3!{q6S!#>K$!#@`ITO4SDMO3SDN!#@f<!sK$OO2SDP!#@i9DE!#@iRT!#@iH!tI$Q!#@l%R!#@l=O!#@lCS!#@lM!tl4DR!#@l=O!#@l]S!#@l$S!#@l2S!#@l@S!#@lQ1!#5q:T!{i4D!#th%DO!#5ZI!wj$T!{E&T!#5ZCT!#5Z@T!#5ZF!tA$!$\r%DU!#5ZCT!#5Z@T!#5Z@T!#5Z@T!#5Z@T!#5ZF!uF$V!uF&V!#5ZFT!#5Z/V!#5Z\T!#5Z@!~{%W!ti&W!#5CD!sV$X!x|&XQDPO!#5;5DN!sw&N!#5%3!~L%!#4mIU!#NO@UO4SDYO!#NO:DO!#4dRU!#4dHU!#NO'Z!#4a=Y!#4aCT!#4aM!ti4DZ!#4a=Y!#4a]T!#4a$[!#4a2[!#4a@T!#4aN!#NMrV!#NM$^p+04]p+042!#NMX!#wE'4Tp+04Sp!#NR&Np!$ti4Bp!#NaC!$Hs+5p+042!#NM~!#NMH[O!#NM&f!#NM~SQBvQB!,G`$QD3QD!%br/RO2SD\!#K43!#N|$SD!#LI3!%&[$CWO!sl0TO2SD^!#L$9!&zn%D_QCYQCZO4SD`QD6QD8O!%b5DC!'l8$SDaQD<QC]!tD/QO2SD!%c5&D!%Fl3^!ty$!#Nz$c!#ND=S!%G{,!tS:!#QT&d!t23!#ti$Ce!te/OO2SD!/MA&DAQCg!#N\%f!#N8+5!#N8%4Q27f[!#N84!#>~5V!#953!#7-5WO4SDg!#8A%g!#?=I!s[$h!#9?%h!#?=CW!#?=@W!#?=F!tA$i!tv&i!#?=CW!#?=@W!#?=@W!#?=@W!#?=@W!#?=F!uF$!%9N%Dj!#?=FW!#?=/j!#?=\W!#?=@!#=b5!t{$kO3SDl!u$&l!#?TD!sV$!$g4%Dm!#Mq&g!|E&1!#Mq>!sa$!#xP%Dn!#MqFW!#MqOXO4SDoO3SDp!#@0<!sK$qO2SDr!#@3:g!#@3RX!#@3H!tI$s!#@6%t!#@6=q!#@6CW!#@6M!tl4Dt!#@6=q!#@6]W!#@6$u!#@62u!#@6@W!#@6O!yv/D!%@c%Dq!#59I!wI$!/>`%Dv!#59CX!#59@X!#59F!tA$!%@E%Dw!#59CX!#59@X!#59@X!#59@X!#59@X!#59F!uF$x!uF&x!#59FX!#59/x!#59\X!#59@!~Z%y!ti&y!#4zD!sV$!#zw%DzQDrO!#4r5D!$+0%Dp!#MP4s!#4LMY!#MP@YO4SD{O!#MP;q!#4CRY!#4CHY!#MP'|!#4@={!#4@CX!#4@M!ti4D|!#4@={!#4@]X!#4@$}!#4@2}!#4@@X!#4@L!#MNrZ!#MN$bp+04ap+046!#MNX!#u^'4Xp+04Wp!#MS&Rp!$oC4!%CM6!#Mb1!$EE+9p+046!#MN~!#MNH_O!#MN&j!#MN~SQCWQC!+}T%D\QD!#KB/VO2SD!-Un3!#M}%SE0!#JG2c!yJ$D4!#MN0XO2SE1!#K;8By!sr&2QD6QD7O4SE3QD^QD`!#MNF!-WH%E4QDbQD:!tD/UO2SE!$mu&Da!ty3b!ty$C]O!&/T>W!#MKD!%A[%E!$ng3!'Mu$D!+=~-4SO2SE!uH'DdQDCQCeO4SE8!#MK+9!#MK%8Q27f_!$na:!#6b5ZO4SE9!#7u$E9!#>qI!u2$:!#8s$E:!#>qC[!#>q@[!#>qF!tA$;!tv&;!#>qC[!#>q@[!#>q@[!#>q@[!#>q@[!#>qF!uF$<!uF&<!#>qF[!#>q-E<!#>q\[O!#M+R!t{$=O3SE!$rU%E>!#?0C!sV%!$rP%E?!#=|<!t'$@!|=&1!#MC=!sx%!$og%EA!#MCF[!#MCO\O4SEBO3SEC!t}=!sK$DO2SEE!#?~9E@!#?~R\!#?~H!tI$F!#@%$EG!#@%<ED!#@%C[!#@%M!tl4EG!#@%<!tJ3!#@%O[O4O3SEH!#@%1EH!#@%@[!#@%M1!#50@!w%$I!zs&I!#50C\!#50@\!#50F!tA$!#}_%EJ!#50C\!#50@\!#50@\!#50@\!#50@\!#50F!uF$K!uF&K!#50F\!#50/K!#50\\!#50@!~:%!$$W%EL!#4qD!sV$!$rR%EMQEEO!#4R5E!${#%EC!#4@3!}c%!#4+I]!#L{@]O4SENO!#L{:ED!#3{R]!#3{H]!#L{&EO!#3x=N!#3xC\!#3xM!ti4EO!#3x=N!#3x]\!#3x$P!#3x2P!#3x@\!#3xJ!#Lyr^!#Ly$fp+04ep+04:!#LyX!#t2+\p+04[p!#L~&Vp!$k@4!%=R6!#M51!$C1+=p!&KU$!#Ly~!#LyFcO!#Ly&n!#Ly~SQD4QD!/&s%D~QE!-sK-4ZO2SEQ!#Iu3!%g&%ER!#Iu2!'dt$D]!#Ly0\O2SE!#L;:Y!sr&TQD^QD_O4SEUQE1QE3!#LyED!&R;$SEVQE5QDa!tD/YO2SEW!sR&E!$Dk3!#;`$D:!#Ly?[!#LyCD!$lK%EX!t/3!/%<$D!0Aa-4WO2SE!$m~&E6QDeQDAO!&TI+4=!#Lv%<Q27fc!#Lv7!#>78^O4SE!%e]%EZ!#>7C_!#>7@_!#>7F!wr$[!#93%[!#>7C_!#>7@_!#>7@_!#>7@_!#>7@_!#>7F!uF$\!uF&\!#>7F_!#>7/\!#>7\_O!#LAR!t{$]O3SE!%e{%E^!#>ND!sV$!'UH%E_!#=B<!t'$`!{]&1!#LA>!sx$a!tP&a!#LAF_!#LAO`O4SEbO3SEc!t}=!sK$dO2SEe!#?D:`!#?DR`!#?DH!tI$f!#?G%g!#?G=d!#?GC_!#?GM!tl4Eg!#?G=d!#?G]_!#?G$h!#?G2h!#?G@_!#?GK1!#4Q:`!#4Q@`!#4QF!we$!$#r%E!$#rD`!#4Q@`!#4Q@`!#4Q@`!#4Q@`!#4QF!uF$!$#r%E!$#rG`!#4Q/!$#r]`!#4Q@!}[%!$|2%Ek!#4:D!sV$!$|,%ElQEeO!#3s5Ec!sw&c!#Kb4f!#3MMa!#Kb@aO4SEmO!#Kb;d!#3DRa!#3DHa!#Kb'n!#3A=m!#3AC`!#3AM!ti4En!#3A=m!#3A]`!#3A$o!#3A2o!#3A@`!#3AH!#K`rb!#K`$jp+04ip+04>!#K`X!#rD+`p+04_p!#Ke&Zp!$gk4!%866!#Kt1!$@D+Ap+04>!#K`~!#K`HgO!#K`%52!#K`~SQD]QD!0Wd%EQQE!+vt-4^O2SEp!#H\3!&TP%Eq!#H\2!/>N$E0!#K`0`O2SEr!#IP96!sr&sQE1QE2O4SEtQESQEU!#K`F!&`v%EuQEWQE!tD0]O2SE!,qJ&EV!ty3!/KC$Da!#K`?_!#K`D!/NJ$SEw!t/3l!v&%6!tb/[O2SE!+>o&EXQE7QDd!#K`-A!#K`%@Q27fg!$?}5!#=X4b!#=X@c!#=XFcO4SE!$+-%Ey!#=XCc!#=X@c!#=X@c!#=X@c!#=X@c!#=XF!uF$z!uF&z!#=XFc!#=X/z!#=X\cO!#K'R!t{${O3SE!%$6%E|!#=oD!sV$}!#=o%}!#<c<!t'$~!{$&1!#K'>{O3SF!&I&$QF0!#K'Fc!#K'OdO4SF1O3SF2!t}=!sK$3O2SF4!#>e:~!#>eRd!#>eH!tI$5!#>h$F6!#>h<F3!#>hCc!#>hM!tl4F6!#>h<!tJ3!#>hOcO4O3SF7!#>h1F7!#>h@c!#>hI1!#40:d!#40F!wD$8!z<&8!#40Cd!#40@d!#40@d!#40@d!#40@d!#40F!uF$!$%h%F9!#40Fd!#40-F9!#40\d!#40@!}:%:!ti&:!#3qC!sV%!%sa%F;QF4O!#3R5F2!sw&2!#3@3!|c%!#3+Ie!#Jb@eO4SF<O!#Jb:F3!~{Se!~{Ie!#Jb&F=!~x><!~xDd!~xN!ti4F=!~x><!~x^d!~x%>!~x3>!~xAd!~xG!#J`rf!#J`$np+04mp+04B!#J`X!#p'+dp+04cp!#Je&^p!$c~4Rp!#JtC!$=V+Ep+04B!#J`~!#J`HkO!#J`&6!#J`~SQE0QD!/%o%EpQE!-<B-4bO2SF!&y+3!#K7%SF!&y+3!,AN$ER!#J`0dO2SFA!#HP9^!sr&BQESQETO4SFCQErQE!-<|FE5!sd&DQEvQEV!tD/aO2SF!/,Z&Eu!ty3n!ty%4!#J`?c!#J`CE7!tP&!&->250!t/%!%^B/_O2SF!,Rf&EwQEYQE6!#J`-E!#J`%DQ27fk!#J`5!#=74f!#=7FgO4SF!%-:%FH!#=7Cg!#=7@g!#=7@g!#=7@g!#=7@g!#=7F!uF$I!uF&I!#=7Fg!#=7/I!#=7\g!#JAS!t{$JO3SF!$/Y%FK!#=ND!sV$L!#=N%L!#<B<!t'$MO2O!#=m5!#=E/!sx%!$zn%FN!#JAFg!#JAOhO4SFOO3SFP!t}=!sK$QO2SFR!#>D:M!#>DRh!#>DH!tI$S!#>G%!%rp=FQ!#>GCg!#>GM!tl4F!%rp=!tJ3!#>GOg!#>G$!%rp2F!%rpAg!#>GG1!#3g@!v{$!%+G%FV!#3gCh!#3g@h!#3g@h!#3g@h!#3g@h!#3gF!uF$!%+|%FW!#3gFh!#3g/W!#3g\h!#IxA!|q$!&f,%FX!#3PD!sV$Y!#3P%YQFRO!#315F!&%,%FP!#Ix4S!~cNi!#Ix@iO4SFZO!#Ix;Q!~ZSi!~ZIi!#Ix'[!~W>Z!~WDh!~WN!ti4F[!~W>Z!~W^h!~W%\!~W3\!~WAh!~WE!#Ivr!3%1$5!s'$1p+04F!#IvX!#nA+hp+04gp!#I{&bp!$`N4!%/26!#J21!$:S+Ip+04F!#Iv~!#IvHoO!#Iv&:!#Iv~SQERQEQ!#Iv$F?QF@!#F--fO2SF]!#I&3!&NV%F^!#Fr2!2\K$Eq!#Iv0hO2SF_!#Gf9!/Mi$SF`QErQEsO4SFaQFAQFC!#IvFW!sd&bQFEQEu!tD/eO2SF!1Si&FD!ty3!{E%EV!#Iv?g!#IvD!$<J%F!%-Z25!~[%E!+}F-4cO2SF!%-Z&FFQExQEX!#Iv-I!#Iv%HQ27fo!&Om;!#<n4jO4SFf!#7j%f!#<nCk!#<n@k!#<n@k!#<n@k!#<n@k!#<nFkO4SF!%0X%Fg!#<nFk!#<n/g!#<n\k!#IWS!t{$hO3SF!$/n%Fi!#=,D!sV$j!#=,%j!#;y<!t'$!%zlF!sx%!%,j%Fl!#IWFk!#IWOlO4SFmO3SFn!t}=!sK$oO2SFp!#={:!%{$Sl!#={H!tI$q!#=~%r!#=~=o!#=~Ck!#=~M!tl4Fr!#=~=o!#=~]k!#=~$s!#=~2s!#=~@k!#=~E!#30;l!#30@l!#30@l!#30@l!#30@l!#30F!xd$!%uN%Ft!#30Fl!#30/t!#30\l!#HxA!|:$!%~5%Fu!~qE!sV$!%05%FvQFpO!~R6F!%7q%F!%7q4!{c%!~+Jm!#Hx@mO4SFwO!#Hx;o!}{Sm!}{Im!#Hx'!&,z=!tg$!}xAl!}xN!ti4F!&,z=!tJ3!}xPl!}x%!&,z2F!&,zAl!}xC!#Hvr!+V+$56p+055p+04J!#HvX!#lW+lp+04kp!#H{&fp!$\K4!%&Z6!#I21!$7i+Mp+04J!#Hv~!#HvHsO!#Hv&>!#Hv~SQEqQE!-:B$QF]QF!1u=-4jO2SFz!#Er3!#IM$SF{!#Er2!/mF$F@!#Hv0lO2SF|!#Ff9S!sr&}QFAQFBO4SF~QF_QFa!#HvF!-@?%G0QFcQF!/rJ-4iO2SG!%'K&F!1j425!1PM$Eu!#Hv?k!#HvD!-A=$SG2!t/3!/tA$FF!tb/gO2SG!%{l&FdQFGQEw!#Hv-M!#Hv%LQ27fs!#kn5!#<74n!#<7@o!#<7@o!#<7@o!#<7@o!#<7FoO4SG4!#9S$G4!#<7Fo!#<7-G4!#<7\o!#HAS!t{$5O3SG6!u$&6!#<NC!sV%!4j:$QG7!#;B<!t'$8O2O2!#HAA!sx%!$+W%G9!#HAFo!#HAOpO4SG:O3SG!&w|=!sK$<O2SG=!#=D9G8!#=DRp!#=DH!tI$>!#=G$G?!#=G<G!$&;Do!#=GM!tl4G?!#=G<G!$&;^oO4O3SG@!#=G1G@!#=G@o!#=GC!~g<p!~gAp!~gAp!~gAp!~gG!xC$!%/j%G!&xSGp!~g0!&xS]p!~gA!{q%B!ti&B!~PE!sV$!-$F%GCQG=O!~16G!%8B%G;!}w4!{B%!}cJq!#Gx@qO4SG!+xj,!}Z3<!}ZSq!}ZIq!#Gx&GE!}W>!%2-Dp!}WN!ti4GE!}W>!%2-^p!}W%F!}W3F!}WAp!}WA!#Gvrr!#Gv$:p+059p+04N!#GvW!#jW+50p+04op!#G{&jp!$Xa4!$}W6!#H21!$5#+Qp+04N!#Gv~!#GvHw!#Gv'B!#Gv~SQF@QF!&e8$QFzQF{!#D--nO2SGG!#Dr3!#HM$SGH!#Dr2!-ns$F^!#Gv/50O2SGI!#Ef9!-\1%GJQF_QF`O4SGKQF|QF~!#GvEF!/Jd%GLQG1QFb!u2/mO2SG!08p&G!%Lx25!0'n$FD!#Gv?o!#GvCF!,qK%GN!t/3!,,9$F!$}&/kO2SG!+/@&G2QFeQFF!#Gv-Q!#Gv%PQ27fw!#Gv5!#;n4r!#;n@s!#;n@s!#;n@s!#;nFsO4SG!#{~%G!&~,Gs!#;n/!&~,]s!#GWS!t{$QO3SGR!u$&R!#<,D!sV$!0,'%GS!#:y<!t'$TO2O2!#GWB!sx$!&4?%GU!#GWFs!#GWOtO4SGVO3SG!'jS=!sK$XO2SGY!#<{:T!#<{Rt!#<{H!tI$Z!#<~%!$#r=GX!#<~Cs!#<~M!tl4G!$#r=!tJ3!#<~Os!#<~$!$#r2G!$#rAs!#<~A!~F<t!~FAt!~FAt!~FG!wz$!'mN%G]!~FGt!~F0]!~F]t!#G6A!{P$!%,t%G!%,tD!sV%!%,t%G_QG!'jo7G!$4f%GW!#G64Z!}BNu!#G6@uO4SG`O!#G6;!'jTSu!}9Iu!#G6'a!}6>`!}6Dt!}6N!ti4Ga!}6>`!}6^t!}6%b!}63b!}6At!}6?!#G4rv!#G4$>p+05=p+04R!#G4X!#hm'54p+053p!#G9&np!$U54!$y'6!#GH1!$2=+U!td$!#G4~!#G4H{!#G4'F!#G4~SQF^QF!+Lh$QGGQG!0X<-52O2SGc!#D03!',u%G!$-x3?!yJ$F{!#G404O2SGe!#D|9!/fm%GfQF|QF}O4SGgQGIQG!0XvFF!1ES%GhQGMQG!%GD-51O2SG!-<r&GL!ty3!-,M$Fb!#G4>53!#G4D!$xV%Gj!t/3!+t{$G2!#G4-oO2SG!-=Z&GNQG3QF!$xV/U!#G4%TQ27f{!#G45!#;M4v!#;M@w!#;M@w!#;MFwO4SG!$,5%Gl!#;MFw!#;M/l!#;M\w!#FmS!t{$mO3SG!#{u%Gn!#;dD!sV$o!#;d%o!#:X<!t'$pO2O2!#FmB!sx$!&/T%Gq!#FmFw!#FmOxO4SGrO3SGs!t}=!sK$tO2SGu!#<Z:p!#<ZRx!#<ZH!tI$v!#<]%w!#<]=t!#<]Cw!#<]M!tl4Gw!#<]=t!#<]]w!#<]$x!#<]2x!#<]@w!#<]?!}}<x!}}Ax!}}G!wY$!%'t%Gy!}}Gx!}}0y!}}]x!#FLA!{/$!%'?%Gz!}fE!sV$!1EL%G{QGuO!}G6Gs!sw&s!#FL4v!|yNy!#FL@yO4SG|O!#FL;t!|pSy!|pIy!#FL'}!|m>|!|mDx!|mN!ti4G}!|m>|!|m^x!|m%~!|m3~!|mAx!|m=!#FJrz!#FJ$Bp+05Ap+04V!#FJX!#gA'58p+057!#FO&52p!$Qa4!$tm6!#F^1!$/i+Y!td$!#FJ~!#FJGp+01!+zJ'5J!#FM~SQF{QF!-L8%GcQG!#bk-56O2SH!0,H3!#F|%SH1!#CI2!+x+$GH!#FM08O2SH!#D=:!&1t%H3QGIQGJO4SH4QGeQGg!#FMEG!$R1%H5QGiQGL!tD/5O2SH!'%l&G!,;A25!,9r$G0!#FM?7!#FMCG!%C%%H7!t/3!+}R$GN!tb/3O2SH8!tb'jQGOQG2!#FM-Y!#FM%X!2s3%@!#FP5!#;24z!#;2@{!#;2F{O4SH!$&}%H!%0VG{!#;2-H!%0V]{!#F1S!t{$:O3SH!#z-%H;!#;IC!sV%!'|M%H<!#:=<!t'$=O2O2!#F1A!sx%!&0R%H>!#F1F{!#F1O|O4SH?O3SH@!t}=!sK$AO2SHB!#<?9H=!#<?R|!#<?H!tI$C!#<B$HD!#<B<HA!#<BC{!#<BM!tl4HD!#<B<!tJ3!#<BO{O4O3SHE!#<B1HE!#<B@{!#<B=!}\<|!}\G!w8$F!z0&F!}\G|!}\0F!}\]|!}\A!zf%!'2b%HG!}EE!sV$H!}E&HQHB!|~7H!+'w%H@!|l4!z7%!|XJ}!#Eh@}O4SH!,l<%!|O7A!|OS}!|OI}!#Eh&HJ!|L>I!|LD|!|LN!ti4HJ!|L>I!|L^|!|L%K!|L3K!|LA|!|L;!#Efr~!#Ef$Fp+05Ep+04!0R^X!#es+5<p+05;p!#Ek&6p!$NQ4!$p]6!#Ez1!$,Y+]!td$!#Ef~!#EfKD!#Ef'N!#Ef~SQGHQG!$%h$QH0QH!0D@-5:O2SH!/aZ3!#F=%SH!/aZ25!0RN$Gd!#Ef0<O2SH!+ig9F!+>s%HOQGeQGfO4SHPQH2QH4!#EfF!0TQ%HQQH6QG!,C1-59O2SH!+j5&H5!ty3!-dw$GL!#Ef?;!#EfD!0UO$SHS!t/3!-d?$G!-{i-57O2SHT!tb'7QGkQGN!#Ef-]!#Ef%\!#Ef%D!#Ef5!#:i4~!#:iE!#LR$4SH!$$p%HU!#:lE!s[&!#:o,U!#:o[!sr&!#EPP!u++VO3SH!#xK%H!'41D!sV%!'41%HX!#:$;!t-+YO2O2!#EVB!s{$Z!tS&Z!#EVE!v^'!#<#Kp+01AO4SH[O3SH\!u-@!sN$]O2SH^!#<6:Y!#<6Q!s}&O!#<9D!tO+_!#<?%`!#<?=]!#<?B!vF'!#<BI!tu8H`!#<E=]!#<E\!zv'3SHa!#<H2a!#<H?!{X+O!#<K6!}eE!v~$!+l^%Hb!}eJA!}e0b!}e`A!#EYA!zc$!%|R%Hc!}KE!sV$d!}K&dQH^!}%7H!&5Z%H\!#EY4_!|XQB!#E\?!sH&SHeO!#E_;]!|OVB!|OLB!#Ee'f!|L>e!|LGA!|LQ!tr4Hf!|L>e!|LaA!|L%g!|L3g!|LDA!|L9!#Eoqp!5t{$p+05Jp+05Ip+04^!#ErX!#eC'5@p+05?p!#Ew&:p!$LM4!$mY6!#F-1!$+?+a!td$!#Er~!#ErKH!#Er'R!#Er~SQGdQG!$%x$QHLQHM!#B&->O2SHh!#Bn3!$I3%Hi!#Bn2!2:s$H1!#Er0@O2SHj!#Cb9!+70%HkQH2QH3O4SHlQHNQHP!#ErF!1ZZ%HmQHRQH!'gH-5=O2SH!/?t&HQ!ty3J!ty$Gh!#Er??!#ErD!/Ak%H!0dO25L!v&%7!tb/;O2SH!&%I&HSQH8QGj!#Er-a!#Er%`!#Er%H!%7&;!#:l7CO4SH!$#V%Hq!#:lID!#:l-!s~9DO4!#;'_D!#EjVDO4SHrO3SH!#wi%Hs!#;ED!sV$!-?J%Ht!#:6?!t-$uO!#>h/!#Ej8!s{$v!tS&v!#EjID!#EjREO4SHwO3SHx!u-@!sN$yO2SHz!#<A:u!#<AUE!#<AK!tO${!#<D%!',V=Hy!#<DFD!#<DP!tu4H!',\=!tP3!#<DR!,Ic$H!',_2H}!#<DC!,If9!}BCE!}BEE!}BbE!#EGA!z@$~!{S&~!}$EwO3SI!z@$WQI0QHz!|^7H!'91%Hx!#EG4{!|5QF!#EGCFO4SI!wC$!|+9y!|+VF!|+LF!#EG&I!,SM=!tm$!|%DE!|%Q!tr4I!,SI=!tP3!|%SE!|%$I3!|%2I3!|%DE!|%7!#EEu!-UE$5Np+05Mp+04!,RLX!#dz+5Dp+05Cp!#EJ&>p!$J^3!$k$7!#EY1!$':+e!td$!#EE~!#EEKL!#EE'!,RO~1SQH1QH!0H-%HhQHi!#AU-BO2SI4!#BA3!$Hn%I!#b>3O!yP$HM!#EE0DO2SI!++I9G!$H8%I7QHNQHOO4SI8QHjQHl!#EEEH!&D^%I9QHnQHQ!tD/AO2SI!,TN&Hm!ty3N!ty%5!#EE?C!#EECH8!tP&!,UF25!'ln$HS!tb/?O2SI!+-#&HoQHTQH7!#EE-!,Pp%4d!#EE%L!#EE2!#:I=G!#:IDG!#:IaH!#DeVHO4SI=O3SI!$$T%I!'2$D!sV%!'2$%I?!#9T?!t-$!'2'F!s{%!%%?%IA!#DeIH!#DeRIO4SIBO3SIC!u-@!sN$!|&$!'24:I@!#;_UI!#;_K!tO$!'2:%I!'2:=ID!#;bFH!#;bP!tu4I!'2@=ID!#;b`!,;R$I!'2C2IH!#;bC!,;U7!|2@I!|2A!y0%!&$9%II!{pE!sV$J!{p&JQI!',#7I!',#%I!',#4IF!z}QJ!#CUCJO4SIKO!#CU:ID!ztVJ!ztLJ!#CU'L!zq>K!zqGI!zqQ!tr4IL!zq>K!zqaI!zq%M!zq3M!zqDI!zq5!#CSuK!#CS$Rp+05Qp+04!,C'X!#b[+5Hp+05Gp!#CX&Bp!$Gg4!$gG5!#Cg2!$%#+i!td$!#CS~!#CSKP!#CS'!,C-~1SQHMQH!/z-%I4QI!#_f/FO2SIN!#@O3!'wx%I!,j[25!2pL$Hi!#CS0HO2SIP!#AC9!,mD%IQQHjQHkO4SIRQI6QI!'yRFH!+G:%ISQI:QH!/zh-5EO2SI!$#&&I9!ty3!&$Q$H!2@,?5G!#CSDT!tP&U!t/3T!t/%o!tb/CO2SI!+tx&I;QHpQHS!#CS-!,Bb%4h!#CS%P!$$f5!#997K!#BEVLO4SIWO3SI!&+:%I!&+:D!sV%!&+:%IY!#8D?!t-$ZO!#BEE!s{$!',{%I[!#BEIL!#BERMO4SI\O3SI]!u-@!sN$^O2SI_!#:O:Z!#:OUM!#:OK!tO$`!#:R%!$zA=I^!#:RFL!#:RP!tu4I!$zG=!tP3!#:RR!,+q$I!$zJ2Ib!#:RC!,+t5!{f=!xd%!#|q%I!#|qD!sV%!#|q%IdQI!-396QI!%+@%I]!#Ay4`!zYQN!#AyCNO4SI!#|q<I^!zPVN!zPLN!#Ay'!#|q=I!#|qGM!zMQ!tr4I!#|q=I!#|qaM!zM%!#|q2I!#|qDM!zM3!#AwuO!#Aw$Vp+05Up+04!,3~X!#_5+5Lp+05Kp!#A|&Fp!$Cx4!$bt6!#B30!#}+,m!td$!#Aw~!#AwKT!#Aw'!,4%~1SQHiQH!3K`%INQIO!#>/-JO2SI!#|k3!#BN%SI!#|k3!,4%$I5!#Aw0LO2SI!#|k9HN!sr&kQI6QI7O4SIlQIPQIR!#AwF!1$e%ImQITQI9!tD/IO2SI!#|k&I!$BV3!1+,$Hm!#Aw?K!#AwD!%M$%I!#|k3!,3i$I!,ao-5GO2SI!#|k&IUQI<QHo!#Aw-!,3c%4!4WK&T!#|k;!#AUD!+}d$I!#|z%Iq!#9+C!sm9PO4SIrO3SIs!#9F%s!#87?!sV$tO!#AlE!s{$!%~[%Iu!#AlIP!#AlRQO4SIvO3SIw!u-@!sN$xO2SIy!#:B:t!#:BUQ!#:BK!tO$z!#:E%{!#:E=x!#:EFP!#:EP!tu4I{!#:E=x!#:E`!+wN$I|!#:E2|!#:EC!+wQ3!{4=!xb%!&~a%I}QIy!zP7I!+57%Iw!#A:4z!z#QR!#A:CRO4SI!-M7<Ix!yvVR!yvLR!#A:&J0!ys>~!ysGQ!ysQ!tr4J0!ys>~!ysaQ!ys$J1!ys2J1!ysDQ!ys1!#A8uS!#A8$Zp+05Yp+04!+~%X!#\r+5Pp+05Op!#A=&Jp!$?>4!$^F6!#AL1!#xw'!&Pa$n!#A8~!#A8KX!#A8'!+~+~1SQI5QI4!#A8%hQI!#x^/NO2SJ2!#>43!3Ue%J3!#>42!+~+$IO!#A80PO2SJ4!#?$9!1>r%J5QIPQIQO4SJ6QIjQI!#x^FI!+X7%J7QInQI!#vz/MO2SJ!$zu&I!#x^3!+,[$I9!#A8?O!#A8CI!'cd%J!#]:3!+}o$I!2lG-5KO2SJ!#zB&IoQIVQI;!#A8,5!+}i%50!#A8%X!#A8;!#@ID!+p@$J!''B%J;!#7C?S!#4S$!#@CA!t79!+cn$J!+,@%J<!#@ZIT!#@ZRU!t6%=!u?@UO4SJ>!#9\;!s[9TO4!#9sUU!#9sK!tc$?!#9v%@!#9v<!u/$!#9vCT!#9vP!tu4J@!#9v<!tP3!#9vR!xz&A!#9v2A!#9vC!+im1!zF3J=!yu&=!yu4!vx%!y^MV!#@9CVO4SJB!y[<J>!yDVV!yDLV!#@9'C!yA>B!yAGU!yAQ!tr4JC!yA>B!yAa!~,&D!yA3D!yADU!yA/!#@7uW!#@7$^p+05]p+05!+okX!#[2+5Tp+05Sp!#@<&Np!$:04!$Xc6!#@K1!#u[+5p+052!#@7~!#@7K\!#@7'!+on~1SQIOQI!#X~$QJ2QJ3!#<G-RO2SJE!#=33!#@f$SJ!'0'3!#g8$I!#uB1TO2SJG!#>#9!$91%JHQIjQIkO4SJIQJ4QJ6!#@7F!#sp%JJQJ8QI!#uB/QO2SJK!sR&J!%<a3!$f~$IS!#@7?!+okDI!'~O%J!%^B3!+ok$I!#uB/OO2SJ!&#'&J9QIpQIU!#@7-!+oh%54!#@7%\!#@75!#?%M!+ba$J!',4%JN!#?%IW!#?%RX!#8ICXO4SJO!#8I<O!#8IUY!#8IK!+Zu'JP!#8I<!u/9YO4SJQ!#8cFX!#8cP!u44JP!#8c=Q!#8c`!+[@$JR!#8c2R!#8cC!+[C/!wz1Q!wzVZ!wzLZ!wz+S!wzSZO4SJT!wzGY!wzQ!u44JS!wz>T!wzaY!wz%!'2V2JU!wzDY!wz,!#=]u[!#=]$bp+05ap+05!+_zX!#WW+5Xp+05Wp!#=b&Rp!$4:4!$P{6!#=q1!#qA+9p+056!#=]~!#=]K`!#=]'!+_}~1SQIiQI!#q$%JEQJ!&Y--5VO2SJ!,~'3!#>4%SJ!,~'25!+_}$J3!#=]0XO2SJX!#;M9P!sr&YQJ4QJ5O4SJZQJGQJI!#=]F!#q$%J[QJKQJ!$m1/UO2SJ!,0Y&JJ!ty3!+_}$I!#q$@!+_}DI!#q$%J!,1Q25!+_}$J!#rd/SO2SJ!,1O&JLQJ:QI!#q$-5!+_z%58!#=]%`!#=]1!#S>A[!#S>W\!#6YK\!#6Y%!#6VR!t0%!#6SC\!#6SP]!u-L!+KW&!#6r<!u-9]!u-3!#71R!+JJ$J_!#712_!#71C!+JM,!vO=]!vOQ^!vOL^!vOZ^!vOc]!vO%`!vO3`!vOD]!vO'!#:Xu_!#:X$fp+05ep+05!+MYX!#Qx,\p+05[p!#:]&Vp!$+s4!$H$6!#:l1!#ja+=p+05:!#:X~!#:XKd!#:X'!+M\~1SQJ3QJ!$F0$QJVQJ!,iN-5ZO2SJa!#7T3!#jH&!&nU3!+M\$JF!#:X0\O2SJc!#8H9!#jH&dQJGQJHO4SJeQJXQJZ!#:XEJ!$bV%JfQJ\QJJ!tD/YO2SJ!-7^&J[!ty3!+K,$J7!#:X?!+M\DJ!#kr&!%i+3!+M\$J!%i_/WO2SJ!&1-&J]QJMQJ9!#:X-!+M\%5<!#:X%d!#:X1!#4o8_!#4oP`!#4oK`!#4oY`!#4ob!+7$$Jj!#4o2j!#4oC!+7''!tEWa!tE%k!tE3k!tEDa!tE%!#64uc!#64$jp+05ip+05!+8,X!#JO,`p+05_p!#69&Zp!#yo4!$<=6!#6H1!#`^+Ap+05>!#64~!#64Kh!#64&6!+80~1SQJFQJ!&\]$QJaQJ!&\Z-5^O2SJ!3'n3!#6c%SJ!#w[3!+80$J!,Q505`O2SJ!3'`9J!#a9&oQJXQJYO4SJpQJcQJe!#64FK!sd&qQJgQJ[!tD/]O2SJ!+9N&Jf!ty3!+80$JJ!#64?!+80DJ!%Ys%Js!t/3!+80$J!,-U-5[O2SJt!tb'hQJ^QJL!#64-!+80%5@!#64%h!#641!~eScO4O!%#$2!saJd!sa$!#34B!'xt%!t/We!t/HeO4O1!#4;ug!#4;$np+05mp+05!'y`X!#D2,dp+05cp!#4@&^p!#ms4!y/$!#4O@!#W<+Ep+05B!#4;~!#4;KlO2SJu!#4>%!'yf~1SQJWQJ!,7}%JlQJ!#kQ/bO2SJv!}:4!&jL%J!+BD25!'yf$Jb!#4>0dO2SJx!~-:!%Ga%JyQJcQJdO4QJnQJp!#4;F!'{=%JzQJrQJf!tA/aO2SJ{!uX'!+G@25n!tv%[!#4;?!'ycDJ!'{s%J|!t/26!'yc$J!%gB/_O2SJ}!tb'sQJiQJ]!#4;-!'yc%5D!#4;%l!#4;2!~ORg!~OHhO4O1g04oa!{D~!s0$:Hzrd_!~'$!s3%i!s3&!}='Fp+01o!0Xm45C!w\,fO2SJ~O!0Xz$p+063!|E,iO2SK!#A1$p!6O3%!682%g051Q!0>aZK0O6!t:$5CQJ~!#7+&J!0>i~!0>i,!v9$1o!ua%K0OBg053Bp!6>a&hO2Q1!xm8jO4!13=+!#Ht8kO4SK1QK!$@m%!sQ%!,eC4!sQ+2QK2O3SK!sT%Wg0555SK4!sV<5Q44QK5Q1YO2O2SK6Q1W!-]^8!sY&O1SK7QK7O2SK8O2SK9O2!1=S%K1!0p?$K3QK9!s:'2!s:&6QK8!1-[-5hO2SK!2%{$SK;!#vw%K:O!0zB85!8nd&!#u<&!s+%SK<Q3AQ3BQ@xO2SK=Q!7R#'@!%CF%1DQ@!$OH'SK>!s/'?!7Q/%!7QW$@x!7QW+pB012FSK@!7QQ/!sk,pB1!sF$A!tI&9:O2SKB!tI,!~,$!tI%Ax!tI,C!s/'D!tI09:!tI5E!tI0!sk,!tI'F!tI&AYO2SKG!tI,AY!tI,ZO2SKH!tC'!7T]&KJ!tL0AY!tL5K!tL1Z!tL3L!0iX4f4Q3RO1SKMQKIf7!s3&NQKCf:!s3&OQK>!{O$!0n<`y!s2'!7L;&9!zR$PO2O!6_QMWf0!5J'$!s_$2!0h#$f0Q!|9829O4!0nn&i2t!6uj%!1,0$ti2u!s7&!0h'$ui2v!s7&!tQ%v!0h<:!sD%i2w!sU&!1#I$w!sl'x!s=&5!s7$x!t<'y!s=&7!s7$yQK6eQK;QK<QK=QK?QK@QKAQKBQKDQKEQKFQKGQKJQKKQ!x#7Q!wx$Q!wq$Q!wj%@LQ@Mf0!~e<!v,%!0qw/!7Mu$u!ufG!u[/!uP/!uE%!#<Z$g056XSKQp!6N&&kO2f2!#7u~!#7u-G!#:4&66QJuOBQ1fQ!0MU~!6O'$3p+067!#;q+mO2!0MU3p!6@Z%!0MX&!0MA06!&C~%44!s3$!0?W-!}x00!#J[uoO2SKR!vR$p+065p+05!'XPX!#KG,lp+05kp+05gp!#Jw&!#gB1!#{06!$9{1!#X4+Mp+05J!#J^~!#J^J24!#Ws'!'XS~1SQJmQJ!2'S15fO2SK!#GL-!$6$%K!2aN-5jO2SKU!#Gx3!557%K!+gH26!'Xq$Jw!#Jy0lO2SKW!#Hl9!%M=%KXQJxQJyO4SK!0Hf+!#>`$Z!s[4!/x<%K[QJnQJoO4SK\!#KSF!'96%K]!t0,eO2SK^QJz!u$/iO2SK!6Qx3J!,[d%K`!un3!'Yf$Jq!#Kq?!'YfDJt!t/&!,]v26!'Yf$J|!ts/gO2SKb!sj4!%ms%KcQJ}QJsO4SKd!#L,+!'Yz%5!7o6%24!#L,1!#5;~!#5;$5!#4H$KRO@!#FM'p+06:!t4&g058ESKe!#9l60O4O1O3g059bSKf!ty~!ty$6!tf%!tG$!#7-522!#7-<=!#7--=!#7-~!#7-223O2!u-'69p+05!'G]X6!sl$1p+060p+05op!#70&jp!#h94!#w[6!#7?1!#Z|+Qp+05N!#7'~!#7'K8!#7''!'G`~1SQJwQJ!'fO$QKUQK!+S<-5nO2SK!0rU3!#7Z%SK!#t&26!'G`$KT!#6e/60O2SKi!#3`9!$1z%KjQKZQK!s1$kQKWQKY!#66F!0Q$%KlQK_QK!6_u-5mO2SK!0r%&K!$1W26!'G`$J!3j^?5!'G`DJ}!tP&!5;V26!'G`$K!0S>-5kO2SK!0s1&K!0x;+5cO2SKpQJ|!#Zp-!'Gm%5P!#5i%8!#5i-!}b%!%\C&!t?$!#W?&!#4Q82!#4Q$Q!#4L~!#4L$9p+06=!~P%!#4L65!#4L<@!#4L-@!#4L=!1Ap+!s/~!s/?!7:=$!s/?f!7$z'2Mp+06Qg05;>SKq!03&8p+02GO4SKrO1fAQAaQKrO1!#Yq82GO4!#Y`82GO4!#]7'~!sG%!#`w@2GO4!$9&$B!t8;!,Ll4!s@&f@f?!,$V5!sD'8f>f7f6!'/H5!u:+n!sb;5f=!%dX8!s^%t!s@:g05<[SKs!{G;!sL$5g05>9SK!sk9f3O5f2OHO4!x21!zT&Qg05?VSKuO2SKvg05A7SKwf<!%/,E!w1%f:f;f4f9f1f0O!0r8%!:2y;!t`%!9`/%f=f<f;!:3++OAQ1fg05BTSKx!~4?!}^9M!t',<O<!sq%D0SKy!sq8!~xP!vN$Kv!t/%:f9O?!t,%EOSKzg05G1SK{!t}RGO7SK|O1Q3!0}{'!#3@%Q3!1Qp$Q33!#34%pB012DSK}QK|O3!#3F$!s$%i2z2p!sF%zO2i2{2!7|$%{O2i2|4pad!s6%|O2i2}4pad!#\j$}!s|&!7Tu&!t4'3!s-&!2?@&5O2i2~2t!1Oq$~O2i302tipB013!76|&6!s-&7!s-&8!s-&9!s-&;!s-&<!s-&:!#Blu7!#Bl$>!#7S&5!'C=X!#SZ+6!|,$3p!#Bq&np!#vj4!$+;6!#C$1!#v~+U!td$!#Bl~!#BlK<!#Bl'!'C@~1SQKTQKS!#Bl%gQK!#ra-62O2SK!-/M3!#CC%SL!'aS26!'C@$KV!#Bl04O2SL!-/M9J!+&6%L2QKWQKXO4SL3QKiQKk!#BlEK!#u#%L4QKmQK!$&&-61O2SL!-/M&Kl!ty3!'C@$K`!#Bl>6!'C@DK!$NN%L!-/M26!'C@$K!,c6-5oO2SL!uH'KnQKbQKc!#B_-!'C@%5T!#B_%<!#QJ/1!#?/h1!#?e~!#?e$Op+06SQ!#?`>IO4SL8!#?`&L8!#?`;I!#?`;I!#?`SI!#?`?I!#?`;I!#?`?I!#?`CI!#?`;I!#?`?I!#?`;IO4Q!#?[?IO5Q!#?V8I!#?V9O!#?V%SQKuO2SL9Q!#?LJI!#?LWI!#?L?Q!#?GVO!s~,!#?G$Q!#?BiOQL9!t&%!#?B&QKzQ!#?8SIO7SL:!#?8'K}QL:!#>l0pB!#>f$!s-${!s-&|!s-&!#>PM!s-$~!s-%!#>DVQ!#3n~!#3nkPp+06T!#3n?JO4SL;O1fBQAaQL;!#3n;J!#3n;J!#3nSJ!#3n?J!#3n;J!#3n?J!#3nCJ!#3n;J!#3n?J!#3n;J!#3nBJ!#3n;J!#3n9P!#3n%T!#3n%<!#3nKJ!#3nWJ!~n$B!#3nnP!s~,!#3npPQL<!t&%!#3n_JO7SL=!#3n/=!#3n~!#3nZ!#K+u!1C@$6Bp+06Ap+05!'GwX!#g[+68p+067p!#K1%62p!$Pn&hp!#w3/!#K@@!#w8+!&BD$!#K+~!#K+K!'Gw'6!'Gw~1SQKVQK!1_R%K~QL!'e:-66O2SL>!#H$3!#K[$SL?!#H$2!'Gw$Kh!#K+08O2SL!/F}9KZ!sr&AQKiQKjO4SLBQL1QL!-,XFK!'H]%LCQL5QK!1Yu-65O2SL!3h?&L4!ty3!'7f$K!-SS?6!'GwDK!,bH%LE!t/3!'Gw$K!7>x-63O2SL!3iK&L6QKoQKa!#K+-!'Gw%5!'Gw%2!'Gw3!#>3~!#>3d!uo$V!#>3?LO4SLGO1fDQAaQLG!#>3;L!#>3;L!#>3SL!#>3?L!#>3;L!#>3?L!#>3CL!#>3;L!#>3?L!#>3;L!#>3BL!#>3;L!#>39R!#>3%V!#>3%H!#>3KL!#>3WLf@f?fD!#>3nR!s~,!#>3pRQLH!t&%!#>3_LO7SLI!#>3/I!#>3~!#>3T!#3]~!#3]cSp+06W!#3]?MO4SLJO1fEQAaQLJ!#3];M!#3];M!#3]SM!#3]?M!#3];MO4fA!#3];M!#3]CM!#3];M!#3]?M!#3];M!#3]BM!#3];M!#3]9S!#3]%W!#3]%K!#3]KM!#3]WMfAf?fE!#3]nS!s~,!#3]pSQLK!t&%!#3]_MO7SLL!#3]/L!#3]~!#3]R!#Jbu!1Z{$6Fp+06Ep+05!'LsX!#oQ+6<p+06;p!#Jg&6p!$Bt4!$tf+!#Jv;!$2o+]!td$!#Jb~!#JbK!'Ls'6!'Ls~1SQKhQK!$>v$QL>QL!43C-6:O2SLM!#G^3!1cR%L!+P426!'Ls$L!-+Z06<O2SL!1XP9K!,=B%LPQL1QL2O4SLQQL@QLB!#JbF!19Z%LRQLDQL!tD09O2SL!sR'L!3|w26!'Ls$Kl!#Jb?!'LsDK!1i8%LT!t/3!'Ls$L!-+Z-67O2SL!$F,&LEQL7QKn!#Jb-!'Ls%5!'Ls%2D!#Jb~!#Jb>!#=zOUp+06Y!#=z?OO4SLVO1fGQAaQLV!#=z;O!#=z;O!#=zSO!#=z?O!#=z;OO4fC!#=z;O!#=zCO!#=z;O!#=z?O!#=z;O!#=zBO!#=z;O!#=z9U!#=z%Y!#=z%W!#=zKO!#=zWOfCf?fG!#=znU!s~,!#=zpUQLW!t&%!#=z_OO7SLX!#=z/X!#=z~!#=zL!#3L~!#3LZVp+06Z!#3L?PO4SLYO1fHQAaQLY!#3L;P!#3L;P!#3LSP!#3L?P!#3L;PO4fDf@!#3L9P!#3LCP!#3L;P!#3L?P!#3L;P!#3LBP!#3L;P!#3L9V!#3L%Z!#3L%Z!#3LKP!#3LWPfDf@fH!#3LnV!s~,!#3LpVQLZ!t&%!#3L_PO7SL[!#3L/[!#3L~!#3LJ!#J@u!'QA$6Jp+06Ip+05!'QAX!#ne+6@p+06?p!#JE&:p!$V14!$fJ6!#JT1!$:C+a!td$!#J@~!#J@K!'QA'6!'QA~1SQL0QK!-+:%LMQL!+3,-6>O2SL!/hy3!#Jo%SL!$Su3!'QA$L?!#J@0@O2SL!/hy9K!$af%L_QL@QLAO4SL`QLOQLQ!#J@EL!-+:%LaQLSQLC!tD/=O2SL!$b~&L!-vQ26!'QA$L4!#J@?!'QADL!-+:%L!25I26!'QA$L!4XI-6;O2SL!0a1&LTQLFQL!-+:-5!'QA%5!'QA%2H!#J@~!#J@5!#=iOXp+06\!#=i?RO4SLeO1fJQAaQLe!#=i;R!#=i;R!#=iSR!#=i?R!#=i;RO4fFfB!#=i9R!#=iCR!#=i;R!#=i?R!#=i;R!#=iBR!#=i;R!#=i9X!#=i%\!#=i%f!#=iKR!#=iWRfFfBfJ!#=inX!s~,!#=ipXQLf!t&%!#=i_RO7SLg!#=i/g!#=i~!#=iD!#3;~!#3;QYp+06]!#3;?SO4SLhO1fKQAaQLh!#3;;S!#3;;S!#3;SS!#3;?S!#3;;SO4fGfC!#3;9SO4f8f?!#3;=S!#3;;S!#3;?S!#3;;S!#3;BS!#3;;S!#3;9Y!#3;%]!#3;%i!#3;KS!#3;WSfGfCfKf?!#3;lY!s~,!#3;pYQLi!t&%!#3;_SO7SLj!#3;/j!#3;~!#3;B!#Ivu!'Ur$6Np+06Mp+05!'UrX!#my+6Dp+06Cp!#I{&>p!$];3!$y=7!#J21!$95+e!td$!#Iv~!#IvK!'Ur'6!'Ur~1SQL?QL!02N$QL\QL!$Zn/BO2SL!7Bh3!#JM%SL!$[#3!'Ur$LN!#Iv0DO2SL!7BZ9L!+Y/%LnQLOQLPO4SLoQL^QL`!#IvF!43B$SLpQLbQL!-tx-6AO2SL!4$j&L!%-Q3!'Ur$LC!#Iv?!'UrDL!44@%L!44@26!'Ur$L!%4?-6?O2SL!5go&LcQLUQLE!#Iv-!'Ur%5!'Ur%2L!#Iv~!#Iv+!#=XO[p+06_!#=X?UO4SLtO1fMQAaQLt!#=X;U!#=X;U!#=XSU!#=X?U!#=X;UO4fIfE!#=X9UO4f8fA!#=X=U!#=X;U!#=X?U!#=X;U!#=XBU!#=X;U!#=X9[!#=X%_!#=X%u!#=XKU!#=XWUfIfEfMfA!#=Xl[!s~,!#=Xp[QLu!t&%!#=X_UO7SLv!#=X/v!#=X~!#=X<!#3&~!#3&H\p+06`!#3&?VO4SLwO1fNQAaQLw!#3&;V!#3&;V!#3&SV!#3&?V!#3&;VO4fJfF!#3&9VO4f8fB!#3&=V!#3&;VO4f5f>!#3&9V!#3&;V!#3&BV!#3&;V!#3&9\!#3&%`!#3&%x!#3&KV!#3&WVfJfFfNfBf>!#3&j\!s~,!#3&p\QLx!t&%!#3&_VO7SLy!#3&/y!#3&~!#3&:!#ITu!'[s$6Rp+06Qp+05!'[sX!#m5+6Hp+06Gp!#IY&Bp!$[c4!%#}5!#Ih2!$8#+i!td$!#IT~!#ITK!'[s'6!'[s~1SQLNQL!&$]$QLkQL!$Y>/FO2SL!-+p3!#J'%SL!-+p26!'[s$L!/a|06HO2SL!-+p9L!1Mz%L}QL^QL_O4SL~QLmQL!4V6FLS!sd%M0QLqQL!$}l-6EO2SM!%$n&Lp!ty3!'[s$LR!#IT?!'[sDL!$:j%M!-+p26!'[s$L!%C>-6CO2SM!-+p&LrQLdQLT!#IT-!'[s%5!'[s%2P!#IT~!#=GP^p+06b!#=G?XO4SM4O1fPQAaQM4!#=G;X!#=G;X!#=GSX!#=G?X!#=G;XO4fLfH!#=G9XO4f8fD!#=G=X!#=G;XO4f5f@!#=G9X!#=G;X!#=GBX!#=G;X!#=G9^!#=G%b!#=G$M5!#=GKX!#=GWXfLfHf!$&'%!#=Gh^!s~,!#=Gp^QM5!t&%!#=G_XO7SM6!#=G-M6!#=G~!#=G4!~q~!~qA_p+06c!~q@YO4SM7O1fQ!~q$7!~q<Y!~q<Y!~qTY!~q@Y!~q<YO4fMfI!~q:Y!~q$E!~q>Y!~q<Y!~q$A!~q:Y!~q<Y!~qCY!~q<Y!~q:_!~q&c!~q&8QKwf=!~qGY!~qXYfMfIfQfEfAf=!~qi_!s~,=!~qp_QM8!t&%!~q`YO7SM9!~q09!~q~!~q4!#I2u!'c-$6Vp+06Up+05!'c-X!#lI+6Lp+06Kp!#I7&Fp!$Z34!$~'6!#IF0!$6q,m!td$!#I2~!#I2K!'c-'6!'c-~1SQL]QL!/_N%LzQL!--+-6JO2SM!2mp3!#Ia%SM!+?P2!9-H%Ll!#I20LO2SM<!#Fz9!+}W%M=QLmQLnO4SM>QL|QL!--+FL!$|+%M?QM1QL!8/R-6IO2SM!$~t&M!%KW3!'c-$L!/_N?6!'c-DL!2kn%M!1Ge26!'c-$Lr!tb/GO2SM!2o|&M2QLsQL!%I\/!'c-%5!'c-%2T!#I2v!#=6Oap+06e!#=6?!uv$CO1fSQAaQMC!#=6;[!#=6;[!#=6S[!#=6?[!#=6;[O4fOfK!#=69[O4f8fG!#=6=[!#=6;[O4f5fC!#=69[!#=6;[!#=6B[!#=6;[!#=69a!#=6%e!#=6%DQKwf?!#=6F[!#=6W[fOfKf!$%-$?!#=6ha!s~,?!#=6oaQMD!t&%!#=6_[O7SME!#=6/E!#=6~!#=6+!~`~!~`8bp+06f!~`@\O4SMFO1fT!~`$F!~`<\!~`<\!~`T\!~`@\!~`<\O4fPfL!~`:\!~`$H!~`>\!~`<\!~`$D!~`:\!~`<\!~`C\!~`<\!~`:b!~`&f!~`&GQKwf@!~`G\!~`&<!~`P\fPfLfTfH!#Te%!~`fb!s~,@!~`pbQMG!t&%!~``\O7SMH!~`0H!~`~!~`+!#Hhu!'j^$6Zp+06Yp+05!'j^X!#k]+6Pp+06Op!#Hm&Jp!$X[4!$|16!#H|1!$5c'61!td$!#Hh~!#HhK!'j^'6!'j^~1SQLlQL!7]4%M:QM!+%$-6NO2SM!7`v3!#I?%SM!'8s26!'j^$L!-/`06PO2SMK!#FX9!%j`%MLQL|QL}O4SMMQM<QM>!#HhF!7``%MNQM@QM!%IL/MO2SM!$|z&M!%I;3!'j^$Lp!#Hh?!'j^DL!6-`%M!3W>26!'j^$M!-/`-6KO2SM!0Qb&MAQM3QLr!#Hh,6!'j^%6!'j^%2X!#Hhm!#<}Odp+06h!#<}?^O4SMRO1fVQAaQMR!#<};^!#<};^!#<}S^!#<}?^!#<};^O4fRfN!#<}9^O4f8fJ!#<}=^!#<};^O4f5fF!#<}9^!#<};^!#<}B^!#<};^!#<}9d!#<}%h!#<}%SQKwfB!#<}F^!#<}%>!#<}O^fRfNf!$$1$Bf>!#<}fd!s~,B!#<}odQM!vZ&!#<}_^O7SMT!#<}/T!#<}~!#HW^!~OPep+06i!~O@_O4SMUO1fW!~O$U!~O<_!~O<_!~OT_!~O@_!~O<_O4fSfO!~O:_!~O$K!~O>_!~O<_!~O$G!~O:_!~O<_!~OC_!~O<_!~O:e!~O&i!~O&VQKwfC!~OG!vu$f;f?!~OP_fSfOfWfK!#T2%!~Ofe!s~,C!~OpeQMV!t&%;!~O__O7SMW!~O0W!~O~~!#HFu!'rm$6^p+06]p+06!'rmX!#jq+6Tp+06Sp!#HK&Np!$W'4!$z76!#HZ1!$4U+5p+06!'rm~!'rmK2!'rm'6!'rm~1SQL{QL!-1Y%MIQM!'FP-6RO2SM!4Hd3!#Hu%SM!4HZ26!'rm$M;!#HF0TO2SMZ!#F69!%D>%M[QM<QM=O4SM\QMKQMM!#HFEM!$WP%M]QMOQM!%G0/QO2SM!${$&M!%Fw3!'rm$M!-1Y?6!'rmDM!-1Y%M_!t/3!'rm$M!1=5-6OO2SM!4J+&MPQMBQM!-1Y-6!'rm%6!'rm%2\!#HFd!#<lOgp+06k!#<l?aO4SMaO1fYQAaQMa!#<l;a!#<l;a!#<lSa!#<l?a!#<l;aO4fUfQ!#<l9aO4f8fM!#<l=a!#<l;aO4f5fI!#<l9a!#<l;a!#<lBa!#<l;a!#<l9g!#<l%k!#<l%bQKwfE!#<lF!vu$f=fA!#<lOafUfQf!$#4$EfA!#<lfg!s~,E!#<logQMb!t&%=!#<l^aO7SMc!#<l/c!#<lx!~>~!7Ru%6l!~>@bO4SMdO1fZ!~>$d!~><b!~><b!~>Tb!~>@b!~><bO4fVfR!~>:b!~>$N!~>>b!~><b!~>$J!~>:b!~><b!~>Cb!~><b!~>:h!~>&l!~>&eQKwfF!~>G!vu$f>fBf4f:!~>LbfVfRfZfN!#SW%!~>fh!s~,F!~>phQMe!t&%>f:!~>]bO7SMf!~>0f!~>w!#G|u!'}4$6bp+06ap+06!'}4X!#j,+6Xp+06Wp!#H%&Rp!$US4!$x=6!#H81!$3G+9p+06!'}4~!'}4K2!'}4'6!'}4~1SQM;QM!2T&%MXQMY!#D4-VO2SM!&qR3!#HS%SM!&qR3!'}4$MJ!#G|0XO2SM!&qR9L!-3o%MjQMKQMLO4SMkQMZQM!'$bFM!$Ux%MlQM^QM!%Dl/UO2SM!$y-&M!%D[3!'}4$M?!#G|?!'}4DM!2V7%M!&qR3!'}4$MP!tb/SO2SM!&qR&M_QMQQM!188-6!'}4%6!'}4%2`!#G|[!#<[Ojp+06n!#<[?dO4SMpO1f\QAaQMp!#<[;d!#<[;d!#<[Sd!#<[?d!#<[;dO4fXfT!#<[9dO4f8fP!#<[=d!#<[;dO4f5fL!#<[9d!#<[;d!#<[Bd!#<[;d!#<[9j!#<[%n!#<[%qQKwfH!#<[F!vu$f@fDf4f<!#<[KdfXfTf!#~7$HfD!#<[fj!s~,H!#<[ojQMq!t&%@f<!#<[\dO7SMr!#<[/r!#<[p!~,xkp+06o!~,@eO4SMsO1f]!~,$s!~,<e!~,<e!~,Te!~,@e!~,<eO4fYfU!~,:eO4f9fQ!~,>e!~,<e!~,$M!~,:e!~,<e!~,Ce!~,<e!~,:k!~,&o!~,&tQKwfI!~,G!vu$fAfEf4f=!~,LefYfUf]fQ!#R|%9!~,ek!s~,I!~,pkQM!#hp$fAf=!~,]eO7SMu!~,0u!~,o!#GZu!+26$6fp+06ep+06!+26X!#iA,\p+06[p!#G_&Vp!$S{4!$vC6!#Gn1!$29+=p+06!+26~!+26K2!+26'6!+26~1SQMJQM!3nk%MgQM!&v@/ZO2SM!'mh3!#H1%SM!'mh26!+26$MY!#GZ0\O2SM!'mh9M!+sH%MyQMZQM!s1$zQMiQM!&v@FM!$TH&{QMmQM!%BP/YO2SM!$w4&M!%B?3!+26$M!78i?6!+26DM!/~d%M!3Em26!+26$M_!tb/WO2SM!&z0&MnQM`QMP!#GZ-!+26%6!+26%2d!#GZR!#<JOmp+071!#<J?gO4SN0O1f_QAaQN0!#<J;g!#<J;g!#<JSg!#<J?g!#<J;gO4f[fW!#<J9gO4f;fS!#<J=g!#<J;gO4f5fO!#<J9g!#<J;g!#<JBg!#<J;g!#<J9m!#<J$71!#<J$N1QKwfK!#<JF!vu$fCfGf4f?!#<JKgf[fWf!#}:$KfGf;!#<Jdm!s~,K!#<JomQN1!t&%Cf?!#<J\gO7SN2!#<J-N2!#<Jh!}tonp+072!}t@hO4SN3O1f`!}t$3!}t<h!}t<h!}tTh!}t@h!}t<hO4f\fX!}t:hO4f<fTf8!}t<h!}t<h!}t$P!}t:h!}t<h!}tCh!}t<h!}t:n!}t&2!}t&4QKwfL!}tG!vu$fDfHf4f@!}tLhf\fXf`fT!#RI%<f8!}tcn!s~,L!}tpnQN4!t&%Df@!}t]hO7SN5!}t05!}tg!#G8u!+C:$6jp+06ip+06!+C:X!#hU,`p+06_p!#G=&Zp!$RK4!$tI6!#GL1!$1'+Ap+06!+C:~!+C:K2!+C:'7!+C:~1SQMYQM!9#X%MvQM!0az-6^O2SN6!#D43!-Tu%N!+z^26!+C:$M!&rL1`O2SN8!#E$9!+BT%N9QMiQMjO4SN:QMxQMz!#G8F!$Rp%N;QM|QM!%@4/]O2SN!$u:&M!%?{3!+C:$M!&rL@!+C:DM!4ej%N=!t/3!+C:$M!&rL/[O2SN!&v<&M}QMoQM_!#G8-!+C:%6!+C:%2h!#G8I!#<9N30p+074!#<9?!wN$?O1fbQAaQN?!#<9;j!#<9;j!#<9Sj!#<9?j!#<9;jO4f^fZ!#<99jO4f>fVf:!#<9;j!#<9;jO4f5fR!#<99j!#<9;j!#<9Bj!#<9;j!#<9830!#<9%4!#<9%@QKwfN!#<9F!vu$fFfJf4fB!#<9Kjf^fZf!#|=$NfJf>f:!#<9a!z6$!s~&N!#<9n30QN@!t&%FfB!#<9\jO7SNA!#<9/A!#<9`!}cf1p+075!}c@kO4SNBO1fc!}c$B!}c<k!}c<k!}cTk!}c@k!}c<kO4f_f[!}c:kO4f?fWf;f7!}c:k!}c<k!}c$S!}c:k!}c<k!}cCk!}c<k!}c:1!}c&5!}c&CQKwfO!}cG!vu$fGfKf4fC!}cLkf_f[fcfW!#Qn%?f;f7!}ca1!s~,O!}cp1QNC!t&%GfC!}c]kO7SND!}c0D!}c_!#Fnu!+Um$6np+06mp+06!+UmX!#gi,dp+06cp!#Fs&^p!$Ps4Rp!#G&C!$/u+Ep+06!+Um~!+UmK2l!#Fn'!+Uj~1SQMhQM!&nX%N6QN!,'^-6bO2SN!,DI3!#GE%SN!,DI26!+Uj$M!+1o06dO2SN!,DI9M!':<%NHQMxQMyO4SNIQN8QN:!#FnF!$Q@%NJQN<QM!%=p/aO2SN!$s@&N!%=_3!+Um$M!&nX@!+UmDM!&nX%N!,DI27!+Um$M!5Y\-6_O2SN!&rH&N=QM~QM!&nX-6!+Um%6!+Um%2l!#Fn@!#<$O3p+077!#<$?mO4SNNO1feQAaQNN!#<$;m!#<$;m!#<$Sm!#<$?m!#<$;mO4faf]!#<$9mO4fAfYf=f9!#<$9m!#<$;mO4f5fU!#<$9m!#<$;m!#<$Bm!#<$;m!#<$93!#<$%7!#<$%OQKwfQ!#<$F!vu$fIfMf4fE!#<$Kmfaf]f!#{@$Q!&#^%9!#<$`3!s~,Q!#<$o3QNO!t&%IfE!#<$\mO7SNP!#<$/P!#<$X!}R]!xR$8!}R@nO4SNQO1ff!}R$Q!}R<n!}R<n!}RTn!}R@n!}R<nO4fbf^!}R:nO4fBfZf>f:!}R:n!}R<nO4f6fV!}R:n!}R<n!}RCn!}R<n!}R:4!}R&8!}R&RQKwfR!}RG!vu$fJfNf4fF!}RLnfbf^fffZ!#Q;%B!#Q;%!}R^4!s~,R!}Rp4QNR!t&%JfF!}R]nO7SNS!}R0S!}RW!#FLukO2p+07!s'$1p+06!1L}X!#f},hp+06gp!#FQ&bp!$OC4!$pU6!#F`1!$-g+Ip+06F!#FL~!#FLJ!%IK$Yp+07!1M$~1SQMwQM!+AV%NEQN!,M8-6fO2SNT!#CH3!&jd%N!-W/27!y~$QN7!#FL0hO2SNV!#D<9!&jd%NWQN8QN9O4SNXQNGQN!,M8FM!$Oh%NYQNKQN!%;T/eO2SN!$qF&N!%;C27!#Ex$M{!#FL?!1M$DM!&Jp%N!,:g27!,7r$N!5Lx-6cO2SN!&nT&NLQN>QM}!#FL-!1M$%6!=Hz%30!#FL7!#;oO6!yZ$!#;o>30O4SN]O1fhQAaQN]!#;o:30!#;o:30!#;oR30!#;o>!t8$!#;o730O4fdf`!#;o8!sD$Df\f@f<!#;o8!u:%n!sb;8fX!#;o8!s^%t!s@;!#;o>30!#;o:30!#;o96!#;o%:!#;o%^QKwfT!#;oE!vu%fLfPf4fH!#;oJ30fdf`f!#zC$T!%|V'8!#;o^6!s~,T!#;oo6QN^!t&%LfH!#;o[30O7SN_!#;o/_!#;oP!}AT7p+07;!}A@1O4SN`O1fi!}A$`!}A<1!}A<1!}AT1!}A@1!}A<1O4fefa!}A:1O4fEf]fAf=!}A:1!}A<1O4f9fY!}A:1!}A<1!}AC1!}A<1!}A:!+Nl%7;!}A&aQKwfU!}AG!vu$fMfQf5fI!}AL1fefafif]!#P`%E!#P`&!}A]7!s~,U!}Ap7QNa!t&%MfI!}A]1O7SNb!}A0b!}AO!#F&uo!#F&$6p+075p+06!+p_X!#f9,lp+06kp!#F/&fp!$Mk4!$n[6!#F>1!$,Y+Mp+06!+p_~!+p_K3!+p_'7!+p_~1SQN7QN!-%P$QNTQN!-@<-6jO2SN!0a-3!#FY%SN!0a-27!+pA$N!,Xb06lO2SN!0a-9M!+Dl%NfQNGQNHO4SNgQNVQNX!#F&EN!$N8%NhQNZQN!%98/iO2SN!$oL&N!%9#2!;s[%N;!#F&?!+oLDN!&GF%N!0a-27!+oL$N!,Xb-6gO2SN!&j`&N[QNMQN=!#F&-!+o8%6!+o8%3!+o82!#;^L9p+07=!#;^?3O4SNlO1fkQAaQNl!#;^;3!#;^;3!#;^S3!#;^?3!#;^;3O4fgfc!#;^93O4fGf_!'T8$m!u:<n!sb;;f[!#;^93!#;^;3!#;^B3!#;^;3!#;^99!#;^%=!#;^%mQKwfW!#;^F!vu$fOfSf7fK!#;^K3fgfcf!#yF$W!%yN,7!#;^\9!s~,W!#;^o9QNm!t&%OfK!#;^\3O7SNn!#;^/n!#;^H!}0K:p+07>!}0@4O4SNoO1fl!}0$o!}0<4!}0<4!}0T4!}0@4!}0<4O4fhfd!}0:4O4fHf`!'Qt$m!u:<n!sb;<f\!}0:4!}0<4!}0C4!}0<4f4!}08:!}0&>!}0&pQKwfX!}0G!vu$fPfTf8fL!}0L!vq$flf`!#P,%!%wv'!}0]:!s~,X!}0p:QNp!t&%PfL!}0]4O7SNq!}00q!}0G!#E`t33!#E`$!}`$9p+06!,#<X!#eM+70p+06op!#Ee&jp!$L;4!$la6!#Et1!$+K+Qp+06!,#<~!,#<K3!,#<'7!,#<~1SQNFQN!,h6%NcQN!0`A-6nO2SN!9jz3!#F7%SNs!#B\2!,#<$NU!#E`/70O2SNt!#CP9!,v^%NuQNVQNWO4SNvQNeQN!0`AFN!$L`&wQNiQN!%6t/mO2SN!$mR&N!%6c27!,#<$N!,h6?6!,#<DN!&Ct%N!9l627!,#<$N[!tb/kO2SN!&fl&NjQN\QN!,h6-6!,#/%6!,#/%38!#E`G!#6P,<p+07@!#;M?6O4SN{O1fnQAaQN{!#;M;6!#;M;6!#;MS6!#;M?6!#;M;6O4fjff!#;M96O4fJfb!'OX$m!u:<n!sb;>f^!#;M96!#;M;6!#;MB6!#;M;6f6!#;M7<!#;M%@!#;M%|QKwfZ!#;MF!vu$fRfVf:fN!#;MK6fjfff!#xI$Z!%vF,:!#;M\<!s~,Z!#;Mo<QN|!t&%RfN!#;M\6O7SN}!#;M/}!#;M@!|wB=p+07A!|w@7O4SN~O1fo!|w$~!|w<7!|w<7!|wT7!|w@7!|w<7O4fkfg!|w:7O4fKfc!'M<$m!u:<n!sb;?f_!|w:7!|w<7!|wC7!|w<7f7O5f3!|w4=!|w&A!|w%O0QKwf[!|wG!vu$fSfWf;fO!|wL7fkfgfofc!#OR%!%tn&;!|w]=!s~,[!|wp=QO0!t&%SfO!|w]7O7SO1!|w/!8:%$!|w;!#E>u!,%f$7>p+07=p+06!,%fX!#da+7!yK$3p!#EC&np!$Jc4!$jg6!#ER1!$'=+U!td$!#E>~!#E>K!,%f'7!,%f~1SQNUQN!-ed$QNrQNs!#DP-2O2S!#B@2[!#Em&SO!/$~27!,%f$N!0_q074O2SO!/$~9N!,y6%O5QNeQNfO4SO6QNtQNv!#E>F!$K0%O7QNxQN!%4X-71O2SO!$kX&N!%4G27!,%f$NY!#E>>7!,%fDN!&@J%O!/$~27!,%f$N!0_q-6oO2SO!&bx&NyQNkQN[!#E>-!,%f%6!,%f%3<!#E>>!#6?,?p+07C!#;<?9O4SO;O1fqQAaQO!+s>;39!#;<;9!#;<S9!#;<?9!#;<;9O4fmfi!#;<99O4fMfe!'Jx$m!u:<n!sb;Afa!#;<99!#;<;9!#;<B9!#;<;9f9O5f5!#;<3?!#;<%C!#;<%<QKwf]!#;<F!vu$fUfYf=fQ!#;<K9fmfifqfefaf]!%s>,=!#;<\?!s~,]!#;<o?QO<!t&%UfQ!#;<\9O7SO!+s>/O!+s>9!|f9@p+07D!|f@:O4SO>O1fr!|f$>!|f<:!|f<:!|fT:!|f@:!|f<:O4fnfj!|f::O4fNff!'H\$m!u:<n!sb;Bfb!|f::!|f<:!|fC:!|f<:f:O5f6!|f4@!|f&D!|f&?QKwf^!|fG!vu$fVfZf>fRf2!|fJ:fnfjfrff!#Nw%!%qf&>!|f]@!s~,^!|fp@QO!}j$:fVfR!|f]:O7SO@!|f0@!|f7!#Dtu!+{V$7Bp+07Ap+06!+{VX!#cu+78p+077p!#Dy%72p!$I34!$hm6!#E01!$&/+Y!td$!#Dt~!#DtK!+{V'7!+{V~1SQNdQN!0^s%O2QO!/,c-76O2SOA!#Ap3!/+1%OB!#Ap2!+{V$Ns!#Dt08O2SO!73l9N!,tQ%ODQNtQNuO4SOEQO4QO!/,cFN!$IX%OFQO8QN!%2<-75O2SO!$i^&O!%2'27!+{V$N!0^s?7!+{VDN!&<x%O!2/027!+{V$N!8mQ-73O2SO!&_+&O9QNzQN!0^s-6!+{V%6!+{V%3@!#Dt5!#6-,!|Y$F!#;'?<O4SOJO1ftQAaQO!+m?;3<!#;';<!#;'S<!#;'?<!#;';<O4fpfl!#;'9<O4fPfh!'F@$m!u:<n!sb;Dfd!#;'9<!#;';<!#;'B<!#;';<f<O5f8!#;'3B!#;'%F!#;'%KQKwf`!#;'F!vu$fXf\f@fTf4!#;'I<fpflftfhfdf`!%p6,@!#;'\B!s~,`!#;'oBQOK!t&%XfT!#;'\<O7SO!+m?/O!+m?1!wX0Cp+07G!|U@=O4SOMO1fu!|U$M!|U<=!|U<=!|UT=!|U@=!|U<=O4fqfm!|U:=O4fQfi!'C|$m!u:<n!sb;Efe!|U:=!|U<=!|UC=!|U<=f=O5f9!|U4C!|U&G!|U&NQKwfa!|UG!vu$fYf]fAfUf5f1!|UH=fqfmfufi!#ND%!%n^&A!|U]C!s~,a!|UpCQON!t&%YfU!|U]=O7SOO!|U0O!|U/!#DRu!+uF$7Fp+07Ep+06!+uFX!#c1+7<p+07;p!#DW&6p!$G[4!$fs6!#Df1!$$y+]!td$!#DR~!#DRK!+uF'7!+uF~1SQNsQN!-5}$QOAQO!7PR-7:O2SOP!#AN3!-7i%O!0zL27!+uF$O!/4X07<O2SOR!#BB9!0^$%OSQO4QO5O4SOTQOCQOE!#DRF!$H$%OUQOGQO!%/x-79O2SO!$gd&O!%/g27!+uF$Nw!#DR?!+uFDN!&9N%O!/7\27!+uF$O!/4X-77O2SO!&[8&OHQO:QNy!#DR-!+uF%6!+uF%3!+uF2!#5x'Ep+07I!#:u??O4SOYO1fwQAaQO!+gC;3?!#:u;?!#:uS?!#:u??!#:u;?O4fsfo!#:u9?O4fSfk!'Ac$m!u:<n!sb;Gfg!#:u9?!#:u;?!#:uB?!#:u;?f?O5f;!#:u3F!#:u%J!#:u%ZQKwfd!#:uF@O4O3f\f`fDfXf8f4!#:uG@ftfpfxfl!#DN%!%b;&D!#:u\F!s~,d!#:uoFQOZ!t&%\fX!#:u\@O7SO!+gC/O!+gC/!wV0G!wV&K!wV&\QKwfe!wVGA!wV$]fafEfYf9f5!wVHAfufqfyfm!#?O%U!#?O&!wV]G!s~,e!wVpGQO\!t&%]fY!wV]AO7SO]!wV0]!wV,!#?Ku!+jQ$7Jp+07Ip+06!+jQX!#]`+7@p+07?p!#?P&:p!$AF4!$`<6!#?_1!#{-+a!td$!#?K~!#?KK!+jQ'7!+jQ~1SQO3QO!/9K%OPQO!0tA-7>O2SO^!#<G3!-Ny%O!&li27!+jQ$OB!#?K0@O2SO`!#=;9!-M}%OaQOCQODO4SObQORQOT!#?KEO!$Ak%OcQOVQO!%$w-7=O2SO!+hm&O!%$f3!+jQ$O!/9K?7!+jQDO!&1?%O!6Kj27!+jQ$!#9_$!tb';O2SOf!tb'WQOIQO!/9K-6!+jQ%6!+jQ%3H!#?K:I!#5v%MQKuO2QKwfg!#5sFCO4O3f_fcfGf[f;f7!#5sGDfxftf|fp!#:M%X!#:M&!#5s\J!s~,h!#5soJ!v7&N!v7$!t4%`f\!#5}\DO7SO!+d//O!+d/,!vZDEfyfuf}fq!#9Q%!%DB&I!vZ]K!s~,i!vZpK!vZ&O!vZ+Efaf]!vZ]EO7SOh!vZ0h!vZ'!#9Wu!+Z2$7N!|#$p+06!+Z2X!#Re+7Dp+07Cp!#9\&>p!$5_3!$T37!#9k1!#oi+e!td$!#9W~!#9WK!+Z2'7!+Z2~1SQOBQO!2R}$QO^QO!&<|-7BO2SO!9h03!#:-%SO!$o<3!+Z2$OQ!#9W0DO2SO!9gz9O!/<n%OlQORQOSO4SOmQO`QOb!#9WF!$6+&nQOdQO!$tL-7AO2SO!&_d&O!+{y27!+Z2$OF!#9W?!+Z2DO!%{^%O!+8e27!+Z2$O!/Ol-7?O2SO!+[n&OeQOXQOH!#9W-!+Z2%6!+Z2%3!+Z23!#4z>Gf{fwp+01@fsfo!$BY$!%gE&!#4}\Np+03Hf|fxfl!#4}oN!#4}%R!#4}'Hfdf`!#4}\HO7SO!&Z^/O!&Z^'!ut[Op+03If}fyfm!utp!-6K%7S!ut+Ifefa!ut]IO7SOs!ut0s!ut%!#7qu!+HO$7!{O$Qp+06!+HOX!#K3+7Hp+07Gp!#7v&Bp!$$\4!$Ff5!#8,2!#c0+i!td$!#7q~!#7qK!+HO'7!+HO~1SQOQQO!/n~$QOiQO!$BI-7FO2SOt!#4m3!2dG%O!49627!+HO$O_!#7q0HO2SOv!#5a9!5%=%OwQO`QOaO4SOxQOkQOm!#7qF!$%%&yQOoQO!+Fk-7EO2SO!$bm&O!&q227!+HO$OU!#7q?!+HODO!%la%O!&2V27!+HO$O!5wm-7CO2SO!&SC&OpQOfQOW!#7q-!+HO%6!+HO%3!+HO2!#4<VQp!9/I&@f{fo!#4?oR!#4?%V!#4?'Lfhfd!#4?\LO7SO!$]a/O!$]a%!u+n!,m6%7W!u++Mfife!u+]MO7SO~!u+0~O3!#6Cw!+5`$7Vp+07Up+06!+5`X!#Gw+7Lp+07Kp!#6H&Fp!#rM4!$856!#6W0!#Z$,m!td$!#6C~!#6CK!+5`'7!+5`~1SQO_QO!&>a$QOtQO!3}J-7JO2SP!2U13!#6r%SP!2U127!+5`$Oj!#6C0LO2SP!#43:!13{%P3QOkQOlO4SP4QOvQOx!#6CF!+46%P5QOzQO!&?--7IO2SP!&Bv&O!$re3!+5`$Oc!#6C?!+5`DOf!tP&!$8i3!+5`$O!+7D-7GO2SP!$W:&O{QOqQOe!#6C-!+5`%6!+5`%3!+5`2!#3Li!,b`%7Y!#3L'Ofkfg!#3L\PO7SP!+C>/P9O3!#5P%!svVQO7SP!-O~/P:O!&N-u3!'y:$7Z!v+$p+06!'y:X!#DH+7Pp+07Op!#4G&Jp!#gD4!$#}6!#4V1!#Tk'!%hV$!'y:~!'y:K3XO2SP;!#4E%!'y=~1SQOjQO!8z@%P0QP!2Ch-7NO2SP<!}A4!&LW%P!&K,27!'y=$Ou!#4E0PO2SP!81k9O!&Ky%P?QOvQOwO4SP@QP2QP4!#4EF!&+o%PAQP6QOyO4SP!6b&+7MO2SP!$FH&P!1`S27!'y@$On!#4H?!'y@DO!'zj%P!46%2!:PP%O!&0$-7KO2SP!&24&P7QO|QOp!#4H,7!'y@%7!'y@%3!'y@2!~DWSO7!~A/!sfTTO7O3g05HLQ!#hU$[p+07_!$$w<UO4SPFO1SPGp+01NQAaQ!s6%H!$%$9!sX$I!$%'9!sC$J!ts&!$%-J!,/q%SPK!$%19!s|$L!$%49!sC$Mp!@0i&!+{|9!sM%Nfip+01B!%^@$m!sN<O!$%F9!sC$Pf]f}!$%I9!,04;!sa%Q!$%L@UO5SPR!sd8!'V?%P!#mw+!xH&3TQ4gg05J5SP!{}'PG!9AH$!>R@'H!:2%&H!$&T9Uf!tJ$!;cj$!s^%6}Q2s!sl+6}!t&'H!t&-!t@,I!s<8J!s<-!sh,K!sR8L!s<8M!sh12r!s40p!sX6N!ur=!:x>%HQ!u_$!ua,PSQ2=!sq5!/gD7!zl$!tb1n!sa/2:!so0o!tp6O!u`8P!s<6f]!uC3fQ!wg0l!so6Q!uwDJ!uw3!wb,R!sc$!>X@5!s$L!?7_$SQ57!#6^+`O2SPUQ58!:=|%2SPVO!?&e4p+07aO2SPWO!?&O%SPX!@>S-!#C'%`QP!#F'$!sD&5!s;%1!?=%$!vZ'0O2SPYQ!ss+]Q3QQ1SQPUO2!sO&PUQPUO3e!s~+1DO2g05K!u+&1!9=u3!sd%!tM&6k!t\-6!>hg$QPUQ?:O3SPZQ5MQPU!:@g&!?'P'PZQPU!?'P$!:Z-kQP;!~m$p+07^p+073!#C;XWp!#QE-7Tp!#CE/!#q,6!$'r6!#CT+!#`:+6p+073!#C;~!#C;K]O2SP[!#C;%g!#C;_!#A%;!s+$O{QP!$%7$!#?=+OO2SP\QP!4,8-7SO2SP!4Q<3O!&%`%P!4Q<&!z:%7O4SP!#q[/UO2SP!$'F9O!$A[%PaQPCQP5O4SP!>}=+7QO2SPcQPBO4O4SPd!#CNB!$+<%PeQP<QP=O4SP!7N^+7RO2SP!'UV3!#F4%SP!%Eq3!'vT$P1O4SPi!#Cb=T!#Cb,SP!1F%9O!$ai%P!9;7&PWO2SPlQP3O4SPmQP>QP@O4SPn!#CI&6!#CI%5!#CI%!?U\'!:WH9!:WE,>}O1SPo!8hB3Pp!:Vp%PpO2O3SPqQ!?,a-!=cI'1sQ!sd$!:Vp0>O1SPr!sI&Pr!sD$?2O4SPs!>qU&!ue$!wo;PeQPl!w^$QPgQ!vr$PjQ!ug/!#:y%!<vF0=bO1SPt!u=+2SPu!v68O!:Vp0PqO2SPvO!:Vp0?4O2QPvO3dSPw!:Vs/PqO!:Vs%SPx!:Vv8!u_$O4O2SPyO!:Vv,!sa$Py!sa$zQ!>|:&Q!>|5IOwQO!&5G%P>QP!'|=-7TO2SP{QP!0'n-7VO2SP!#f[&PfQ!{<+Ph!#N<&SP}!|C%~!|CB!~b&SQ0Q66!~X%P]Q!}y,!{W6U!{W/Q!/500P!,Ut27bO2SQ!sP$3!~@%Q4Q!~3&SQ5!xj'7Q!xC%6!xC&!A=Z-!$tK$!>|J%QPWQ?:O3QPWf0O5!#=f'g05L3SQ6!#=^%!>yc/!=#^-\Q5>!{x-Q7O1SQ8O1SQ9!:^t%Q9!|&$Q:O2SQ;!#>H5Q4m!s}$!?C7$Q<O2SQ=!#>S'Q>!#>S1Q1DQQ!%TA$Q!:QL$SQQ=!#=}'Q=QQ=O3e!#=b2!{r&DO2SQ?O2SQ@!sl'6k!sy+!#=n&Q6!:]n+Q:O3O3SQAQ5M!s?$9!s9%6SQ!@X0%QQAQQ=!#=|$SQC!#>#l!#:d'Y!#ZF$`p!#>6&4!#>1XXp!#>64!#ZU+!#gl+!#>6J!#gq+7p+074!#>1~!#>1K^!#gb'h!#>-^SQ!-r#&!~S;Q0QQ3!~B0SQEQQ1Q!}>F!#9kD1\!s84!s%4Q!?,h-QFO!#:?2QG!s95H!#:R%QH!}N%I!#:R/!#:/'1sQ!sd$!#:R,D!sA-!:\s$3QQ:O4SQJ!#:O0!vN-!v/%!#5%7Q=O2SQKQP5O!#4q'O4O4SQL!vY%!#:]2\Q!#:U+SQMO2SQN!v{8!#:X1QIO2SQO!#:X1PuO2QQOO3dSQP!#:X/QI!#:X'QQ!#:X8!uh$O4O2SQR!#:X-!sa$QR!sa$S!#:XTyQP!&%u%PcQPAO4QP`QQ!#`F/WO2SQT!zF3!#E<&!#E/'P^QPEQP!2=5%SQU!#CsB!&&f%Q!/t%27cO2SQWO2!#<8$!#<'%SQX!#:n;V!#:n/!7oJ0PeQ66!#@B+}!#_H+8Q!x;%7!x;&_!#:P5QAQQ=!?7g,QDQ!yB'!xx:!:t+?!:t;C!s>:@5O1SQZ!zI,!;`P,SQ!=;kDQ!=;k&Q!=;k$Q^g05LXSQ_g05MDSQ`!#Do5Q\!}C=[!sA-JQ1\Q2aO1SQ!s'$b!#D-2!u/,O1SQcQ5BQQbQQc!tY%dO4SQe!~,&!v{'3~Q1Sg05N6SQfQ1RQQ2QQ?O3SQg!}[61!#4j4\Q!=MI%!v'6hO2SQi!#F&6!#F,$!u<$jO1SQk!s[,lO2SQm!0^R0SQn!~lH^O2SQo!~l2QNO2QQo!}o$p!~l1!==<'SQq!~l:e!~l+r!~l0^O1QQr!sa$sg05NcSQtQ!~n5!}T/QXQ!|B5QK!|B9f0!|AAV!x%%Q!w|,6O3!:sd%QNQ5JQQb!s2$d!#@r$u!sB,6XO3SQv!w%-101QQng05PESQwQQgQQMQQhQQlQ5Y!yZ$!?G8$5Q!xB%x!s4'!ws$yO9O4QQgQ3~Q3QQ3~f0O2SQz!w/&!tp&W!yn$f0O3!u0$!sA-!#4>'eO2SQ{!sN,!#ulkP[p+07dp+07c!v|$!#BBX\p+07!sq$!#vU'!#YW,!#ul+!$:f1!#BV;!#uq+;p+078!#BB~!#BBKbO2SQ|!#BE%l!#ub~SQP3QP!$]j%P{QP!<eq-7XO2SQ!0O|&!#:Z'Q{!#:M%!sQ/ZO2SQ!9T>9P!29=%R0!|q$hO4SR1QP|QP!?UnFP!%Zp%R!,Z&27fO2SR3O2QP^O4Q!#=M'Q!,9P27dO2SR4O2QP!4@Y?7Y!#uOC!#?#%SR5QQK!#?&'Pb!#3<+;!~s%f1QQiQ!#6C2!z0$!#3V%!AaD-3i312K0pB1131f1!}Q0R4!#8\$R6Q40O3Q7>Q!0MM%DQQ@O3SR7dSR8QR7!:Fd%Q!@gP$!si$As!#N_-p+07gO2O2SR9f0O2SR:!sz$!yB$]f1!96J$6!sb3!w&$1DO2SR;!sV$g00[aSR<Q15QR9!t</f0!sO&=!t#-SR>!#6I$gg05Qk!s0'SV!s0$!0M1-!y]$R?!:3?-R?!0M-97\O!0M-6!0D:;!0D--!0DF/SQKIQKMQ3!0D:01!>u'W!:d6D!0I7-!#<y'5=!#<l'R@O2O3Q7lQ!>u1$7nQ1J!#U^$3SRAO!:T^e3nQ7l!::+,!:J}A@7Q7p!:RB$!0J~D37!0J|$R@!/}3%!/q;$f1O2SR!0E#$9Q37f!:kw&!x&/!0KR&p+085p!9df&[O!:J`-!0H>l!{n$C!{U-!zM%!z~%D!|{%!&|L%f!{G,1!|G%E!sF&9Q15f2f!wb$F!0Pv%RG!s>&1f0O3SRH!sd,!?1G$RI!sd$SRJ!sX'KQRJ!s[&3f2O3SRL!sA%g05U5!tC'Mf1!:Fu/!s-%!/t/$!?;~&RN!u'&RG!vm$W!s+$XSRO!}:%i!@sJ%SRPQ!0+K&!s;$O3SRQg05UU!$4yua!#YY$h!w%$p+07!>YqX!#ZB,^p+07]p!#>B&Xp!#pi&!$B`6!#>Q;!#pn+?p+07<!#>=~!#>=Kf!#YY&80!#>:~SQP?QP!-=Y%Q}QQ!07C-7\O2SR!9:c3!#>i%SR!23+27!>YF$PkO4SR!-:Z-7^O2SRU!#<=9!&U+%RVQP|QPeO4QQ~QR1!#>UF!%oC%R!%3y3jO2SRXO2SRYQQ!,/M-7[O2SR!&u'&!#?64!'{J$P^!#>b?]O2SR[!#>eB!$T,%R\QQKQP!,tp-7YO2SR!#VG&R5!#W2&!#?$+?QQi!zZ$!#>g%!AsC-3Q3=QR[!#;g/[!#;g:_O2SR^!#;jN!0X~Q!:y09!A0d/!:i_91Q4lO4!A1;$!:i]&!:I9fKQ5;O1SR!ur$`Q4q!:e|+!#;yeR`!sr37O!:fwI!:H{'9Q15!#A]$3SRaQRBf3!#;J4!s+$Nf0Q8!~f$8f>!#eR$!:HT-!#;PmpB2131i321!u/$3!s7&!s+-2pB013!#Ep&R6Q5vO3Q!#EM:R:!sF$!#E-8R;!sc&!#Dn3R=!s]-SRb!#Dd%Q!#=<,RD!sc%!#=/1RE!s=%46QRFO1SR!C4t&Rd!s:$HO!u1+I!sP$SRe!sH'fQRe!sK$L!CBf&g05V!?QN%SRg!#<c=!@b[&Rh!#<c&d!x$$V!s+$USRiQRP!t&$QO1!$1D+RX!#rW%:aO2SRj!#qm+F!@$<$RkQ1FQ4dQRkg05VUSR!@lJ%3gf0Q4!%%_'Q5JQ1`Q1Rg05WZSRm!s1%XCSRnQ1`g05XaSRof0O1O4O3SRpO2SRqQ27i332bsn10112U0002111330!#MQ%g05YaSR!?h|&!$?e8aO4SRsO2SRtO1SRuO2SR!x+'SSRw!$355jQR!'k~$!sD&FQ4dO1SRxQ1VQ4dQ73!$8B,!tC8`O4O2SRyO1SRzO1O2QRxQ19Q!vP-f0Q!uY$!uS5SR{QRvO3i341o!{7$!$5y&RrQ!sz%|!wP&RkQ66Q!uF,Q3Q!t2$!w<$R|O2SR}!#\{$RkQR}QR}O3e!wU+Q!wP$Q!wK$QRog05[:SR~!t2$!wQ%g05\RSS0!s9%6Q!xO+f!vO2!=l5%S1!xe$g05^7SS2!sS'!sJ%!$9n1!$E9;`O4SS3O1!$?zR`f`O5SS4!$:F5p!@p}$O1!$:^2AaQ!t92Rz!tw4d!xQ<!sw4!$FHQ`!$FH$!$=v6!$FX8!tD1!sS,E!tqN+01U!s>:Q!t'7!$GF8!t'1!$Ao:!wT$!$Ao/!sz$ft!u<83!u<QM!$A86p!s;12?!uG6m!vyN!$IO8!sS42;!v&1f\!zC8!$Fu7!$Iw8!w#GJ!w#3!{?+!$JV?`O5!t%$!$C=]SS5Q4LQRz!xT$1f!>[>$!;U2/RzO2SS!=kt$!sA'g05_]SS7Q!se$O2QS6O3eQ!?uI%HO2SS8Q19!s4%Q72QRzO1!sH&1S!;0I$!#3x%!=PO$S9!$'|'S1QS9O3eO<!$Bd4RXO2!#7|&!$Bd$!#83%6!#id%RXQ:kO3SS:Q6jQRX!#;>%!$Bd%Rkg05a;SS;!#5V'S:Q4HQ4dQRppB0133SS<O5SS=!#6c%!#6r$!s5$QRk!$CBoQ|p+07ip!#Qa&=!#Q\Xap!#Qa4!#h}+!$CL+!#QaJ!$+A+@p+07=!#Q\~!#Q\K!6[}'81!$C?}PAQP!%}R%R]QR!2zS-7]O2SS!$^c&R\QRYQPaO4SS?O4SS@!sO,_O2SS!%}{0RWQQTQQ0O4SSBQ!#O{-P]QP^O4SS!5m'F!#SE%SS!$]_3kO2SSEO2SSF!#S`$RRQ!#Rw+!|T2p!#S-%SG!#Pg8RVQQK!#R~1SSH!#P>$@QQm!y<$!#P>%g!#}5D!#yC1!$/G7!#yO$d!#bv'SIO!#yT2SJ!s95K!#|l%SKO2O3SSLg05baSSMg05cMSSNQ40!$BE+QaO1SSO!#|\+!sy$!s_$P!#}=5!tR$2O3Q:aO5SSQ!$/?/!s+%S@Q!xY+!xH2Rv!#U3%!xE%!v^,!#;k%!#|T,!#{T+O2SSR!v}8O7SSS!#{C/SLO2SST!#{C2mO2QST!;rU2SLO!;rU?!uT$O4O2SSU!#{=-!s^$SUO3dg05d9SSVQ!@50/3g!#6w%SEQ:kO3Q4HQS<QRuQ!#{a$!;rD0g05ebSSW!w#$SQSPf0!{V=!s+$PhQP!'q6%Q~QR0O4Q!#Z}'RVQSF!zf$SSXO4SS!0zr+7`O2SS!,B@0SD!#\f&SS[Q!#\\'RS!#t9&!}8G!%kM%S!:GP27l!#G_$!#3<%S>Q!~v%^!}83R^!$/w+S!#4>0RWQQK!#3+%`QRZQ!~s%SSaO4O5p+07A!#}j&m!;rl&7@Q27!sC$3hO!,&s&!;ro&SSO2SSbf0Q6rQSbO1O;!#KH&tQ1S!#ePu!+BS$7jp!#:w&!+BSX7bp!#:w4!#|v+!$sd1!#:wE!$@:+Ap+07!+BS~!+BSK3hO2SSc!#:u%!+BV_SSd!#4H3YQ!{f+!{U266!#dh$S!1]?'Sa!#4K$AQ!#4+$!+>O%3!+>O/!#QQ%!@ex%5fRg05h4Q!@ep$6?O1SSfQ5:QSf!#6D%!s/$!#6]$gO2Q1s!@f>$Sh!#F3$!$Iq21!:=<9B5!#8F2O2SSiO!@e20Si!#Do+iQSi!#S#-g05hTQ1`QSfQ59QSgQ1j!<'K'5O3SSjg05i<QSg!$a1$!sm%jQSi!$`>/Sd!w%K!~S/!#VY8bO4!#i:'!~D%k!wPH!#<U3!#<F7\Q!@K#&SSl!v]3SSm!#;}&m!we%ng05j^!#;o+R_O1SSo!#;Q,l!#;Q%SgO2SSp!#;Q/!u0%!s2&^Q!#5+'!#4s$!v2&!#iv&SiO2SSq!#;b'!ue'!xr6\QQjO1SSr!xf/s!z^:!#;a0nO2SSt!#;a1SRO2QSt!#;a3n!#;aAp!#;a'u!#;a/nO1QSu!su$!$CcQP^QP!5$b%RZQR2O4!#?,+RWQS]!#8T%!936-7aO2SS!?FG0S\!#E~'!#Eq-!z<Ec!uF%xO2QP!0=W%SSy!#;CB!'g2%Sz!#;C2m!#:m${!#=7'!#<~$|!#EU;`O2SS}!#;P,!$1C0SDQQK!#=A$T0QRRQ!#4Y$!yB%BQ!xs%A!xs&i!$DL5!}r$!$Wk+g05kJQSi!$Wh3!$D43=X!|80T!s'$2!$We%T2!|=$T!%?q%!#4o6!$E,7!}S-5<!s~%4!}K3!s=%5O2ST6!#511T!#T&&SQT6QT6!#511lnQ5Ig05mVQSiO1!$WT&`QT!#U:&T7g05n>QSiQ!u2$!#58&T7QT6!$nPr!#:}'d!#>J$!#TT$p+07?!#>JXcp!#>O4!$<G+!ye$!#>OO!$Wc+Bp+07?!#>J~!#>JKi!#R>'3!#>G_T!%;Z&!~+/S|Q!|o+!|^%!#31%SQSq!#9x'!|lB!#OF6!$M^7!#Oa7!s>'T!{U0!@^63ST:!s95;!#:L%T;!}5%<g05ob!#:L%!#:D-!sc$!$M-+!sA0!@^I&T!{w$=!#:_0!vJI!#4{$T6O2ST>!vU-ST?!vX%!#O@4!#:Z+ST@O2STA!vz8!#:]1T<O2ST!?O`2SsO2QT!?O`3T<!#:]@!ub$O4O2ST!?O`/!s^$TC!#:]WkQP!:p1%RRQRSO4!#A?,DQS{QQ!0wO07bO2STD!#820z!#O87!#:ZDd!uC%EO2QP!#8e%ST!:d'B!#<]%STG!#:Z2n!#s%$!#<r%SvO4STH!#:W;a!$Ww-T!-6?0S\QQKQR5O4STJ!#=#/66!#<U'!|t%CQ!xx%B!xx&j!#:b5T7QT6!$X0,T8Q!z#'!y]:!$X0N!#D_1!#Dq61\!#IM$T!A_w%ST!A_m,ST!A_g3!s$3STN!}p'N!}p%OQQ_g060N!}X'!#Z&,!sv$!}s:L!sA,!$Wk41\Q6>!tF1P!$Wp%TP!tF%QO4STR!~R&!vc'!$Wp%61@ST!$Ru&SxQT6O3O1STTQ!$W0;!#520!CDr&O1STUO1STVO1STW!s;,XO2STY!$WG1TZ!~hHOO2ST[!~h2TAO2QT[!~h4O!~hBR!~h+\!~h0OO1QT\O3dQ!$W97!|k/THQ!{\+!{K2T>!{K3!$&0$!{J=!$W9&TT!#W~%TA!$W-+TQO3!$WG'TAQ6XO3!$W$1TZQQwQTTQT@QQhQTX!$V{%TQQ!$Vp'TXO2O9O4QTTQ3~Q!$Vc'!xa+TE!xa&!$Vh0!sF+!#49>fO4O2!se/!#YHkScp+07op+07n!vj$!#ArXgp+07fp+07ep!$Ww&!#YH+!%1g1Sp!#B-C!$W;+Fp+07C!#Ar~!#ArKmO2ST!C&H%87!$?k~!$rF$!'1Z%SAQR!%wJ/cO2ST!&5k&!#9_380!#9_'!s[/eO2ST!6[I9P!%MR%T`QS>QR\O4Q!#Og'S!#OMFg!~L%aO2QR5O!#cgG!%3B%T!2J628!2Bo$RVO4Q!#=`'!#Op4!+WJ$R!-#'?7d!$W`D!1R'%TcQQK!#?H4T>!#?H%!#3q&FQ!$Wn,!#6j2!zw$!#43%m!$Wn052K1pB1135!$Wn'!~WHe!~W-STd!$Mu$!#3w%5O2STeQ!$XE$T!;yh&!#De$fO3STgdSThQTg!$:%%Tf!$9J+TS!$XS1!tN:hO4STi!#?k$jf0O2O1STk!$Xm0T5!$:e,!t#/!x~$T!;lb$Tl!u2%!$:}$Tj!tY2f0!sO+m!t+/0g061^STnQTi!#\z0!s%~!s%]Q!?sdC!s$oSToO2STpg062<STqQTiO1STr!wS2Tp!vz+s!$]?%63fSTt!sL1n!xq:iO4QTo!x8&STuO1STv!$U>'!$^P$!sc<j!sc1w!$@X%1000!tL'u!$?`$Tx!t],TwO1STy!xw&!$?b$64ASTzQTuO1f0O4QTxQRhQRif0!tL=k!tL&ST{QT5f1O3ST|!2fP+!s<$O3ST}O1g064bST~!#<EiT]p+084p+083p+07H!#<EXlp!#X#/ip!#<O/!$l_1!%076!#<^1!#WC+Kp+07H!#<E~!#<EJ42O2SU0!#<E%!B`vESU1!#<H^RSQR!%o%$!#;c+dO2SU2QT!%}j/hO2SU!9H73Q!1b[%U4!#:W25O2SU5O2QSDO4SU!0W3-7jO2SU!#;W7[QQ!+H}%U8QTDQS!1t&-7fO2SU!:?_&!#;r0!{Z:lO4SU:!#<2'!#<yER!'Gy%U!+j|286O2SU<O2SU=QT!:qA-7gO2SU!1%#3!#@@%SU!-^j28!#nB$RW!#=E?iO2SU@!#=HAR!#Sg%UAQQKQS\O4Q!#@e'T`QT!#@N$!#=H+K!$V6%J!#=/$42!$$w,UBQ6oQ3~g066@SUC!vn<DQ40g067cSUE!#6-%U:Q1!=u5$UFg068ESUG!sA&!$<N8lO4g068cSU!%]8$As!$?g9lO!4Da$O2SUIg06:>!#5p%UF!#6u-U!$d]$Q3~!$OW+TSf0O1!sL-f!#Ng$SUJ!#6s-f0!$P=%!s['1!s[&!$Oc%UKQUJ!sD,2!sD0QTzf0O1f0!$Of;SSUL!tp$!;vR$SSUMf0!2ao;3mO4SUN!vl$!$Qw+RdQRfQRc!#9Z'f3f!v0$O!#99-Rg!tU>!$Q=&UP!$Q=&f!$Q=/UQf0!ta:nO4SURQ1;!#8x%UR!#8x$USf!AoH&T!tx%!#9?$nf0!#9_$UT!sO$!#@L$QTe!t-:oO4SUUf0O6O1i361EpB0136Q46QUSO1e!#:B+!tT$O3O1!@bx%32!$W>%2O3!xy,!$k^$eO4!s7&40QUD!#BL$!s4%3~!A}A13~!#:k&Q1xO2SUVf0g06:XSUW!#;,CQ1xQ4C!DX|$!#7n'3nO2SUXg06<2SUYO4O7g06=WSUZ!swF0Q1xg06?2SU[!#<UD+03nQUHQ26!$L_&O1SU\O8Q10Q!t>Hw!tA$5O2SU]!v-2U]O2!zl$!$M$3f0!}Q&g06@P!t4Df0O6Q!vmGU]!vm$0!$^B'4O7!#Ze1U^QU]!u,+QUVf!xC$UV!#Gc$4m!%KR$2SU_Q!x0S@r!#4a5f1O4SU`O4O7SUa!vsH!vh$g06Ao!#A_Kf1O7SUb!uR;U_Q!tJJ!sd%3~O2SUc!tU%CVSUd!tXReQUc!sr+!tX0GQ!#8-'U`Q!#7j$SUff0O2!#Lc&!y2%SUg!wO%hQ!{`LQ!{[Ff1g06E7SU!3{|$!{]%g06FYO2SUj!{b&!xiSq!xi70O4!xf%ki372gbpB0137O9SUl!v,-fQUgO2SUmQUa!vR$!$Vy%!x1$Q!DtP+!sB1O2SUnQ1T!~CG8?p+08>O7!u#$!si+g06HBg06I]SUoQUo!30<>!~7$0QAs!&b{B!DxO$!~<'K9SU!4Zn3Q1@Q1DO1f2O5f2!}W3qO4O!B%B$4Q44g06LWSU!%w'3QUqO4!tZC!sK$O3O2SU!#456!sE$SUtO!324'O2Q1DO3QUs!s-+4{Q15Q6[!vN%N4g06NT!2\<$f0O2SUuQ1pQU!90\'O2O2!#bz&TQ15Q1DQ1{!#6Z$3O3O3QUuO4SUv!wR1Q!wHn!$ed$Uw!wK$Q!wF>1O5f!2yS1SUx!wF0Q!wA7x!wAGx!wA'y!wA8!t5&!w>2!4p^$!#7,'4SUzi383out!$eF1801!|Q%g06O1SU{Q!s%%R=g06ON!%2H%!zB$Okf!2{z6!vn;?!z|&!vW?3O5f3!vW3|O4SU!?Ly$TSQAsg06PHf1!viA|!viG|!vi%QU!39w,!t6$!uZ$1O2Q!#?SWg06Qc!yT5QU|O5SU~!t-%4O7!#:SHcQ1xQ!#8wMg01\gSV0!ue444Q!2R@7QU~O4!E&A$g01TQSV1!sb8!vlC~O4O!<Rk$U~O5O5O7!#:K9f0!#9pM!#D7-!#:j,!#K`3Q!uh61p!uh9!~$$1f3O2Q!ub61pQUwf3O2f1O5O5SV2!#L_&1!#;NFQV2QUiQUjO8!yUI0QV2!#B-2Q10QUki392g7pB0139O9!#:y&mQUa!#AzUf3!#C=4i3:3vr5n0113:!#sU&i3;2x0i3<2g5n200113;!<Sv$13<13:!#K}$O9!#t30SV3i3=4inb2i3>3len!sb%2U!sb'=13>!tM01!sh1i3?2gvi3@2vr!tF3?13@!tF6001i3A2g1i3B2r1!s\3A13B!s\;C2g0i3D2r0!s\3C13D!s\'!s-$0!sd3p+07I!#^e~!#^e[U1OOSV4!#\TEVQR!1[4%U9QTbO4Q!#[F'U8!#Xm27O2SV5O2SV6QSzO4SV7O4SV!:t0+7lO2SV!;t^9!#]e%SV:Q!#][%SV;Q!#]Q'!#]@0QURO2SV<!#]>%!#[fES!$`\%V!&BD288O2SV>O2SV?QT!2CO-7iO2SV!/]'&UAQU=QS\O4SV!>6\=7kO2SVBQ4nO2SVCO2SVD!#[L1U;QQK!#\y$!#\l'U?QT>!#\I%O4SVEO4SVFp+07M!#[A%!+aC%4!+aC,SVG!#ah%SQ2A!#<}$SASV!DOT$!~80T]QUYO4SVIO3QU!Cm11!$#`$IQV4Q!sx+Wg06T]SVJ!sN-QV!$U:$!{;N!{62hp!%U?/!{6PQp!$Vc/!{E$G!#fz~!#fzK1O2SVK!#fz%;!#fzDO!$8DER\!zq'QT_!zV%V@QV!-wu-!z%%L!yr3T^!yr5!|I0NO2SVM!#cP'!|I;V:QV6!#gt$U3Q!#g0+!{Z6jO2SVN!{Z&OO2SVP!{Z38QQK!#g=$!#g0-T>!#f^'!#co$L!{T&K!{T&3!{T/Qg06V>SV!|v%p!yp~!$qS$8!#{K%!2|^IT]O6SVSQU!tF$HQVQp!%'N%!29L$kp+03kQ3=QV!AGR$SVT!%=1%V!AGU:!#61$U!2x36VV!2oBk!%=<3!%<e$!%<c+!<}+U!<|'$RAO2Q3o!%R5%Q<O2SV!=Eo&!sfAVWQ7lQ!%R3'!2tn<Q1fQ!:[u$@yO1SVX!t5$Q37QQ!99c&f!A+b$OSVY!%:{,!%;e_SV!sS%y!tM&VXQU!2y\%UY!tE&SV[e!<k90!s/~!s/|_!s%$=Q1a!s%$=Q1d!s%$fQ19!$F?G!s+&[QT!1q7%V!<QJ+85O2SV]!#tx08=O2SV!'A#'!<L5+7mO2SV!sl'!#=B-8AO2SV!3T#3!sE+1O2SV!/t-%V!',;28NO2SVdO2SV!+z?'[QV!-hU%VfO4SVgO4SV!B8V+8CO2SV!-iu9!sK+3O2SV!3T^%V!<8\+8;O2SVl!t9-!4[R%VmO4SV!<N`+8?O2SVo!t-;7oO2SV!2?`%V!38</!#ky84!5MK&!sq+U!#AM&r!#A|G!tg+4O2SV!/Tb%Vt!vn3OO2SVuO2SV!?Jm,V!9pM%V!'zG-8@O2SVx!t6<0O2SV!9Lq%V!$5V28MO2SV{O2SV|!uI-!/5%%V}O4SV~!#:U<8BO2SW!BaM%W1O2SW!#wW;!t_+2O2SW!t0&W4QQK!tG-!11-%W!%$X-8>O2SW6!x1<!tJ$!s_'8QT!>e5,U!vO&W!'Er%SW:!#;k$d!#;k%c!#;k%!;g9,Q22Q23fGQW2!{|$!w%$!EFI8!Ea0+p!$A3/mp!#KS5!,~^$f3OOf2QQif1Q!=s1-O7!36G+SfAg06X0SW;QUYO1O3SW<!sC$uf1O1!<xD-!$\Q%f0!<NRO!{-%2SW=O6!u]&@p+07_O7!t'$!#EV$p!$]X/!s'$!%JR$8B!<u-%!'X5%f0QW!%;-+!z2%!s611!s622!s62;!s62<!s62C!%8C94Q1f!3'D~!3'D,7`!ur%OQW=!3'A$!3<&74E!tc%KQp!8Dq&EO!$eR$!<W++8CO2SW>Q@!B6S%1cf2!<qQ%7d!<qQ4!$%=$!s$'SW?O!+5|&@O2i3E3fc'pB013EO2i3F2F!s4%FO2i3G2t6!s4$GO2i3H2t5!s4$HO2i3I2t4!s4$IO2i3J2t3!s4$JO2i3K3r20!s5$KO2i3L3r19!s5$LO2i3M3r18!s5$MO2i3N2a!#Y4$NO2i3O2a!tA%OO2i3P2a!tA%PO2i3Q2a!tA%QO2i3R2a!tA%R!uF&C!s-&B!s-&!uG$S2r!tI%SO2i3T2r!tH%TO2i3U2t!%SB$UO2i3V2t1!s4$VO2i3W2t!u8%WO2i3X3ra!v6%X!}O$!#?<~!#?<~!#?3mU!%bM%W@Q!#:#%!#6r+<O2SWAQVwO4QVxQV~O4SW!&o0+!#8G$!+6R0W!se-:O2SWDQW5O4SWEQ!#7d'W8!#<QED!#<Q%!#7\&!#Ms9kQVeQVmO4Q!#=v'V!3Nn28LO2SWFO2SWGQVrO4SWH!#:m=AO2SWI!#:m%JO2SWK!#:m1VcQQKQVfO4Q!#B='V`QT>QV!$35%SWL!#9Z$c!#9Z%!Bz,%4J!#9Z2!#6I$WK!#6~&8?!#9]F!#9X<p+07h!#9]H!#9F;!$Ss$!#9FUDO2SWMO6!uF&?p+07^!#9F3!$Tz+!s'$a!#6R$A!#9F4J!#8N-7oO!#9VP:!#9VAB!#9F~!#9FI_!ur%NQWM!#9F>D!#9F-D!w0&!z|$WQW0!#997c!#99DN!#99-pB!#92$!s-$F!s-&G!s-&!=ln%3I!s-&J!s-&K!s-&L!s-&M!s-&N!s-&O!s-&P!s-&Q!s-&!#89=!sF$S!s-&T!s-&U!s-&V!s-&Wp+07g!#7d~!#7dv!#Ohm!'$z%WOQ!#M-%QVl!#5]'WHO4SWPQ!#O-1V!<xP+89O2SWQQVfO4SWR!#4t/!#7ADC!#7A%!#5C&!#7A8W4QV|QW5O4!#8H:p+08KO2SWSO2SWTQW9O4SWU!#7A=@O2SW!@&U$SWWO2SWX!#7A2zQQKQV}O4QW!%,s&VwQT>QW@!#7A&Y!#7A$b!#7A%a!#7A%I!#7A6AQWX!#4y&8>p+08=!#7DD!#7?<!zv$!#7Da!%RO$!#7DUCO2SWZO6!uI&>p+07]!#7D3!%SV+!s'$!#Fp%@!#7D4W!#7D/n!#6\0!#7TC9!#7TAA!#7D~!#7DI^!ur%MQWZ!#7D>C!#7D-C!w0&!{#$WQWI!#7D7b!#7DD[!#7D~!#7Dxp+07f!#7<~!#7<m!#73m!1@8%W\Q!#Wx%Q!#Ft%QW6QWUO4SW]Q!#Z;1!#Y{&p!#v8%W^QV}O4SW_!#4f/!#73D!6@d&!#55&!#GN9cQWG!#F04!#731JO2SW`O2SWaQV\O4SWb!#73=?O2SW!>ZK%WdO2SWe!#732qQQKQVr!#:=$!s:&mQT>QWO!#73&f!#73$a!#73%!'xy%4H!#736@QWe!#7-+p+08<p+08;!#76B!#71<!zp$!#76a!&5=$!#76UBO2SWgO6!uL&=p+07\!#763!&6D+!s'$!#D`%?!#764d!#6~/m!#761!#7FB8!#7FA@!#76~!#76I]!ur%LQWg!#76>B!#76-B!w0&!{&$WQWV!#767a!#76Dh!#76~!#76pp+07!#p@~!#p@e!#6}lS!A#A$SWiQ!#nX%Q!#FX%QV^QWbO4SWjQ!#ll1!#Uz&p!$0>%Wk!#Uo%l!#4X/!#6}D!6Z1&!#5#&!#6}9zQWT!#El4!#6}1IO2SWmO2SWnQW@O4SWo!#6}=>O2SWp!#6}%qO2SWr!#6}1W8QQKQW9!#:/$!s:&5QT>QW!#WM's!#6}$`!#6}%_!#6}%G!#6}6?QWr!#6x1p+08:p+089!#7$@!#6{<!zj$!#7$a]p+07\!#7$UAO2SWtO6!uO&<p+07[!#7$3!t,%!s'+!#DD%>!#7$4q!#6`/l!#6p1!#78A87!#78A?!#7$~!#7$I\!ur%KQWt!#7$>A!#7$-A!w0&!{,$WQWc!#7$7`!#7$@SWuO2SWv!#7'~!#7'hQV5!#6y~!#6y[!#6pm!$rB%WwQ!#yJ%Q!#F=%QWAQWoO4SWxQ!#wS1W!$?f+86O2SWy!#UF%z!#4K/!#6pD@!#6p&!#V|?VqQWa!#EQ4!#6p1HO2SW{O2SW|QWOO4SW}!#6p==O2SW!>5y%X0O2SX1!#Fo2`QQKQV\!#9z$!s:&fQT>QWi!#6p%X2!#6p$_!#6p%!Cjr%4F!#6p6>QX1!#6k6!~}$QW`!#6q>!#6l<p+07d!#6qa!%W2$!#6qU@O2SX3O6SX4!uS&;p+07Z!#6t3!%X<+!s'$!#D&%=!#6t3X0!#6T/k!#6d1!#7+A86!#7+A>!#6t8SX5!#6w~!#6w3[!uu%JQX3!#6w>@O4SX6!#6z+@!w9+!=sH&WpQ@NO2SX8!#7$2_!#G&CX9!#6}~!#6}`p+07c!#6w~!#6wR!#6nm!+,L%X:Q!$3l%Q!#F-%QVlQW}O4SX;!#U-+!#49'V]!#Tt$X<!#4</!#6aD?O4SX!8AR$!#4f&!#fb98QWn!#E84!#6d1GO2SX>O2SX?QW!t_$@!#6d=<O2SX!@yz%XBO2SXC!#6d2wQQKQW@!#9n$!s:&}QT>QW!8TD%SXD!#6d$^!#6d%]!#6d%E!#6d6=QXC!#6_6!~m$QWmp+085!#6g<!#6b<!zR$!#6ga!$Vo$!#6gU?O2SXEO6!uS&:p+07Y!#6d3!$Wv+!s'$!#Cf%<!#6d4B!#6D/j!#6T1!#6tA85!#6tA=!#FZ~!#FZIZ!ur%IQXE!#6a>?!#FZ-?!w0&!{1$WQW~!#FZ7^!#6XDF!#6X~!#6XXQQ=!#6N~!#6NI!#6El!$_%%SXGQ!$>$%Q!#E[%QWDQX@O4SXH!#TN+!#3r'Vs!#T<$XI!#3u/!#6ED>!#F$&w!#F$?`QW|!#Db4!#6B1FO2SXJO2SXKQWiO4SXL!#6B=;O2SX!B|M%XNO2SXO!#6B2mQQKQWO!#9B$!s:&rQT>QX!<VE%SXP!#6B$]!#6B%!+x9%4D!#6B6<QXO!#6=6!~K$QW{p+084QQ=!#6C:!#6><p+07b!$A-MQQ=Q!$A&+XQ!#6V9!$W@$!#6VU>O2SXRO6!ug&9p+07X!#6V3!$XG+!s'$!#CE%;!#6V4N!#66/i!#6F1!#6fA84!#6fA<!#6V~!#6VIY!ur%HQXR!#6V>>!#6V->!w0&!{E$WQXA!#6V7]!#6VDS!#6V~!#6VPQU<!#6N~!#6N@!#6EcV=Q!$UH%!#E-&QWQQXLO4SXT!#Sj+!#3d'Vj!#SX$XU!#3g/!#64D=!#64%!#46&!#649wQX?!#D24!#641EO2SXVO2SXWQWwO4SXX!#64=:O2SX!>{|%XZO2SX[!#e$25QQKQW!us$!<hu&W9QT>QXG!#64&\!#64$\!#64%[!#64%C!#646;QX[!#6/6!~%$QX>p+083QQ=QXJ!#658!#60<p+07a!#65H!#5z;!$f7$!#5zU=O2SX]O6!uU&8p+07W!#5z3!$g>+!s'$!#B^%:!#5z4Z!#5Z/h!#5j1!#62A83!#62A;!#5z~!#5zIX!ur%GQX]!#5z>=!#5z-=!w0&!{3$WQXM!#5z7\!#5zD^!#5z~!#5zHQU!#dc~!#dc8!#5id:!$_3&!#DR&QW^QXXO4SX_!#Ro+!#3A'W3!#R]%`!#3D/!#5iD<O4SX!C]v$!#3n&!#5l9mQX!#C\5!#5l1DO2SXbO2SXcQX:O4SXd!#5l=9O2SX!@b-%XfO2SXg!#Dz2fQQ!#El$QV!'/\&V\QT>QV!-^N%SXh!#5l$[!#5l%Z!#5l%B!#5l6:QXg!#5g6!}s$QXJp+082QQ=QXVQXb!#5m6!#5h<p+07`!#5ma!$ty$!#5mU<O2SXiO6!uV&!ty$V!#5m3!$v$+!s'$!#Au%9!#5m4f!#5M/g!#5]1!#5}A!$^}3!#5}2:!#5m~!#5mI!>[w$8FQXi!#5m><!#5m-<!w0&!{4$WQXY!#5m7[!#5mDj!#5m~!#5m@QVM!#5e~!#5e-!#5\cU;!$pF&!#Cz&QWkQXdO4SXk!#R1+!#31'Vb!#Qw%l!#34/!#5\D;O4O2SXmO2!#3^'!#bt95QXW!#C+4!#5\1CO2SXnO2SXoQXGO4SXp!#5\=8O2SXq!#5\%rO2SXs!#5\2}QQKQWw!#8\$!tD&@QT>QV!#SX't!#5\$Z!#5\%Y!#5\%A!#5\69QXs!#5W6!}b$QXVp+081QQ=QXbQXnQXm!#5]4!#5X<p+07_!#5]a!%'S$!#5]U;O2SXuO6!uW&6p+07U!#5]3!%+Z+!s'$!#AX%8!#5]4r!#5=/f!#5M1!#5mA!$mlC9!#5]~!#5]IV!ur%EQXu!#5]>;!#5]-;!w0&!{5$WQXe!#5]7Z!#5]D!$&Q~!$&Q9QT6!#5U~!#5Lg8!$y^&!#C]&QWyQXpO4SXw!#QI+!~y+Vy!#Q7%x!~|0!#5LD:!#5L$yO2!#3N'!#D&9fQXc!#Bd4!#5L1BO2SXzO2SX{QV=O4SX|!#5L=7O2SX!&\`$SX~O2SY0!#5L2rQQKQX:!#8L$!uN&OQT>QU!6@X%SY1!#5L$Y!#5L%!,xe%4@!#5L68QY0!#5G6!}Q$QXbp+080QQ=QXnQXzQXyQT6!#5M2!#5H<p+07^!#5Ma!%9u$!#5MU:O2SY2O6!uX&5p+07T!#5M3!%:|+!s'$!#A8%7!#5M4~!#5,/e!#5=1!#5]A!$isC8!#5M~!#5MIU!ur%DQY2!#5M>:!#5M-:!w0&!{6$WQXq!#5M7Y!#5MCY3!#5M~!#5M0p+07]!#5Gx!#5>dA!%6?&!#C?&QV]QX|O4SY!#Ps,!~k+Vp!#Pa$Y5!~n0!#5>D9O4O2SY6O2!#3@'!#5>9}QXo!#BF4!#5>1AO2SY7O2SY8QV!t_$9!#5>=6O2SY!@w/%Y;O2SY<!#a029QQKQXG!#8>$!s:&\QT>QU!;Wz%SY=!#5>$X!#5>%W!#5>%?!#5>67QY<!#596!}B$QXnp+07oQQ=QXzQY7QY6QT6p+07i!#5A0!#5<<!yk$!#5Aa!%H3$!#5AU9O2SY>O6!u[&!v5$S!#5A3!%I:+!s'$!#@t%6!#5A3Y;!#4y/d!#511!#5QB!$gpB7!#5A~!#5AIT!ur%CQY>!#5A>9!#5A-9!w0&!{9$WQX}!#5A7X!#5AD?!#5A~!#5A$p+07\!#59o!#50d4!%?I&!#B{&QVsQY9O4SY@!#PG+!~]+W7!#P5$YA!~`0!#50D8O4SYBO2SYCO2!#35'!#539rQX{!#B,4!#531@O2SYDO2SYEQU;O4SYF!#53=5O2SY!'?\$SYHO2SYI!#CK2\QQKQV=!#83$!tD&iQT>QU!'i,%SYJ!#53$W!#53%V!#53%>!#5366QYI!#5-6!}4$QXzp+07nQQ=QY7QYDQYC!#53%!$u5%!#56,!#51<!yh$!#56a!%V>$!#56U8O2SYKO!u^'3p+07R!#563!%WE+!s'$!#@]%5!#564H!#4^/c!#4n1!#5FB!$epB6!#56~!#56IS!ur%BQYK!#56>8!#56-8!w0&!{<$WQY:!#567W!#56@SYL!s/%!#56xp+07[!#5-f!#4}d?!%Ok&!#Bb&QVjQYFO4SYM!#Ox+!~O+V_!#Of$YN!~R0!#4}D7O4SYOO2SYPO2!#3#'!#_p99QY8!#Al4!#4}1?O2SYQO2SYRQU8O4SYS!#4}=4O2SYT!#4}%UO2SYV!#C22@QQKQV!uy$!#a6'wQT>QU4!#4}&W!#4}$V!#4}%U!#4}%=!#4}65QYV!#4x6!|{$QY7p+07mQQ=QYDQYQQYP!#4}%!$c#-!#5$'!#4{<!yb$!#5$aSp+07R!#5$U7O2SYXO6SYY!ud&2p+07Q!#5'3!t0%!s'+!#@G%4!#5'4U!#4C/b!#4S1!#5;B!$csB5!#5'8SYZ!#5-~!#5-3R!uu%AQYX!#5->!|B$[!#51+7!w9+\!{K$WQYG!$S]$Y]!#572V!#CGB!#54tp+07Z!#5+]!#4{cTb!%Y+&!#BU&QW3Q!~u$!#OZ'!~J+V9!~J5!#4uD6O4SY^O2SY_O2!~w+!#Bt9\QYE!#AV4!#4u1>O2SY`O2SYaQUAO4SY!%%4>3O2SY!%%4%YdO2SY!%%42WOQQKQU;!#7x$!s:%X:QT>QU?!t|%!#4r$U!#4r%!-vs%4<!#4r64QYe!#4m6!|j$QYDp+07lQQ=QYQQY`QY_!#4r%!$QD3!#4u%!#4p<!yS$!#4uaRp+07Q!#4uU6O2SYfO6!ud&!|O$P!#4r3!t,%!s'+!#@'%3!#4r4!%%I0a!#4B1!#5&B!$aqB4!#Bw~!#BwIQ!ur%@QYf!#4o>6!#Bw-6!w0&Q!#4i%T!#Bw7U!#4f~!#4f0p+07Y!#4^T!#4Ud`!%or&!#B,&QVbQ!~U$Vj!~&3VL!~&5!#4UD5!#^U$gO2!~T+!#BI9@QYR!#5_?p!$nA%YhO2SYiQU4O4SY!@Rn=82O2SY!D64%YlO2SYm!#4R2\QQKQU8!#7O$!uN&GQT>QTb!#4R-T!#4R%!Ewz%4;!#4R63QYm!#4M6!|J$QY!}b$kQQ=QY`QYhQYg!#4R%!$@I87p!#4P?p+07Y!#4Ua!t`$P!#4UU5O2SYnO6!ug&!ub$O!#4U3!t,%!s'+!#?R%2!#4U4l!#3m/`!#3}1!#4eB!$_bB3!#4U~!#4UIP!ur%?QYn!#4U>5!#4U-5!w0&Q!#4U%!$~v8T!#4U~!#4U$p+07X!#4MK!#4Ddc!%e'&!#AQ-!~G$W3!}t3U7!}t5!#4DD4!#4D$oO2!~F+!#4D9OQYa!#5N?p!$ky%YpO2SYqQU?O4SYr!#4D=1O2SY!EHZ$SYtO2SYu!#4D2iQQKQUA!#7>$!s:%V=QT>QT`!#4D-S!#4D%R!#4D%:!#4D62QYu!#4?6!|9$QY`p+07jQQ=QYhQYpQYo!#4D%!#y|Ap!#4B:p+07X!#4Ga!'9<$!#4GU!xE$vO6!uj%!ue%N!#4G3!':C+!s'$!#?&%1!#4G4t!#3_/_!#3o1!#4WB!$]SB2!#4G~!#4GI!+Y%$8>QYv!#4G>4!#4G-4!w0&Q!#4G%k!#4G7S!#4G|!x2$!#4?B!#46dG!%a^&!#A2-!~9$Vb!}f3V@!}f5!#46D3!#46$wO2!~8+!#469\QYi!#5@?p!$im%YxO2SYyQTbO4SYz!#46=0O2SY!BQR%Y|O2SY!BQR2WwQQKQU4!#70$!uN&:QT>QT!3##-7R!#46%Q!#46%9!#4661QY}p!&'h:QYhp+07iQQ=QYpQYxQYw!#46%!#41Zp!$=9+!#49^!'FJ$!#49U3O2SY~O6!um&!uh$M!#493!'GQ+!s'$!#>f%0!#494|!#3Q/^!#3a1!#4IB!$[jB1!#49~!#49IN!ur%=QY~!#49>3!#49-3!w0&Q!#49%s!#497R!#49t!x&$!#419!#4$cSz!%^S&!#@n-YzO4SZ0!#M5+!}[+U3!#L{$Z1!}^0!#4-D2O4O2SZ2O2!~0+!#4-9iQYq!#58?p!$gg%Z3O2SZ4QT`O4SZ5!#4-<7oO2SZ6!#4-$Z7O2SZ8!#4-1X:QQKQU?!#7$$!s:%U;QT>QT!$h=&Z9!#41$Q!#41%!/r@%48!#4160QZ8p!%~<:QYpp+07hQQ=QYxQZ3QZ2!#41%!#4+_p!$,_+!#44\!'SS$!#44LU0O6!uc&!u^$L!#4#3!'TM+!s'$!+pI%o!#4#3Z7!#3?/]!#3O1!#47B!$Y|B0!#4#~!#4#I!@3<$8<QU0!#4#>2!#4#-2!s8%!#4#'{!#4#7Q!#4#l!wz$!#3w0!#3nd\!%[D&!#@N-!}k$Vp!}@3U>!}@5!#3hD1!#3h$:O2!}j+!#3h9wQYy!#?R4!#3h19O2SZ;O2SZ<!&e2$Z!=b0=7nO2SZ!@Ld%Z?O2SZ@!#3h2GQQK!&g84T>QSz!#@p-P!#3e%!F_#%47!#3e57oQZ@p!%z]:QY!'_B$QQ=QZ3QZ;QZ:!#3e%!#3`dp!#v9+!#3hZ!'{@$!#3hLVKO6!uf&!ua$K!#3h3!'|:+!s'$!#=u$7n!#3h4?!#3$/\!#381!#3xB!$fvBo!#3h~!#3hIL!#3h$;QV!$+m?1!#3h-1!s8%!#3h&Z6!#3h7P!#3hd!wr$Q@J!#3WfD!%X'&!#?z&QV9Q!}Z$W7!}/3!&qAA!#3W90!#3W$AO2!}Y+!#3W8X:QZ4!#4a4V?QTGO4SZB!#3?=mO2SZC!#3?%DO2SZE!$9%2=QQK!&iF'!t+&AQT>QS!'Kx/O!#3?%N!#3?%6!#3?6nQZEp!%vf:QZ!sJ$fQQ=QZ;QV>QZA!#3?%!#3:ip!#f&'!#3BY!+/W$!#M:U0O2SZFO6!uv&!uq$J!#3O3!+0^+!s'$!#=E$7m!#3O4D!~W0[!~g2!#3_B!$dhBn!#3O~!#3OIK!#3O$:QZF!#3O>0!#3O-!w0'Q!#3O%!&RQ8O!#3O\!wj$Q@J!#3>\RW!%TS&!#?M-ZBO4SZG!#K8+!}1+!&sQ%SZH!}40!~,/UUO2SZIO2!}G+!#3,9GQZ<!#47'V7!~t5V!A02%ZJO2SZ!&KR3:!~g$!&se%!tY&4!~g$!&}h%SZLO4SZMp!~e$!~m%M!~m&5!~m7mQZ!{O$!%rS7QZ;p+07eQQ=QV>QV5QZI!~m&!~hop+07OO!#WD$!~pV!+;D$!~pU3oO2SZNO6!uy&!ut$I!~p4!+<K+!s'$!#<M$7l!~p5!&L00Z!~02!#3$B!$S`Bm!~p~!~pK!,D:%9QZN!~p>3o!~p-!?Vr$o!~p,C!~p8N!~pU!wb$!~h$!~_1VG!{D,lQVDp!%j~:QV>p!&g@$=QV5QU<QV<!{D&!{?op+07!GHU$!',n/!{G=!sH$!{J2!'3_$!#TBMXO6!ur&!t@$H!{=4!'4Y+!'4^$!{=%k!{=4VC!zE0Y!zU2!{MC!$MgBl!{=~!{=KI!{=%8QU!$??>3n!{=/n!']O%!{=&VU!{=8M!{=Mp+043!6|s%5OQVQ!{+,kQVPp!%cC:QV5p+07cQQ=QU<QU5QVM!{+&!{#op+07M!{+%!',F>ZO!{25K!{22!'+d'43QVS!uR&!uM$GO7SZP!zg2!',;+!',@'4!v5$!@d[$SZQ!zm+!sz&O!yx0X!z02!{$C!$GTBk!zp;SZR!zs~!zs3H!u~'87QT]OBSZS!zy=mO4SZT!z|,m!s;%2SZU!{#'B!{#-p+04!@a1&7L!{&5SZVO2SZWO2SZXO2SZYO2SZZO2SZ[O2SZ\O2SZ]O2Q3QQ5OQZO!7&Y$XQQZ]!,9}/U!s_$^!s7$!%[V%f!+'J&SSZ_!+Uv%Z^O2!%[n&g06YOSZ`!%[{$6SZa!|C$!z$+Z\!-^C$83QZPQZ[p+03e!s4$QQZZp+040!s4$RQZYp+04?!s4$SQZXp+024!s4$TQZWp+02!}F$ZUQZVp!6w/%3!7fA'!s$]g06ZmSZbp+!'6P~!'6P3QhQ!#`]%!s%59Q1Sf!w%+!wG$!x[$!s+&12E!s82!s+2SZc!ym'7HQVQOKeOP!'M}JxQVIO7p,9gret_mret!s:&2O6Q!'vZ8mO4f0!A/8$3!FuN]!#D9+lO2p!$Vt'O9!vZ$!'BQM!#?F6!#yB+!#6rT!,-&+!x?$!1NC~!1NCCZF!'BD%:!'BDGUBO7e!,M/$35p!,L++5!s+4!#CN$!+74'd!'yQ$!+9/;k!,L20!+8K0l!,L2-!+83/m!s]/0QTpQ!+4V-s!tC&!+4A'v!'{#/w!'z]-!s:&u!,ac$Zd!s7'y!'yO,g06\Y!+32+ZdQRNQROQT|QT}!tm'nQU:g06];Q3CO1SZeO!'z^$!,QA%!'xV+f0Q1rQU!C~]$SZfg06]YSZg!s9$CQ3=QU@!,Vz-U@!'@a1VB!,Vm}Q!'@QC!A>@E!E`w$CO2!75HAQ3F!'?8&!'>K$!'>],!'?5ZZ!GUZ$y!-W%'5QZf!wE$g06^<SZiQUN!z#$QVTQ!'D&V=QY!DrM%Zj!w\&Y^O2Q3O!wj,YB!,kA5SZkf2!79e$ZlQ3If5!s3&mQKIf8!s3&nQKCf;!s3&o!,p4\!'EA[!,oy/=O1O3SZp!'ET%t!'EIG3tQ7lQZ!AEB&O7SZ!AW,+Zq!,ZjBSZrQ!,Vw%!>z\$ZO1SZs!@,Y+!=\`,WQZs!A7d+AZ!w:0!sr$tf0QXap!-Dr%B!z'+y!yM-w!yq-!,ZySi3!G3v&8pB213Y!yoZZjQZkQ!y0$Q!y%$Q!xz$Q!xs&!'Jyu!}e/T5O2SZu!xNHZu!xN2!'JqA1D!t,$Q37QT5!wk&!~W0!wRlp!wG$O!+0Y&!+2g$3e!s=$!s;+:!s;$!,[q+V5!-OJ5T4O1SZvO1SZw!+vG%ZwO2O3SZxO2SZy!#P5%!,Xe/!,Va'!F{m$HO4!,Xu:!#aZ%!,[E'!+848nO4SZzO2SZ{O1SZ|O2SZ}!#Gq+~!,[E487QZ!8mq$!sD%!,[=7!t;9mO4O2S[0O1S[1O!,[=/R{Q!tF'!,Zm-!sR%!u~-66!sN+!,Zm1[2O2S[3!#KS$RkQ[3Q[3!,Zm=QR~!t,$!,Zh$QS0!s4%!,Zc+43!um3wO!t2$4!w>%!,Z^&!#Me&!#OT$!,Z^DmO4S[!@:1$!#P1&!,Z^GmfmO5S[6!-sZ1{!sl+!,ZT-!t/2PSQVM!s4/!sO&d!wm<!s|4!#DI%!,ZYJm!,ZYR!tD1!,ZYA!tq42y!s40w!ub6g!soE!,ZE:!w;$!-u60n!ty63!tyIu!sa/!-sy02F!u/6m!vMN!,Z,8!sS9fu!uq3fi!yq0t!sD+[!v@AJ!v@3!,Y^Hm!,Y^e[7!GS5T!s%~!s%o4O!+YF@!s$=S[8!sKE!s$YS[9Q[1!{{$4f!GQ{$!,]l/[1O2S[:!#[Z%!sA&S7Q[7Q[9O2Q[:O3eQ!,]\1[1O!,]\587Q4QQ[!,$0$1S[;!s{&SQ[4Q[;!,]a9V5O2!#:@&6k!#:O,!,]a&V5!-bW+ZxO3S[<O3S[=Q6j!sB$9!s<$!,]o&Q!,]j&43Q[=!,NE$O5S[>!#9T%!#9c%>Q[3!,]^rZNp!%Xu-7!1^}X!$D97!#g0+!#flT!$$z+Mp+07!1^}~!1^}CYv!#Vd%!1^s_S[?Q!'wi&T!us$!'wi3!,Y|e1KQZv!|W/@!|j5A!s95!BM%$`Q[BO2O3S[CQSMQ!,Yw-!+~k-!sg$!sM$D!,Yo5!t@$2O3QZxO5S[E!,Yo5V8!$@&,!'}k0Z}!'}X/VE!$2]$M!#;D&!,1U,!+}|,[FO2S[G!vs8O7S[H!+}n/[CO2S[I!~G%!+}n+YO2Q[I!+}n2[C!+}n@!uW$!#EI$!E|u$!+}n%!s^$[JO3dQ!,Ym244!#3'&>Q[<!,Ym'Z|Q!,Ym6Q!,Yh'[Df0QZM!,VL$N!+}3&Y!,VL'M!,VL&!$x|$!z5$!,VL&[HO2S[K!,VL$[K!,VL,Z{Q!,VLnZFp!%ss-7!E%2X!$]t7!#cF+!#{JT!$A{+Np+07!E%2~!E%2BQYn!#3V%?!+{un!$2?-!$2-166!$1s/Z!'U&%NQ!|A%!$0S5!#Lk'!#9^$[?!}vK!#M=$Z{!+0X1VEO4S[!wF$MQ!}_:!,5WH!#5o3Qa!#4}2!s$3S[M!#55&M!#4f$NQQ_Q!-et'!#52'SOO!-eo6D!,4m,Sh!,4L%Sh!sq%OO4S[P!#5;%!uX'!-`;-Z!-]y$S[Q!#4r3!#4x'U!t}1RO2S[S!sU7\QTVO1S[!G5%'S[UO2S[V!+F>1[W!w%8!,4O1[NO2S[X!#5_1[GO2Q[X!#5_3N!#5_AP!#5_'Y!#5_/NO1Q[Y!,4O;!z|D!$9=-!#UI8o!tE%Z!$:C1!{N+!$+n$!{M7!#5{$V!ww4!-e4+[G!,5++[OO3!s?/!,5+5[WQQwQ[QQ[FQ[RQ[U!,5+%[O!,$0%!xK%[!s4'U!,57%[QQ!,57-!tX%[Z!-dt@!v,9!$V&$!-e-uY~p!&YP-7!1]vX!%>y7!#yb+!$TsT!$+8+Qp+07!1]v~!1]vCY!+7]&!1]lo!$h{-!$hj=!x|9!$hj$[\!$hj1!$fo+!,13&[SQ!#3N2p!$g08O3i3Z2K3pB113Z!-a{1!tZ?0!zX+S[]!,-z%!-b,G!sv:3O4S[^!#^o$_f0O2S[`!,0V0!-bE8!v+$1DO2S[a!,0Q-[_QR>!,%s$[^!+n{$[bQTqQ[^O1S[c!sp/[!:kf$S[!,3G%RNQRO!sb%!t{95!,&W&[e!-Xg&[fQ!#fK$!s9$O3S[g!#w/+!sl96O4S[hQ!#w?&R!HZB$]S[i!#w8$[!BKC%[jQZg!s4$CQ3=QY!ETO/Y!ETO2YG!#w36!#t35[j!+Zs$Zi!tn:7O4S[k!w>$!tF$!D6{%[l!tI'T!tI3!CDL6S[m!-e4<=!tI:<O4S[n!uu&o!t0&[n!#u&1!sb9>O4S[p!#uD6[q!#ysG!#oK-ZrQZtf0!t9:FO4S[r!2S-&!#mT8!-M{_p!#qu$[lQ!vd>[oQ!uPV!#qu}n!#w:Hn!#qjS1DO2QKH!#qb8S[s!vq-!w7`!#qe'[kQUH!#qe&Z!s;'h!s;$Q!,5dkY!'tI'!'d0$S!#<|X7p!&5<4!#=-+!&QwAp!#==4!#Za+V!td$!#<|~!#<|BX!,Jv&G!#ZW`t!#=#2!%j$-!%io=[kO2S[u!%iU1YWO4S[!&7j$Q[Sp!%g]8S[wg06_bS[xp!%`x%!+6}%!xe0!'L32!&+65!#SM,!%?2T!tm$Rp!xB'QQ[wp+08Fp+08Ep+08Dp+08!''`'!&gh+!@+v%f:!#=r%1;!#=r+U{!,Ew'!,2M%[yQ!,2H@48O4S[zQ!,2FA!sM%!Fc:$S[!C__$!$5z+!tY&UH!tY5!tn$!tZ&}!tZ+f0!t?'!sr55wQ[kf0O6QYOf:!#>X'!$=k747O4!sb$ep!$b#%!5>l$np!$Ig&!/+K$!&qN~!&qN@!s/k!&cSdqQV!GQr%!|Y$p!'6w%[!,y['[QW!/[;%\!-k9-8KO2S\!7aF1[QV!7}z%\!-kJ28XO2S\3O2S\4QVkO4S\5O4S\6!sx,MO2S\!$cs65[QV!'zY%\!'J-,EO2S\9!sJ-!,<E%\:O4S\!?`8+8IO2S\!/}P3W!3ii%\=!#IMEOO!'z[%!%36?!t&,!/+|%\>!u}3YO2S\?O2S\@!sU-!+GJ%\!+[g-8JO2S\!A0f3W!'mN%\!6tQ28WO2S\DO2S\EQW4O4S\!&,6>LO2S\!&,6%\HO2S\!&,62!tA,!'?0%\JQQKQVt!ts/!s`$K!sX4!wu'LQT>QV!$uH%S\M!#Lt$n!#7/%m!#7/%U!$gv2fGQ\I!y|$!v#$!+4JE!&vK8p!#7E'!%NY/[S!'+y:!#J@$SfCQ\!JRb&!s6$@Q\!,:J%1Sf?Q\D!0AZ+!$gn5!#Sf$!$s`UOO2S\NO6!ut&Jp+07i!$_W3!#Tm+!s'$l!$\c$L!$_W3\!&,x/!+4HC!+Fx2E!s62F!s62M!$_W~!$_WIj!ur%YQ\!$gn>4O!$s`-O!w0&!{~$!+G@,MO2S\O!$_d7n!$_dBS\!8S:%0!',I~!',II!s-&!tN'!+5,C!s-&X!|A$!#;[~!#;[~!#;RdW8!#7^&!#55+FO2S\QQ\AO4Q\BQ\FO4S\!A^\+!#6D$!sm1\J!sE,DO2S\TQVtO4S\UQ!#6#'\L!#9jE!:A,&V!%+_?\8Q\4Q\:O4Q!#;&'\!%Ez3VO2S\!s'$WQVcO4S\!'/9>KO2S\!'/9%\ZO2S\!'/92\2QQKQVkO4Q!#>i'\0QT>QVq!#8;&!'/9%m!#8;%!0DL%4T!$y358LQ\[p!#5H%8I!#8>F!#89<p+082!#8>T3!#8>1D!#8>-V!#8>?!+Y\%!#8>TNO2S\]O6!ut&Ip+07h!#8>3!$[Z+!s'$k!#5J$K!#8>4!'/X/!+5BC!#8N2D!#8NAL!#8>~!#8>Ii!ur%XQ\!'/X?N!#8>-N!w0&!{R$WQ\G!#817m!#81D^!#81~!#81~3Wp+081!#8%~!#8%v!#LLd`!#JW&Q\9!#5z'\XO4S\_Q!#L+1\2QVi!#Ka%`!#5+/!#7QD!:Y#&!#5S&!#7Q9JQ\E!#Gf$!#8X9p+08UO2S\aO2S\bQVzO4S\!?]O=!#JC$d!#7Q%eO2S\f!#7Q2CQQKQW4O4Q\!&},&\AQT>QW!&]Z&\g!#7Q$l!#7Q%!Gw7%4S!#7Q6KQ\f!#4[&8Hp+08G!#7TD!#7O<!zX$!#7TTD!#7T1V!#7T-a!#7T?!$j|$!#7TUMO2S\hO6!uw&Hp+07g!#7T3!$l'+!s'$!#Ex%J!#7T4e!#6\/!+5`B!#7d2C!#7dAK!#7T~!#7TIh!ur%WQ\h!#7T>M!#7T-M!w0&!{U$WQ\!'1?8l!#7TDi!#7T~!#7Txp+080!#7L~!#7Lm!#7Cdw!#VW&Q!#GI%Q\KQ\cO4S\jQ!#XG1\CQWC!#W|%k!#4v/!#7CDL!#7C%W!&_j?\2Q\W!#FP4!#7C1TO2S\lO2S\mQVqO4S\n!#7C=IO2S\!C;q%\pO2S\q!#7C2=QQKQVc!#:@$!s:&:QT>QV!%up%S\r!#7C$k!#7C%!HNL%4R!#7C6JQ\q!#4J&8Gp!#gb'!#7FB!#7A<!zR$!#7FTV!#7F1a!#7F-l!#7F?!&aF%!#7FTLO2S\sO6!uz&Gp+07f!#7F3!$?~+!s'$!#E$%I!#7F4p!#6N/!+5~B!#7V2B!#7VAJ!#7F~!#7FIg!ur%VQ\s!#7F>L!#7F-L!w0&!{X$WQ\d!#7F7k!#7FDt!#7F~!#7Fpp+07o!#7>~!#7>d!#75dm!#l'&!#G,&Q[~Q\nO4S\uQ!#j]1\=QVa!#VG%v!#4h/!#75DK!#GR&!&+%?\CQ\b!#F44!#751SO2S\wO2S\xQW8O4S\y!#75=HO2S\!G2W%\{O2S\!G2W2\LQQKQVz!#:2$!v7&tQT>QV!'~b&\}!#75$j!#75%i!#75%Q!#756IQ\|p!#700p!#wl'!#78@!#73<!zL$!#78Ta!#781l!#78-w!#78?!+WW%!#78TKO2S\~O6!u}&Fp+07e!#783!$\h+!s'$!#Dd%H!#784{!#6@/!+6BB!#7H2A!#7HAI!#78~!#78If!ur%UQ\!&+<?K!#78-K!w0&!{[$WQ\o!#787j!#78C]0!#78~!#78hQY7!#7-~!#7-[!#hKd5!#x$&!#Fg&Q\QQ\yO4S]1Q!#v`1\LQVx!#Us$]2!#4X/!#6}D!;D~&V!+#E?\=Q\m!#En4!#6}1RO2S]3O2S]4QV`O4S]!&-x=8GO2S]!&-x%]7O2S]!&-x2\0QQKQVq!#9z$!uK&kQT>QVm!#6}%]!$G/%i!#6}%!1<g%4P!#6}6HQ]8p!$/f9BQ\l!#6~>!#6y<p+07n!#6~PQ\lQ\lO3S]:!#7&/w!#7&,]3!#7&?!&sX%!#7&TJO2S];O6!v&&Ep+07d!#7&3!$91+!#79$!#46$G!#7&3]!&/?/!+6`C!#7:2@!#7:AH!#7&~!#7&Ie!ur%TQ];!#7&>J!#7&-J!w0&!{`$WQ\z!#7&7i!#7&D<!#7&~!#7&`p+07m!#6|~!#6|R!#Frdf!$1|&!#FM&Q\9Q]5O4S]=!#U]+!#4K'Vo!#UK$]>!#4N/!#6sD!;\f&!#4u&!#6s9LQ\x!#ET4!#6s1QO2S]?O2S]@QVwO4S]!,nO=8FO2S]!,nO%]CO2S]!,nO2\AQQKQW8!#9p$!s:%W4QT>QW!-cN%S]!$r6%h!#6s%g!#6s%O!#6s6GQ]Dp!#6n5!~M$Q\wp+08?!#6v<!#6q<!z>$!#6vRwQ\wO3S]F!#6v-]!$1B-]?!#6v?!$Gu$!#6vUIO2S]GO6!v,&Dp+07c!#6v3!$H|+!s'$!#D-%F!#6v4!%is/!+7$C!#7-2?!#7-AG!#6v~!#6vId!ur%SQ]G!#6v>I!#6v-I!w0&!{c$WQ]!&2M8h!#6vDH!#6v~!#6vXQ!+G0~!+G0~!+G00V}!$=e&!#F3&Q\TQ]AO4S]I!#U3+!#4;'W6!#Ty$]J!#4>/!#6cDH!#ff&!-q5?\0Q]4!#E:4!#6c1PO2S]KO2S]LQVmO4S]M!#6c=EO2S]!,uX%]OO2S]!,uX2\:QQKQV`!#9`$!tD&cQT>QV!@U$%S]Q!#6c$g!#6c%f!#6c%N!#6c6FQ]Pp!#6^5!~:$Q]!sJ$>!+Fw<!#6_=p+07l!#6dQ]3Q]3O3S]R!#6d/?!#6d-K!#6d?!',=%!#6dTHO2S]SO6!v-&Cp+07b!#6d3!$SP+!s'$!#Ch%E!#6d4!%qg/!+7jC!#6t2>!#6tAF!#6d~!#6dIc!ur%RQ]S!#6d>H!#6d-H!w0&!{d$WQ]B!#6d7g!#6dDT!#6d~!#6dPQYD!#6\~!#6\@!#6Sdr!$S]&!#Ek&QViQ]MO4S]U!#Ta+!#4''V^!#TO%V!#4-/!#6SDG!#F8&f!#6S?AQ]@!#Dr4Vv!,_,$]W!#6;=DO2S]X!#6;%YO2S]Z!&8{2tQQK!,`^'!s:&zQT>QV!0e+%S][!#6;$f!#6;%e!#6;%M!#6;6EQ]Zp!#665!}i$Q]?p+08=QQ=Q]K!#6<8!#67<p+07k!#6<R!#EZ$S]\!s:-KQ]KO3S]]!#6@'Vu!#6@?!$a^$!#6@UGO2S]^O6!v3&Bp+07a!#6@3!$be+!s'$!#C2%D!#6@4Y!#5H/!+%N2!#6PB=!#6PAE!#6@~!#6@I!,sP%QQ]^!#6@>G!#6@-G!w0&!{i$WQ]N!#6@7f!#6@D_!#6@~!#6@HQYQ!#68~!#687!#e6d9!$^d&!#E7&QWCQ]WO4S]`!#Su+!#3w'!,mW%S]a!#3z/!#4s-[!@[9$!#42&!#5p9:Q]L!#D#'Vg!#5_4W!&_Q%]bO2S]c!#5R2kQQK!,mA4T>Q!-';&S]d!#5R$e!#5R%!22u%4L!#5R6DQ]cp!#5M5!|{$Q]Kp+08<QQ=QVuQVd!#5S6!#5N<p+07j!#5SK]]!#5E+VuQVuO3S]e!s7'dQVdO3S]f!#5I=!'=I%!#5ITFO2S]gO6!v&&Ap+07`!#5I3!$q'+!s'$!#Ao%C!#5I4b!#4Q/1!#4a1!#5YB<!#5YAD!#5I~!#5II!,oS%PQ]!,L1?F!#5I-F!w0&!{S$WQ]X!#5I7e!#5IDhO2S]i!#5L~!#5L>Q[u!#5D~!#5D-!#5;QVh!#Qx,n!,y@:!#C^9EO4O2S]jO2Q!-7d-!-3'+!#3R$!-3';!{q%!-3--p!${/0QVup+08;QQ=!~+${Q]j!+DZ4!-3?N!#3S?e!s+$!#3V'{QV{O3S]!5>v$W?O2S]l!yY~!yY8!+?7~!+?7WWB!#Hm,!-$i<!yH9D!yH%m!-$l1!,~q+!yH%!,~qMp!%%L0QVdp+08:!yH${QWFQ]m!+<V5!yD=p+!-#'2!yI@!s+%k!yI&WFQWFO3S]!/bC$WNO2S]o!yI~!yI0p+!,xh{!y:S!,w$,!,vb=!y:9C!y:%p!,ve1!,tj+!y:%!,tjRp!%/['QV{p+089QQ=!wx$SQ]p!&P2$83!y=1!y8=!w2$!y=Mk!s+$n!y='SQWSO3S]!EmS$W[O2S]r!y=~!y=$p+!,nar!y+S!,ly,!,l[=!y+9BO4S]sO2S]t!,la1!,jf+!y/%!,jfW!#3;$WFp+088!y/$SQW`Q]t!y/&!$[i%!y2-!,jxN!y2@n!s+$q!y2'`QW`O3S]!=ra$WhO2S]v!y2{p+!,d]i!xyS!,bu,!,bW=!xy9AO4S]wO2S]x!,b]1!,`b+!xy%!,`b\QWSp+087!xy$`QWmQ]x!xy&!$A7-!x|+!xw=!w%$!x|Mq!s+$u!x|'mQWmO3S]!-Zl$]zQ!,[Nvp+07d!xt^!xkS!,Xp,!,XR=!xk9@O4S]{O2S]|!,XX1!,V]+!xk%!,V]_p+086!xk$mQW{Q]|!xk&!#Qo2!xn'!xi=!v{$!xnMu!s+$y!xn'{QW{O3S]}O2S]~O2S^0Q!,QBnp+!,PJW!x`R!,Nb-!,NQ=!x`9?O4S^1O2S^2!,NT1!,LY+!x`%!,LYd!x`${QX>Q^!'Dp&!#et87!x^A!vu$!xcMy!s+$}!xc&X>QX>O3S^!#f%$!,GGfp+07b!xUL!xLS!,Di,!,DX=[pO2S^4!,DD1!,BI+!x2%!,BIg!va$JQ^4!x2&!#IeA!x0<!vU$!x5M}Q1fQ^!#zN%QXJQXJO3S^5!x5%!,<~]p+!+/<E!w|S!,:Y,!,:H=!}J9=O4O2S^6!,:K1!,8P+!x;%!,8PjQXVQ^!+VF&!x6[p!%Qu'!x>J^!s/$^5!x>'VQXVO3S^!4gD$!,3BVp+!'~l<!x,S!,0u,!,0d=[nO2S^8!,0M1!,-R+!wn%!,-RmQ^8!wn&!wi`p!%V`'!wqI5!s+$7!wq'bQXbO3S^!G|E$!,%FNp!'v04!w`S!+~y,!+~h=!|g9!+~h$^:!+~h1!+|m+!ww%!+|mn^!'L;&!wrep!%[T'!wzG7!s+$9!wz'nQXnO3S^!1|H$!+wcFp+07W!wr$!wiS!+u>,!+u,=!wi9!+u,$^<!+u,1!+s2+!wi%!+s2n^!'0X&!wdjp!%{^'!wlE9!s+$;!wl'zQXzO3S^!,jB$!+n&>p+07V!wd$!w[I!+k[-!+kJ=!w[9!+kJ$^>!+kJ1!+iO+!w[%!+iOn^>!w[&!wVop+07Y!',/$X!w^A;!s+$=!w^&Y7QY7O3S^!4=_$!+dG6p+07U!wV$!wMA!+ax,!+ag=[zO2S^@!+aM1YJO4S^Ap!w1$!w9%!+_Un^@!w9&!w4op+07X!w9%!u&/!w<9=!s+$?!w<'DQYDO3S^!>/D+u!sf$O1Q!+Z\0p+04=!'4>+[w!uz,!+TRQ[u!uz&!uuop+07W!uz%!%mw>^C!v$,?!s+$!245&YQQYQO3S^DO2S^EO2S^F!v-,U!#|c1!t/$R!t+%!+Td3S^G!#|31!sU+!%mm+4=!yM$!'4b$^HQ!'4b-=QYUQYZO4S^IQ!#z~~!#z~0R!te+!+SZ$S^JQ1fQ!+SC$!+S4$!+S%&p+04?!#z\&!+S+5S^KO2S^LO2S^MO2S^NO2S^OO2S^PO2S^QO2S^R!'2p'^C!'2p$^FQ^R!s/$?Q^E!&Vt%Y7!sC&BQ^D!s:'D!sb%!x#$O!0?H$!'2U'UO1Q^Qp+078!s^$GQ^Pp+03o!s4$HQ^Op+04:!s4$IQ^Np+04I!s4$JQ^Mp+02>Q83QY[Q^Lp+02!{]$Y\Q^Kp!JOR%4!3Kq'!s$]QZbp+!%tk~!%tk$p!#z9%47Q[RQ!#DB%!s%5!#y&%f7QWm!|1&!s6$1QW{O!$KG&0QX>O!#;w+C!s+$B!'2i@pB013!{W$!~f$RQ[wOKeO_O4i3[3HewpB213[!%~v$p!',6+Z!s810!&#<%3~Q[]!'+K%!&5\9[`!',00!&4}/[a!',0-[_QRbf0Q[bQ!&4W,[!'-9%RhQRiQ[fQ46Q[g!1P0-YD!&s=2=YO1S^S!&s5%^SO2O3S^TO2S^UO!&s5?=!&s5Q!%xR87O4S^VO2S^WO1S^XO2S^Y!&KX&S^Z!&s55@Q^UO2O2Q!sD%!1OL8!t;86!#@:$[O1S^\!&s53!tF'!&s5-!sR%]!u~,66!sN+!&s51^]O2S^^!$/K$RkQ^^Q^^!&s5A^!23K$!&s5%!s4$!&s5,<!um3SO2O2S^_!&s51<!sE%!$3=$!&s5C46O4S^`!&s5S46fvO5S^aO!1Nm8o!&rA5QAaQ!t92PSQY_!s4/!sO&d!ww<!s|4!#93%!&s?I46!&s?Q!tD2!&s?@!tq52|!s40z!ub6g!soE!&s?:!wE$!&s?0q!s[+^\!tG-x!tG/2!2hu/2m!tc6m!v%N!&rs7!sS52k!uF1fr!&rl/v!t#5[h!uzDJ!uz3!&ryG46!&rye^bQ[8Q^\!wO$_fP!&nk4^\O2S^c!$;0%!&nk+!s`$O2Q^c!&nk5^\O!&nk6@Q4QQ[!JNx$1S^d!s{&SQ^_Q^d!&nk9YDO2!#5v&!&nk$!#6,%!&nk&YD!&nk+^TO3S^eO3S^fQ6j!sB$9!s<$!&nk4<Q^f!&nk'^g!#52%!#5A%gQ^^!&nk/[tQ!&5L'!&`#$!#FS2!&iv\=[O1S^h!&[@3^i!s95j!&[S%^j!#:w$k!&ib>!sg$!sM$l!&ib5!t@$2O3Q^TO5S^m!&ib5!&8y=^Y!&8f3!v=%!#3b%!&ib,!&[7,^nO2S^op!#J4:p!&[%/^kO2S^!GF5$!&[%,VO2Q^q!&[%2^k!&[%@!uW$!#;v$!2@m/!s^$^r!&ib7=!yz'7Q^e!&ib'^XQ!&ib@^lf0Q^A!&ib$W!&Yi&V!&ib'V!&ib'>O!&ib2^pO2S^s!&ib$^s!&ib,^WQ!&ibnY>p!$:Y-7!E0]X!#fJ7!#Q++!#PhT!&il+W!td$!&Ba~!&BaCR!&Ba%!E0^o!#Xe=66!#XR3!v$$Q!|A%!#XO5O!&ib1t!}vK!#Cj%W!&Cf6^t!t<%!}_:!0x;N!#5X<!ISE$!~v'u!#5A2!s$3S^v!#5Q&v!#5&$w!&i~81sQ!st$!2Pt8!tD$!0ww8!0yc&O1S^x!&jG%^x!t:%yO4S^z!#5x%!v='!&eN-^!2Ij$S^{QQiQ[S!&iI1^|!vh8!&iI1^wO2S^}!#5F1^oO2Q^}!#5F3w!#5FAz!#5F'~!#5F/wO1Q^~!&iIA!#`JJ{O2S_0!#`J5!zv$f0!zu;!#5K$!vb5!&i2+^o!&i2+^yO3!s?/!&i25^|QQwQ^{Q^nQQhQ[R!&i2%^yQQxQ[[O9O4Q^{Q!&hw4_0!&hwA!#N:8:O!&hwxXip!$l;-7!D|SX!$,s7!#X+'!#llU!#`l+Z!td$!#7>~!#7>BWt!#7>%!D|Lo!#vlI!x|9!#vl$_1!#vl;!0s+,!~|3p!#w,8O3i3\2K4pB113\!&hw7!tZ99!zX+S_2!&hwO!sv9<O4S_3O2O2S_4f0O2S_5!&hwF_!0AD%2S_6!&hw-_4!&hw'_3!&g|$_7QTqQ_3O1S_8!sp/_7!sh&9!&hw3!t{9>!&hw&_:!&hw&_!0ZS&!s9$O3S_<!&]`lX3p!%]h-7!D{9X!$P,7!#B9'!$3<U!#bk+^!td$!}e~!}eE!LN1%8!D{2ES_=!}hN!$=cH!y?9?O4S_!51x$!$=`8!'|;$!$=`5S_?!0gL$!&X~9!t$$@Q40Q!0gB'X=!&Z?&_A!&[s+^1QUHO2S_BO1S_C!{V$>!{V&!s'$Eg06aP!{t&_A!0fk-_!2M0$g06ajQ_CQ_D!#rr%3~Q_C!sP0!2Mz%ULQ!0eM&]{!tG&FQUPQUQf0Q]wQUH!|6&]w!|6&Gf<!&^@&DQ!0cc'U!?kO$!~\%S_HQ7>Q]s!0cB$pB!0c=&_G!0c=/!t-$!0c=7!t#$!0fa$GQRKQRF!u/&UO!'lT-RM!0fX=!2NT%!sq&R!0h5$!2NQ%f0!xp:@O4S_IQ1D!&te+_I!&tK$[if1Q1rQ_!Hc\$S_JQZg!s4$CQ3=QW~!&rw$_K!&km%W~!&rw1W!IW|6S_L!&tE6_J!&tE'!tw9AO4S_M!&tE'Wp!tL&N!tL'p!tL3!FMb6S_O!'jGV!ta9JO4S_P!v;&Q!tH&_P!&t]1!sb9LO4S_R!&t]6_S!'dj;!&tE&!sy9PO4S_T!#8N$!'gGw!zi$YQ_NQ!vdV_QQ!uP2!&qo%!'dVg!s-$\!|d+!20]$!~[+@!0lw4_@!0lwB!0P@$!0L_QWtQ!0lS$!0clp!#AL$UHQ!0l<N!0l1$!0jA<!0gmL!sp&!0h_e!0VV%!0gw<hQ!0d|+!0dqC!0daL!%Xu%7QUvQUz!0\l5V3!0PGR!0P;L!0P/L!0O{X\!#BB~!#BB[_=OOS_UQ!$bJX_MO2S_V!$b05S_Wp+!/Co?S_X!0L50Q!0L06X3!0L0$_Y!0L0;\Q_UQ!ss+WQ!0L'0_Y!uh&!wCL!$i]6!#am'!$M`U!$&G+!wM$!4pU~!4pUCW!Mbn%8N!0KvV!$bcI_IO2S_Z!$bI5S_!u~$!/:'=S_\QVR!wM~!wM+p!&\d%4@QX4!0I4%[Q_\p!,|Z%5fp!8N3%4>Q_KQ_LQ!0D''!0Ch~!0Ch~!0Chp\LQ\K!&df1PO2S_!En',V!4t8%_!@ah-8TO2S_!<,,3\!16A%_!/a`3aO2S_!s'$bQ\!8,h08V!&tl:\!&x6%_!/t7,NO2S_dQ\>!sh/RO2S_!KWE3W!2f0%_!#NaFXO!%N+$\C!{W,!v[<[Q[!ITZ-!u],bO2S_!-^m,[!&}:&S_!5[3-8SO2S_!4Nw3V!3Zi%_!4Nw28`O2S_kO2S_lQ\!}=$!HZg=8UO2S_n!%@j$_oO2S_p!w%<!0@:%_qQQKQ\8!ts/QO2S_!5}L3V!<5I%_sQT>Q\!6@O'S_t!~?$!~x%8!38c%4^!$G#2fGQ_p!yY$!v#$!&gWF!%Ah7p!#3c'!$c1+S_u!/62V!&y_&!%@]TXO2S_vO6!uI&!vU$2!%@]2!$=@,!$Fy$!&30&!%@]2_o!$&t'p!&U~E!&fd2N!s62O!s62V!%@]~!%@]H83!ur%bQ_!,HM?X!%@]-X!w0&!{S$!&xD,VO2!%@g687!%@gC_wO!%O2~!%O2G!s-&!&xA_>!#:b~!#:b~!#:Ye0!#7&0!{W%2S_xQ_hO4Q_iQ_!3bR-8U!#5Y1_qQ\7!#5H$!#5;'_s!#8xEW!#8x&!-br?_cQ_b!#:E$!#:8'_!/7L3_O2S_yO2S_zQ\CO4S_{!#7~=TO2S_!Ix#$S_}O2S_~!uK3`QQKQ\JO4Q!#=Z'_^QT>Q\!62>'S`!$_k$!#7O%!3hT%4]!$WP6UQ_~p!#5/&R!#7RF!'AqA!#7R,`1!#7RW!$L`$!#7RUWO2S`2O6!uI&!vp$1!#7R3!$W6+!s'$4!&3X&!#7R3}!#6Z/!&V2B!#7b2M!#7bAU!#7R~!#7RI2!ur%aQ`!-T=?W!#7R-W!w0&!{#$WQ_n!#7H76!#7HC`3!#7H~!#7H~!&wX$:!#7@~!#7@v!#77dA!#H~&Q!#Hn&_eQ_{O4Q!#JG1_`Q\S!#4S4!#6xD!=n]&!#4z&!#6x9qQ_l!#8#?p+08^O2S`4O2S`5Q\=O4S`!0v#=8SO2S`7!#6x$`8O2S`9!#6x2jQQKQ\2O4Q_!%C5&_hQT>Q\0!#6x+:p!%0>$ip+084!#6x%\!#6x6TQ`9p!#_8'p+08P!#6{D!'Qi@:!#6{-;!#6{W!%CW%!#6{TVO2S`<O6!uL&!uG$0!#6{3!$g-+!s'$!#D[%S!#6{3`8!#6'/!&UuB!#732L!#73AT!#6{~!#6{I1!ur%`Q`<!#6{>V!#6{-V!w0&!{&$WQ_|!#6{75!#6{D=!#6{~!#6{xp+08!'U,~!'U,n!#6jd:!#Tg&!#FB-`6!#Fv$!#4E1\1!#4E4!#6jD!>+d&!#4l&!#6j9`Q_z!#7q?p+08]O2S`>O2S`?Q\LO4S`!/fN>RO2S`!/fN%`BO2S`!/fN2_fQQKQ\C!#9a$!v1&>QT>Q\!3Al'S`Dp!%:v$ip+083!#6j%[!#6j6SQ`Cp!#6e'p+08Op+08N!#6mB!#6h<!zL$!#6m-E!#6mW!$Kc$!#6mUUO2S`FO6!uO&Pp+07o!#6m3!$Lj'!s'%!#Cv%R!#6m4!/fJ/!&U`C!#6}2K!#6}AS!#6m~!#6mI0!ur%_Q`!,E>?U!#6m-U!w0&!{,$WQ`7!#6m74!#6mDG!#6m~!#6mpp+088!#6e~!#6ed!#6\cVt!#i?&!#E~-`@!#Ty-!#47'\B!#474!#6\DT!#6\&!-YD?_jQ`5!#7c?p+08\O2S`HO2S`IQ\0O4S`J!#6\=QO2S`K!#6\%LO2S`M!#6\2sQQKQ\=!#9S$!uK&8QT>Q\:!#6\+Np!%E?$ip+082!#6\%Z!#6\6RQ`Mp!#6W0p+08!s:$L!#6_@!#6Z<p+088!#6_-O!#6_W0p+07o!#6_UTO2S`PO6!uR&Op+07n!#6_3!t,%!s''!#CZ&Q!#6_4L!#5g/!&UIB!#6o2J!#6oAR!&$V~!&$VIo!ur%^Q`P!#6_>T!#6_-T!w0&!{0$WQ`!/fS783!#6_DQ!#6_~!#6_hQW`!#6U~!#6U[!#6Ldk!#u-&!#E`-`J!#TM-!#4#'\<!#4#4!#6LD!>Q3%!#4N'!#6L9fQ`?!#7S?p+08[O2S`RO2S`SQ\AO4S`!37G=8PO2S`!,X}%`VO2S`W!#6L2^QQKQ\L!#9C$!tD&JQT>QVt!#6L+Xp!%Ou$ip+081!#6L%Y!#6L6QQ`Wp!#6G5!~V$Q`>!#6M>!#6H<p+087!#6M-Y!#6MV!&v_&!#6MTSO2S`ZO6!uS&Np+07m!&7}3!%b3+np!#C:+P!#6M4V!#5U/!&U2B!#6]2I!#6]AQ!#6M~!#6MIn!ur%]Q`!0m@?S!#6M-!s8&!#6M'K!#6M72!#6MD!0m@~!0m@ap+086!#6G~!#6GR!#6>cW4!$-G&!#EB-`T!#Sy-!#3q'\!#3q5!#6>D!>mx&!#4@&!#6>9sQ`I!#7E?p+08ZO2S`\O2S`]Q\:O4S`^!#6>=OO2S`!II|%``O2S`a!#6>2hQQKQ\0!#95$!tD&2QT>QV!2ry+`bp!%Z<$i!~v$!#6>%X!#6>6PQ`ap!#695!~G$Q`Hp+08H!#6A<!#6<<p+086!#6A-c!#6AW!%uw%!#6ATRO2S`dO6!uV&Mp+07l!#6A3!$Dh+m!#Bt,O!#6A4`!#5I/!&U3B!#6Q2H!#6QAP!#6A~!#6AIm!ur%\Q`d!#6A>R!#6A-R!w0&!{4$WQ`!,_X781!#6ADe!#6A~!#6AXQ!&tc~!&tc~!&tc1c!$9Y&!#D|-`^!#SK-!#3a'[~!#3a4!#6-D!?'u&V!3KU?_^Q`S!#754\@!'~S$`f!#5n=NO2S`g!#5n%hO2S`i!&tE2>QQK!+$+'!s:&CQT>QW4!#5n+jp!%dA$i!~K$!#5n%W!#5n6OQ`ip!#5i5!}t$Q`!td$G!&tE=!#5j<p+085!#5o-k!-&RW!$If$!#5oUQO2S`lO6!uW&Lp+07k!#5o3!$Jm+l!#B>,N!#5o4h!#4w/!&UYB!#6#2G!#6#AO!#5o~!#5oI!+8d%[Q`l!#5o>Q!#5o-!s'%!#5o+_!#5o70!#5oDm!#5o~!#5oPQW!';:~!';:A!#5^dz!$N9&!#DD-`f!#R]-!#3Q'!+4W,!#3Q'!#4J-_!5^a$!#3a&!#5G9hQ`]!#6N'\!'J/5\!IDS%`!s'$o!#5%28QQK!+4>4T>!+Gb'O4S`p!#4y$!#5%$n!#5%%V!#5%6NQ`op!#4|5!}-$Q`\p+08FQQ=Q\?!#5&8!#4}<p+084!#5&-q!#5&W!&5,%!#5&TPO2S`rO6!uX&!-+i$!#5&3!$Xl+!s'$!#A#%M!#5&4n!#42/!+CdB!#5:2F!#5:AN!#5&~!#5&I!+5P%ZQ`r!#5&>P!#5&-P!w0&!{%$WQ`g!&d57o!#5&Ds!#5&~!#5&HQW{!#4z~!#4z7!#4qQ\6!#Pf,;!+?y:!#Bq9!+Sl6\MO4S`t!#3-$!#36$!+PE;!|#%!+PH-p!+-g0Q\?p+08EQQ=Q\3Q\D!#376!+PXKS`u!#37A!+J4~!+J4BQ_Z!yC~!yC0!y:SR!#Gr,!+G<<!y:9NO4O2S`v!+G?1\\O4S`w!y5%!y=%!+EGMp!'|a0Q\!sJ$D!y=$DQ\VQ`v!y>5!+EXKS`x!y>C!+?A~!+?A9!&j<~!&j<W!+=%-!+<p=!y,9M!y,%y!+<s1\gO4S`z!x}%!y,%!+:{Rp!'b_'Q\!'C5$!y,$VQ\aQ`!0#o5!+;2LS`{!y-C!+4s~!+4s1p+!+4'{!xwS!+2],!+2L=_RO2S`|!+281\rO4S`}!xX%!x`%!+0@Wp!~_$\Vp+08B!x`$aQ\lQ`!&Wt&!xc2!x^=!vv$!xc/~!xcC!+&8~!+&8%p+!+%Hr!xRS!+#z,!+#i=!~K9K!~K$a0!+#l1\}O4Sa1!xa%!xi%!'}t\Q\ap+08A!xi$lQ\wQa0!xi&!$M^%!xl-!'~'KSa2!xlB!'wl~!#A{$!xdf!x[R!'uX-!'uG=_PO2Sa3!'u31]9O4Sa4!x<%!xD%!'s;_p+08@!xD$wQ]3Qa3!xD&!$3Y-!xG+!xB=!vj$!xG/5!xGC!'m1u!#@}$!x?]!x6S!'js,!'jb=!}k9I!}k%6!'je1]EO4Sa7!xE%!xM%!'hmdQQ=Q]3Q]?Qa!&XI%!#rC4!xP&!xK=!v{$!xP/8!xPC!'bcmp+07l!xHU!x?S!'`O,!'`>=!x?9H!x?%9!'`A1]QO4Sa:!x7%!x?%!'^IgQ]?Q]KQa9!x?&!#Zl87!x=A!vu$!xB/;!xBC!'XAep+!27[N!x1S!'V,,!'Ut=!x19G!x1%<!'Uw1][O4Sa=!x%%!x1%!'T?jQVuQa!&TA%8!#ApF!x/7!vo$!x4/>!x4C!'N5]p!&rEF!w{S!'Ky,!'Kh=!w{9F!w{%?!'L&1]dO4Sa@!ws%!w{%!'JhmQa?!w{&!wv[p!%=6'!w~,A!w~C!1iuUp!&qf=!wmR!'C$I!wm9EO4SaBO2SaC!'C'5SaD!wh%!wp%!'C-na!05o%!wkap!%A{'!ws'E!wsBW!0>PMp+07a!wk1!wbR!'ABI!wb9!'AB$aF!'AB5SaG!wW%!w_%!'AEnaF!w_&!wZep!%FW'!wb%H!wbC!2;|Ep+07!$KE$!wQS!'?YH!wQ9!'?Y$aI!'?Y5SaJ!wI%!wQ%!'?\na!-y4%!wLkp!%y{'OOSaK!wTC!$Ar=p+07_!wL$!wCJ!'=pH!wC9BO4SaLO2SaM!'=p5SaN!w>%!wF%!'=sna!-m0%!wApp+07bOOSaO!u,'!wI>!#9P5p+07^!wA$!w81_X!u^,!':XQ_V!u^&!uYo!uT$OOSaPp!%YR1!#zT<!sH$O1QWuO2Sa!$XY,p+04F!&e4+_\!ub,!'7OQ_Z!ub&!u]op+07`OOSaRp!%V0AaS!uh5^!#}A1!%US'4FQ!1g03SaT!#|i1!%V&+!%V/'4!{0$!1g6$SaUQ!&dk-FQX0QX5O4SaVQ!#{\~!#{\0[!te+!1e~$SaW!u~$6!s+$7Q1SQ!1eM&!}u$!#{:&!1eP5SaXO2SaYO2SaZO2Sa[O2Sa\O2Sa]O2Sa^O2Sa_!&dk'aS!-p]'a_Q!-of-^O1Qa^p+07AQ83QaTQa!v\$8!s4$UQa\p+04C!s4$VQa!u9$R!s4$WQaZp+02G!t#$6QaYp+02!z`$X7QaXp!N5?%4!5n5%!s$'Sa`!s71!s$I!&d:%!%\T~!%\T1QhQZ!wO$@p!%\Y%!-nbQ_Y!-nb4_Y!-nb<4@!-nbiXEp!#_>'!-nX$Z!%d~M!#606!#E}'!~~V!&q>+!w3$Y!%d~~!%d~CZ!%d~%M!%d~G_?!-nX+\p!&hH+\!s81013\Q!%ul%2!&hH@_5!&hH=_6!&hH-_4!&hH$_7Q!&4$,_9!&hH-_;Q46Q_<!&hH%!,aF3!,a7'_F!,`m$_!D#r$Sa!1>n$!,__,!&,N$_BQ5v!&'A+{!&'A,{!&'A$abf;!&'A+!&'&%w!&'&2ab!&'&0{!&'&3!%y,&5vQ_B!%y,'5vQ!&@x'U{Q!,ak&f0!u5&M!u5&c!u51S!u5&aa!u5/!sT$!tP&!s`%3Sad!3j5'!u5+aL!u54d!ty:aa!tyCQ5v!QPr%!tn05wQac!~<-_F!s3-X=fB!xP,@!s^$SaeeQae!&8^lWtp!#v=-7\!&8^X!#MZ6!#f2'!#?4U!&tP+_!td$!~}~!~}D]g!~}&P!&CEb!%pG&!'Sm;SafQ!,nB$!vo$!$-]7p!#j]/!%u>~+07ZQafp!$ni9!#af0!E|a%f!4Eb$49p!<'E&!uZ$<p!5pm'!$H^~!$H^@!s/k!#SgE!%j#&!xX$!%j#:_u!+9XFfCQ_!@nN%!s6%@Q_!,0^-_k!+9P%!%cX~!%cX~!%cX~!%cX~!%cXW!%__&!y/%!%__9`1!y/K!+~U1_k!y//!<[Q%Q!%Y?~!%Y?~!%Y?~!%Y?~!%Y?F!%U]&!xv%4!xv&!%U]1`;!xvKk!xv2y!xv-`4!xv'!%O:~!%O:~!%O:~!%O:~!%O:4!%KX&!xe%!%KX9`E!xeKy!xe1`4!xe/!'61%Q!%E2~!%E2~!%E2~!%E2~2Q!%AP&!xT%!%AP9`O!xTJ!xD%!xT->!xT/!<$X%Q!%;#~!%;#~!%;#~!%;#m!%7E&!xA%1!xA&!%7E1`Y!xAGQ`>!x2&!xB-H!xB/R!xB'!%0t~!%0t~!%0t~!%0t]!%,:&!x3%!%,:9`c!x3IH!w{&!x3-R!x3/\!x3'!$~f~!$~f~!$~f~!$~fJ!${D&!#S8$!${D9`k!wxIR!wh&!wx-\!wx-\!,#1&!$to~!$to~!$to~!$to:!$r&&!wg%!$r&9`q!wgI\!wW&!s7'\!w[%Sag!wk,3!wk'!$kX~!$kX~!$kX~!$kX$!$jN&!wZ%!$jN9`!#V{Bag!wO-3!w?$Sah!s7'DQ\DO3Sa!61V$!$i`~!$i`~!$i`t!$hS&!wB%!$hS9`x!wBCh!s+$i!w4'VQ\VO3Sa!5jn$!$gV~!$gV~!$gVc!$fI&!v{%!$fI9`{!v{Ci!s+$j!v{'aQ\aO3Sa!+Vl$!$eK~!$eK~!$eKT!$dU&!vl%!$dU9`~!vlCj!s+$kQ]!4eJ$!$cF~!$cF~!$cFC!$b9&!vM%!$b99a2!vMC!+QG$:Q]!8M:$!$a#~!$a#~!$a#2!$`1&!v<%!$`19a5!v<B!,S#$]FQ]!7l_$!$^t~!$^t}!$]g&!v'%!$]g9a8!v'CF!s+$RQ]!7Qt$!$\O~!$\Ol!$[B&!ur%!$[B9a!#c_B!,9B$]\Q]]!ur%!$Z#~!$Z#Z!$Xr&!ua%!$Xr9a>!uaC\!s+$]Q]!Ecb$!$WT~!$WTJ!$VG&!uP%!$VG9aA!uP<!+rOTp!$Tf`!$SV&!u#%!$SV9a!#e-<!+muLp!$QrW!$Pe&!tn%!$Pe9aH!tn=!+iBCp!$N~N!$Mq&!t]%!$Mq9aK!t]=!+db;p!$L/E!$Jw&!tL%!$Jw9!$I=&!tO:!+`#3p!$I5922Q!&y|&!t>%!+]19!$Gu&!sK,!}d5]zQ!$Gc=af!sn$!$F%%!sn%!$'j7l!st%^0Q!$B+-l!+#T%0Qa_Q83Q]uQ]!KL3$SQW`!sC%]yQ]}!s:'m!+#q'W{!+#q%!$A<~!$A<n!'~PH]!-S[/1!,Jq-0!,Jq'!wQ$!'~PQ!$BZ%af!'~P']3Hn!'~P$]!$=-Fn0112S01!',5$f0!@11$!sJ%2SOBQ^Xg06bSSamQ^V!/'dA!0$}R!'8i&aBp!0}_$!tD$!6i=t6OBi3^3sfE!uS$^!s+$!+%aA!v7:!tM%SOBQZ|QamQZzQ3=!0+D&!'<-%VB!'=l1ZC!0+c~!vd'[np+02a!vd~B!uy$^i3_3Hm!y{%_!s+$!03]G!vp:!@9z$SOB!t,'!s-'QRuQamQRsQ3=QS!P6O/S!P6O2S}!w$~!w$+UUp!8Ks$p!w$~!z_+!6\F'!6\X8!vm:!@<%$!vm6i3`5Hhead!s5$`i3a4Hrng!ss$ai3b5Hdisj!s5$bf1f!J8P-10!J8P'!sF$2i3c2Hz!s2$c!sR+1!sR;d4Hmem!s4$d!sTEe7Hfields!s7$e!sWEf3Hz!sS%f!sSC!s+$`!sL'1!sL>2z!sr7!'<X$!sL-{!sLH|!sLH}!sLH1!sLH2!sLH3!sLH4!sLH5!sLH~!sLG30!srH6!sLH7!sLH8!sLH9!sLH;!sLH<!sLH:!sLA2ei3g4Hrel!sZ$gi3h5Hfile!s5$h!sc+!}}:!t'7!sF%i3i4Hf1cpB213ii3j4Hvr0!s4$ji3k3Hwi!s3$ki3l3Hf!#4%$l!6=4t!QAU%!=n4,E!$NUW!?#q7bp!>\H&Xp!@Cg9Sp!@go9Gp!A+?&Hp+05E!$NU~!$NUBK!'{4%69!5bg~SQJ!@@9'QJ{QJqO4QK!$uz&J!4QM262O2O2QJ!79x$!@?6'KdQK!12{&J|QJtQJh!#I2%!%kM1K\Q!@g^'J!8=X26!5#c$J!9n',!$s#%44QJ!3U|$!sH$!sx0!>~k3!#w#$JmO4Q!@i`'Jw!@wA&!s$%!xR$!7kC$5G!#Ls$1!E=c/ei3m6Hagain!|e$mi3n5Hple!s5%n!}<Ci3o5Hpath!s5$o!sUEp7Hout!t-'p!}|=!sW'q6Hin!sV'q!sVEr5Haout!s5$r!sU'!#;t:i3s5Hn!sU's!t+Et4H!vI't!sTEu4Herr!s4$u!sTEv5Hseek!s5$v!sUEw5H!S5w$013w!sUEx6Hrese!u`%x!sVEy6Hstra!sV%y!sVEz6Hlev!#7s%z!sVE{5H!S8n$013{!sUE|4Heof!s4$|!sTE}6H!S8}%013}!sVE~4Hhow!s4$~!sTD407Hdirec!t,$40!sWE15Hwan!sU%1!sUE25Hsize!sU$2!sUE33Hfd!sS$3!sSE45Hmod!t&%4!sUE54Hpos!sT$5!sTE65Hnex!u^%6!sUE75Hhav!tZ%7!sU?2!sU$85Hgok!s5$48i494Hag!s4%9i4:3Hhi!sp$:i4;3Hnz!s3$!#@^+!#4@:4<4Hgo!}+$4<!sT?212TpB012!PXw$!{O$2!P`T$!P`O$!@1+$!JYo$q!s+$!S&W$0f0O1!J4^626!S<;$an!J4\;anO4!$|%'!LLD,N!%zGJanO6Saop!0sk&lp+03KO!J4NGMQanO!J4G9N!#R-%!&5>%41O2!J4D@aoO!J3l~!J3l1Op!8_k%4>Qan!J3e-Qp!JKp'Q!v6$!1L?$0!s\$!J35-R!sT$f;Qao!#=5+@!P8X&p!JK^,Q!@d7~!@d7&!#^r$AQan!@FW-anQ@qO3Sap!tS$vQ@zO!@F+0!#FUkan!#`C&!JL8~!JL8~!JL8~!|{&!#FK$!JL9a@pO3f2Q!J9Q~!J9Q/!yi'!y[+1!@M,+4!C|}%!1oa$F!@M,=!'}I-!z3r!tW$Cp+03X!z3Y<p!H<K4!z8$4p!J&kH!zG2Zp!J7$&[!td$!z3~!z3If!;_>~1SQ@Z!I~w&Q@XQ@YO4QASQA<O4Q!J$S+7Q@[Q@_O4O4Saq!&9Q8A@!J7M&SarQ@|Q@}O4Sas!#Lv2!#9O'9!6D0-a!+JH0A!%yL&PYO2Q@nO4QA2QA!#Lk+3[!#Lk$3ZQ!S&L13i4=4!#Vl&4=!$|yl!zp%Cp+!J>m~!J>m~!J>m~!J>m$!zp$Q!R]>FSau!ztG!J<7-A8Q!J:o1!J:^'Q?O2SavQ@W!{,%!J:3FSaw!'u%=an!'u%$ax!'u%:3W!xcN!x^27!x^'!JL;$!x^P`!x^+Wp!xm'!:'`,au!'rq-!}c/asQ!|t5av!|l0Say!~C%zp!|r?!'wl8ax!tZ&!v5L!v026p!IGH-!v0Q_!v0+Vp!v?'U!v51Sa{Qaw!+wT+Q?Q!8Rd2Q?!%1r&Sa|!+ur1Q1D!8Q-&a|!#~X%Q!MKh%!s1$!sd$!8;&,Q@!8Q^+!sc+!8:l'?!8Q\$a}Q5MQQ?Q!8Q\2a}QQ?!6b2/!z,~!z,^!xe&WOQQ!yL?QPqQ!8Gj1!#9@=av!JIg$!#9=%QatQ!zX%!t/%Pu!t/5O7QPwQPxQ!8EtU@l!J=l&!J=i&Q!JJD'A!G[03FO2Sa~!#:6%Sb0O4Q!J?^'!#;A%f!|T$b1!uW:PQ66!#<Z0!#;k::O2Sb!#;n$Sb3O2Sb4O2Sb!IIq0A6!vO$aO4!#=>&Sb6!vL'\!vL&[Q27f!,L6,!#O6%`!z#%f0O5QQBQ!8A`'!#:o~!#:oZ!z'+XOQSb!vx'!w+>av!w+0Sb8Qb5Q!v:CQQIQ!8<+1!t2/!sk%!wF2QK!wF0!xm%9!t2%QN!t25O7QQPQQQQ!8:0U@^!JDq&!JDn&QAIQAKO4QB@!uy3!#C[%Sb:!u|$T!th%;!vQ:D!vQ$!{f&b0O4Sb<!zZ<!9s#&Sb=O2Sb>O2Sb!0QS0A@!{O$!~$'!H/E+3]!v4&\Q27fC!zT6!89M2b7Q!vn?QQ^Q!85y'!sO'!+`\-!#7E%Sb@!7}86SbA!wj9pQQqQQs!+bz8!ve/b<Q!us5QK!us4SbB!uv$!#?&$!uu:V!u146O3QQuQ!82Z3bAQQwQb@!82U5QxQ!82?$g06d2!}c~!}c0aoQax!}c%!sA$!wV/Q!t%$!w'3SbCf7p!AR@%2;!$jm~!$jm@!s/k!$CgE!~?ABF!H:t&!H:q'DbQDcO4Q!Gj`'E8QDeQD!8/q=D_QavQCZO4Q!Hd4'D!92224!$N~$BzO4Sb!NNi=4!P9R&SbEO2Sb!P]c2D]QQK!HfG$!Hf:'D!I6j'SbG!~Y+4!'T^%43Q!RtO0Q22!++j$bFp!F;@'!'t>E!Hk6B!&#q+!%lg>!&a14!#]S%!&a1M!Sj~%QaxO3SbHO6SbI!uD&!,DW$!&a52!#^^+!s'%!'TM$4!'TM4bE!&`=-4!'4}14!'D\14!'TM14!'D\14!'TM14!'TM<!#PD~!#PD2!#=s$40f0fAO!H_y%O!$nv~!$nv?!tF&!%Fqf4!#5'~!#5'~!#4zf?!HIV&!HIS&QD6QbD!G|a$!#3I1!Hrj&D3Q!#38$!#509dQav!HGz$DeQD!2%+=4!PGc&SbJO2Sb!1u@2D:QQKQB}!#6h%^!#4T+!'RV%42Q27f!'C,64RQbKp!E]w'!#4WF!#4R<p+048!#4W[0p+03of0QbI!tb&Op+03!'Qc3!JH+,op+04!'Qc$4!'Qc4b!1sj/4!'2Y1!#4,CJ!#4,AR!#3u~!#3uQ3o!#3u~!#3u~!#3u0p+047!#3m~!#3mv!#3ddO!HT%&!H+~&!~p+!HUN+;!~:,!#3V9]Qav!#4$'D!/Fe=4P!#3V'LO2Sb!'_?2D7QQKQBz!#5D%[!#3V+2!#3V%!~3$!'@E64QQbMp!FxK0!#3YD!#3T<!y#$!#3YZ!JT1%!#3Y%M!t`'3!'No3!JTZ,np!#=S$!vE$!#3Y4!'^>/4!'0C1!#3iCI!#3iAQ!#3Y~!#3YRn!#3Y~!#3Y~!#3Y$p+046!#3Q~!#3Qm!#3HK!I1G:D:Qav!#>@'D=O4Q!I001DAQQKQC6!#3j$!I/D0!~2%!I/D2!~2,PQD?p!GOH5!~5C!~0=!wc$!~5\!}_$m!~5%!th%Mp+03!'Jc3!J_d,m!#;k%p+04!'Jc4D>!}=0!',N1!~EDH!~EBP!~5~!~5Tm!~5~!~5~p+04!0I/~!0I/e!#>FdI!I<?&!I<<&!~+,!Hk/'f!}v,!~j:7!~j$!#=T%!s:%CZ!#Y$2!EiG$B?O4SbN!#>i=N!#>i'OO2Sb!/>s2D4QQK!IhX$!IhK'CW!J:j&SbQ!#3n+!'IT%3oQ!SSl0!#3n+OQbPp!G\3:!#3q@!#3l<!yO$!#3q[mp+03l!#?$%P!tf'3!'He3!JlR,l!#<'%p!F+V%!#?$1!/=U/4!':Q1!#4%CG!#4%AO!#3q~!#3qRl!#3q~!#3qtQQ?!#3g~!#3g[!#3^dC!II`&!II]&QCYQ!~U$!#cm'bGQCVQb!@8O=DAQav!#?$'C!'Ul=4!Q#X'bRO2Sb!;K12C]QQKQBF!#5>%~!#3&'3!'GU%3nQ27f!';B64NQbSp+!Gh29QQ?!#3'>!~~=p+044!#3'[!~P$k!#3'%S!tg'3!'Ff3!IzY,!s'$!'Ff$4!'Ff4bR!~30!'Ff1!#3;CF!#3;AN!#3'~!#3'Rk!#3'~!#3'lp+043!~}~!~}T!~teS!IS4&!I'A&!~6+!ITb+^!}X,!~t:4Qav!#>?'C!0_Y=4!M]^'bTO2Sb!+hv2CZ!~t$?!#4T%{!~t,!'G;%3mQ27f!'@y64MQbUp+!H@q9QQ?p+04E!~w=!~r=!xe$!~w\!$HH$!~w&U!tj'3!0oU3!$Hq,!s'$!']o$4!0oU4bT!~#0!0MG1!#3/CE!#3/AM!~w~!~wTj!~w~!~wfQ!'nD~!'nDt!J0h:C]!}v$!#<z%CaO4Q!J/N1Ce!}N$O!#3-%h!}N,!'KL%!J-b3!}N,LQCcp+!HK<9!}N&D!'ks<!}J>p+042!}O\!$+Q$!}O%!tp%Ip+03!0hf3!$+z,!s'$!'Z<$4!0hf4C!/B?/4!0GP1!}_DD!}_BL!}O~!}OTif0QQ=!}P~!}PZQa~!}H~!}HB!#<}cAD!J:{&!J:x&!}G+!Ihn'DD!}9,!~,:Z!~,$!#<3%!s:%B!$~>24UO2SbVO2!Jfk$b!/^9=4J!#=K'XO2SbY!#=K2W!~{$;!J?8$!t>&vQ!K='%SbZ!#34+!'QS%3kQ!T/_0!#34+KQbYp+!HWE9!#34%CQQ=QC`!#358!#30<p+041!#35[!$8[$!#=^%Y!tl'3!0dG3!$9+,!s'$!0dG$4!0dG4bX!~=0!0CM1!#3ECC!#3EAK!#35~!#35Rh!#35~!#35UQA!$-G~!$-G8!~|eP!JGb&!JG_&QByQ!}p$!#_^'bQQBuQb!C5<=Ce!~|$!#=a&8!~V>I!~V+[O2Sb\!~V2B}!~V$I!#4\%!$:w+3!'W8%3jQ27f!'QJ64JQb\p+!Hb_9!~E&BQQ=QbVQC7!~F7!~A=p+040!~F\!$Cv$!~F&\!tm'3!0_G3!$DG,!s'$!0_G$4!0_G4b[!}N0!0>i1!~VDB!~VBJ!~F~!~FTg!~F~!~FOp+03!0]`~!0]`/!~7e@!JPN&!J#a&!}Q+!JR#+~!|s,!~7:W!~7$!#<u%!J~9+!~76H!~7+]O2Sb^!~73z!~7$C!#3o%A!~7,!'\^%3iQ27f!'W=64IQb^p+!I;z9!~7&AQQ=QC7QBwp+04=!~:5!~5=!xG$!~:\!$O,$!~:&^!tp'3!0ZI3!$OV,!s'$!0ZI$4!0ZI4b]!}B0!0:,1!~JD!$F+BI!~:~!~:Tf!~:~!~:Gp+03n!~2~!~%P!K/6:B}!};$!#;Z%C2O4Q!K,t1C6!|k$S!~K%!K,,0!|k%!K,,2!|k,HQC4p+!IEb9!|k&@QQ=QBwQC!|?$!$&]$!|n3!|i=!w'$!|n\!$Xp$!#SY%4!ts'3!0T53!$YA,!|}%!|n%!0T54C3!{v0!0471!|~D!$B}BH!|n~!|nTe!|n~!|n?p+03!&HIy!#;`d0!K8g&!K8d&!|e,!Jdk'h!|W,!}K:z!}K$!#:n%!s:&!7tg24QO2Sb_O2!Kf8$b`!#<-=F!#<-'aO2Sbb!#<-2vQQK!Kh`$!KhS'B;QAI!Kh,$bc!~R,!'g2%3gQ!T`_0!~R,GQbbp+!IQ19!~R&?QQ=QC1Qb_p!$[81!~U0!~P=!xr$!~U\!$dB$!#<E%b!tv'3!0Ol3!$dk,!s'$!0Ol$4!0Ol4ba!}]0!00L1!~eD!$AyBG!~U~!~UTd!~U~!~U7p+03l!~Mp!~De:!KDn&!KDk&QB>Q!}8$!#\?'bZQB:Q!|I%!#F~96!~D$!#<G%BQ!}v>E!}v+dO2Sb!4Pj2BF!}v$D!#3|$!s:&IQ@~!Kp%$b!$qt,!'li%3fQ!Tyb0!}v,FQbep+!I[|9!}v&>QQ=Qb_QBPp!$L%6!}y-!}t=!xF$!}y\!$o8$!}y&e!ty'3!0K%3!$oa,!s'$!0K%$4!0K%4b!4P+/4!0+|1!~1D!$AeBF!}y~!}yTc!}y~!}y/p+03!7%Lg!}hd@c!KM3&!JzW&!}&+!KNd+GQBHQb!$qN=BvQav!#;n'B!3qc=4D!}h+gO2Sbh!}h3?!}h$P!#3H%!$K`+3!'r7%3eQ27f!'m764EQbhp+!J549!}W&=QQ=QBPQB<p!$>];!}Z+!}U=!x/$!}Z\!$yg$!}Z&h!t|'3!0FC3!$z8,!s'$!0FC$4!0FC4bg!|b0!07h1!}jD!$?NBE!}Z~!}ZTb!}Z~!&N'%3j!}R^!#Q0L!L+E9BF!|[$!#:S%BKO4Q!L&r1BO!|3$@!}k&T!|3,!'vG%!L%r3!|3,DQBMp+!J><9!|3&<!|3$<QBJp!$/q@!|6&!|1=!vk$!|6\!%&r$!|6%!u+%Ap+03!0A03!%'C,!s'$!0A0$4!0A04B!$`@01!{N2!|FC!$<YBD!|6~!|6Ta!|6zp+03i!|-U!#:Hdk!L5>&!L5;&!|,+!K`5'C:!{w,!|k:?!|k$!#9V%!s:&!2,024MO2SbiO2!L7,$b!4as=4B!#:n'kO2Sbl!#:n2;!}a$6O4QB9QAH!}a,!'|8%3cQ27f!'wT64CQblp+!JHr9!}a&;!}a$JQbip!#{yE7p!}_@!xI$!}d\!%GB$!#:t%l!u&'3!7Ko3!%Gk,!s'$!0WE$4!7Ko4bk!|l0!5?w1!}tD!$;FBC!}d~!}dT`!}drp+!MJ[&!}S~!}S-Y!LA8&Q!LA$%QBBQ!|G$!#Y/'bc!{i,!}S:O!}S$!#:v%!s:&!:&>24LO2SbmO2!L>8$b!1\~=4!OeT'boO2Sb!-=f2BI!}S$0!#3Y%E!}S,!+&+%3bQ!US30!}S,BQbpp+!JSB9!}S&:QQ=QbiQbmp+!KuRG!}QB!xC$!}V\!%Uj$!}V&p!u,'3!7D#3!%V;,!s'$!0SR$4!7D#4b!-<g/3!5<?1!}fD!$;MBB!}V~!}VT_!}Vj!v~$!}NC!}Eeh!LH=&!Kte&QBRQ!|9$!#XV'bf!{[,!}E:;!}E$!#:Z%!s:%A!4\<24KO2SbqO2!Lk|$b!4iI=4!OpK&SbsO2Sbt!}E3C!}E$:!#3K$b!#p_,!+/x%3aQ27f!+'U64AQbtp!%A/:!}E&9!}E$mQbqp!}@hp!#z#+!}HY!%x#$!}H&t!u0'3!7>'3!%xP,!s'$!7>'$4!7>'4bs!}H0!58\1!}XD!$9`BA!}H~!}HT^!}Hb!vv$!}@:!}7ea!LVb&!#mC&QB9Q!|'$!#EM+D!{M,!}7:I!}7$!#:>%!}7&!9j~24JO2SbuO!Lvv%bv!}7>!<2y&SbwO2Sbx!}73SQQK!Ly9$A?Qar!}7,!+5i%3`Q27f!0F`64@Qbxp!%=g:!}7&8!}7$qQbup!}2mp!#nv+!}:W!|_$]!}:&x!u3'3!78/3!sO&!s'+!78/$4!78/4bw!}&0!54|1!}JD!$8TB@!}:~!}:T]!}:Z!vn$!}21!}%en!L]i&!#lN&QACQ!{u$!#D{+T!{?,!}%:C!}%$!#9z%AR!|[>>!|[+yO2Sbz!|[2AG!|[$!%bi&7!|[,!+:_%3_Q27f!0JP64?Qbzp!%:i:!|[&7!|[$uQAQp!|Vrp!#c%+!|^U!|'$\!|^&z!u6'3!71e3!M1%,!s'$!71e$4!71e4by!|>0!51,1!|nC!$6xC?!|^~!|^T\!|^R!vf$!|V$!|MeW!LhP&!LhM&!{g+!#D'+H!{1,!|M:SQav!#98'A!%Q=>!P8p'b{O2Sb!1tH2AD!|M$!%k>%!M2f$!|M%!+AJ%3^Q!V&;0!|M,>Qb|p!%9%:!|M&6QQ=QAQQAA!|Hxp!#X6'!|PT!{u$[!|P&|!u9'3!7'A3!O#M,!s'$!%j^$4!7'A4b!1sM/3!5,61!|`C!$6ZC>!|P~!|PT[!|PJ!v^$!|H$!|?C!M9r:AG!{Q$!%sq-!M8U1AP!{%$!%vl&!#km,!/?a%!M7f3!{%,=QANp!%49:!{%&5!{%$AQAJ!z|}p+03_OOp!u'&!{+M!zQ$Z!{+%!uA%:p+03!6{a3!O/N,!s'$!6{a$4!6{a4AM!zd0!5$%1!{<C!$31C=!{+~!{+TZ!{+B!vV$!z|$!zs4!%vJ%!yw&!%vK2!yw,<Qb>p!%/,:!yw&4!yw$JQa~!yr}p+03^!yw%!u'0!yz6!sB$!y}2!&E3$!#6'%>!uB'3!6s03!&E\,!&Ea$!y}%!6s04b=!y]0!4z#1!z5C!$/5C<!y}~!y}TY!y}:fB!'81+bC!yJ,;Qb4p!$%m:!yJ&3QQ=Qa~QA;p!yE|p+03]!yJ%!%|0<}!yM/[!yM2!%}:$fB!yM$4!uE'3WO7Sb~!yP2!%}f+!%}k$fBp+!JFG$O7Sc0!yS,BQb!$Kl/!:dQ$!ycM!$'-C!6ja;Sc1!yV~!yV<XfB!yV$Sc2O2Sc3O2Sc4O2Sc5!'=z'b}!'=]$!wM,c5p+03>Q83Qb~Qc4f6Q83Qc0Qc3f?!s1$1Qc2fNg06e`!t@$D!/3l$!t=&f<Q3=Qb2!'2E-b2!'2E1AL!'2EB!'2,8>Q!8RR%!'1XGQV[e!|8&!7%G'32!%{8-c6O1Sc7O3!N0A$p-0QbH!&`f~!&`f-YfC!v;$HOBQ3L!/DE-!/Sb$!&Bk/c6O2Sc8Q!4Nx'c8O2Qc7QZ`Qc6O1O6!Rm|$!0B,^O!&X:%b7QbCO3e!s5,!&3h340!;1l9!&<c43e!'4r4!+\KLax!+\K4ax!:#o$!+\#[!&R6$!$01$O!uN$VQa{Qaw!+XU$+04Ef1O6pB012!''I2!&lp7!&jfN!xW$3401021112!/Gm$!#70,Hp+!?&y%8p!T-K+2O8i4>4Hab1pB214>i4?4Hfr!s4%?!{W$ki4@3Esp!s9$@i4A2m!sE%Ai4B3Hst!s3$Bi4C2WM!s2$Ci4D2MU!s2$Di4E3dSC!s3$Ei4F9diet_hull!s9$Fi4G3dHd!s3$Gi4H3dH!s@%Hi4I3dHa!s3$Ii4J3zhT!s3$Ji4K3zhS!s3$Ki4L4zhL5!s4$Li4M2CH!s2$Mi4N3Hmi!s3$Ni4O2H!y?$4OOBi4P2m!&p%$P!u6%!u0%!u&%!t{%!tn%!tg%!t`%!tY%!tR'Q4zhS!sj%Qi4R4zhL4!s4$R!tM%!tF%!t@'!s-$A!t:Y!s+$Ki4S4zhL3!s4$S!t2<P!t2^Qi4T4zhL2!s4$T!t2<!u>bU4zhL!y[%U!t2<!u>6i4V3zh!ss%V!t?LQi4W4zhL!wq%W!t?5i4X3zh!t8%X!s+$Ki4Y3zhL!s3$Y!#3p,8!TE_`Wp+!T3?&!TE_$g!&J>L!RcG7Cp!TBj&9p!SzrRh!~g+ip+01!<[g~!<[gBp+02!;zf%2Z!+h'G56O7ei4Z2F!||%Zi4[5Hlo48!s5$[!s+$!xA%!'Nw,4Z!sg$\!#6v6!'<L-i4\2ST!sX$!sR+!'/H6!&{8$!{k12li4]4Kfm!#5o$]i4^3Kv!#4u$^!sG$mi4_3_H!t:$4_!t`$!'FGD4`4Hlo!sZ%`!&~IB!uz%i4a5Hsn_!#5X$ap+01bf0O6i4b3H!U>@$4bi4c2Hf!s2$c!&}s<i4d3R!#8R%d!u;$n!w$-Ni4e3Lcw!sl$ei4f5Lcsep!s5$f!'#FDg6Labo!'$u%g!sVEh5Lmono!sU$!'@TCi4i6Ltran!''&$i!sVEj5Lrefl!sU$j!sUEk4Lloc!sT$k!sTEl4Lpo!v8%l!sTEm5Lpush!sU$m!y9En4Lown!sT$n!sTEo5Lperm!sU$o!sUEp5Ls!xC'!'9LD4q4Lst!'+c$!'9JD4r3Lm!',s$r!sS=i4s6Hlaws!#7p$s!#72\fzfvfuO9fJ!#6~I!V,/'ffe!VO?7KfJfLfI!#6B~!#6BAf~Q1Yf}!/]AJ23!V;$6Q2BQ2E!VgHHOOfNQ25fMQ!$YR0O7efbf8O6fcf<O6i4t3Hf!|/%ti4u3Hs!y[%ui4v3H!Ne+$4!U]j$oi4w3Hva!s9$w!|-Ex3H!V_w$4x!sSEy3H!Vb=$4!'<[D4z4Hfm!'6f$!'<YD4{3H!'=^$4!'<WCp!#I1+hi4|1!#4E$|!s7$!s2$2Wi4}2!vO&}i4~1F!s1$~!sf$G!s+$H!s+$I!s+$Ji503s1!uP$50i513s1!t:$51i522s9!s2$2i532s8!s2$3i542s7!s2$4i552s6!s2$5i562s5!s2$6i572s4!s2$7i582s3!s2$8i592s!u<$5!8f3$N!s+$O!s+$P!s+$Q!s+$RpB!'i$/12Ei5:2s!tw%:i5;2s!tv%;!sV$U!s+$V!s+$!/~6$ii5<2g!vJ$5<i5=2!yO%5=i5>2r!y;$5>!sP$!#Ls%i5?4H!'FH%5?i5@3H!#6;$5@i5A3Hg!y|$5!{n$38i5B5slot!w<$5Bi5C4arg!s4%Ci5D3!xo&5Di5E2V!s\$5Ei5F2Fm!s2$!w^%=i5G1f!s7$Gg06gR!~H=2Cl!#PC224!U@d,!#B-l!#4n/!'9h&OFei5H4Hszw!t}$Hi5I6Hsrc!'H>$5Ii5J4Hp!s4&Ji5K3Hag!s3$Ko").
Qed.

(** gzvprintf's statement at zlib 1.4 (GzRel: the next_in pin with its size-0 half; GzContracts with the handle's size clause): the four premises of [gzvprintf_ok_if] are conjuncts of gz_ok, gz_fields and
    wr_api. *)
Theorem gzvprintf_ok :
  gzvprintf_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok.
Proof. exact (gzvprintf_ok_if again_of_ok_c3 ni_pin_of_fields_c3 srcin_of_c3 szw_of_c3). Qed.

End V.
