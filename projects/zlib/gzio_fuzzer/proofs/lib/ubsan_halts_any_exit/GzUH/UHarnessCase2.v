(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Bytes ITree Nodes SysStep FP ZBridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzWrite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UImage GzPcU.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzUH Require Import UHarnessDefs UHarnessKit.
Import ITree.Exc.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_UHarnessCase2 () := KReplay.lz_vm "#$PcC99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit2Gz;GzContracts<zrd_keep_law!t#`3GzU6UImage5usegs!turi!tui!t#2=gzfwrite_stmt!uwd5GzPcU9!sU$pc_uI47Corelib4Init9Datatypes3nat00I45stdpp9bitvector;definitions2bv00K!sh+7Numbers7BinNums1N02!sD=8positive!sKI3!tx<6option00I!tX=Z!sD/!sf24list00I!w{b6GzDefs4gzst00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!uuG1!u525Peano2le!wG/!x172!sEA!s~4Logic2eq00C56Stdlib6ZArith6BinInt1Z6modulo!xg>Z02!zh`4GzUH<UHarnessDefs6hworldK!x3A!tDa3Lib2FP4frm0!u5r5croom!w283and!x3>!uO%1!z|=prod00!#3yn5ownedC!~Y@7Z_to_bv!y;<3ad!siB;bv_unsigned!yb@3!uSo3gzf!svo7mode_ok!szo6api!syc!|Q7cells!|1d3Mem8bytes_at!umc5GzRel8gz_!sx$!{M,5Lists7ListDef6Forall!#4C=2le!y[@1!s`>!u<d!#8J&zlen!{x=po!#>X`4Spec5Monad5implM!~s=bool!~sb3GzM9M!yV&P8run_op_p!u8k1MC!#:7;fstI!u1bH:GzioDecode3gop!v'e!sx/;dec_op_body!}\r7at_joi!y]>sub!vY=snd!~?d6MState2MS!sqd5Frame3mkR!#<?rTABLE!#@1<of_n!#4La!tC52jt!#=>;!#E\&!#?i`6Common8PropExec7seg_romC:!u?c=!u?'Case24Case<hw_dp_bound2!~6k9implM_evt!ySd4Exec3!spl8evt_step!#:ReOps5gbi!|{cGzH;Gzio!wa&:h_vla_openK!s~o8vla_ini!#GGc!#5\0!s}$peek!#4Z<mul!w4c7GzWrite8!#Rg&!#;<<unit!#87e!vY/;!wY%close!yNi4gre!#3M<!#IE$!#@;<3eqbK!#PjG4tree02!sSO1!#54C!sH3!#L1,1!#RQ:?!s<2>!tH$!sE+>ms_svc_pendingI!sl[achine_result00!snZ=!sn'state!#Tv<!smB4stepK!uAi!w:92eq01C!s@78eq_ind_r!#>Gj;lift!t\&!szk:interp_eff!#Xy@3Sem4exec!{/A5Instr5instr08!sRHaluop01K!#]yC1!#Q~@D!#Ri%_obligation_1K!uKEcore01!#>mo6v_addi!vpE2w0!uKA9bv_!#TI$!sNA6b!tA$!#=8dStepD!#Ue&_!vq'add!uCE5alu64!#_XH4sext!w:p8alu!w<%!|%j8step_gen!#4&Y:fetch_wor!#^m=bool02!t0Z8is_ecallI!}JM!#d@B!#?9$C:d!s-$_any!vnd8StepFast;sf_!#D'&!#3MM5!sRG;branch_co!#;J>!zC16bv_eqb!uWm8sf_cong1!sym<sf_!uQ&pc!y^B1!u@uT!wnN3!tMm7sf_btg!#K8ndone!#N}w7c2_tailC4!#DZ%9micromega;ZifyClasses7rew_iff!sMB5mkrel!#EN24Znat5Nat2Z6inj_le!sH>9is_nonneg!t:69SatDivModCZ_mod!sP&!sW'!#Fn:>pow_po!t#'!#j`74True!#aQ=:pow!sf9!{/,:comparison!sp>7!sL%eI!uV5:ZM!vu,!s\$!xV$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'0C!su;5eKind!t<<4kind01!t\F4K!t\L!su77EnvRing5PExpr!sI8!st13Op203K!#Ox@1!un<8B!t\&C!x?@CZ!sT$Checker_sound!sXA=!sX0C!xS<4fi!sq8!}P/;!}w&_rev!#Ig8!sC%f!~hC6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#3VDapp!{c@2!xpE4!sIE3!sIE2!y^I1!#e,;6length!wD89False_!x6$!sE66!#NL$!#4g75!sa$!#xK3!#5+-!zz,!#ow$4List:!#ot$_inv!sE7?!sE,!#8o$!#:kb3Arr9u8ro_rea!#Ibd3Mem2wa!u179nth_error!#fY<to_nat!#F9Y=ov!u;$!#su$!t3<4la!#jge7ZBridgeBinr64!#{3'_lit!t&l6zr_litK!#4=?!#:0/!{tE5Psatz06!sOK!}\?3Pol!#7oE!sp&2!u>N1!#3c?3!#:LE8!sJF!#3eE7!#3eH5!{9=eqb_eq!#3F73not!#?v<eqb_neq!#RZIzext!#T}@:bv_extract!#|<=N!#`{L6BvBase@le!}$%_to_wor!#3Kh3zxb!v:<9add_assoc!t:hAzext!v:'!uB$!#VDo9b_add!#WCc!#O%3load_goal!#MfM6!sRHmsize!#Oan?sf_install!u,$I!#[?C!#_%$!$;rI9bvmap_set!#P=p!#BW$!#e^9trans!y?p6v_andi!#chM:!tNp!#^,$!tPJ!#Xk/2!#B=;4neg!#X\`4GzUH;!#S&&Kit8sz_facts!s}rzxb!~[%!#Re<8inj_suc!#3~d!#aG%A!#>w-_wrap!uKq:zlen_cons!#s~<9mod_smal!{R95proj!#F&+4Bool!s'$=negb_true!#W&/!sG,>!sG$f!#Gj$ff!uPe!$'8/9cas!$Lh$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** GzH/HarnessKit's cell of [C] bytes (case 2's, [sz * nitems] rounded up to 16). *)
Lemma cell_vla_bytes_gen : forall (d' : list Z) (msz C : Z) (nn : nat) (jr : list byte),
  1 <= msz <= C -> Z.of_nat nn = (if zlen d' <? msz then zlen d' else msz - 1) -> length jr = (Z.to_nat C - nn)%nat ->
  let J := map bv_unsigned (firstn (Z.to_nat (msz - 1) - nn) jr) in
  firstn (Z.to_nat msz) (upd (gz_bytes (firstn nn d') ++ jr) (Z.to_nat (msz - 1)) (Z_to_bv 8 0))
    = gz_bytes (vla_bytes (vla_peek msz d') J)
  /\ vla_bytes (vla_peek msz d') J = firstn nn d' ++ J ++ [0].
Proof.
  intros d' msz C nn jr Hm Hnn Hjr J.
  assert (Hle : (nn <= length d')%nat /\ (nn <= Z.to_nat (msz - 1))%nat).
  { unfold zlen in Hnn. destruct (Z.ltb_spec (Z.of_nat (length d')) msz); lia. }
  assert (HJ : length J = (Z.to_nat (msz - 1) - nn)%nat).
  { subst J. rewrite length_map, length_firstn. lia. }
  assert (HV : vla_bytes (vla_peek msz d') J = firstn nn d' ++ J ++ [0]).
  { unfold vla_bytes, vla_peek. cbn [v_size v_copy].
    replace (Z.to_nat (if msz <=? zlen d' then msz - 1 else zlen d')) with nn
      by (unfold zlen in *; destruct (Z.leb_spec msz (Z.of_nat (length d'))), (Z.ltb_spec (Z.of_nat (length d')) msz);
          lia).
    replace (1 <=? msz) with true by (symmetry; apply Z.leb_le; lia).
    rewrite firstn_app, firstn_all2 by (rewrite length_firstn; lia). rewrite length_firstn.
    replace (Nat.min nn (length d')) with nn by lia.
    rewrite firstn_app, (firstn_all2 J) by lia. rewrite HJ.
    replace (Z.to_nat (msz - 1) - nn - (Z.to_nat (msz - 1) - nn))%nat with 0%nat by lia.
    cbn [firstn]. rewrite app_nil_r, <- app_assoc. reflexivity. }
  split; [|exact HV].
  rewrite HV. replace (Z.to_nat msz) with (S (Z.to_nat (msz - 1))) by lia.
  rewrite upd_firstn_cell.
  2:{ unfold gz_bytes. rewrite length_map, length_firstn. lia. }
  2:{ unfold gz_bytes. rewrite length_map, length_firstn. lia. }
  assert (LC : length (gz_bytes (firstn nn d')) = nn) by (unfold gz_bytes; rewrite length_map, length_firstn; lia).
  rewrite LC, !gz_bytes_app. subst J. rewrite gz_bytes_unsigned. reflexivity.
Qed.

(** Case 2's cell: [n] bytes rounded up to 16 by [& 2032], for [n] up to 256. *)
Lemma al_facts : forall n, 1 <= n <= 256 ->
  n <= Z.land (n + 15) 2032 <= 272 /\ Z.land (n + 15) 2032 mod 16 = 0.
Proof.
  intros n Hn.
  assert (Hall : forallb (fun k => (k <=? Z.land (k + 15) 2032) && (Z.land (k + 15) 2032 <=? 272)
                                   && (Z.land (k + 15) 2032 mod 16 =? 0))
                   (map Z.of_nat (seq 1 256)) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in Hall.
  assert (Hk : In n (map Z.of_nat (seq 1 256))).
  { apply in_map_iff. exists (Z.to_nat n). split; [lia|]. apply in_seq. lia. }
  specialize (Hall n Hk). repeat (apply andb_prop in Hall as [Hall ?]).
  rewrite Z.leb_le in *. rewrite Z.eqb_eq in *. lia.
Qed.

Section Case.
Context {St ptr DS IS Cl : Type}.
Variable gops : gz_ops (M St) ptr DS IS.
Variable hops : h_ops (M St).
Variable gfuel : nat.
Variable addr : ptr -> Z.
Variable stack_of : gz_fn -> Z.
Variable GZ_STACK : Z.
Hypothesis STK : forall f, 0 <= stack_of f <= GZ_STACK.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Hypothesis LAWS : env_laws usegs addr env frame client.
Hypothesis L_fclient : forall c s s' m m' sp X a n,
  frame c s s' m m' sp X -> client c s sp a n -> (forall x, a <= x < a + n -> outside X x) ->
  agree_on m m' a n /\ client c s' sp a n.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis GBIND : forall A B (m : M St A) (f : A -> M St B), gbind gops m f = mbind m f.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
Hypothesis VLA_OPEN : forall B i (k : list Z -> M St B) s Q ms A bs,
  bytes_at usegs (ms_mem ms) A (gz_bytes bs) -> vla_ok i bs -> implM usegs (k bs) s Q ms ->
  implM usegs (gbind gops (h_vla_open hops i) k) s Q ms.
Hypothesis VLA_CLOSE : forall B (k : unit -> M St B) s Q ms,
  implM usegs (k tt) s Q ms -> implM usegs (gbind gops (h_vla_close hops) k) s Q ms.
Local Notation G := (gzst ptr DS IS).
Local Notation gzf := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned := (owned dblocks iblocks).
Local Notation hworld := (hworld addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client).
Local Notation at_join := (at_join addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client).

(** The kit, at this section's variables. *)
Let igb := @UHarnessKit.igb St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let gz_room_mono := @UHarnessKit.gz_room_mono St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let frame_carry0 := @UHarnessKit.frame_carry0 St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let join_gen := @UHarnessKit.join_gen St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let join_stop := @UHarnessKit.join_stop St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let gzf_after := @UHarnessKit.gzf_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let gzf_local := @UHarnessKit.gzf_local St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let mode_after := @UHarnessKit.mode_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hroom_after := @UHarnessKit.hroom_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.

(** The temp file's fd facts, read off any env (projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzH/HarnessCase's text). *)
Variable wr_ok : St -> Z -> Prop.
Hypothesis L_wr_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> wr_ok s fd.

Lemma env_wr_okf : forall c s m O sp tp lo (f : option G), env c s m O sp tp lo -> wr_okf wr_ok s f.
Proof. intros c s m O sp tp lo f E g _ _. exact (L_wr_env _ _ _ _ _ _ _ _ E). Qed.

(** musl's memset at U. *)
Hypothesis MEMSET : memset_z_stmt.

(** Case 2 from 0x170d8 (sz in s5, ni in s4, the input's rest at s2, its length in s9): s10 saves the stack
    pointer; a cell of [sz * ni] bytes (rounded up to 16 on the stack), zeroed (harness patch 03), the copy of the
    input at [S], the overflow check, the NUL, gzfwrite(cell, sz, ni, file), the cell's end; a zero result ends
    the call. *)
Lemma c2_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre d2 : list Z) dp'
    (sz ni S : Z) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v s6v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  zrd_keep_law usegs addr zrd dblocks -> zri_keep_law usegs addr zri iblocks ->
  gzfwrite_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ d2) -> frm0 fc ->
  croom k r -> (k <= 1)%nat ->
  1 <= sz <= 16 -> 1 <= ni <= 16 -> S = dp + zlen pre -> dp' = dp + zlen pre ->
  implM usegs
    (gbind gops (h_vla_open hops (VZero (vla_peek (sz * ni) d2)))
       (fun s => gbind gops (gzfwrite gops gfuel s sz ni r)
                   (fun x => let (f, r) := x in gbind gops (h_vla_close hops) (fun _ => gret gops (f, r =? 0)))))
    s (at_join k c s0st m00 lo sp0 gp tp rsav dp' d2)
    (MS (mkR ra (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7 (wz S)
             s3v (wz ni) (wz sz) s6v (wz TABLE) (wz (Z.of_nat k)) (wz (zlen d2)) s10v s11v t3 t4 t5 t6)
        F (wz 0x171e0) fc None m (seg_rom usegs)).
Proof.
  intros until fc. intros ZRDK ZRIK GZFW HW FRM ROOM HK HSZ HNI HS HD.
  pose proof HW as (ENV0 & FACC & ENV & GZF & MOK & API & CELLS & DATA & DRNG & CLI & DPOS & DLO & DLEN & LO & AL
                    & SPB).
  pose proof LAWS as (L_mi & L_stk & L_sep & L_perm & L_own & L_push & L_pop & L_fl & L_frefl & L_ftr & L_fmono
                      & L_above & L_csep & L_cw).
  pose proof (L_stk _ _ _ _ _ _ _ ENV) as ST. pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  pose proof (stk_lo_nonneg _ _ _ _ ST) as LO0.
  pose proof (STK FGzfwrite) as STK0.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
  rewrite unsigned_lit in ST by lia.
  pose proof (munch_refl [(lo, bv_unsigned sp0 + -192)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  assert (ZP : 0 <= zlen pre) by (unfold zlen; lia).
  assert (ZR : 0 <= zlen d2) by (unfold zlen; lia).
  assert (ZA : zlen (pre ++ d2) = zlen pre + zlen d2) by (unfold zlen; rewrite length_app; lia).
  pose proof DATA as SRC0. rewrite gz_bytes_app in SRC0. apply bytes_at_app in SRC0 as [_ SRC0].
  unfold gz_bytes at 1 in SRC0. rewrite length_map in SRC0. change (Z.of_nat (length pre)) with (zlen pre) in SRC0.
  rewrite <- HS in SRC0.
  assert (LD2 : Z.of_nat (length (gz_bytes d2)) = zlen d2) by (unfold gz_bytes, zlen; rewrite length_map; reflexivity).
  assert (SB : 0 < S /\ S + zlen d2 <= lo) by lia.
  clear DATA.
  set (n := sz * ni).
  assert (HN : 1 <= n <= 256) by (subst n; nia).
  destruct (al_facts n HN) as (HAL & AL16).
  set (al := Z.land (n + 15) 2032) in *.
  eapply implM_evt; [| intros ms' HP; exact HP].
  carve_frame 4096%nat ST.
  do 7 step.
  rewrite (unsigned_lit ni) by lia. rewrite (unsigned_lit sz) by lia.
  replace (ni * sz) with n by (unfold n; lia).
  rewrite (unsigned_lit (n + 15)) by lia.
  fold al. rewrite (unsigned_lit al) by lia.
  repeat match goal with |- context [bv_unsigned (Z_to_bv 64 (bv_unsigned ?x + ?k))] =>
    rewrite (unsigned_lit (bv_unsigned x + k)) by lia end.
  replace (bv_unsigned sp0 + -192 - 4096) with (bv_unsigned sp0 + -4288) by lia.
  lstep.
  step. if_cases K2; zify_cond K2.
  { exfalso. rewrite !zb_signed, !unsigned_lit in K2 by lia.
    rewrite !(proj2 (Z.ltb_lt _ _)) in K2 by lia. lia. }
  (* the copy length: min(dataLen, n - 1) *)
  set (nz := if zlen d2 <? n then zlen d2 else n - 1).
  assert (NZ : 0 <= nz <= zlen d2 /\ nz <= n - 1).
  { subst nz. destruct (Z.ltb_spec (zlen d2) n); lia. }
  set (nn := Z.to_nat nz).
  assert (NN : Z.of_nat nn = nz) by (subst nn; lia).
  set (aln := Z.to_nat al).
  assert (ALN : Z.of_nat aln = al) by (subst aln; lia).
  (* the probe piece, the cell's [n] bytes (zeroed by memset: harness patch 03) and the rest of the [al] *)
  set (nnn := Z.to_nat n).
  assert (NNN : Z.of_nat nnn = n /\ (nn <= nnn - 1)%nat /\ (nnn <= aln)%nat) by (subst nnn; lia).
  lazymatch type of FR with rw_cells _ ?mm ?A [C8 ?z; CB 4088 ?j] =>
    pose proof (rw_cells_split_CB usegs mm A [C8 z] 4088 j [] [(4088 - aln)%nat; nnn; (aln - nnn)%nat] FR
                  ltac:(cbn [sum_nat]; lia)) as FRS4
  end.
  clear FR. cbn [app mk_CB_cells] in FRS4.
  lazymatch type of FRS4 with rw_cells _ ?mm _ (?c0 :: ?c1 :: ?c2 :: ?c3 :: []) =>
    pose proof (rw_cells_app_elim mm _ [c0; c1] [c2; c3] FRS4) as [FRP FRC];
    pose proof (rw_cells_app_elim mm _ [c2] [c3] FRC) as [MZ R2];
    clear FRS4 FRC
  end.
  cbn [cells_size csize Nat.add] in MZ, R2.
  lazymatch type of MZ with rw_cells _ _ ?A _ =>
    replace A with (bv_unsigned sp0 + -192 - al) in MZ by lia end.
  lazymatch type of R2 with rw_cells _ _ ?A _ =>
    replace A with (bv_unsigned sp0 + -192 - al + Z.of_nat (nnn + 0)) in R2 by lia end.
  pose proof (bytes_at_firstn _ _ _ nn SRC0) as SRC.
  assert (LSRC : length (gz_bytes (firstn nn d2)) = nn).
  { unfold gz_bytes. rewrite length_map, length_firstn. unfold zlen in NZ. lia. }
  do 5 step.
  lazymatch type of MZ with rw_cells _ _ _ [CB _ ?j0] => call (MEMSET (bv_unsigned sp0 + -192 - al) nnn j0) end.
  all: try exact MZ.
  all: try (rewrite unsigned_lit by lia; reflexivity).
  all: try reflexivity.
  all: try (rewrite unsigned_lit by lia; lia).
  all: try assumption.
  lazymatch goal with H : rw_cells _ _ _ [CB _ (repeat _ _)] |- _ => rename H into MZ0 end.
  lazymatch type of MZ0 with rw_cells _ ?mm ?A [CB _ ?zs] =>
    pose proof (rw_cells_split_CB usegs mm A [] nnn zs [] [nn; (nnn - nn)%nat] MZ0 ltac:(cbn [sum_nat]; lia))
      as MZS
  end.
  clear MZ0. cbn [app mk_CB_cells] in MZS.
  lazymatch type of MZS with rw_cells _ ?mm _ (?c0 :: ?c1 :: []) =>
    pose proof (rw_cells_app_elim mm _ [c0] [c1] MZS) as [DST Z1]; clear MZS
  end.
  cbn [cells_size csize Nat.add] in DST, Z1.
  step. step. step. if_cases K3; zify_cond K3; [| step].
  all: do 3 step.
  all: lazymatch type of DST with rw_cells _ _ _ [CB _ ?jk] =>
         call (memcpy_z (bv_unsigned sp0 + -192 - al) S nn (gz_bytes (firstn nn d2)) jk) end.
  all: try exact DST.
  all: try exact SRC.
  all: try exact LSRC.
  all: try (rewrite unsigned_lit by lia; reflexivity).
  all: try (left; unfold zlen in *; lia).
  all: try assumption.
  all: try (rewrite ?Z.mod_small in K3 by lia; rewrite NN; rewrite unsigned_lit by lia; subst nz;
            destruct (Z.ltb_spec (zlen d2) n); lia).
  (* the cell as one byte array, then the harness's NUL at [n - 1] *)
  all: lazymatch goal with H : rw_cells _ _ _ [CB _ (gz_bytes (firstn _ _))] |- _ => rename H into CPY end.
  (* the zeroed rest of the cell and the [al] bytes' tail, as one cell *)
  all: lazymatch type of Z1 with rw_cells _ ?mm ?A1 [?z1c] => lazymatch type of R2 with rw_cells _ _ ?A2 [?r2c] =>
         replace A2 with (A1 + Z.of_nat (cells_size [z1c])) in R2 by (cbn [cells_size csize Nat.add]; lia);
         pose proof (rw_cells_merge usegs mm A1 [] [z1c; r2c] []
                       (rw_cells_app_intro usegs mm A1 [z1c] [r2c] Z1 R2)) as REST
       end end.
  all: cbn [cells_bytes cbytes app cells_size csize Nat.add] in REST.
  all: clear Z1 R2.
  all: lazymatch type of REST with rw_cells _ _ _ [CB ?kk _] => replace kk with (aln - nn)%nat in REST by lia end.
  all: pose proof (rw_cells_CB_len _ _ _ _ REST) as LREST.
  all: lazymatch type of CPY with rw_cells _ ?mm ?A [?c1] => lazymatch type of REST with rw_cells _ _ _ [?c2] =>
         pose proof (u8arr_of_rw_cells usegs mm A _ _
                       (rw_cells_merge usegs mm A [] [c1; c2] [] (rw_cells_app_intro usegs mm A [c1] [c2] CPY REST)))
           as U
       end end.
  all: cbn [cells_bytes cbytes app] in U. all: rewrite app_nil_r in U.
  all: clear CPY REST.
  (* the UBSan check: the cell's address plus [n - 1] does not wrap *)
  all: step. all: step. all: if_cases K4; zify_cond K4.
  all: [> exfalso; rewrite ?zb_lxor_ones in K4 by lia; rewrite ?unsigned_lit in K4 by lia; lia | idtac
       | exfalso; rewrite ?zb_lxor_ones in K4 by lia; rewrite ?unsigned_lit in K4 by lia; lia | idtac ].
  all: step.
  all: lazymatch type of U with u8arr _ ?mm ?A ?bs =>
         pose proof (u8arr_store_ok usegs mm A bs (n + -1) _ U
                       ltac:(rewrite length_app, LSRC, LREST; lia) eq_refl) as SOK end.
  all: step.
  all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mm (Z_to_bv 64 ?E) (le1 ?v)) _) =>
         change (write_to_mem mm (Z_to_bv 64 E) (le1 v)) with (write_to_mem mm (wa E) [Z_to_bv 8 (bv_unsigned v)]);
         lazymatch type of U with u8arr _ _ ?A ?bs =>
           pose proof (u8arr_write usegs mm A bs (n + -1) (Z_to_bv 8 (bv_unsigned v)) U
                         ltac:(rewrite length_app, LSRC, LREST; lia)) as U'
         end
       end.
  all: clear U.
  all: store_done.
  all: do 5 step.
  all: apply evt_done.
  (* the model learns the cell, then gzfwrite(cell, sz, ni, file) *)
  all: lazymatch goal with U' : u8arr _ ?mm ?A (upd (gz_bytes (firstn _ _) ++ ?jr) _ ?x) |- _ =>
         replace x with (Z_to_bv 8 0) in U' by (f_equal; apply unsigned_lit; lia);
         replace (Z.to_nat (n + -1)) with (Z.to_nat (n - 1)) in U' by lia;
         destruct (cell_vla_bytes_gen d2 n al nn jr ltac:(lia) ltac:(rewrite NN; reflexivity) LREST) as [VB1 VB2];
         destruct U' as [UB UW];
         pose proof (bytes_at_firstn_b _ _ _ (Z.to_nat n) UB) as UB2;
         rewrite VB1 in UB2;
         set (J := map bv_unsigned (firstn (Z.to_nat (n - 1) - nn) jr)) in *
       end.
  all: assert (D2R : Forall (fun x => 0 <= x < 256) (firstn nn d2))
         by (apply Forall_app in DRNG as [_ D2]; rewrite <- (firstn_skipn nn d2) in D2;
             apply Forall_app in D2 as [F2 _]; exact F2).
  all: eapply (VLA_OPEN _ _ _ _ _ _ (bv_unsigned sp0 + -192 - al));
         [ exact UB2
         | split; [cbv beta iota; subst J; rewrite zero_junk by (subst nnn; lia); apply vla_bytes_zeros|];
           rewrite VB2;
           apply Forall_app; split;
           [ exact D2R | apply Forall_app; split; [subst J; apply unsigned_bytes_range | repeat constructor; lia] ]
         | ].
  all: cbv beta.
  all: set (bs := vla_bytes (vla_peek n d2) J) in *.
  all: assert (BSR : Forall (fun c => 0 <= c < 256) bs)
         by (rewrite VB2; apply Forall_app; split;
             [ exact D2R | apply Forall_app; split; [subst J; apply unsigned_bytes_range | repeat constructor; lia] ]).
  all: assert (ZBS : zlen bs = sz * ni)
         by (rewrite VB2; unfold zlen; rewrite !length_app, length_firstn; cbn [length]; subst J;
             rewrite length_map, length_firstn; unfold zlen in NZ; fold n; lia).
  all: lazymatch goal with |- implM _ _ _ _ (MS _ _ _ _ _ ?mc _) =>
         pose proof (gzf_local c s m mc file r sp0 tp lo ZRDK ZRIK ENV GZF API MU WM ltac:(lia)) as GZF1 end.
  all: assert (ROOMS : gz_room r (sz * ni)).
  all: [> eapply gz_room_mono; [| exact (proj1 ROOM)]; fold n;
          assert (0 <= Z.of_nat k * 2 ^ 61) by (apply Z.mul_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia]);
          assert (2 ^ 32 = 4294967296) by reflexivity; lia | idtac
       | eapply gz_room_mono; [| exact (proj1 ROOM)]; fold n;
          assert (0 <= Z.of_nat k * 2 ^ 61) by (apply Z.mul_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia]);
          assert (2 ^ 32 = 4294967296) by reflexivity; lia | idtac ].
  all: eapply igb; [eapply (GZFW r file (bv_unsigned sp0 + -192 - al) sz ni bs ltac:(lia) ltac:(lia)
                              ltac:(fold n; lia) ZBS ROOMS API) | ].
  all: try solve [eapply L_push; [exact ENV | rewrite !unsigned_lit by lia; lia
                  | rewrite unsigned_lit by lia; apply (munch_weaken [(lo, bv_unsigned sp0 + -192)]);
                    [intros ? [Hx _]; split; [exact Hx | exact I] | assumption]
                  | assumption | assumption]].
  all: try solve [split; [exact UB2 | split; [exact BSR | split; [reflexivity | split; [reflexivity
                         | split; [reflexivity | split; [split; [exact GZF1 | reflexivity]
                                                         | split; [exact (env_wr_okf _ _ _ _ _ _ _ _ ENV)
                                                                  | split; [rewrite unsigned_lit by lia; lia
                                                                           | split; lia]]]]]]]]].
  all: try solve [rewrite unsigned_lit by lia; lia].
  all: try solve [rewrite unsigned_lit by lia; Z.div_mod_to_equations; lia].
  all: try solve [assumption].
  (* gzfwrite's return: the handle after it, the cell intact, the frame and env since the case's start *)
  all: intros [r' rr] s' ms' POST.
  all: destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F'
                         & fc' & m' & E & FRM' & ENV' & FRAME' & KEEP' & (RES' & RNG' & STEP' & API')).
  all: subst ms'. all: cbn [fst snd] in ENV', RES', RNG', STEP', API'.
  all: pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF1 RES' STEP') as GZF'. all: cbn [fst] in GZF'.
  all: destruct RES' as [A0 _]. all: subst a0'.
  all: pose proof (mode_after _ _ _ _ _ _ _ _ GZF1 GZF' STEP' MOK) as MOK'.
  all: pose proof (hroom_after _ _ _ _ _ _ _ _ _ GZF1 GZF' STEP'
                     ltac:(fold n; split; [lia | assert (2 ^ 32 = 4294967296) by reflexivity; lia]) ROOM) as HR'.
  all: pose proof (gzw_zero rr RNG') as ZG.
  all: pose proof (rw_cells_of_u8arr usegs _ _ _ (conj UB UW)) as CELL.
  all: rewrite upd_length, length_app, LSRC, LREST in CELL.
  all: replace (nn + (aln - nn))%nat with aln in CELL by lia.
  all: apply (frame_carry0 _ _ _ _ _ _ _ _ FRAME') in CELL; [| rewrite unsigned_lit by lia; lia].
  all: lazymatch type of FRAME' with frame _ _ _ ?mc _ _ _ =>
         pose proof (L_fl c s m mc (wz (bv_unsigned sp0 + -192)) [] lo ltac:(rewrite unsigned_lit by lia; exact MU)
                       WM ltac:(do 3 eexists; split; [eassumption| lia]))
           as FA end.
  all: pose proof (L_ftr _ _ _ _ _ _ _ _ _ FA (L_fmono _ _ _ _ _ (wz (bv_unsigned sp0 + -192)) _ _ _ FRAME'
                     ltac:(rewrite !unsigned_lit by lia; lia) ltac:(intros ? Hxx; exact Hxx))) as FRAMEC.
  all: assert (ENV2 : env c s' m' (owned r') (wz (bv_unsigned sp0 + -192)) tp lo).
  all: [> eapply L_pop; [exact ENV' | exact ENV | rewrite !unsigned_lit by lia; lia |];
          rewrite !unsigned_lit by lia; pose proof (stk_of_rw_cells _ _ _ _ CELL) as K1;
          cbn [cells_size csize] in K1;
          replace (bv_unsigned sp0 + -192 - al + Z.of_nat (aln + 0)) with (bv_unsigned sp0 + -192) in K1 by lia;
          exact K1 | idtac
       | eapply L_pop; [exact ENV' | exact ENV | rewrite !unsigned_lit by lia; lia |];
          rewrite !unsigned_lit by lia; pose proof (stk_of_rw_cells _ _ _ _ CELL) as K1;
          cbn [cells_size csize] in K1;
          replace (bv_unsigned sp0 + -192 - al + Z.of_nat (aln + 0)) with (bv_unsigned sp0 + -192) in K1 by lia;
          exact K1 | idtac ].
  (* the cell's end, then the join or (no item written) the exit *)
  all: replace (ret_pc (wz 94808)) with (wz 94808) by (apply bv_eq; vm_compute; reflexivity).
  all: cbv beta iota. all: apply VLA_CLOSE. all: cbv beta. all: rewrite GRET. all: apply implM_ret.
  all: subst S dp'.
  all: step. all: step. all: if_cases K; zify_cond K; cbn [snd] in K.
  all: first
         [ replace (rr =? 0) with true by (symmetry; apply Z.eqb_eq; apply (proj1 ZG); exact K);
           step; apply evt_done;
           eapply join_stop; [exact HW | exact FRAMEC | exact ENV2 | exact GZF' | exact MOK' | exact API' | exact FRM'
                             | exact HR']
         | replace (rr =? 0) with false by (symmetry; apply Z.eqb_neq; intros E0; apply K; apply (proj2 ZG); exact E0);
           step; apply evt_done;
           eapply join_gen; [exact HW | exact FRAMEC | exact ENV2 | exact GZF' | exact MOK' | exact API' | exact FRM'
                            | exact HR'] ].
Qed.

(** The input lies below 2^47: UBSan's pointer checks on it ([p + 1 = 0]) never fire. *)
Lemma hw_dp_bound2 : forall c s0st m00 lo sp0 tp rsav s m (r : option G) file dp rest,
  hworld c s0st m00 lo sp0 tp rsav s m r file dp rest -> 0 < dp /\ dp + zlen rest <= 2 ^ 47.
Proof.
  intros until rest. intros (_ & _ & ENV & _ & _ & _ & _ & _ & _ & _ & DPOS & DLO & _ & LO & _ & SPB).
  pose proof LAWS as (_ & L_stk & _).
  pose proof (stk_lo_nonneg _ _ _ _ (L_stk _ _ _ _ _ _ _ ENV)) as LO0.
  pose proof (STK FGztell) as STK0.
  lia.
Qed.

(** Case 2, gzfwrite(input, sz, nitems, file): two size bytes ((b & 15) + 1, 8 by default), a cell of
    sz * nitems bytes. *)
Lemma case2 :
  zrd_keep_law usegs addr zrd dblocks -> zri_keep_law usegs addr zri iblocks ->
  gzfwrite_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 2.
Proof.
  ltac2:(KReplay.run1z (kr_t_UHarnessCase2 ()) [] "#60rp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp'2p'3g0000g001IS10p,3ptrp,2DSp,4addrp,3zrdp,7dblocksO6g002WQ!sR-I!sR0ip,7i!sR-40!sR$2St!t'0!s\$2Clp,4gopsp,5gfuelg005Jp,8stack_of!tT2!t-%5d_tinp,6d_toutp,5i!s7&i!s7&!t|'!tZ,p,3envp,5framep,5wr_okOFg006[S11!t[&2Stg007:S12g007]S13g008;S14Q!s%1g008`S15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g009ES1=Q12Q13Q!sP%>O1S1?O1S1@pB1000S1A!tP$Q1Ag009gS1BQ1<!s%%g00:ES1CQ1<O1Q1=g00:e!vp3O3O1S1DQ1B!s%'CQ1BO1!sl+!s%Vg00<3Q!u}$<_S1E!ut$!ul&FO1S1GQ1<O2!uP'!up$HO1S1Ig00=DS1JfUg00=^S1Kg00>=S1LO1O2g00>\S1MQ1Bg00?6S1NfHg00?VS1O!t3$E!s+'!t<&PO1S1QO1S1RO1S1SO2Q!sP&!sG&TO3g00@4S1U!z/@!yh%8GZ_STACK!ysu6clientfVfUfTfQfPfNfMfSfRfLfKfJg00AJS1VQ1BfIfHO3OOg00Ajf3O1g00C3!u/3fYfNO5f2Q!uO~!uOPYfXfWfTfS!uS$VfUfOfNfMQ!uJ%LfK!uJ&DHS1W!sk%fZfYfXg00DcS1Xg00ECS1Y!u@%Q1BO2O1S1ZfTfRfUO7Q1W!tD'!s_$WfXfVfTQ1XQ1Y!{C%!sX%[!sR&!t1&WfVg00EcS1\!vC5!uV5fPO6g00G5S1]Q1;g00G[S1^g00H8S1_Q1;fTO2S1`g00HbS1a!~c2Q!zS%b!z>%cO1!s/%dO2O2S1e!uB+g00I@S1f!#5a<!#5=ifWfVfOfPOB!tD%JPS1g!ye4PO4!sE%KdS1h!sE=M7S1ifVfTfQO3!s9%NMS1jQ10fVfNg00O[S1k!xe&MfLO3S1lO1!sf'PjS1m!#49&Wg00QKS1ng00QgS1of0O2S1pg00RES1qf0!~,'4Q1:!vg%rO1S1s!vl%ti201xpB0120S1uQ1l!tb$!zS,ZfWQ1e!te$RaS1v!tD$lO2S1wO5Q1WQ1qQ1ofNO2!s3$nQ1^fNQ1wO2fU!s:&qQ1wg00SmS1xQ1T!t_$E!s%-!#3o%yO1S1zO1S1{O1S1|O2S1}!s}-Q1^fU!}?-!#4X+!s%;r!t#%~O1S20!y]%!yc&2!s'$2O2Q1`!t1&M!uP$NQ1`!s}$8O1S23O2Q1oO3!tO$`Q!u56FO1S24O1S25O1S26O1S27O2S28O2!s$?g00TJS29!#:9%0!}7$Dg00UXS2:O2S2;g00V8S2<g00WLS2=!sQ$O1!{L6!#>&$4h!#>1,fQg00XVS2>g00Y3S2?!#:U&g00ZES2@Q1TfMO2S2AO3O9fXg00[]S2B!#5b~!#5bL\f[fZfY!#8;%SfRg00]4S2CQ1^fOQ!zF&!|0$NfMO3O2S2DO2!s?%g00]QS2EQ!ul,Q2AO3S2FO2O2Q2FOMg00]nS2Gg00_9S2HfLQ1]Q1;!z#$_Q1;!z}%dO2O2!tP$KfJfIfU!sL%fPO2fHfGfFfEfDfCfBfA!sf+fO!y:$5O1!t<$!sW%OO2f@f?!sK&!tz%!#5t%`DO2S2I!s6+aYS2Jf\O1!sJ'!uL%fM!tZ$>f=f<f;f:f9OOf8!s\+b9Q1TO1O2S2Kf7g00cKS2LQ1<O1S2MfWg00cmS2NQ10O1O7O7f0!#8/%!w2$Q1ZfVfTfW!#8u0]f\fZf[fYfWQ!#8e0]fZfYQ!#8`ISO6!v}3WO2S2O!w$&S2PfUfX!t-$Q!#7x~!#7x&ZfYfRfSOB!t?$!#7s4SO4!s@$h!s@<ifYfWfTO3!s4$jQ10fYfQQ!#7_'PfOO3S2Q!#7_%Q!#7Z%uQ2Q!#6a1]fZQ2PfQ!{<&2QO2S2R!#6\-Q!#6\-QQ2RO2fX!#6\'2RQ!#6#3X!#6#02!{]$O!#5A12OQ!#59/2OQ!#4fB!y2/^f]f[!y6$X!y22^!yh%!y2IT!y25XO2S2S!y2+TfVfY!y2~!y22[fZfSfT!y2<T!y2<!s@'ifZfXfU!y2/ZfR!y2,QfPO3S2U!y25U!y22^f[Q2TfR!y2'UO2S2V!y2/R!y2/RQ2VO2fY!y2,V!y25Y!y27S!y23S!y22S!y2BQ!#:k,2;Q2<Q!#:QRUQ2>!#7Y/@Q1Tf!{t$WO3O9f\Q!#:=~!#:=N`f_!{e$Z!#I'%VQ!#:8$S!#:8/RfQO3S2!{4$Y!#:;&Q!#:61WO3S2Z!v`%ZOMQ2GQ2HfP!{y3Y!#:++XfW!#J8$fY!#9S%TO2!#Ls$fI!#:4&!#:++S!#:+5SO2fDfC!#:+&YO2Q!#9w&Q2Jf`!#9r3!wL$[O2fBfAf@f?f>f=OOf<Q2Kf;Q2Mf[Q!#9Q1!#3'%`f_f]f^f\fZ!#3'1af^f]!#3'JW!#3'4[O2S2\!#3'']fYf\!#3'~!#3'0^f]fVfW!#3';W!#3';!s@'if]f[fX!#3'-]fU!#3'+TfSO3S2^!#3'4^!#3'1af^Q2!sb$!yw%^O2S2_!#3'-U!#3'-UQ2_O2f\!#3'+_!#3'4\!#3'6\!#3'2\!#3'1\!#3'B!xl+bf_f^!xlKX!xl5\O2S2`!xl+afZf]!xl~!xl2_f^fWfX!xl<X!xl<!s@'i!{z$Y!xl/^fV!xl,UfTO3S2b!xl5b!xl2bf_Q2afV!xl'bO2S2c!xl/V!xl/VQ2cO2f]!xl,c!xl5]!xl7!#M@22`!xl2`!xl@!#8odY!#8o7UO2S2dO3O9f`!#8o~!#8oOdfcfb!#59$!#H-%!#8o$W!#8o/VfUO3S2eO2S2f!#8o:dO3S2g!v`%g!#8o'T!{w3]!#8o+\f[fSfRfQf]!#8>%XO2fP!#9'%!#8w%!#8o+W!#8o5W!#LN$!#8a&f!#8o1d!#8o3!wL$hO2!#M$-OOf@Q2Kf?Q2Mf_Q!#KB6dfaf`!~eKZ!~e5^!ul/_!~_~!~_2bfafZf[!~_<[!~_<!s@'ifaf_f\!~_/afY!~_,XfWO3S2i!~_5i!~_2efb!v53_O2S2j!v8'Y!yo'iO2S2k!~y/Y!~y/YQ2kO2f`!~y,k!~y5`!~y7j!~y3j!~y2j!~yA!w|~!w|/cfbf[f\!w|<\!w|<!s@'ifbf`f]!w|/bfZ!w|,YfXO3S2l!w|5!#_?2ffc!w|3`O2S2m!w|'Z!w|'lO2S2n!w|/Z!w|/ZQ2nO2fa!w|,n!w|5a!w|7m!w|3m!w|2m!w|>!#7ud]!#7u7YO2S2oO3O9fd!#7u~!#7uOhfgfffe!~U$`f_f^!#7u%[!#7u/ZfYO3S2pO2S2q!#7u:oO3S2r!v`%r!#7u'X!xz3a!#5/+`f_fWfVfUfa!#7D%\!#]&%RfQ!#7}&!#7u+[!#7u5[!#J?$!#7g&q!#7u1h!#7u3Y!tH$!#Jn,OOfDQ2KfCQ2Mfc!#7r0!}r~!}r,efdf]f^!}r<_!}r<!s@'ifefcf`!}r/ef]!}r,\f[O3S2s!}r5s!}r2iff!wv3cO2S2t!wy']!xj'sO2S2u!}r/]!}r/]Q2uO2fd!}r,u!}r5d!}r7t!}r3t!}r2t!}r?!va9`!va<!s@'ifffdfa!va/ff^!va,]f\O3S2v!va5v!va2jfg!va3dO2S2w!va'^!va'vO2S2x!va/^!va/^Q2xO2fe!va,x!va5e!va7w!va3w!va2w!va<!#5Sda!#5S7]O2S2yO3O9fh!#5S~!#5SOlfkfjfiff!}:$cfb!#5S%_!#5S/^f]!#kM$z!#5P:yO3S2{!v]%{!#5P'\!xu3e!#5P+dfc!#lv%e!#4w%`!#XN%!#m-'fQ!#5P+_!#5P5_!#Fx$!#5B&z!#5P1l!#5P3]!tH$!#GO,OOfHQ2KfGQ2Mfg!#5P2!|T5b!|T<c!|T+ifgfd!|T/ifa!|T,`f_O3S2|!|T5|!|T2mfj!v]3gO2S2}!v`'a!wQ'|O2S2~!|T/a!|T/aQ2~O2fh!|T,~!|T5h!|T7}!|T3}!|T2}!|T=!vE9d!vE+jfhfe!vE/jfb!vE,af`O3S30!vE430!vE2nfk!vE3hO2S31!vE'b!vE&30O2S32!vE/b!vE/bQ32O2fi!vE+32!vE5i!vE631!vE231!vE131!vE:!#3qde!#3q7aO2S33O3O9fl!#3q~!#3qOpfofnfmfjfi!#BR$!#3q%c!#3q/bfaO3O2S34!#3q933O3S35!v]$35!#3q'`!xs3i!#3q+hfg!#fR%i!#3@%d!#SP%!#fb'!#xK&!t_&!#3q3c!#Bt$!sK&!tk$!#3q-p!#3q3a!tH$!#CK,OOfLQ2KfKQ2Mfk!#3q2!|85f!|8+mfkfh!|8/mfe!|8,dfcO3S36!|856!|82qfn!vC3kO2S37!vF'e!|8'6O2S38!|8/e!|8/eQ38O2fl!|8,8!|85l!|877!|837!|827!|8;!v%%nflfi!v%/nff!v%,efdO3S39!v%59!v%2rfo!v%3lO2S3:!v%'f!v%'9O2S3;!v%/f!v%/fQ3;O2fm!v%,;!v%5m!v%7:!v%3:!v%2:!v%8!#39di!#397eO2S3<O3O9fp!#39~!#39Otfsfrfqfnfm!#@8$!#39%g!#39/ffeO3S3=O2S3>!#3<:<O3S3?!v`$3?!#3<'d!xt3m!#3<+lfk!#`w%m!~c&h!#No%!#a/'!#q[&!tb&!#3<3g!#@`$!#3<&>!#3<1t!#3<3!wL$@O2!#A:-OOfPQ2KfOQ2Mfo!#3?2ifpfnfk!{z/qfi!{z,hfgO3S3A!{z5A!{z2ufr!v+3oO2S3B!v/'i!{z'AO2S3C!{z/i!{z/iQ3CO2fp!{z,C!{z5p!{z7B!{z3B!{z2B!{z9!uq+rfj!uq,ifhO3S3D!uq5D!uq2vfs!uq3pO2S3E!uq'j!uq'DO2S3F!uq/j!uq/jQ3FO2fq!uq,F!uq5q!uq7E!uq3E!uq2E!uq6!~kem!~k8iO2S3G!~k$t!~k~!~kQxfwfvfu!~o$pfofn!~k&k!~k0jfi!#>~$H!~h;GO3S3I!v]$3I!~h+h!xo3q!~h,pfo!#[j%q!~7&l!#L/%!#[z'!#kT&!t_&!~h4k!#?W$!~h'H!~h2x!~h4i!tH$!#@-,OOfTQ2KfSQ2Mfs!~e3!{d$tfl!{d,kfjO3!{a4!sB%lfkO3S3J!{m2yfv!u|3sO2S3K!v#'m!{m'JO2S3L!{m/m!{m/mQ3LO2ft!{m,L!{m5t!{m7K!{m3K!{m2K!{m7!uX5mflO3S3M!uX2zfw!uX3tO2S3N!uX'n!uX'MO2S3O!uX/n!uX/nQ3OO2fu!uX,O!uX5u!uX7N!uX3N!uX2N!uX4!~Eeq!~E8mO2S3P!~E$x!~E~!~EQ|f{fzfy!~I$tfsfr!~E&o!~E0nfmO3S3QO2S3R!~H;PO3S3S!v`$3S!~H+l!xp3u!~H,tfs!#X_%u!}o&p!#J^%!#Xo'!#f#&!tb&!~H4o!#>c$!~H'R!~H2|!~H4!wL$TO2S3U!#?@-OOfXQ2KfWQ2Mfw!~N3!{T1ofnO3!{Q2}fz!u_3wO2S3V!ub'q!vo0pfoO3S3WO2S3X!{]/q!{]/qQ3XO2fx!{],X!{]5x!{]7V!{]3V!{]2V!{]5!uE/~f{!uE3xO2S3Y!uE'r!uE0qfpO3S3ZO2S3[!uE/r!uE/rQ3[O2fy!uE,[!uE5y!uE7Y!uE3Y!uE2Y!uE2!}zeu!}z8qO2S3\!}z$|!}z~!}zPp+01Ap+01@f~f}!~+$xfwfv!~$&s!wp0rfq!#=G$]!}};\O3S3^!}}%^!}}+p!x}3y!}},xfw!#Vk%y!}L&t!#IG%!#V{'!#bT&!t_&!}}4s!#=x$!}}']!}}1!uX$!~$4!wR$_O2!#>U-OOf\Q2Kf[Q2Mf{!$%^2!vO/f}!uH3z!uH,t!vR0sfrO3O!#]a/u!{>/u!sT0tfs!w$%`O2f|!{R,`!{R5|!{R6!tZ%{O2S3a!{\3a!{\2a!{\3!tn+v!tn/v!tn0uft!tn%bO2f}!tn,b!tn5}!tn<|O2S3c!tn3c!tn2c!tn0!}Jey!}J8uO2S3dO3O9!xG$!}M~!}MTEp+01Dp+01Cp+01B!}W$|f{fz!}S&w!wa0vfu!wa%eO!}S:dO3S3f!}S%f!}S+t!{13}!{1,|f{!#U,%!{W&fx!#H2%!#U='!#`6&!t_&!}S4w!#='$!}S'e!}S5E!}S4u!tK$!#=],OOf`Q2Kf_Q2Mp+01@!#<R2!zv$x!zv/y!v;0xfw!v;%gO2!~o%!zy+g!zy4!#5j$!z|:!tM$O2S3h!{#3h!{#2h!{#1!th+z!th0yfx!th%i!th%B!th,i!th8B!th?AO2S3!$1|23!$1|13!$1|-!|ge}!|g8yO2S3k!|g'E!|g~!|gTIp+01Hp+01Gp+01F!|q,p!#;T,!|s&{!wt0zfy!wt%l!|s;kO3S3m!|s%m!|s+x!|s2!xX+!|v$!tE-wfvfu!sD$!|N&|!#Fi%!#SQ'!#]y&!tk&!}#4{!#<,$!}#'l!}#5I!}#4y!}#$!#<_,OOfdQ2Kfc!}#&D!}#3!{0$|!v:0{fzO3!uE'D!{,+!sI/|f{O!zH$!{>6E!{>?DO2S3n!{>3n!{>2n!{>/!tL5}f|!tL<F!tL?EO2S3o!tL3o!tL2o!tL+!|bd!xo%!|e7}O2S3p!|e'I!|e~!|eT!y?$Lp+01Kp+01!z%$!|o,!#:l,!|h%p+01@!wf0~f}!|k%!$6s:3pO3S3!$6s$3!$6s+|!|k6F!|k0!tK%!#Qd$!sD$!sX%p!#60$!#]E'!|v&!su+!tq&!|q3!s=$!#;N$!|t'q!|t5M!|t4}!|t$!#<$,OOfhQ2Kfg!|t&H!#:u5!v>,!tE$f~!{%<I!{%?HO2S3s!{%3s!{%2s!{%+g00e!t@$Op+01Np!xN'!#3G$p!xI0!xb,!xS/!u&+!#6T$O3S3tfgO>!}O'o!sM$O2!u:%!sZ&!ud$3t!|S%8!tW&fd!|\eF!|\7!tl$O2S3uO3O9S3v!u]$!|b~!|bTQp+01Pp!wN0!|l,!#:g,!|b,D!yJ3!#:y$!|h%w!|h;uO3S3x!|h%xOMS3y!#4s1!v;'3yO6!}-%p+01A!}16J!}10!tr,@f~f}!sG$!|U,E!#E;%!#Q-'!#Zk&!uC,!}47D!#;[$!}4'w!}45Q!}43!u{%2O2!#<8-OO!#\Q+!%#j'E!s+-!s5/!s%%4Q24O1S3z!%#m,3{O1S3|!s2%}!%$0,2S3~fk!~<&L!~<,!w>%!%3x~!%3xNp!z#5!~1,!x-,!~c,!#7|,!y},Df0O3OO!#iV$!sV+F!#i\'!sU$f1!#i_&!#^T/!sP$f2!#^W$!~m'H!{/3Gf3!#?G+OO2!#5v5Hf4!#5v0!#3o&J!#3o-J!s]3If5!t$%!#3{+h6S40!{b$!#=beM!#=b76O2S41!#=b&T!#3~~!#3~RXp+01Wp+01Vp+01Up+01Rp!#4?5!#3~+K!vs3Jf6O3O2S42!#3{941O3S4!w>%43OM!#3_-H!#3_5Q!#3_'S44!tV1!#?N1Q!#31+LO2S45p!#SQ0p!#^40|!#3z/K!#3z-S46!sr,KO2S47f{!#f,'!uQ$!#4$1X!~V$48!#>9/6O2O2!#5:+ftOOfsQ3~fr!~{&S!#>9,3i212DBpB1121i224DLEN!s4$2i233DLO!s3$3i244DRNG!s4$4i254DATA!s4$5i262HW!s2$6!ui$!#3s~!#3sR!#:o;!#NS+!#D{+!#Dl,!#:r,Q1X!y[$!#3y0!s\$E!#3y/D!sP-!#4#8E!sH-!#4,,G!{63F!sN-!#43%N!#437G!sO/!#494I!#49-I!#4p3!t41!#4?+i@!#4<3g00jOS49!#4AC!#4#+;g00k[S4:!sZ/4hopsg00m3S4;g00nKS4<g00o`S4=!{t$7O1S4>Q4>O2!tn+2O1O3!~',!tTGYQ1DQ1BO2S4?!tZ$10=S4@!#6QE!#Vj%0Q!tT$!xZ$O:Q4?!sz+!sj'Q2;O2f0!t^Gg011NS4A!tX%1n!v14O2Q4Ag013G!uRE!sj$4RS4BQ1DQ2:f2g0152S4Cf1Q1oO2O4O7pB0000O9i272x0i281fi291rn2001127000120128129!%Bk%4DO9i2:1s!s6$:S4E!#8}$S!#8}~!#8}R!#8x1Tp!#F99M!#8}+!#<r4!{_/S4FO2S4!}:+!z1'S4H!z@-MS4I!#9'-G!#9'5P!#9',J!t\1!#QN1PQ47p!#8q;!#u&,!u5&!#8s-K!#8s+JO2S4Lfz!#o6&Q!uA%M!#8v2W!uF%N!sL'HO2S4O!#QB-OOS4PfrQ3~fq!#8u%R!#8u+S4QQ2Gg015OS4RQ1<Q!s+@g016<!%>E$4Sg016iS4TQ1<f!{L$SO4Q!s5%}O2S4U!s8-p!#Yu%4V!su'S!s?%Q2I!sa&S4W!sT/OO2S4X!tQ1!sZ'4L!t=0p!#N@%4Y!sO2fw!t&+ZO4!sU/GO2S4[!u]7!sa'{!sa+\!tD'7O2S4]!t[4O!sP+^!t1/!ww$_!t'9y!sY+`!sW,@O2S4a!sQ3u!sQ+bO4!u;$2M!wk=!s\'|!s\+c!t/,PO2S4d!u64N!sR&!u3/NO2S4e!wD9!z%&>O2S4f!t6+g!sc,AO2S4h!ta3v!sQ+i!t:,Q4JO2!u?>Q4K!xY4CO2S4j!t,3x!t,+k!sS/EO2S4l!t&:M!zt1~O2S4m!t#3t!t#+n!wG%O4S4o!$A2+!%PE-EQ3}O1S4p!#O<'4qO2S4r!}29sg017KQ1MQ1=!|d&tg017fQ4QO1Q2MO3Q1Mg018lS4ug01:4S4vO1g01;;Q10Q4QO2S4wg01<7S4xQ4vQ4sO2S4yO3g01=?S4zQ4tQ2MO2g01=YS4{Q4uQ!sk&>7!t\'g01?KQ10g01@^!uP-6O1S4|O2S4}g01AES4~g01B1S50g01B]S51Q1G!u{-FO1S52O1S53O1S54g01C@S55!sL1!#Rm&!%SP+S56O1S57O1O2O3Q!s}&oQ!s`&sO2O3S58!s?$3Q1bO1S59Q4>Q55Q!s/$!sG%:O4S5;g01D3S5<Q!#5P-O5O3!wH$O3O2!u{'Q1M!s1'f0Q!v`%2G!|n=!s+%nQ4m!yO&lQ!#4e$d!yy4]!sH&jQ4k!|k1HO2S5=!sW1!}]&Q45O2Q!#3O$[!zt8fz!zN'5>Q4hQ!|\%O4S5?!~xC!#77$S5@!tY,QO2S5A!t12Q48!~q+S5BQ!#7,+gQ4YQ!#6J-Q44O2S5C!t@:!sI%6!|u+VQ4`O4Q!#5m9!#L[-!#Oh,!#FJ0!sr+aQ!#5h$S5D!s,%EfsQ4r!#L{72S5FO3i2;1mpB012;Q4{!#:m$D\S5Gg01F0S5Hg01FUS5IQ59Q5:O2S5JO2S5K!tj$!y?+!y=3!w?5!vR0!x+10O2S5L!wO&M!vm-5CQ!u?'Nfsg01G=S5OQ1;Q3~Q4}O3!uO9Q!uO%<1b!uO$<!uO%!#@Q,oQ5JO2O2S5P!u=;5N!vX>!t/$!t&'z!sc,y!#^X+!#A_%!s5'oO2S5!yo$R!tJ+Sg01GbS5T!t_'S5UO6g01I=S5VQ50Q!wD$IeS5WQ59Q1;Q5:O3O3S5Xg01JPS5YQ5H!w_&3S5ZO6Q4wg01KfQ10Q!#@q;Q51Q1HQ1!%_N'!#4/-4Q57!#_O,!#47%[Q55Q1HQ5[!#3Z$\Q5;Q4|Q4zQ1=Q1IO1S5]!x=$IQ5\O2S5^O2Q1MQ5]g01M7S5_Q10Q3~O2Q5^O3dS5`Q4zQ2:g01N9S5aO2S5bQ1M!s9&YS5cQ5\O1Q5a!sU$d!t:'Yg01OYS5e!#L^$5fO1S5gQ4TQ5fQ4BQ!s?$!tm%O!}?$h!tX&gg01PES5i!s~&h!s~$jO>O6O4g01Q6S5k!#]/4!#OlPQ!#Og5Q4;Q4<!w6$:O1S5l!#OP0S5mQ!#KC+4IO6Q4ofrQ!#;h6!x%:4!s54!s%2E!sM=RO1S5n!xW'o!xd/p!xw3!s$3S5q!y/'q!y/%rg01RLS5sg01S8S5tQ!#;T+E!#:B%uO1S5v!#:e&OQ!t6$!#;$6OQ5oO1S5w!sD+3Q1QO1S5xQ5wQ55Q!s/$!tH%yO4S5zQ4|Q2G!v_%2:!#4~$SjS5{Q1;Q4OQ5QO3S5|!#@78!vc;25O1S5}!uh%~!uw06!#=D+61O2S62!t%4EQ!#A2,63O2S64n010!s#$20000S65!#AC6Q4zQ!|d,rO2S66!|d'Q!|_%4rO2Q66O3dS67Q!|O'Q5cQ5r!|J+68!sp$!|25z!|2'69!|2'Q5i!sa%69!sa$:g01TWS6;Q1<!#5t,Efsf0!#5s8i2=1ypB012=!wH%Q!wC,HO3Q!#7g$4rQ5WQ5xQ1;Q5yO3O3S6<!sB,4}O3S6=!vE-101Q65g01UjS6>Q5|Q4qQ61Q63Q4|!xv$yQ4zQ1BQ!wN%?!s4'!w7$@O9O4Q5|Q2:!#3}$f0O2S6A!vN'|f0O3S6BQ2:Q6BQ!#ho6!~fR5m!#Z`O4?!t2$!#ZPXQO:Q4DO!#X$$:!#3P$W!#Wm~!#WmR[p+01Zp+01Yp!#i{&!#Ww+Sp!#i{'!#Wm+N!#A&2M!#A&+S6CO2S6DO2S6E!#U7$6!#a{+MO6S6G!#F1EZQ4Y!#Ao$5=Q!#Sp0SO2S6H!#Bp=p!#Ow%6IO2S6J!#B^%_Q4\O4O4S6K!sr,KO2S6L!tO7SQ4a!#A,$6M!t'3OO2S6!t0$OQ4^O4S6P!sy,JO2S6Q!#B8&@!#Ds&O!#RiEh!t?&R!st,TO2S6S!u]8!#YI%[O!|b$T!#Rt5RO2S6U!sc'gQ4lQ5>O4S6V!#G6'!#AI0!t@&!#\&&6W!#RK@!sc'!y&&!#[b&S6XO2S6Y!#Fy'[Q4c!tf/!w^$Z!sz?!yV%[!sh+!#K[&O4S6\O4S6]fv!#4p$f1Q62Q!#7\4^fu!#5X%V!#m|0>1KpB112>f1!#3h'g01WAS6_O3!#Ef%!#Gj'1<f0Q4f!#E%&S6`!sH'PQ6`Q4z!u3$fO2Q5SQ5UO6Q5XQ5ZO6S6a!sf%Q5XQ4fQ1<eO3S6bQ!#@V$6GQ!u:$62!tv5!#D2A1EQ56O1S6cO!#>126d!#>1%6dO2O3S6eQ4~Q50!#>#/52O1S6fO1S6g!#=d+!st$2O3Q58Q5:O4S6h!#=F&!wm-6KQ!|=+6PQ!{N+4g!{N'S6i!{Q'!wp%j!$eK+!#<e,!#=2-kO2S6l!wv7!#<T/6eO2S6m!#<T162O2Q6mO3d!#<Q/6e!#<Q&!#<N8!uT$!#<N$n!#<N-!s^$6nO3dg01WaS6o!xw$<!#SrKk!zk$SO4Q6Z!#4g$!}u,!{P'6O!|#0O4S6p!|+,LO2S6q!w=1R!#412PO2S6r!#T&%S6s!w],5M!~F'!#3yF!#6c$S6t!tN,UO2S6u!sJ-!#3y3\!~D%v!#3y+!#76+g!#6h+!#3i;!&#D+S6w!#3iL!&#A,S6xO2S6!#bv&Q5=Q5@O4!zO-!sm8!#:T0N!#TX9!#7W+S6zO4fwQ6lfv!z\&W!#B-0?1t!~x$?!~E%f0O5!~@-jfvQ!{@7!~@4!~F+!#JI@!s%8EQ!#JA'6{!~q3!s$,S6|!s95}!#36&}!#36$~g01Y4S70!#If5!sf$!#Ic+6fO1S71!s@${O1S72Q55Q71Q72!sr$73O2S74!#3K%!~e8!u9-!s%+!#I:&S75!t{276O2S77!#3-6S78!#310~O2S79!#312lO2Q79!#313~!#31@!u:$O4O2S7:!#31/~O1Q7:O3dQ!#HQ1!}q0pQ!~'+!}]%6V!#5w'!yt$f0!ys9!#Hv%!#HF$6lQ5WQ71Q1;Q73O3O3Q77g01Y`S7;Q6kQ76!wB$3!#H%%!vK%<O5O4g01[2S7=!zS&78g01\AS7>p!#D+9!#u/6!#D6,p!$/316!$#~'Q6F!#Fw$Q6!so$!$<c7p!$F[5p!#t'0Q6IQ6[!$;&2p+0!~f%]p+01\f9fqfpftg01]^S7?Q!t8%[Q1KQ!&IG$Q1n!#AZ+!#3B,7@g01^ES7AQ11!~p$JQ2JQ1ng01^jS7!tX$[!sa-!vq%!#BM,!t2'!s{'!sH&!t1-CO<ftO4S7DQ!t=$_LS7!ug$\O1Q1nQ1o!#6J/7Fg01`1S7!v=$OQ1SO2S7H!sP%p!$7`&!s]$!sA%I!s4'Np!$1q$SO2O2!&Nt$!&Nz%7Jg01`bS7KQ1TQ27O2S7L!$&p$Q1TO2S7M!tX'7O!$'Y$!$NL$!sf'N!s/'O!t;'!s\$Pg01aJS7Qg01afS7R!t,%f1O3!#~%$i2@2Ha!z}$@S7SQ7PQ7Q!t9'8!tt-!sF$TQ!to%1|O2S7UQ!td+1|!td+1}!td,V!s/'W!t#&!tO%1|!tO,!tI'X!tI0!sk,!tI'Yf1Q4zg01bJg01c0!uZ'O2Q7MeS7ZO1S7[Q7Vf4Q!s3%\Q7NQ1Xg01cQS7]O1Q1CQ7]O1g01d=S7^!{n$g01d[S7_!s3'e9S7`g01e]S7a!s;'fHS7bQ4A!$&L$fgS7cg01gGS7dQ!sL&Q!sG'Q!sB%kS7eQ1Bg01hVS7f!z12gg01i9S7hQ!sA%4>O2S7i!~_$i`S7jO7Q!t&9Q!s}$Q7iQ!sc+23O2O4Q7jO7O7g01j@!s_,cO2S7kg01jbf0f2!#Tc$Q6_!#5s$2:g01kTf0f2O2Q6_!#B%$l@!t|$of1O3O4S7li2A4__ffpB212Ai2B8__varmap!s8$Bi2C5__wit!s5$C!$Nv&!|~'>!{v%4>!tx%2f0i2D7__arith!sY$Di2E7__sat11!s7$Ei2F6!s7$9!s6$Fi2G!s6%8!s6$G!s<'H!s]&0!s7$H!sc%S7mi2I!s@&2!s:$Ii2J4cstr!s4$Ji2K3HK!s[%KS7nQ7n!#X6&EO2g01l_S7oQ!$PW$!#SR,2J!#4a'1S7pO2S7q!s;$L!xF%rQ7qO3!s^,6X!#i&$7sQ6XO3Q7A!vy$B!sH%O1Q1Bf!{i%0!s9-!yN%mJ!s9%f1f0O3S7tO1!#9]$!$0G%7uQ7rQ7sg01mhS7v!t$'!s%-2C!t/0!s18!sJ$Q1B!uv%g01nNS7w!tT+o1S7xQ2C!tT$2O4!#;2%;i2L1n!s1$LS7yQ7qQ6XQ!tS81^!tSE!sJ$!tS+Q!tN'Q7xQ1^!tI3!tD'zp!$/O&N!s^%p!$:P%7p!z;'g01oUS7{!#93&!v4%!#99$!tW9!#98+f0O1!tA&0S7|!#9>37CO<OBS7}!xo'Q1oQ!t9N7|Q1LQ1o!#:/&!y>$~O<S80OB!vo'}O<Q7DQ7@Q!#:1+7FQ7HQ7JQ7LQ7OQ7SQ7TQ7UQ7WQ7XQ7YQ7[Q7VQ!#5W%BQ1XQ!#5U020:S8!z:$1O2S82Q!#5U%!#3y?g020XS83!s1%1;S84!s1&^S85!t6$5O2S86Q7gO3S87!#4L%!uN$88O3g022AS89Q87!#4\%Q7kQ7l!#3\$!#3P$!#3G$i2M4__x!{U%!$Zj$!}?,!&U@%!#6G$8:!t-$Q8:O3pB112Mf0p!$Ez$!#3_$!~o%!#34$!#3@-!#35-!#3#$!~w%!~p%O4!~Y7g022hS8;Q1BQ6CO2!tP%<Q2JQ!s;%!#nM,S8=O2Q8<O3e!sq&6FQ6EO3eOeO4OBOBi2N3sf!tK%N!u`$>!#Ff&|Q5a!vN$3HS8>!#dt~!#dtvP!#dt5V!#dt~!#dtR!#Gi6!#G_7!xm,M!#QF2L!$=c/8?O2Q!$=P0!$=M$!#T};!s+%i!#a~&Q4[!#W#%U!#Rs=!tX$!#R[,!#V9&!#SQ3!sb+!$+y$S8@Q6J!$+%$!#`Z+c!#`9-!#Vz86M!#V+,!#V\6Z!{T$!#VY'5AQ6i!#VK=S!#VK'!#VHLM!~M,!uq-!#W^$Q!$-i2!sg18?!sX-!$%D&O4O4fuQ64ft!#O0%U!#bS-g023gS8A!#A]$Q2:Q2:p-0f0Q7Qg024CS8Bn0112<!#cF&i2O1e!{S$Og024`S8CQ5af0O6Q8BQ8>Q8Bf0O2S8Di2P1!#3z$P!#9O%>!sq&1!#qP$f0!#4f%>i2Q2b!#@-$QOBO6Q!$ZJlL!$ZJ6!$EX,8E!$ZP&!$HQ~!$HQ~CQ!$H#'!$Z/08EO3S8!&^[$8F!}[$4QO3!x+%!#9e$!w^%!#gi$4!s+$5!s+$6!~]$!sn&!$cd~!$cdW!#US1!v1,!{G$Lp!#5-/!#UA,!$TE/VQ1Bf2f0O3!$Vs0!s`$J!$Vs/!s_&f3f1!sT$!$Vw8J!sL&4!$d$$!$V{-L!#6O2K!sR&5f!sP$O!$W#%SO!$W#6L!sS&6f4!sS%!$W'4NO!$W',!#u[6!sg$7f5!t<'!$W/%!|wnQ!|w9!tG$8f6O3S8GO2S8H!|~'X!|~~!|~T\p!#\a4!#\W7!#;l+O!#f448G!#;g$IO!$dQ88HO3S8J!}H%J!$dQ0LQ6w!t:1!#];1UQ6rp!#]CIQ6yQ6Np!%-y%!#8n%I!$cd$6v!#hC/8GO2O2!%9B&fyfxOOfwQ3~!#a27!#EN$1!$cE$!$c>$!$c6$!$c-$!$c$$f0!#34~!#34R!#@{1!#6:+!$o|+!#6X+!#aJ,!xG,G!{,&1!#A=,!#3:/!sf$I!#3:/!#3h'!sZ0!#3@8!#3f'!sR0!#3F,!$kS4!#3r&!sX0!#3L%R!#3L7!#3y'!sY1!#3R4M!#3R-M!#4;;!tH3!$ca'25<S8K!uZ%f7!sM'g025[S8L!s>%p!#4D-!$'%,8Mf3O5O5!sa$!s[$6?S8N!w,&Wp!},%!w,-N!#3h&!w,1S8!#qI'!{S$>f8O2S8Pg027NS8QQ6xO1S8Rf5Q4zQ1@g028VS8SQ1?Q8Og0294S8T!#Bj'1S8U!vK$!#fK'\!#fK6\!#fK/8VQ!#fF3Q!#fA$\!sW-!#fA-\!#fA77CO<fuO4Q8V!#Rv%]!#f%1]!s^$!#ey$PQ!#9=$!#ev&PO2Q!#ek1R!#ek5!#SeH!#Sb0Q!#b4%!#SXGQ88Q7hQ7g!#RmA!tx'!vf'f!#DF$!#R:GS8W!s/$!#R=/!w$$<Q8RO2O;Q1!$U9$CQ1?O1S8XO1S8Yg029TS8Z!y~'Q8R!xN+4Q4TQ8X!y~$?Q8P!z#$!sb$[!{_$!#o>&1TO2S8\!#R^%!|D2O!ze&9!}33TO3Q6aQ!$&\'!$D4y4=Q1^g02:YS8]f!#u@$zO1S8^O2!w1,!$m#b!#SOV1^Q8]f<Q!tX4p+01U!#Sc5[!#>u~!#>uR_p!#rY0p!#t]:!#>u+R!y23Q!y2&;!#5^-_!#?/$`!#Sp5S8a!#>q%O!#Q'5XO!$$P'8b!tS1!%'x+L!sP$!#Sm+SO2S8cp!#uoI!#Qg/R!#Qg-S8d!s{,RO2S8ep!#@#'!#?m&`O2S8f!$j^2_!#62$g!#@&0_!s|%hp!$l,3OOfzQ3~fy!#@3%Z!$$P+!$P5&!#W8D\Q4_!$/9%q!$<z1WO2S8i!#Sv88e!#Sn&6QQ6M!$,$$X!#U99V!#W;%j!sc'cO2S8k!sz4h!#VW+!$fn'6t!$+n&!$/XFl!t8&l!u<,XO2S8!$dw2Q8gO!$<A4VO2S8n!sQ'gQ6ZQ8@!$/S,8b!#Wl@8d!v3+LQ6R!t%/MO2S8o!s]:!$i/&!$3:+O4O4S8pfzQ4r!xN5O7Q5`Q5dQ5jQ!$4rSc!t4$SO4Q8o!x_%!v<,!tf'8k!u=0O!$b23!w#'!{Q,!#w@$!uP2!{//!~@%<!~@/q!{A%r!wQ-!$]@4!$6o$S8s!wU,O4S8t!xyC!{<%S8u!wK,YO2S8v!ts9!}9%`!#]u/S8wQ!{g+5M!{Q/!uU/!#4%,!&zk+O2S8x!ti:!sc0p+01S!#^166qQ6t!{q/!v{Cp+01RQ8q!$5H0!|L+S8yO4O4f{Q4rfz!yj&[!$-S3!$5C48aQ!zI<Q5rQ!$US'!sL$!$Q1-8h!$UN$8z!$CN78{!{B867Q68Q6:!$108!xh5!wl/4g!wl-8xQ!uj'f0!ui>=!u'4HO3Q6<Q!$Rg38{Q6>Q8z!$Rb56?Q!$RL%8!#|a$!$RB'!s|%r!v%$f0O3!t<$!sA-!|45>!|4/|!yc%}!sf,!#m6e!#A^AQ8]f?!#?w1S8~!#AT~!#AT@@!#AT8Y!#AT5_!#AT~!#ATRcp+01bp+01ap+01`p!#A^/!#Yd,!#AT+V!~23U!y+&?!y+-90O3O2S91!#AT692!#8VD6MQ6Q!#9l%d!#>71[O2S93!#3|=!tu$!zU$94!sj&eQ8jO!$D\0!se15=!#77$95!sp3W!sp%6!#57>90!#5&,!#pE-8u!#6#&O4O4S97!#8fA6Z!tU&8!uf,\O2S99!tM9!#8f$c!#8f/!s`,ZO2S9:!s`'gQ8oQ8s!tW%;!#8s;\!#8s-9!tv:!#8s4V!#E=/9=!t]&S9>Q4XQ8l!#qE$!sm>9!u:,!#=p&S9?!vW'@f~Q6^f}!#5|%^!#^03!$SZ,!#4e9=!#OA,2O2!#8J$9AQ6_O3Q!#zvh!#4fE>!#4f29B!#4f~!#4f:8~!#4R%X!#4R5^!#4R~!#4RR!#4M1_p!#g39X!#4R+U!#4R2TQ8|!#4@$CO!#{`V8@!}P'Q4X!#4=$!|f,!{36!tS$!{5,!}-+!#|>3!sb+!#Fs$S9DQ94!sy38}!~:,!|R+8l!#F~+!#K@:95Q!#6#+!#3?6b!#3?0!#ET+g!#4e+!#3/;[O!#|+TU!#|+7!#7D$!%+H6!~~/C!~~-!#A{&O4O4f}Q62f|!~x&]!~x/Q!#|#$5a!#|#-8BQ7Q!#{z0!#{u$Q8CQ6_!#{p'!#]g$PS9E!#{d&!#3g%9AQ5a!$`>+GQ5HQ!%%@%1Q59!uY$E!s%7!$S%,S9F!s,%GO1S9H!%0j%9HO2O3S9IO2S9JO2!ut$!$a@%!ve&a!#3>'K!$aP'9L!%$Z59!#o+$9L!#_E%9KO!%#m,5R!sG'!%#O$!s3$6Q!%#G&Q!%#B'9IO3O3S9MQ!%#='!s9$6S9N!tj%Q9MQ9K!$bD%9O!#He%92Q!#7[$4!#7[4!$bDB!%4e,1!$V|<9G!vm/P!$T_-!s9%Q!s95R!$Vs%9R!w/%S!$c'252O1S9T!$Vy+!sl$!$y|8!tB$2O3Q9IO4S9U!#Wy/!#>%-9;Q!#<719>!{B&9KO2S9V!#;g'!#;8+W!#rv'1!$W\63|O1S9XO1S9YO1S9Z!u[,[O2S9\!#;r6Q!$WP-9SO2S9]O2S9^Q!$WS/4O2Q9]O3dS9_!$WV/9S!$y4'9`Q!$WY7!u}$O4O2S9aO!$WY,!sa$9!sa%b!#UnS6RQ6!%2%$Q5A!#7#%9!#34296!#7I'8l!#6m$!$d-0!#B4&!#7K+XO!#UnG@!#FZ-cO!#Cr0!#E$&9D!#87+O4S9d!#CrB!#F_$S9e!#C8+!wT$f!t_9!#7Y$d!#7Y0!#8-+g!#Fd+S9g!#7\;]!#Ce/h!ti9!#7_4!'?S/S9i!#Ce'jQ5LQ8u!$8:B!#=$2VQ9c!#U`0!#9g%S9!$7i%p+01@Q9\f~!{-&_!#Uc59MQ9K!#Uc,92Q!|G$!{e7!%/KK!#3|4!#4Q1!#4K05uO1S9lO1S9m!}7%n!s,%!%/[-9!%/[D9!%/[&9!%/[$9rQ5sQ!%/Q/!tD%6O1S9sO1S9tO1S9u!#4@,!%/Y0!#4v/o!sA,5x!#3Z+9nO1S9v!tP%!%/c&9!%/c$9xO4S9y!#5-%!vw$!#W1-9=Q9KO3S9z!#4W6!$g{-!$sF-}!uw={O2S9!%0S4EQ!#54-}O2S9~!#ZJ1:0!#5EDrO2S:1O!$eo09\O2Q:1O3dS:2!#5B0!%/P+:3!#5B9y!#5B&:4!#5B/rO1Q:4!sa$5!#[n8!~|/9gQ!}?29jQ9V!|d+!{x0f0!{w>!#[q&9z!$f:%9\!%/v+9xO3O3S:6!sB,4}O3S:7!#\51:0Q6>Q9zQ9[Q9{Q9}!#\5%9x!#vH%!wo$:8!s4'}O2S:9O9O4Q9!#\K69i!y>$!#\K=^p+01Y!#3i/::!s[,!#NX~!#NX+C!#NX2:;!#\@~!#\@@D!#\@8]!#Nl5c!#Nl~!#NlRgp+01fp+01ep+01dp!#N{4!#w4$!#Nl+Z!#8j2Y!#<d%!%mK,S:<O3O2S:=!#N~XjQ4e!#9]%S!#\=1_O2S:>!#:Y=p!#Y@%:?O2S:@!sm&UQ95O4O4S:AQ!#t52!sk'6q!#;k$:B!sv3[!{J%C!#;r>:<!#?O0!#rZ'9eQ4d!~|$S:DO4!#s~C8o!tU&E!ul,`O2S:F!tM9!#?O$g!#?O/S:G!sc,^O2S:!$|e,5AQ9!%Mg$:I!#?_;`!#?_-:J!ty9!#?_4Z!~t1!%]:&S:LQ9VQ98O4Q!$~p+!sm7:=!#?J+!#DH'!#6M&CQ!%1@&9|Q!#9L4Mp!&=/$!s-$b!#Ph-i2R2K!$;f$R!#\h8!u4$X!u4/!#;t$:N!#\`$!$qn+E!s%~!s%b!#Mz-!s$~!s$$S:O!#<3$1BQ:O!%RG%9KO2S:PO3S:QdS:RQ:QQ4{!sI$P!v^$!w?$4C!%Rv0!wB$!'Mg,S:S!yU%Tf0O2S:U!wI$i2S1zpB012Sf1Q:Of0O6!sw3!z/$:OO2S:V!#a`%A!tL$T!tL/f0!sJ&W!sJ$!sz%S:Xf0Q:Sg02;7S:Y!s1%<SS:ZQ:S!$9`+h!$9`6h!$9`/:[!$9`;h!sW-!$9`-!'P&%!$9`5!{:$O4Q:[!$9c%i!$9c1iO!$9c+\!$9c1\!$9c4^!$9cCKQ1TQ5lO2S:\!$vc+5lO!$vc'x!sH,]!$vn':^!s/'_!$vn/5l!$vn3:`!$vn/!sk,!$vn%:a!$;98:^f7!$v^$:bQ7Np-0!w%$BQ1VQ7]g02=cS:cg02>OS:d!$gG$?8S:!$gh%?a!sR$!#Z2':fg02@BS:g!s>$K!s%'!$po$:hO1S:iO2S:jO3S:kQ!sy$Q!sT%:hO2S:l!s4&1LO2S:m!#C8$ng02@kS:o!#;>$7]!#?o&!$iv%AWS:pQ1B!$=E&f1Q!$j-$!{Z$qO4!$=V&g02B5S:r!$=[8!$=r?!$j1$E!u`+sQ89!$j1&TO2S:t!$>5%S:uQ2LQ4AO1Q!t8;`!$y]82BYS:v!sB7f4O6S:w!trB4!s+$6Q:sO3Q7hg02C=S:x!v|$tQ13Q26!#?3$y!tz+zO7!t|D!$A&@g02C`S:{Q86!s|+|!sz+!ua9!$A~F!$mm,!sS@7Q:{Q!u[,;O3S:}!$|-'O8S:~O8O8!$Bl:!|O$Mi2T4__x!#Jd$Ti2U4__p!$\0$U!{{-!$wf$Q1TO3S;0Q1Wf!$L2%f1!z&$;!'G4&!~6%f!s0$W!#34&^f3!#5&,;!sM&;2!}e$!#3F0!}s-M!s+$T!s+$U!&a2&!#58$2S;3!#Dk2g!#Dk%Q!#rL,3O2S;4!sZ$fGfJf^O6!$EI$i2V!$|E%3!s7$V!$EZF!$EW,Vi2W!sg&4!s7$!$Et$!$q,&!v1$5!#9K-:S!#8w$;6!#9C$!vv&W!#9@+1f0O2S;7!sF&!w8$2f1O3S;8!#5e%;9Q7t!sX,2f!vm$:!sX$S;;!#7$%;!$G1$Bf3f2O3S;<!s>%g02DG!t4%f1n20!#A$&12!s-%!#6P$!$z3&;=!tq&;9!wG$;!s+$LS;>f0!#<U%]!xB/?Q:O!t{%@!#=`%!s9$O3S;A!#vb~!#vb0G!#O02;B!#O0~!#O0@H!t[4C!#O3%a!#O35g!#O3~!#O3Rkp+01jp+01i!|K$p!#O=/!$+k,!#O3+^!}F3]!}F&!&;k,S;D!}I%E!#O3W95Q6!&-o%8m!#O31cO2S;F!#J,=!tr$!}O%G!sj&nQ:B!#dz1!se2d!#K9$;H!sp3_O2S;IO2S;J!#L29!v'$;D!#O00!#y25!#QT$S;KQ6SQ9eO!$D>F5A!s[&L!uw,dO2S;M!t[9!#Cd$k!#O>/!s`,bO2S;N!s`'g!#Ml,S!#kB&S;OO!#x`>dO!#x`T^!|$/PO2S;Q!#Nl&9VQ:E!#z5/!sm7;E!#OF+6HQ98!#OF-GQ9|p!&[U$Mp+01f!#xl/!#HQ'k!#HQ6k!#HQ/;R!#HQ;k!sW-!#HQ-k!#HQ?EO4Q;R!#HQ%l!#HQ1l!#HQ,_!#HQ1_!#HQ4a!$[6Yp-0!#Fq1Q:c!#El&e!s+$fQ:lO3S;S!s=4!#Fb'!%8;$;TO3Q:mO3S;UO3Q!#F'8Q!#E~$82f2Q!#Eo-!#BZX!#Cv$!#Ep$4!wo+VQ7gO3!#Eu+!#<_$W!#B{&;X!#CwB!#F?ZQ!#EwH;V!#Ew&Q!#E_+;Y!#E_-!#G&85O6S;ZO8!#CUD!#CM$!#CE$i2X4__p!#Ca$X!x`1M!td$:!#=8%[!#?U&!$]L$1Wf4!#Cd%2f3!$f~%S;\O2f6!#C2F!s+$X!$&O$;3Q!#B_&:fGfJO7!#B_$!#BNQ!#B7'!s-$R!s+$P!s2-!s8+012R!#AX%:N!$'4$!#V:::U!sF$!#U^8:V!sc%!#UK4:W!s]-S;]f0Q:SQ!#Ct,;6!sa%!#Ci1;7!%4|&DgS;^Q;8O1!#C^&_Q;^Q7tO!#\>&;:!sR$S;`!#CZ&`Q;^Q;<!sY'g02E@!#CSC!%AX&;a!t[&;_!wb$=!s+$0S;bQ;@!t#$AO1!$-T+;Q!$-T0o!$,{%1oO2O3S;cO2S;dO!$,{&4tQ1=Q8XQ4tQ!$e?'gf0!$e>01<g02EaS;eQ1>Q1;g02FLS;f!s1%G5S;gQ1>g02GSS;hf0O1O4O3S;iO2S;jQ2Mi2Y2bsn101!u[%21112Y00!t'+HSS;!&{T$>fHO2S;lO1S;mO2S;n!$/X';o!$/X2;PQ;dO2O2Q;og02I\S;pp!#:>-!&pD%!#FS$P!sY&!v&%!y5&!#:o$!'t|,S;q!yG&!v;8!'QN%!#Ig$r!vF-!u_$!uY;Q!uT+IO2O1S;sO2S;t!zI'Q4{Q8YQ!$iI-;lQ8[O3S;uO2Q8Y!t^2f0!t>;S;vQ;tO3i2Z1o!t+$Z!vT&;m!xc,5LQ!tL+!&3~$tQ;nO2Q!xQ'Q!xL$Q!xG$Q;hQ;u!xC%g02J?S;wQ;lO1O6!yK-!#=p&qO2S;x!v7,f?O6!w?$q!w?$f0!#O-%!+S<2Q;QO2!x='5T!xJ+!#uP&;Q!$4N+;cO3S;yO3S;zg02KVS;{!sG$9!sA$!~,%4tg02LmS;|!tq&fQ;z!#=p'8XQ;i!uv$YS;}O5S;~!wq3G!%AU%<0!%A8%4tQ;~Q<0Q4teO3!$m2~<Q4=Q;C!#Lo~!#Lo@I!#Lo2<1!#Lo%b!#Lo5h!#Lo~!#LoRlp!#Lt4!#u31!#Lt$!#Lo+_!#Lo2^!#Lo%!&`w,S<2O3O2S<3!#Lo5S<4!#Ik<!s+$98Q6H!#L'%v!#Lo$;!#JG1SQ;!%~{%8iQ:E!#K<$!$5G0!#JT&!#L<+`O2O2S<5!#H}9!uM$<2!#L91!$SO4X!#JJ$<6Q6uQ!#JP$O4S<!$QqC!&Fr%<!$Qq,eO2S<!$Qq?l!#L<0!#Ob+g!#O?+S<:!#Ky;!+-4+O2S<;!ti9!~'&!&Qn'<<Q9VQ;K!$I=BQ<3!#Kb,!#O>$S<=!#Ke+HQ9~p!&}e$Mp!#UT$!$3rB!$0-4!s8-9t!#pc3<>!s95?!$3/%<?O2O3S<@g02NDS<Ag02O0S<BQ5a!$2a5!sq$!sW$C!sD'!$3B&9uO2O3Q;cO5S<D!$@W/!xg/<:Q!w&2<<Q;n!vi+!v:'S<Ep!&rs-!$2v09YO1S<F!uH+2S<G!vd8O7S<H!$1{/<@O2S<IO!$1{1~O2Q<IO3dS<J!$1{/<@!$1{'<K!$1{8!ue$O4O2S<LO!$1{,!sa$<L!sa$Mg02O\S<NQ10!tk'!tx%!#:/%xQ;yO3!#9H';}!#<Q%4xQ1Yg02Q6S<OQ1AO2S<PQ4BQ!s4$Q5<g02Q_S<Q!wi$<Q<Cf0!|s=!s+$9eQ6S!#Sg%:!#3D$<!$AA3<5!#3D%m!wb$O4Q!$?<+!w~%!$AA3a!|Q%R!{p9!$AD-!&fx,S<S!#3V1!tY';H!}w,O4S<T!#3EB!#5h$S<U!#3E+fO2S<V!t_9!#3E$m!#3E1!t1+g!#67+S<W!#3E;f!#3E/!$xp:!sc0p+0!,,B%!#~U%!#X=,<6!#6Q8!vg9p+01_Q<S!#9B$Y!#3q,!#6v$S<!%OH&5p+01I!$7^&!&Q[$S<[!|r%2M!sF%h!%b1'!&YU&<HO2S<\f0g02ROS<]Q<\O1O;!#@=%<4Q!}^'!}7:!$NgK!s;5EQ53!#4\$^!#4o4_!s95`!#5&&`!#4Q$a!$NX/!$@s-!sd$!$NP,!tk$9s!sm%b!sN-^!#5E&c!#Lq&T!#Lq&T!s?%dO4S<e!#5EM!y&>_!%qv%S<!${w'!#5p5p!#5m7EQ!#5e0g!wT8!$@_1<aO2S<h!#5b1<GO2Q<hO3dS<i!#5b0a!#5b+j!#5b9e!#5b'k!#5b/aO1Q<k!sa$l!$N{;!~B/<WQ!|]25MQ;t!|0+!{A'!{?%!ug%H!ug&h!$I_5!$W?$;I!#Io+<dO3S<mO3S<nQ<fg02SaS<!ti$<!+5c2Q;IO2!%v^&<fQ5Y!sq$9!sk$Q5T!x--6O5!&]H&2T?S<pQ;m!#SN/8^!y[&8^!y[%qO2S<rO!$ZK58]!tM'sO2!sV%2S<s!#N'-!y[+!sR,m!sR-tO2Q5Vg02USS<u!tY$!uv+qO3S<vO3S<wg02V?S<x!sG$9!sA$!#Lg$1<Q<wQ<t!$Z<$!#Km~<Q4=Q<1!#Km~!#Km@J!#Km3y!#Km%c!#Km5i!#Km~!#KmRmp!#Kr4!$B#6c!#Km+`Q<Y!#q46!}@G!#:w@T!#:r,S<z!}kT!$`kQE!sM-!s+/!'BN-<!&8j3S<!&8`4<!&8`&<!&8`$<~Q4~Q<u!#G06!&8^-!sA2{!sA&<qO4S=0!#8k0!vv@<z!vp&<sO2!vS:!#G75!#G:$XO1S=1O1S=2!uJ+2S=3!w&8!#8X2~O2S=4O2S=5!#8[0gO2Q=4O3dS=6!#8[0!&90'S=7!#8[8!ur$O!s|$8!#8[/~O1Q=8!sa$9!$`XS;OQ6u!#Ag%3Q4WO4S=:Q!#Cl+!zZ'<R!z@%=;Q8v!vk$O4S=<Q:!$}W0!#D]&!#FF+bO2O2S==!{M:!#FF,!&oU,S=>!#FF/S=?!#GX+;L!#D{&S=@O4S=AO4S=B!#FOB!#Hs$S=C!#FO+gO2S=D!th9!#FO$n!#FO0!#IP+g!#IB+S=E!#FO;g!#FO-=F!ti9!~V5a!~V2=GQ5LQ;HO!$e>6!#FM=`Q=>O3O2S=HO2S=!',G&!#J%&S=J!{s,JQ!{D%I!{D&i!#>58<uQ;sQ<vO3Q<sf0!#=5&!$q-/<dO2S=K!#<r61TO2S=L!#g`'=M!$p:5=K!uq$=M!#=%%=LO!$p:0!sG&!$p:$!s3$!$p:,<mO3S=N!$p/+<dO3O6S=O!#<q%=NQ=L!$p/%=P!#<t~!#<t$y!#<t~!#<t@K!#<t2=Q!#<t%d!#<t5j!#<t~!#<tRnp!#<y4hp!#<y5!#<t+aQ=H!#a96=!#SL&!#3+-=EQ!}G2=G!|Z0!#D1+!#hE&J!#hE$!vr$S=SO2S=TO2!}N+!|\%S=U!|_B!#=%B!#<o-!&nF'S=V!#<Q3=W!#<Q%=WO2O3S=X!$v>224O1S=Y!#<>+!sl$!$v>55l!#<T$dO4S=Z!%O4;!#8j-=!%3{&=LO2S=[!#8d'\Q:HQ=A!$0?$=UO4S=]!v/%!#<]2EQ!#<M0^!vN8!#<M1=XO2S=_!#N#1=3O2Q=_O3dS=`!#<J/=X!#<J+a!#<J9Z!#<J'b!#<J-!sa$=b!sa$c!#<JS:BQ8n!#<J%9!#<J%dQ!#9g+!#7g&=!%:K%=e!#84&O4Q!$^B1!#:U&!#<G+c!#9J$!$tL9!#<G-K!#<G-g!#<G1h!#=Y+<8!#:s&S=!&_a'!uY<S!#>w&S=j!#<A+hO2S=k!tb9!#<A$o!#<A1!#?Q'g!#?@-l!#<A;h!#<A/m!ti9!#<A4b!#<A0!~HBK!~H0n!s]$;L!#`F4!#<m@aQ=g!$vT$S=o!#<j'!#^G&O4S=p!#31$KQ!{a%J!{a&j!#<j5=NQ=L!$vZ,=RQ!|e'!|F:!#3nE!s+2!s%'6fO1S=q!#3u2rO1S=s!#454t!#45&t!#45$u!#45/!&gB-!sd$!#I`8!t=$!se$vQ!%1/+5O1!#[k&!#`q'3S=wO4S=x!#4U5!#4'$!s2&?!wuC^Q=!%Rl/S=y!wm6!#4u+z!#4u8!#4x$!v%$!#M1'S=|O2S=}!#5$GuO2S=~!#5$2^O2Q=~O3dS>0!#5$0u!#5$'>1!#5$9x!#5$&>2!#5$/uO1Q>2!sa$3!#5$G!#4a-=eQ=[!#4P%S>!#4S,!#3M-5M!#GB+!v[&!{M,}!{MC!#CM$=T!#YP+=wO3S>5O3S>6Q=yQ!#\C$>!,?k2Q=T!#@x-O2Q=yQ5Y!sq$9!sk$Q5T!x^16!|[0!xK&!wy:Q5!%$=FE!|^7!s;/!s2/cO1S>!'6E%S>8!|`->9!|s3!s$3S>:!}'&>:!{y$>;Q5sg02WU!#><+3zO1S><!|r,!s~$!}5,!#>W-!tN$!%#w51EQ!tr'O1S>=!}D$xQ>=!tD%>O4S>?!}?&!va'!'0a%2XGS>@!$kM%=IQ=LO3O1S>A!#>F5!vL+75O1S>BO1S>C!ue/DO2S>E!#?$6!}%,>FO2S>G!$mM1>H!}:G>;O2S>!#ty2=}O2Q>I!|=$!#ty0>;!}:,!#ty9!v6$!}:%!#ty/!sa$>L!sa$M!&fp>!|p;!#4{;n!{f/!#4x'!}C:!&KR$!}B=!%$L&>A!#oP%=}!%$L+>>O3O3S>N!sB,4}O3S>O!%$L1>HQ6>Q>AQ=|Q>DQ>F!%$L%>>!$Hk%!xH%P!s4'!x1$QO9O4Q>!&@u$!%$L&!ya,o!ya&!%$Q0!sF+!#<z7c!#AC%!',7->RO3O2S>SO2S>T!s{/!$Xg~!$Xg+N!#N\2>U!#P9~!#P9@O!t[4V!#P9%h!#P95n!#P9~!#P9Q22p+021p+02!{9$op!$329h!#P9+e!y63d!y6&!&wq,S>W!y6%X!#Pc6>Y!#IxD<6Q8v!}<%:>!$Xj1jO2S>!'-9>!tu$O2O2S>!%pR%=[Q<U!#<j$\Q!$Us+!sh18i!#Hd$>]!ss3f!ss%^!#3F9!v-$>W!#J>/!t},aO2S>!'Q4@^!#Go5N!$<X%>`!#Gr$>a!#4Q693Q;LO4S>b!#K=E8!&PE%>!'`/,kO2S>d!tf92J!y:$!#K=0!s`+iO2S>!%o['gQ99Q<8!sI,!#?K1!t:&!$YMSe!#KD=>a!#@<$CO4Q:!$^k>Q>X!vQ-:!#Bf%O4S>fO4S>gp!&[P$!%%x%>EQ!#;Q4hp!&KJ$Mp+01m!#8A,3i2[2K!$PE$[!%%x'!#6Q@b!|A&!&Vl-!$6`$!#>$&i!%_t~!%_t5M!%6e4!#6L~!#6L7>U!#65%g!#655m!#65~!#65R!#601np!$h29g!#65+dQ>SO!$gLV;K!}n'Q:H!#5`$>!%ya>!t;$!#4^$j!#5S+!}O%!#452!se'!#Yc%S>kQ>[!}D:!#5;$R!#5;0!}+A!#5-7M!#Uw->l!#5'7!}X,!#5$8>]Q!#8O+!#4b61!#4b0!#YN+g!#60&!#4U=j!#4UUd!#4U>l!s>$<U!#]34!sr+>!'D&&!#Zi+O!#mu%MQ>Ep!&Z~$Mp+01l!#4'-Q!%_{'[!#4$&i!%_{4!$X+,1<f0Q5Q!#m]'>m!#m]5!$Q$%>m!#m]%5QO!#m]0!$QI+!sT'!#m],;yO3S>n!#m]+!$Q6+1<Q>nQ5Q!$'M/>YQ!#7%&>!+/j$!#6e2!#PQ2!%Ne$O1S>o!#O2&!$Zj$>p!#Y7/!'XT'5v!#f96!$XC%;cO4S>q!#Xb5!#>k4>]Q!#>E45!$lX&S>r!|t%!#<}+!#9X$s!uU%!va&!%]]44Q1EQ3!#~\4>tO2S>u!v38!#NE2pO2S>v!#NE1>GO2Q>v!'6-2>pO!'6-?!v+$!#N?$w!#N?/pO1Q>wO3d!#{vTHQ9:!#4v%F!#fR$>xQ>!%ia3>^!vi&yQ=[Q=C!#=>$zQ!$ud1!#@R&!#5K+g!#5K${Q5MO4!#Ck3!#4HEO!#4H/|!#4H7!#@r$S>}!#BMF!#F?$S>!$Y<%!}s$O2S?0!tc9!#4i$3!#4i0!#5>+gQ9f!#FD&?1!#4l;l!#4l,S?!#4oKf!#|#1?3!#4r0|!sA$=j!#9<5!#8w6!#@y'e!#@y%O!#@y0S?4!vt-!#FC%?!%Jg$?6!#5O$OQ!{`%N!{`&n!#^35>nQ5Q!#fZ,>YQ!|{'!|E:!#\}3!#\S14!s%Q!%^%$O1S?!'lE3!}~-?8!s959!#4i%?9O2O3S?:Q!'C97?!#\M,!'C1$?7O1S?;Q!'C1$?;!se%<O2S?=!#4s%!uz'77!#3A9S?>!#3D/?:O2S??!#3D2uO2Q??!#3D2?:!#3D@!tU$O4O2S?@!#3D-!s^$?@!'BLA!~J8>{Q>rO4S?AQ;NQ!}5,!yB+!#Z2$!yA=!'Bc&>u!'Bc+?<O!'Bc$Q7;Q>t!'B^%?<Q!'BS$Q!'BN$>YQ?>!$p~$fNQ1B!#HZ}>V!#Wl~!#Wl@P!#5N$?!':--?!%1X&i!#H`5o!#H`~!#H`R3!#Wt5!$?46i!#H`+fQ?4!#H`3!zK?!z:%!#6H?Q8]f0!vg&D!#975S?E!#S-+!#97-?1Q!#7R1!#7#1?D!#7w$F!#7&'!#6+$!#6%&!~H%!{f77!w{$Sg02XeS?GfNfFO!%?t$!'<}/>UO2Q1nQ>U!'<}%Q!$|D%]Q1^Q>U!#P/+cO1S?HO2Q2!&Zy%!sq4V!sq&V!sq8V!sq%!si+!|_~?!$mE~!$mEAQ!#aM2?I!|\&j!|\520!|\~!|\T4!|a5!$2t7j!|\,g!#>72f!#>7%P!#>72J!}'D!s+5;LQ93!#>k$>_!#Rc$?!$aV1SQ>{!sH%=[!|2$!$md4!#Bg&!#Db+h!z\$>r!$k8/!~97?!&0C,!#Be'!#D0C!#Fo%S?!'nm,mO2S?L!t49!#D0$4!#D01!#GI'gQ:H!#G8%!#D,;!,Z{+!#QsLg!#Qs=?B!vA%k!#GzC?JO!#GN2!#4O+P!#4O%O!#4O%!,[&3!#3G/?!+V%%?I!#3G6!|m%R!|m4M!#3^27>p+027p+026p+025!{B:!#Zi2!{L4!{;+i!{;&S!{;/S?!#iq'!{v,!,YD&?NO2S?OO2S?P!'vI$?Q!u8&S!#8w%!&b7,S?SQ4>!si,TO2S?Tp!$<j6!w;&RO2Q=Lp!%mt:p!%]Q$]!#X%+S?!,lu&?O!&vD$!'[|I2:p+029p+028fQp!&e=/Qf1!%?''27!%?'527!%?'/?!&s8;27!sW-!%?',27O!%?'>QO4S?WQ?!&s>%28!%?-028!tE%X!%?1%k!'Yy$?Y!%?4+k!%?44m!'Z16?ZQ7m!%714Q!tL3?XQ?YQ?Z!'H\K!%?_,;U!%>u1S?[!%>x1:qf!&tD'O4S?\!%?$_;VQ89Q!%]Q'!%ZT+!%\UHtO3S?]Q89!s:,;VO3!%Ys&!%=;G!uz&;!'RO%Q1^!%YW$2Q;1O3!%<J4f0!#9h123!}S&]!#9h0p+024fSO!%X$$!%<XYQ!'UL4jQ2JQ:hO1S?!}}$_!'UG,?`Q?!%W]'Q2CQ?T!'L_$?aQ?T!'UGI7uQ?`Q?aQ!'Tr^7yQ?_Q?T!'T2_!'SY$j!ul%4!'SY&jO2Q?^Q1T!'R<Q:hQ1TQ8\O<OBS?b!'S,-80OB!t~&?bO<!|ce!&}]1!'R2IQ83Q1BQ?]Q88!%Gh$?]!&}cA!{1%Q1!'QJ3TO2S?c!'QE$?c!'QE/24!'QErj!'Q'+?!#y7&?dQ8=O2Q?d!'Q'+?QQ?PO3eOei2\2_H!u4$\i2]2SZ!s2$]!%B'$!%B%'1012!#ug%i2^1a!tO$^Q>`g02Z<S?efN!#8O+2!#8O62!#8O0f!#8O;2!sW-!#8O-2!#8O?LO4Q?f!yA&3!#8L13O!%PT+f!%PT1f!#8F4h!'+d[!z0@!%MZP!%j8F!%k/'?g!sVB6Q:{!%nd&s!'g=,S?h!#8;'?h!#7PBS?i!sh$t!%iC'f!x;$jQ1qf1!t$%!%sv-MS?kf0fXfP!%Kp%!%LV[O6!'Xl$!s6$!'Xe$[!'M:9[!s+$QOB!sV,!s-,!sh,!%MND!t-:R!t-,!t\-!'Np;!sT3i2_3ZLb!s3$_i2`3RD!sP%`i2a3BR!s3%a!'EFmP!'EF78MO2S?l!'E:&!+?v~!+?v~!+?v=8!//>$?mO!'E:8?lO3S?!$Pq$?n!'E:0KQ6W!t:1Jp!'+Y/T!'Dd%!'{RHYQ6If~!,^<'!ta$2IQ6T!#jS/8!/-`$!'{z,OOfvQ3~!+:f8!'QUT!'EA~!'EAP!#K51!w,,!'QY+!x_,!'1E,!xN,!'C+,!s-$1!'QW%!'EE/!sj$M!'A>/!'Bu,!s-$2!'Qa%!'EI:!'B[,!s-$3!'Qk&O!'EM,!'LP5!sT%8!s-&4!'Qu%!'EQ'VO!'EQ6!';D,!uS%!'R#%!'EU7QO!'EU,Q!sq3P!si&:!uf'!'R1%!'R3/!'ET';!u\'f6O3S?oQ!'EV-!'6v+?oO3S?p!'EQ+;O1!sk,8f7!s^+f<!ux'f7O3S?q!sx0R!sC&<Q?qO3f4O5!sw'8O1Q!'FE'\p!|x$!x,/S!s`&=!vH'f8!x,'S?r!#>U'1]Q1>f=O2S?sQ8Q!vC&!'E~+2O1S?tf6Q4zQ1@Q!'FN$?rQ!'F<2a!%j/6a!#@Y0u!%j/;a!sW-!%j/-a!#@Y;fzO4Q?u!%j+%b!#@V0!&h5$!#@V%U!#@V1U!#@V4W!#@V6!'D#=?t!'D#&8Y!%W++\Q?t!%]R0!%YG'?sQ!'Cb'!w{+]!tl&!w{-!'X+&>!zR'f9!w{,vQ1!#5]$>f:O2S?w!wv,U!#]/$1S?xf7!wq1vQ8TQ1TO1!wv1b!wv7b!wv1y!wv<b!sW-!wv/b!wv={O4Q?y!wv&c!wv2c!wv-V!wv2V!wv5X!'K4~!'K4A!#UR+!'K4:7P!'K#N!y{=x!y{7]Q?x!y{;w!y{,!#T4+!+&O$!s%$8;!yj$O2S?zO1S?{O1S?|O1S?}O1S?~Q1^Q2JQ!sC$@!'xt$!/ML'@1O2S@2!#TY'!#b=$1^Q@!'yE-@!&0~-@4!s3/5Q!sd$!#T~J~Q@5!#S5Q?}!sZ-!s]+K!s]+Q8:!sS%S@6g02[SS@7Q?|Q@4!s[<@6Q@7Q?{Q@3!sJCzQ@0!{r&@0O2O<!s$%Q@2Q@2!s?'2O2O<!};,c!};7c!};0@8!};<c!sW-!};/c!};=|O4Q@8!};&d!};2!-}B$7E!y>&<O2S@9!sJ-Q@9!}]-X!}]2X!}]5Z!#P,x!#_RF!s+%7!+&%$@:!%x/'!#_]'!#OI$!{<%;O3S@<!#W^Q!#j~%:!wr/=!s3,!#W{$!t-%>!#Ws+!#Vu'fEO2O1!#W}Ti2b5cstr!#3h$b!#3>-!#X4+!+&-'!#9N&!'5I,!#@/$f:!#9N$S@?O2O1!}R$!#XB&!#AV$@?!u;$!s4%f:O2!uC$O3S@@eQ@@!{',d!{'7d!{'1A!{'<d!sW-!{'/d!{'=}O4Q@A!{'&e!{'2e!{'1=O2S@B!{'0B!{'-Y!{'2Y!{'5[!#X2~!#X23?g!#Vd+g!#VdB!t1$pQ?j!#VH-!yz/FO2O1f8!#VRY!ys0!v2'!x|$;O2O2S@CeQ@C!'\Z~!'\Z/Q8]fB!#tz2@DQ9BO2f=!$$@~!$$@,:;Q8~p+01\!$1_5b!#Uq~!#UqR!%n46!#uK8!#Uq'Y!#M12!#?@$Bf!%',&>f=!#3;$EO3O2S@FO!#V/%!wF$2f=OMO6S@!#Ur&V!#|e5_O!'\;'@H!tX1!#W_1_Q:?p+!+SO9p!'\f/KQ::!#wb+YO2S@Ip!#W1'!tT&@FO2S@J!'[l2f!y^%K!#V_/@E!tp%!t+$!'ut<O!t[$BQ3!y%$A!#Vz%a!$A8+!'[~K8s!&dc&Q6!$V{%!$pZ:@!%@r'!&d4'!&f$+!s+%;OQ:@!s^4L!$%a+!&<Y'98!&c%-!$'+8:B!$ST,!st+K!st,!%$Q+g!&gN&!$%S'@H!$&=@::!uD'!&iW%!+g%5!sp&J!$&U'!'#]&O4O4S@!w;$BQ4r!wK8!'Z{L!&jv4:BQ!&jP@!{}%!,t9%f?f!$sy$@N!yT%O!vA,8nQ!&jX$S@P!w+3:G!%$$/!xD,!&i&1:L!&?U&!&hOA!}|2YQ@NO!'%0/!xa+S@Q!$,O&C!v_&!&hK6!%%0'!'Wp1@GQ!wDB!'Wv/!sR'!&}i-@L!'FU$@R!'Wy7@S!xC;!'W|@!w+/:IQ:JQ!u`-!$FA$!u_==!tp4!'Wf:@SQ6>Q@R!'Wf?@RQ!&zA4@O!'WfM!,ok%fAf@!#]/'!'Wd~!'Wd5F!#<h3TQ@DO2fA!#<h~!#<h,;BQ:;p+01`!#<h5f!#<h~!#<hR!$hj2p+!&Qv4!u?$!#<h+]!}j3\!x`&F!#<p&fA!#3a$U!#<h$V!#<h'AO2!wL$!&R$HD!&O&&Q8i!&+7%!$9b>!tj$!#3>+!&&}'!&$T2<6Q;G!#4;>@U!#5i$W!#5i,!&M{&:E!&M]-!#9z8;H!$>v,!$=b51jO!$=b0!$Y1'g!&R>+Q!$=b:cO!$=bN;!+FT,!%Ve%!'lb5!sX/@V!vb-!&}^&!#4=&FQ6!xr$E!#4>%e!#ny-pB!'V$G!,nw%f@f?!#3#/S@X!$u6$7~!#OC&oQ5RO3S@YdS@ZQ@Y!&Ew%5R!sD$!t4$!&u32!t7-!+3~&CfB!t7%S@!'#@$@\f0O2S@]!&t>,f1Q1o!&u:6!xu$1oO2S@^!&u:-@\!tS/f0!sJ&_!sz/0Q1NQ@[Q:]O2S@`g02\7Q@[O1S@a!t8/@`!sd&b!t0%;=Q!&az$!#uW/f!+5?&EfD!#mU&O!$]2S!s%~4Q2!$^&9!s$mS@cO2S@d!+hA%S@!#U`&!s9$O3S@f!${g~!${g&<yQ@TO2!#Xh%!#9H~!#9H$=QQ;!#W&$!%[o~!%[o~!%[o?!#9H1`!{O&!+=>&FfEO3S@gO3S@h!~$%i!#9K'EO2!wO$!#9K5!%j07!%is@@hO2S@j!#7F-9fQ=@!#8=0!%]D4!sy9!uU'!#tO'!$L{+:!%ggF@i!#7e3!#73+JQ6!-8c$!#73%!%gI-!#4T'j!#4T%1BQ1Nf0Q@c!#4}$!#4Q,!&hd&@g!#Ak0kg02]QS@l!wQ%@g!$wW'BQ1NQ@k!ss,!&OJ&!#6|-fFO3S@mO2!tP/Q8:!tQ>fFO2S@!%Am,S@oQ!tN%!su$!tM/1^Q@!+;-,!tZ5N!#lf&!t$$G!uR/!t//p!s`&!&wg&0!ti1@pg02^jQ!sN$!$:l+0!#b#520!#b#0q!$:l;0!sW-!$:l-0!#b#;!x^$O4Q@q!$:l%1!#b&0!%$k$Q7G!uk0I!uk;r!uk&!sg$@r!s1,!s<,!v^2K!sq9!sX$!#bO2G!~C$!$Md$@s!#c8+e!#c84g!$Md6@t!$M6V!&eX$!&ea';TQ!'+P$!&eC@!$MO'2!$MO+!$M[-!#d3M!'+h]6O2S@uQ89Q!#lJ+!s}_@u!'%-03!'dM$3S@v!$O43!$?P[@:!'&bG@:!$?M+!yD$!'&\+!&f&J!xY'p!}Z&2!$Oo$!#np$wO3Q1qf3!-O,/oQ1^Q;!{Z0xO2Q1qQ@x!zr6!#hc-!$PX91m!#5/%W!s-&SfR!#LU$!-][$@!-bh%fRO2S@{fFfGfMO5!#iDWV!#iD-!#5M,@p!#58$!#45'1!#4561!#450|!#45;1!sW-!#45-1!#45?KO4Q@|!#45%2!#451!$H^$@sQ!}zI!&k4&!#n:1!'6n2!'6~32O4O4S@}!&p0f!&p6-yO2S@~!#w$$!#w,'8!}Hg!|A&~!$Hk&A0!&o7B3O6O8SA1!|1H!'3N'!y>%=!y>%?jf!$Xs%SA2!{J4U!&n<$@{f:fFO4!zhX!zb&!s+$>!s+/!#q~%!s4%P!sF4!$Gt$!'rR&@X!%9U$!#OK:@]!&nD0!#Nh/@^!&nD-!#NU-@_!s]/0Q@`Q!#N6,@b!s^%;aQ;bQ@eQ;^Q@fO1Q9NQ!'pw'!#J`|=QQ;BO2!#uN$!$t-~!$t-/L!#^Y2A3Q;C!#=3$!#Jw4k!#Jw~!#JwR!$kQ6!#]P1!#J|$!#Jw+b!#7j2a!#7b%KQ@mO3SA4O3O2SA5O2Q@n!wS$MO6SA6!#IQ5!%k?1!%D}'!%xi5!%xT@A4O!%Fm0HQ!%x-$SA!&M4,=lQ!%vLO!#K$+SA!-%+&SA9!%5]&!%q1AA5!#K-,!&74%A:!#K1+KQ6!#K9%!#K1$!%b}'Q9SQ!'wB1!u<AA9Q9V!ta+!t2'SA;!t5%9\!t58O7Q9_Q9`Q!'u4U:E!%Y{&!u{$W!%I1/!v''=f!sH&!%I?'!%KL1=jQ>j!wJ:!#Ld,!$Jg&HfGO3O3SA!'\U1!yC+<U!%Hc-SA=!%K[9k!%NW,!#b&5!#JQ$!t-,!&$]+g!za,SA>!#b,;!/`|+O2SA?!vd7!z07!/`y/SA@!z0+AQ5LQ<8!#xb=!vS4!{$%A<!#rV0!&%2&AB!zE,L!y6&K!y6&k!#rV5!'tc2A6Q!ysBQ9rQ!'q>'!sR'!#pd-A8!'\K$AC!']_7AD!zr;:2Q:3Q!'nd:!xb/A>Q!wC2AAQ9V!vh+!u|0!#rr$!u{=!#rr&ACQ:6Q!'n@3ADQ6>QAC!'n@5:8Q!'n&%AC!#rg5A@!'n&Ge!y3/!'n#~!'n#0>VQ=QO2!&7~%!#<@~!#<@$?CQA3p!%:g~!%:g~!%:gC!}X2!%HB,!#<1$fJ!#58$!$0-$A!$0-+JO2!wL$!#rD;!%Na->y!%->,!%C%7!#3E=AE!#6\0!#r~'>k!%;XJ!t+9!uy'!#5:-G!#`I'V!%KyFAF!#4z+!#9L'!}y'OQ!'it$!%<I6!#pV$!'in>d!|n4SAH!#mP$!'fBO!/eP,SAI!u\%Jf0O2SAK!#p%0!'f=8!v1$:OO2SAL!#p%-AJQ:Xf0QAIQ:Y!s+$ZQAI!#Ql+4!#Ql64!#Ql/AM!#Ql;4!sW-!#Ql-4!#Ql?NO4QAM!#Ql%5!#Ql1!#]a$!#]N$h!$A]1h!#]K4j!$A]B:\Q:_Q:`Q!'dH<Q!'dA2!#]`3!'D1':!'gY$:n!#]b3SAN!#S:I2!'c:%3O2O4SAOO4SAP!#SDB!#QZ-!#RQU!'cL$!#Sf$@~Q@;O3SAQ!#R_'R!'D6Y;ZQ:zO7SAS!sg,~!#\:Li2c4__x!{B%c!#SC0!s%%n!'_C%SAT!#\^-3!$J3&AUQ1Wf5Q;\O2SAV!'_t%3O2SAW!'_w/!$Uj-AX!#\m$AX!'_w>!#\s1!s+$c!#T['!$fc&24O2SA!$@P%fXO2SA!'}}2!%-v,2l!#{D%A[!sb$fLfMfRfjO!,]t$!#UH$!'`&S!s+$!'_w4A\!#3,-AI!~}&]!#zv1^!#9d$!v=-^!']r&A_!#Wk%!s9$O3SA`!#ww~!#ww&?SQ>VO2!%{h%!#T=~!#T=-T!#T=3aQ?Cp+01m!%IE53!#?:~!#?:R!%A86!%A-7!%@M4!#?:'!%A0,!#?B$fN!#?:$b!zo%c!#?:'NO2!wc$!$2XG=CQ:!'7i%;M!&'n1oO2SA!+R%9?U!#=G&;NQ>c!#Mg1!sX199!#L_%e!#>4-p!&%3%AfO2SAg!#?D9!#@J$b!#@J0!&MP'?KQ:FQ>!,S2?!tU,!#Qn$SAh!uY+20O2SAi!tJ9!#;6$7!#PC0!v;+nO2SA!#RD'gQ>_Q>]O!$3T=20O!%J8Tj!{V/!vL$l!#B9,>~!'0B7!#B9/c!#B9+:>!%NV%!#B9&S!']'%R!#B9$22!#{\/!%8J^!'U40!#=F4!'yh'lQ;U!#t$5SAmQ!'ZH33Q!#<{$n!#<{B!'YPD!#=ED!#<b^!'Y:F6O6!#<w$SAo!'Y<M!#<t&B!'Y:4BQ;[!#=$%!~p$!#r`&3!#<N$!#=$$Q1Wf6!sL$^f3f4!$zh'f8!#<M4SAq!#<V@!s+$!'YO%AYQAZQ!#;~&:!#<$$O9!#;~,!%3|U!s-$!'YTHAH!#hq$!#IL:AK!#j60!#Hu/AL!#j6-AJQ;]!#Hb$!#=:,A]!#iz-A_Q;^QA`O!'WN,AlQ!'W,A23f!'W,-!'SeITO2SArO1SAsO2SA!'RB'SAu!%~z2Ak!%~Y&AuQ!'V6$!#3I'Q!'V6,Ak!sT&!'V65!0#A,SA!#9{$!uD:4Q!'V+VUO2O1SAwO2SAx!wX'!'V+5Ar!'V+$Ay!'V+-;vQ!s\+!'U\&As!w:,5L!sF,!'U\&At!'U\=Ay!'U\$Q;wQAr!'UW/23!#6D&vO2SA!'So'O4fF!'UW$AvQ!'UW@Al!'UW/!wf'!'UW&Al!&'4$A{Q;{QAl!&'404tQ!'U?&22QA{!#Np';}O5SA|!vx3S!%EH%A}!'U3+A|QA}!'U3~!'U3,AaQ?CO2!%}_%!#DG~!#DG-U!#DG3~Q?I!#=:$!#DG44!#DG~!#DGR8p!#DL4!%^T7!#DG+k!#DG2!%^\%fTQ2QO3SB!,$@$B1!#D>'OO2!wZ$MO6SB2!#AX<!s+$=jQ:>!#>m$<!&l$$QA!,?B3Ag!#D%%FQ>~!#D%$!#m<0!#BA&!#Cp+lO2O2SB!+q{9!uI%B!,#c1!&mF4!%hR%SB4!#BN+O4SB5!#D%A!#Fa%SB6!#D%+1O2SB7!t^9!#D%$8!#D%0!#G1+g!#Fs+SB8!#Cw;1!#mF-B9!ti9!sc%A!-wH'B:Q9VQ?K!&m7/!tr7B!tk,!#G'&SB;!#Cc+T!'U%%S!#Cc%3!#l2'<@Q!'Ry1!v_/B8Q!tz2B:QAt!ta+!t2'SB<!t5%!'HA$!t54O7SB=Q<JQ<KQ<MQ!'Q%22!-cp&Az!'Q%3!#7v$4xQ!'Pq0Q!'PlN>kQ:F!{/&V!{/%!x\,!vn'B!%o:%;M!uU$!&By4!yG'!{/,m!x<%>!w[9!#u6-UQ2UO3SB?!{<2!|9'Ae!y],O4SB@!{'C!}N%SBA!{',!tZ$B!tZ9!{'%9!{'2!,<p,!}u+SBC!{'<2!{'0!#OH9!sc1!~N$!#eN-!#Ky,B!~79!vb:!#5G$B?!#5%$!+&>,!~\&SBF!v\%!'PG$UQ!'PY$T!'PY&24!'PY3B=O2SBGf0Q<]QBG!'PT,B2Q!{9BQ<aQ!'M|1!|HA!v?>k!'M|&BH!uK'!|s6!t]&g!|p:Q<iQ<jQ!'L9=!yl/BCQ!x/25MQAx!wZ+!vk'!vi&g!vi'!vg$!#y55!&D_$Af!'3>$BIQBH!&na%BI!#A>3fO!'K~'BHQ5YQAf!'K~1k!'K~1Q<pQAsQ!'KXAAw!'K++BJ!#D#-!w7+!sR,!'L+,BKO2!'7<%A!'7<$SBLQ<xQAs!'K@3BLQBK!'K@~!'K@,A~Q?IO2fP!#Az~!#Az3V!#Az2BMQ?Mp+01o!#Az55!#Az~!#AzR!%ug$p!#B#/!%yU7!#Az+lQBE!#AU'PO2!w5$!'K;+!|BA!#5K@!&Bb/BN!|mTQ<~Q!'Hz1!t]ABN!tW&BJO2!t::!'6L$!~%6Q=6Q=7Q!'F|U>]Q>!,]#%=D!&J+$BOQ!#:%+!vC'B!#:S&PQ<9!tm$!&G:/!u9%A!#<S2n!}Y%Q!w3:!#<S,VQ2XO3SB!&W~0SBS!#=`+Ah!#;0-TO4SBU!#<YB!#>x$SBV!#<Y+3O2SBW!t`9!#<Y$:!#<Y0!#?U+g!#?G+SBX!#<Y;3!#<Y/Y!ti9!z45m!z43ZQ5LQAe!$6{7!#<W=lQB!&rt$B[O2SB\!#:5&!#@3%SB]!yj,V!yj&U!yj&5!#8m8<uQAw!'Fq$BJf0O5Q=OQ!'Dg~!'Dg%BMQ?MO2fQ!#6C~!#6C3W!#6C3^Q?Sp+020!#6C56!#6C~!#6CR!&,1,p!#6H&4p!#6H5!#6C+mQB[O2Q2[!w-$MO6SB!$'k&!|n/BXQ!{12BZ!zD0!&Tv4V!#Wm$!&0l$B`O2SBaO2!{8+!zF%SBb!zIBQ=XQ!'Bo=!#4]-BPQ=[!#4L%SBcQ>ZQBT!#mg$BbO4SBd!t8&^!{[:Q=`Q=aQ!'@yU>cQ;N!#6G%k!#6G%eQ!#3o+!}o'B!,5{%Bf!~<'!&9Q/!u=%V!#6G2o!~u%!sk'!~\5@y!#671g!#7D+B6!#4f+!#plC!#8\%SB!#pl,4O2SB!#pl?;!#611!#96'g!#8},!#6-:4!#p_Un!'@[OW!zH0!$nh$Ah!&l0BQ@zO2SBk!#6?'!#9t&O4SBl!zt%W!yb&V!yb&6!#6?5!'@F2B_Q!zGBQ=uQ!'=s7!{:%!s2&S!u5B1^QB!'xg/SBm!uB6!|+,n!tc&}!|+;>0Q>1Q!';}I!{e/BfQ=[!{T&SBo!{W,!zf/5M!zf3!w+-}!w+C!#L4$BaQ>5O3SBpQBm!#L4&!0Tm2QBa!#8--O2QBmQ5YQBa!';o-!vZ06!x+0!vGAQ>;Q!'8`'!sR'!'3P%!&z,&B\!&yY&Bq!&{/7Br!wK<JQ>KQ!'66@!w%;!y><j!#U>6!wT;!$Gs$!wS=!$Gs&BqQ>NQ!'5g3BrQ6>QBq!'5g5>PQ!'5Q%BqQ!'5Q7Bk!'5QUo!#E<%YQ2b!%/g'!'5C~!'5C7Z!#?>1QBM!23d$!#@j~!#@j1[!#@j3sQB^!#7+$!#@j4:!#@j~!#@jR>p+02=p+02<p+02;p!#k?94!#@j'21!$8120!xw&ZQ2eO3SB!0[S$BuO2Q2h!wS$!$0<GB!#jt$S!#=Q%!$0<-26O2SB!+aW>!tg$!|s,=[QBA!|q$!$,]+!sb1;!#L4&w!sm32!#>UBBt!#>U/Q?L!~gB!#<&4Z!#<&/x!#3-6=DQAh!#?DG;M!uA&y!vO,7O2SBz!t`9!#?D$>O!$12725O2SB!$L\'gQ=kQB6!#?Q?7!#?QT21!#?Q=B!0?X$BV!&XW7!sP0uO2SB!/pj&Q<V!#;T%O!#NH%ZQ!'4I$Y!#6T%9!#6T,3i2d2K!$LS$d!'4IIn!{P&XQ2^!#5I1SB}!$KA%!->:'T!xd&=LO2SB~O3SC0dSC1QC0!$&b%B~Q!$&b'>@!%>B=!vQ&!tK$[!s-&WfVO!&%j%SC!#Rv$C3f0O2O1SC4!%>Q1T!$'W,!t8/!v[$!%zf%C5!$MS-C3!tj2f0!sO+6!%>[0C2Q:Y!s+$ZQC!%{6+2?!$Mv6?!$Mv/C7!$Mv;?!sW-!$Mv-?O!$Mv>YO4QC7!$6X%@!$Mv1@O!$Mv'23!$Mv023!$Mv325!$Mvk!uU$!$7P4j!%+[,!%+RE!$Mk<:q!}X$!$M^~BQ86Q89Q!$MP'!src:{Q!%+4K!&D1H!,/8/!%'ZQ?j!}m%f1Q1^f!%q/&Q1qf!&4K+Ap!%'g$!,-HF!%'>&fcO2SC8!~'3!&,C&hQ36O3SC9!}}%:fWfXf^!%'5/!$M%jC;!~`2C!~X,<!~/$g02_MSC=!#3-0!u/12!u/&\Q2i!%I3&TO2SC>O1SC?!#3H$!$N7+[!sD&@!$8o%!|Q$!sE%C>!s:$SC!#Ee,C@O1SCB!#3e%1!+is$_hQC>O1f0O4QCA!$8r$!%/=324!tg&^Q2p!#5l&CQ1Tf1O3SCDQ;^!#7>%!s<$O3SCE!$|R~!$|R/!#DU$`!#DU2CF!s@&\!s@4GO2f[!#FC~!#FC3a!tR4H!s@&]!s@2p+02:!#FW5@!#FW~!#FWRDp+02Cp+02!y4$Ap!#Fk9:!#FW+7!yi3!&A|&`Q2sO3SCI!yl%JO!#p,&[O2!wn$MO6SCK!#C&<!s+$BhQ>!,,:$QB7!#F^1<O2SC!#Du>!tn$!}}%M!#Fa'!sO+!#G^%SCNO4O4QB!,Vh9>!,,V%CO!t%38!t%%P!#C99!v5$CIO!#Fu/!#_m4!#FuC`!#Fu-CQ!#Fu6?LQBw!#CH$SCR!#_>B!-4w%CS!vi,=O2SCT!tc9!#>D$D!#Fx9;O2SC!/b+,AjQBy!tW%V!#F{;=!#F{,SCW!tv9!#F~47!$$p&CX!tX&SCY!sN0CQO!#KN/<!-PP%CZ!#aB/!t17C!&t[,!'<>-!#dz%SC[O4SC\!#GN+`!'Gl%!0|8%2?!#Yl'!%&54!w[/CVQ!ui2CYQ9VQ!tr'!t2'SC]!t5%!uy&!'u90>CO1SC!+UW'SC_O2SC`!t_8O7Q!,y~1>E!,y~&!%&vYC[!vC$S!vu&WO4Q!yV,!vY'CP!}++C!0+N$!#M:+!sl%!}e49O!#PVA!#3c$aQ2vO3SCa!|l2!-Vs9!|l>a!|l-!|i7!{6+O4SCb!|iC!,:m%C!'^M+2>O2SC!'^M?E!|i1!#5%+gQAdQ!#4M$SCe!|\<>!|\0f!ti9!|\58!|\+!-Wy&SChQ5!'#o,=D!s=&i!#4hD!#8S07QCa!%+@0!#4Q%SCj!|P,aQ!zo%`!zo&@!#d{5!%+@2CKQ!{~'!{T:!'xlH!s%8!+&m99l!|u,k!%bl,ClO1!s$ASCm!'Br%CmO2O3SCn!,yp/!+_c-!st$!+&n8!tD$!'x_+!'C0$!s/$!s{%oO4SCp!#3x%!v='!%/'-CX!$y`$CqQ!,xT7!#3O-rO2SCs!#g'1Ct!#3`:!'Cz-CnO2SCuO!'Cz0C`O2QCu!'Cz2Cn!'Cz@!uG$O4O2SC!'Q:&gQ5i!s^%Cv!'Cz;!}\/CeQ!{w2ChQ9VQ!{8'!zL0!#gs$!zK=!#gs&Cq!$DW%C`!'w'+CoO3O3!s?,4}O3!#h<1CtQ6>QCqQC_Q9{QCr!#h<%CoQ!,x@'CrO2O9O4QC!#hD0!x5&g!%19F2:!$:v&!,x5~!,x55d!#G43wQCFO2f_!#Hc~!#Hc3e!tU4xQCH!#6$$!#HO4D!#HO~!#HOR!tt$Gp+02Fp+02Ep!#HY/@!}2$!u?$!#HO+!#6z3!&`m&dQ2|O3SC!%WH$C!2,['!wT$2f_!#h/HCNQA!#HO&{!#HO1@O2SC{!#8e=!tn$!#8R+=[QCO!#Dm08O2SC|!tL7SQ?!,M1%C}!sz3<!#>dBC!$#k0Q!#fT+!sZ8!#>W6dO2SC~O1SD0!#>]=B7QC!0KB%!#>ZAA!-h^%D1!ut,AO2SD!u?:!#>Z$H!#HE9?O2SD!-9W,!$N1-=!-kK$SD!$${@AO!#hPT;!#>r&D5!ux'9VQC!v$$!,PY?Cz!vR,Ai!#D=%!#6x&dQ2!,xy+!#9q2p!&UW$Mp+02C!#hY0e2K!/5R$e!%6-<29!#5c-SD6!%6%T2<!#Z-$D!#PZ$D8f0O2SD9!%5|F!vF$:OO2SD:!#gO-D8!%5|$D7Q:Y!s+$ZQD7!#g++I!#g+6I!#g+/D;!#g+;I!sW-!#g+-!1?U%!#g+9cO4QD;!#g+%J!#g+1JO!#g++=!#g+1=!#g+4?!%5|x!%5I,!%4pf!$vQD!%3n-!sH9!,nPg!'2k,!sS??]!#f07!$wTU!vs0TQAUQAVQ!%4p4!{]$<O2Q1qQD<!%4keIO2SD=Q3T!#:T2!/=J&rQ3Q!#bh%D>!sX$fafbfgp+01@!%4dwD?!}m/D7!}e&@!%4d52>!v1&A!%4_&D!%eL&!s9$O3SDC!+&A~!+&A0h!#[Z$D!'[^,SDEQCwO2fc!#BQ~!#BQ3i!tX&F!tX/GQCxp+02B!#BT5H!#BT~!#BTRLp+02Kp+0!#5|%p!#B^/!#dC,!#BT+?QC:O2QC8!w1$!#B$HOQBW!#;H$!#=]'9O2SDH!#B51DO2SDI!#<<=p!#>?&J!#B8-}!#V<1!se1B7!#>S%K!sp3@O2SDLO2SDM!#>99!#B1$9!#B10C!-Pb@!#B16h!#YbAB{QCc!#B'GBB!uD&N!vU,EO2SDO!t]9!xG%L!#B'9CO2SD!#fE'g!#@Y,S!#]|&SDQ!#B'?E!#B'U?!#B''R!#B',D1!ti/:O2SDS!sr?C:!v_-iQCS!#B8-h!%5f%!1LE%2G!#Aw-!#?T+L!#?T6L!#?T0T!#?T;L!sW-!#?T-L!#?T?fO4QDT!#?T%M!#?T1M!#?T,@!#?T1@!#?T4B!&i1Y!%3u2!%7J,!%7:D!%yUE;VQ:t!%y?$!,jD'!#>l'!%5|l!#9x$?cQ:OO3Q!%5:N!#<y$!#<W&:!#<Y$!%5:ge!s+$P!s2-!s8+012e!#<_%D6!%5:@D9!%5:=D:!%5:-D8!%5:$D7Q!#=h,D@!%5:-DBQ;^QDC!%5:-DJQ!+z},!%2t7H!%5:VeO2O1SDUO2SDV!%57'DW!%571!~g%!+{K%!sD%!%3<1C~!%3<$DX!%3<1!s}+!%3<&D0!u<,5L!sF,!%3<&!tp%D0O2SDY!%3G=DX!%3G+C~!%3G0GQD!/N^,fYO!+`J3DJO2!+}l+!uV-!%3%&DJ!$qV$DZQ;{QDJ!+}n+Q!%3%1GQDZ!%3%0D[QDY!%2j+!s5$!%2j~!%2j,DGQCx!2h%$!#B8~!#B81j!#]c2D\!s@&f!s@4]p+02C!#BL5!1b{~!1b{R!#:#$!#BQ1!#^11!#BQ$!#BL+@!#JL2!&}u&iQ39O3SD^!#JO$_!#]z'dO2!wq$MO6SD`!#?1<!s+$CSQB!%xs%D!-W&%!#?/+!#<b&D!$#%+D1O4O4SDa!#uJ2!#?u&!#B;+A!#=w$b!#>F9!uL$D^!#B81!$FYTi!#B8BvQDQO4SD!%2A$D!-ogB!#F#%SD!-og+2FO2SD!-og>!#=L$!u>,!#FB+gQBz!#Ew%SD!-og;2!1gP+O2SD!-ogJ2@!$FU0SDiQ9!,WA,!#cE%SDj!#F4CD_O2SDk!#Ef1SDl!#B0+iQCs!#B8$!{/%H!#s}D4!#s\6!s8'!,T25Dm!s95n!#sM%DnO2O3SDoQ<AQ!,b+:!sg$!sM$pQ<cQ<dO5SD!+D|0!xp/DgQ!w32DiQDVQ!vO'!uu'SDr!ux%!wC&!,A`3>BO1SDsO1SD!,d\+2SDu!vO8O7SDv!#sE/DoO2SD!+Ce&!#sE'sO2QDw!#sE2Do!#sE@D!+D_'DxO!#sE,!s^$DxO3d!%7h4H!#:@&LQ<m!%7h0DU!v=$!%7h<Dp!%7hCCcQB!+#8%CU!#3n%!&0h3Db!#3n+!-y%$DyQC!$ju0D!%\f22B!|B%!$Q39!$%q-jQ3=O3SD{!#3{1T!|#?!#3{7j!#3{$SD|!#3~<!~U%SD!~Z&~!#3~B!+cw%E0!#3~+GO2SE1!tf9!#3~$N!#3~/SE2!#7e,gQC|!#7W&E3!#4%;G!#4%-E!,s,7!#4%6A!#4%0!#3~0!uB'5!#7zD!#:|0@QD{O3O2SE6!#7i4E7!}D%!%8o$j!#yh&sQ4}!1=1$i!%8z'I!%8z3DvO2SE8!%8z$E8!%8z,D`Q!~='!}f:Q5!,bP]!s2&y!#5$'E!+{]3SE:!s95;!#5N%E!$$x$E<!,bZ;!sd$!$%u+!,bM-E!+{q,59Q@!,,]&!%r1%E=O4SE>!#5vM!y$>@!s|%2SE?!x$'!#6I3SE@O4SEA!#6L8EQ!#6</EB!#6<9!#69/E<O2SEC!#691DuO2QEC!#692E<!#69@!v&$O4O2SED!#69-!s^$ED!+Sr>!~@/E3Q!|X25!0{;&!#3J'fO2O1SEEO2SEFQ!|9'!{J'!{H%!ux%i!ux&I!$2C5!$p@$DL!,,?+E!'6~$EGQE?!$pK%E!1W:2QDL!'C3&2QE?Q5Y!si$9!sc$!#L%%!x=&!$pC+D`Q!x#'!w`:!|6CE!|#7!s82!s/'!/?1%EH!{z/I!|55J!s95K!|H'K!{K%L!+\v81OQ!sd$!|H,!,,;-!t:$!|H,1OQEHO1SEM!|P&EM!t'%NO4SEO!$x55!#GJ7!#G5;^QD_Q1a!us$5!u=%P!|[%Q!#GE/!#FE$Q2MQE@!#Bu&!#?{5EQDsO1SER!v6+2SES!|]HLO2SET!|]2EBO2QET!|]4L!|]BO!|]+U!|]0LO1QEU!+]QD!#>?7Dz!+\E$CTQD!+[B1!}/5!w5:!#:a$@!#=I-SEVQ!}@4SEW!}C+S!}CJk!}C-!%x#$EXQEQ!}C'!3B=2QDkO2Q!x]%QEQ!}C$k!yy$N!$zc$D_!sD%!%Gt/DU!%GtB!#3a$Y!#n^$EZO2SE[!%Gz@DU!%Gz+E\!%Gz'DU!%Gz$E]Q<xQDU!%Gz3E]QE\!%Gz~!%Gz,D\QD]!3<R$!#W2~!#W21k!#Vp2E!+A1&g!s@4_p+02D!#W25J!#W2~!#W2RNp!#W74!$6B6D!#W2+AQE6O2Q3@!wE$MO6SE`!}dH!#5I:E6!{?$SEa!#H^1!#G[%EbQ2MQ!}8D!%H65Eb!~r?E!$Sf&E[O2!~O0SE!#U}$Ed!t@%!#@04!#6Q0e!~q:Q!,ij1ES!,ij&!%HrYDQQB!,0R%CL!#MW$!#J8+!v}'Dz!#MW'E!+f=$EfQD!-+$0!#J~&!uQ%p!#rb$O2SE!&'<:!-dk22A!#Me%!2rW&gff!$rw'Eh!x@&i!#K]/j!y-3!#M{Fk!#ZxA!#LL'O4SEk!#MuB!#Q4$SE!0$5+2HO2SEm!t`9!#Mu$O!#Mu1n!#Ql,gQDH!#Q^%Q!#Mr:H!#Mr/o!ti9!#:74B!#:72pQ5LQDK!#QcCEhO!#Q73Eq!#E$+kQ!zp%j!zp&J!#:c8<uQEE!%Ia$E[!$PP,E`Q!|#'!{`:!#M@D=rO1SEr!#C<4s!#C<&!1f&$Et!#C<04!#By,r!#By%=vQ=wO4SEu!~[<!s8&2!#c]5!#4;2!/7;0Ev!y~4QE4Q!~~%!uz%!+SL$!~\6SEw!#B20tO2SEx!#B22eO2QEx!#B23t!#B2Au!#B2'y!#B2/tO1QEy!#B2>!|45!{8/5M!{8-!zk2Ep!vM0!}c5g!$eA-E!$@A$!zo'EqO4SE{!zC,!vW%!zCB50QE[!%=_$E|QEv!#Au&!2M?2!#7k$!x%-QEvQ5YQE[!%=_-!xL06O5!+mf%E`QEw!#v|$fjQ1!+mf~E^QE_O2!#O^$!#@G~!#@G/l!#@,3}QDEp+02E!#@01SE~p+02K!#@3~!#@3ROp!#@84Ip!#@85!#@3+BQEhO!#or&fO2SF0!w;$MSF1!#<U2!#;d-!#:B-?E!#9S-!|B?!#3S;z!#:P6!|m0!{wI!+mG%!za&f!za5!w|'!uTM!u&8E^!#<G7!ur??E!#36??F!~_0!ucO!$0l'N!$0l6N!$0l/F2!$0l;N!sW-!$0l-NO!$0l>hO4SF3QF2!$0o%O!$0o1O!tE%4!$0r%!$0O$SF5!$0u+B!$0u4D!'6n6F6!'6nM!+\c,!+\Ng!'5G4!%0[E!$1R'!'3]$EPO2!+\HX!%-z&@>!&9}&!%//&!sz%!%-_<!#E^+!'E|&tQ3W!%+I&!~T$oO2fdO!+\Q`!$2w$3@QE!$06+F0!#8p~=QE}QDEO2!#<:%!#8p~!#8p-m!#8p2F7QD!#6Y$!#Qz5L!#8m~!#8mRPp!#8r4!$E^+!#8r,!#8m+!%3#3!#r{&lQ3A!#L3%F8!ya+gO2!wW$!+umEC}QB!#N>%CT!#N`%!'[83Eg!#N`'D!&,{$!$a<1E!0Ht22!,#R$F!-bO3;!0HR,D!-TL?E}!#9y5!$DWD!,;8%F:!#MH+IO2SF;!t49!w@%P!#MH/!#QZ5!sY/D!&+4,DS!#Qj%!#Mc;IO!$DWTC!#M`0!tL1!vx$QDNO4!#;cAF8!#;c7!#:o$l!#:o%!2^`%2K!#:o5?Gfkf_O!,&}5E!}2$nQE^!+v\6E^!}S%!,'h?E}!si&!3ic$O2SF<!sl1}!sl2SF=!#4u}F7QDG!3l-$!#4u~!#4u1n!#KA$F>!#4x-?QD\!~d$!#4x5!2jA~!2jAR2Qp!#4}4!$S]1!#4}$!#4x+!2jA22!'yY&mQ3!'c-%SF@!#4x'hO2SFA!w]$!#4{ED1QC|!{W&!%X'%F!-[{1SQF9!#4{+!%7p$D!}O1F:!#4{2E!}s/!|s2A!#3?-!$p'?QF7!#3?5!#5$D!#7E$SFB!#5$+JO!$m[?Q!#4}1!'l1?DG!#3,,U!#8/&!#4}:J!#4}UD!#4}>!&|#$De!#8^CF@O!#8^6!#4}$m!#4}%l!#4}%!2l_,!,+K5F?!#4&$F?!,+K<o!#?G3C!#4>1Q?Gflf!3;S%F<QF=!#5>6F7!t:&7!t:7F7!s{3!$az~Q8]fr!uN4D!v-$fm!#5O~!#5O3s!tU2QFC!w~$!#5I5R!#5I~!#5IRVp+02Up+02Tp+02Sp!#CW9L!#5I+IQD>O2Q3T!w'$!#4uFeQCT!{O&P!$ab1N!},3S!#4[2I!|5,=[QF!/Mf$D!%849CU!}I4p!~D%!#3h43U!#3Y+!#bv@FD!}a-3QEl!#5?GCL!tZ-!vq$!#5<@V!#5<0!s]+M!vA@!{S$!#5F'{QF:!#5F?O!#5FUI!#5F=F>!vy1!#:N%!$Gd/!t$7D>!u+-dQE0!#5T,22!#5T$21!#5T%Q!#5T@!3+$%FC!#5T<p!}U3!#4T1!,:v$Yp+02Xp+02Wp!|&:Rp!#>f9!|4&!#>F'!+kS&!3Yc&q!,0Q/3SFEfp!|b,!1=;2!se-3Z!#?,&!'9[+pO2SFGO2!uT&u!uT3!s=%q!#Bk%H!s@0!t=%@1O2SFIp!#Ne6!xH&H!,;N&!%Rp2!%1=-!|q+!-W}+FF!%UD$!s=$!&4u6!&|f1\p+02[p+02Zfop!&_L-23f6f!#[|&!vG1F!+C>$FJO2!$_]%1^QFG!uN&K!#X+'!w%,Mf0O2Q3_!u{+!13e2!x+'fv!s-&r!wy1!{i$!&j;&!,4k32LQ!+_;$!+NO$pO2O1SFL!$7E&FLO2SFM!sR+2JQ:iO1SFNO2SFO!#Yv&QFMQFI!+^|LFMQF!-\H$BQFMO2QFOQFI!,4Hd!#fc$!0N^$!v:%O2QFNQ@1!,4HRiQ@!x0'!v%$<OB!+^W,2Y!#b:6Y!#b:0P!#b:;Y!sW-!#b:-Y!#b:>23O4QFP!#b7%Z!#b71Z!sa$!+VU'rO2SFQ!sJ-QF!32-$!#bV$N!$lJ1N!#bS4P!+VU^!'gD4!#bU,!#aa@3Q!'f^+6!#aj+@;O3O3Q;V!$lE$!+^LI!#am4!{_%f0Q@wO2f1O2Q!+^<+!#ab'!{u+{O2!$QX$WO!+WIe!+^>'!|_1!+^I$!~x$1O!+]},!}Y-FKO2QFGO2QFJO3eQFFfeO6O!+~v$\i2f3SZ!#uT$f!,7U<!tS$^!sY'g3SZ!,#X$g!sYCQEi!&tF,EYQ?effQ!#i]2F4QF5Q!#heI?iQ?kf0fpfgO!,2ocQD|Q?efj!taitfhO!,4Ro!,4--!s+$!$qZA!,3F9!sJ%Q!sr2d!sr-d!s+4!sx%dQ!#~^$B}!$qK$!%}+:C4!$rT0!%|7/C5!$rT-!%{w-C6!s]/0QC2Q!%q5,C<!tC&!%px&C?!s7%!s4&@!%of,!s:'>!s:$SF!'&q&CB!t0&1!%p3$`I!%p3+FR!%2J$QCDQCE!%1{~!%1{0_!#@K2BsO2!&-j%!#N|~!#N|$CFQCGp+029!#Nh5?!#Nh~!#NhR!#Bc6!%nU2!u?$!#5F+6!#@p2!,28&_!s-&[fZ!#Ec$!/>#$FT!#E8'ZO2SFU!wO$!&6FHV!%jv&QA!+K6%C!1k#A26!#O@/!%bD$!%_M2D4QCM!#Kc9!#D7$!/Cl1!%i[@!$:A7_!$/\-F!0x|/!tn'?0QC[!#O\>CO!$^a,!#OD6C!#OD0!%/:+g!%n|+!#Nt;<!#NtU6!$`i1!#Nt/!+Km$CNO!&w&6!sP0T!sh,>dQBh!#Nf,1_!-2|%^!#Nf%>!#Nf,!#wU'!/iO&!+8l$T!#56,1^QFU!#I$%WfO!$KO%BQFW!sN$!#DS+D!#DS6D!#DS0X!#DS;D!sW-!#DS-D!#DS>1^O4QFX!#;J%E!#DS1E!#D1,8!#D118!#D14:!%1U\Q!#D15!++$aAQ!,]08!+&KX>!wr%!+&@<3@f:fY!+&@ed!#?4%!#=@G!#>:9!sJ%!,L8~!,L83!++6D!,LVLh3ZL!#Dz$hi2i3ZL!sP%ii2j3RD!v=%j!s+$`i2k3BR!s9%k!s+$!,LonT!,Lo7?pO2SFY!,Lo&!1S4~!1S4~!1S4=?p!#;o$Z!#;o&!,Lo1FYO3SF[!#UI$[O!,Lo/OQ!1RsC!1RfM8dQ!1R?5!tg$2IQ!1R&1?pO2!3r:/!1R#B!,L{Ki2l2d!sD%li2m2b!s2%m!#Ly$i2n1l!%8y$n!{F%2112S12!2:-$ni2o2b!t0%o!#MS%!sS7fhfFfBf6f2f0O6Q4v!{&hG!3e^:CO2SF\!{+'N!{+~!{+T!+{i6!1ma+!yJ-!{+,E!{+3!+zp%!#dY%!{'7\O3SF!+g4$F]OMf0O7f0i2p2H!#4`$pi2q3ms'!s3$qO:pB2121i2r3_H!$&K$r!yL%!#Ro'1!#Ro40!#5V&3!sLCi2s4DPOS!s4$s!sTEt3_H6!s3$t!sS'1!tO?4!tuH5!tGEu3_H!{~%u!sSEv3_H!|Y%v!sSEw3_H!}4%w!sSEx3_H!}=%x!sSEy3_H!}8%y!vKCi2z3_H!s3%z!vRH\!sL?2!sy${4ROO!#?@${i2|3FR!s3%|!s+$6i2}2HB!s2$}i2~2HK!s2$~i302fcpB0130i311F!s1$1i322t!xj$32i332t!wU$33i342t!w4$34i352t!vk$35i364s11v!s4$6i374s10!s4%7i383s5!s3%8i393s4!s3%9i3:2a!{O$3:i3;2a!t@%;i3<2a!t@%<i3=2a!t@%=i3>2a!t@%>i3?2a!wd$3?i3@2a!wC$3@i3A2a!vZ$3Ai3B2t!sJ%Bi3C2t!sJ%Ci3D2t!sJ%Di3E2ra!s2$Ei3F2d!}D$3!u~$2<i3G2dp!s8$Gi3H4file!s4$!,nV$9i3I4rsa!uF%Ii3J2t!sT%Ji3K2g!s2%Ki3L3sp!t?%Li3M2lo!s2$!wh%!0NG$:i3N3m!xd%3Ni3O4s0st!s4$Oi3P1!wj%Pi3Q1k!s1$Qg02`k!#6P?!#7W6!#6f~!#6f0Q1TOFei3R4GZFW!u&$Ri3S4ZRI!z;$3Si3T4ZRD!s4%To").
Qed.

End Case.
