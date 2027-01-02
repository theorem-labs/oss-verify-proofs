(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Bytes ITree Nodes SysStep FP ZBridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzWrite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUH Require Import UHarnessDefs UHarnessKit.
Import ITree.Exc.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_UHarnessCase2 () := KReplay.lz_vm "#$XUC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only2Gz;GzContracts<zrd_keep_law!t1j3GzU6UImage5usegs!u1|i!u1s!t12=gzfwrite_stmt!v=n5GzPcU9!s_$pc_uI47Corelib4Init9Datatypes3nat00I45stdpp9bitvector;definitions2bv00K!sh+7Numbers7BinNums1N02!sD=8positive!sKI3!tx<6option00I!tX=Z!sD/!sf24list00I!x7l6GzDefs4gzst00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!v#G1!u?25Peano2le!wQ/!x;72!sEA!s~4Logic2eq00C56Stdlib6ZArith6BinInt1Z6modulo!xq>Z02!z|j4GzUH<UHarnessDefs6hworldK!xGA!tNk3Lib2FP4frm0!uI|5croom!wP83and!xQ>!uc%1!{L=prod00!#4]x5ownedC!#33?7Z_to_bv!yc<3ad!siB;bv_unsigned!z2@3!u]y3gzf!t$y7mode_ok!t+y6api!t'm!}?7cells!|wn3Mem8bytes_at!v3m5GzRel8gz_!t&$!|;,5Lists7ListDef6Forall!#5O=2le!z?@1!s`>!uFn!#9`&zlen!|f=po!#@4j4Spec5Monad5implM!#3u<bool!#3uk3GzM9M!z0&P8run_op_p!uLu1MC!#;k;fstI!uElH:GzioDecode3gop!vIo!t&/;dec_op_body!~^|7at_joi!zA>sub!vw=snd!#3Am6MState2MS!s{n5Frame3mkR!#>9|TABLE!#BI<of_n!#5bk!tM52jt!#?B;!#H0&!#B%j6Common8PropExec7seg_romC:!uSm=!uS'Case24Case<hw_dp_bound2!#3Bt9implM_evt!z7n4Exec3!szv8evt_step!#<LoOps5gbi!~/mGzH;Gzio!x;&:h_vla_openK!t0y8vla_ini!#JWm!#780!t/$peek!#6+<mul!w\m7GzWrite8!#VQ&!#=J<unit!#:#o!vw/;!x%%close!z2s4gre!#4m<!#Li$!#Bq<3eqbK!#TTG4tree02!sSO1!#6TC!sH3!#OU,1!#V;:?!s<2>!tH$!sE+>ms_svc_pendingI!sl[achine_result00!snZ=!sn'state!#X`<!smB4stepK!uAi!w:92eq01C!s@78eq_ind_r!#@7t;lift!tf&!t+u:interp_eff!#\w@3Sem4exec!{CA5Instr5instr08!sRHaluop01K!#b%C1!#UT@D!#V?%_obligation_1K!uKEcore01!#@Iy6v_addi!vzE2w0!uUA9bv_!#X%$!sNA6b!tA$!#>NnStepD!#YO&_!w,'add!uME5alu64!#cjH4sext!wNz8alu!wP%!|Qt8step_gen!#4fY:fetch_wor!#c1=bool02!t0Z8is_ecallI!}rM!#hfB!#@;$C:d!s-$_any!vxn8StepFast;sf_!#E_&!#4#M5!sRG;branch_co!#<8>!za16bv_eqb!uaw8sf_cong1!t'w<sf_!ue&pc!y|B1!uT~gT!x4N3!tWw7sf_btg!#MFxdone!#Q[~ase7c2_tailC4!#F+%9micromega;ZifyClasses7rew_iff!sMB5mkrel!#Fx24Znat5Nat2Z6inj_le!sH>9is_nonneg!t:69SatDivModCZ_mod!sP&!sW'!#H@:>pow_po!t#'!#oV74True!#eY=:pow!sf9!{W,:comparison!sp>7!sL%eI!uV5:ZM!vu,!s\$!x`$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'0C!su;5eKind!t<<4kind01!t\F4K!t\L!su77EnvRing5PExpr!sI8!st13Op203K!#Q^@1!un<8B!t\&C!x?@CZ!sT$Checker_sound!sXA=!sX0C!xS<4fi!sq8!}P/;!}w&_rev!#K98!sC%f!~hC6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#3VDapp!{c@2!xpE4!sIE3!sIE2!y^I1!#hG;6length!wD89False_!x6$!sE66!#Ov$!#4g75!sa$!#}A3!#5+-!zz,!#t#$4List:!#s|$_inv!sE7?!sE,!#8o$!#;#l3Arr9u8ro_rea!#Jxn3Mem2wa!uE79nth_error!#ii<to_nat!#G;Y=ov!uE$!#x9$!t3<4la!#n=o7ZBridgeBinr64!$$='_lit!t4v6zr_litK!#4e?!#:X/!|DE5Psatz06!sOK!~+?3Pol!#8?E!sp&2!u>N1!#43?3!#:tE8!sJF!#45E7!#45H5!{M=eqb_eq!#3n73not!#@F<eqb_neq!#T+Izext!#VY@:bv_extract!$$l=N!#buL6BvBase@le!}<%_to_wor!#3ir3zxb!vD<9add_assoc!tDrAzext!vN'!uV$!#X&y9b_add!#Y3m!#PI3load_goal!#N|M6!sRHmsize!#Q%x?sf_install!u7$I!#]CC!#aA$!$B0I9bvmap_set!#Q]z!#Cc$!#h<9trans!ygz6v_andi!#f<M:!tXz!#`E$!tZJ!#Zo/2!#C];4neg!#Z`j4GzUH;!#TT&Kit8sz_facts!t/|zxb!#3S$!#TA<8inj_suc!#5$n!#cs%A!#@?-_wrap!u_{:zlen_cons!#w@<9mod_smal!|695proj!#Gr+4Bool!s'$=negb_true!#Xr/!sG,>!sG$f!#IZ$ff!uZo!$/|/9cas!$T2$".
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

(** The temp file's fd facts, read off any env (GzH/HarnessCase's text). *)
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
  ltac2:(KReplay.run1z (kr_t_UHarnessCase2 ()) [] "#61Lp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp'2p'3g0000g001SS10p,3ptrp,2DSp,4addrp,3zrdp,7dblocksO6g002kQ!sR-I!sR0ip,7i!sR-4N!sR$2St!t'0!s\$2Clp,4gopsp,5gfuelg0062p,8stack_of!tT2!t-%5d_tinp,6d_toutp,5i!s7&i!s7&!t|'!tZ,p,3envp,5framep,5wr_okOFg007MS11!t[&2Stg007lS12g008OS13g008mS14Q!s%1g009RS15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g00:7S1=Q12Q13Q!sP%>O1S1?O1S1@pB1000S1A!tP$Q1Ag00:YS1BQ1<!s%%g00;7S1CQ1<O1Q1=g00;W!vp3O3O1S1DQ1B!s%'CQ1BO1!sl+!s%Vg00<oQ!u}$=[S1E!ut$!ul&FO1S1GQ1<O2!uP'!up$HO1S1Ig00>@S1JfUg00>ZS1Kg00?9S1LO1O2g00?XS1MQ1Bg00@2S1NfHg00@RS1O!t3$E!s+'!t<&PO1S1QO1S1RO1S1SO2Q!sP&!sG&TO3g00A0S1U!z/@!yh%8GZ_STACK!ysu6clientfVfUfTfQfPfNfMfSfRfLfKfJg00BPS1VQ1BfIfHO3OOg00C0f3O1g00DC!u/3fYfNO5f2Q!uO~!uOPYfXfWfTfS!uS$VfUfOfNfMQ!uJ%LfK!uJ&EbS1W!sk%fZfYfXg00F=S1!s-$]S1Y!u@%Q1BO2O1S1ZfTfRfUO7Q1W!tD'!s_$WfXfVfTQ1XQ1Y!{C%!sX%[!sR&!t1&WfVg00G=S1\!vC5!uV5fPO6g00HYS1]Q1;g00I?S1^g00I\S1_Q1;fTO2S1`g00JFS1a!~c2Q!zS%b!z>%cO1!s/%dO2O2S1e!uB+g00JdS1f!#5a<!#5=ifWfVfOfPOB!tD%L>S1g!ye4PO4!sE%M\S1h!sE=O9S1ifVfTfQO3!s9%PYS1jQ10fVfNg00R1S1k!xe&MfLO3S1lO1!sf'SJS1m!#49&!s7$kS1ng00TGS1of0O2S1pg00TeS1qf0!~,'4Q1:!vg%rO1S1s!vl%ti201xpB0120S1uQ1l!tb$!zS,ZfWQ1e!te$UAS1v!tD$lO2S1wO5Q1WQ1qQ1ofNO2!s3$nQ1^fNQ1wO2fU!s:&qQ1wg00VWS1xQ1T!t_$E!s%-!#3o%yO1S1zO1S1{O1S1|O2S1}!s}-Q1^fU!}?-!#4X+!s%;r!t#%~O1S20!y]%!yc&2!s'$2O2Q1`!t1&M!uP$NQ1`!s}$8O1S23O2Q1oO3!tO$`Q!u56FO1S24O1S25O1S26O1S27O2S28O2!s$?g00W4S29!#:9%0!}7$Dg00XLS2:O2S2;g00XlS2<g00ZJS2=!sQ$O1!{L6!#>&$4h!#>1,fQg00[^S2>g00\;S2?!#:U&g00]WS2@Q1TfMO2S2AO3O9fXg00_9S2B!#5b~!#5bL\f[fZfY!#8;%SfRg00`ZS2CQ1^fOQ!zF&!|0$NfMO3O2S2DO2!s?%g00a7S2EQ!ul,Q2AO3S2FO2O2Q2FOMg00aTS2Gg00biS2HfLQ1]Q1;!z#$_Q1;!z}%dO2O2!tP$KfJfIfU!sL%fPO2fHfGfFfEfDfCfBfA!sf+fO!y:$5O1!t<$!sW%OO2f@f?!sK&!tz%!#5t%d>O2S2I!s6+e]S2Jf\O1!sJ'!uL%fM!tZ$>f=f<f;f:f9OOf8!s\+f=Q1TO1O2S2Kf7g00gYS2LQ1<O1S2MfWg00h;S2NQ10O1O7O7f0!#8/%!w2$Q1ZfVfTfW!#8u0]f\fZf[fYfWQ!#8e0]fZfYQ!#8`ISO6!v}3WO2S2O!w$&S2PfUfX!t-$Q!#7x~!#7x&ZfYfRfSOB!t?$!#7s4SO4!s@$h!s@<ifYfWfTO3!s4$jQ10fYfQQ!#7_'PfOO3S2Q!#7_%Q!#7Z%uQ2Q!#6a1]fZQ2PfQ!{<&2QO2S2R!#6\-Q!#6\-QQ2RO2fX!#6\'2RQ!#6#3X!#6#02!{]$O!#5A12OQ!#59/2OQ!#4fB!y2/^f]f[!y6$X!y22^!yh%!y2IT!y25XO2S2S!y2+TfVfY!y2~!y22[fZfSfT!y2<T!y2<!s@'ifZfXfU!y2/ZfR!y2,QfPO3S2U!y25U!y22^f[Q2TfR!y2'UO2S2V!y2/R!y2/RQ2VO2fY!y2,V!y25Y!y27S!y23S!y22S!y2BQ!#:k,2;Q2<Q!#:QRUQ2>!#7Y/@Q1Tf!{t$WO3O9f\Q!#:=~!#:=N`f_!{e$Z!#I'%VQ!#:8$S!#:8/RfQO3S2!{4$Y!#:;&Q!#:61WO3S2Z!v`%ZOMQ2GQ2HfP!{y3Y!#:++XfW!#J8$fY!#9S%TO2!#Ls$fI!#:4&!#:++S!#:+5SO2fDfC!#:+&YO2Q!#9w&Q2Jf`!#9r3!wL$[O2fBfAf@f?f>f=OOf<Q2Kf;Q2Mf[Q!#9Q1!#3'%`f_f]f^f\fZ!#3'1af^f]!#3'JW!#3'4[O2S2\!#3'']fYf\!#3'~!#3'0^f]fVfW!#3';W!#3';!s@'if]f[fX!#3'-]fU!#3'+TfSO3S2^!#3'4^!#3'1af^Q2!sb$!yw%^O2S2_!#3'-U!#3'-UQ2_O2f\!#3'+_!#3'4\!#3'6\!#3'2\!#3'1\!#3'B!xl+bf_f^!xlKX!xl5\O2S2`!xl+afZf]!xl~!xl2_f^fWfX!xl<X!xl<!s@'i!{z$Y!xl/^fV!xl,UfTO3S2b!xl5b!xl2bf_Q2afV!xl'bO2S2c!xl/V!xl/VQ2cO2f]!xl,c!xl5]!xl7!#M@22`!xl2`!xl@!#8odY!#8o7UO2S2dO3O9f`!#8o~!#8oOdfcfb!#59$!#H-%!#8o$W!#8o/VfUO3S2eO2S2f!#8o:dO3S2g!v`%g!#8o'T!{w3]!#8o+\f[fSfRfQf]!#8>%XO2fP!#9'%!#8w%!#8o+W!#8o5W!#LN$!#8a&f!#8o1d!#8o3!wL$hO2!#M$-OOf@Q2Kf?Q2Mf_Q!#KB6dfaf`!~eKZ!~e5^!ul/_!~_~!~_2bfafZf[!~_<[!~_<!s@'ifaf_f\!~_/afY!~_,XfWO3S2i!~_5i!~_2efb!v53_O2S2j!v8'Y!yo'iO2S2k!~y/Y!~y/YQ2kO2f`!~y,k!~y5`!~y7j!~y3j!~y2j!~yA!w|~!w|/cfbf[f\!w|<\!w|<!s@'ifbf`f]!w|/bfZ!w|,YfXO3S2l!w|5!#_?2ffc!w|3`O2S2m!w|'Z!w|'lO2S2n!w|/Z!w|/ZQ2nO2fa!w|,n!w|5a!w|7m!w|3m!w|2m!w|>!#7ud]!#7u7YO2S2oO3O9fd!#7u~!#7uOhfgfffe!~U$`f_f^!#7u%[!#7u/ZfYO3S2pO2S2q!#7u:oO3S2r!v`%r!#7u'X!xz3a!#5/+`f_fWfVfUfa!#7D%\!#]&%RfQ!#7}&!#7u+[!#7u5[!#J?$!#7g&q!#7u1h!#7u3Y!tH$!#Jn,OOfDQ2KfCQ2Mfc!#7r0!}r~!}r,efdf]f^!}r<_!}r<!s@'ifefcf`!}r/ef]!}r,\f[O3S2s!}r5s!}r2iff!wv3cO2S2t!wy']!xj'sO2S2u!}r/]!}r/]Q2uO2fd!}r,u!}r5d!}r7t!}r3t!}r2t!}r?!va9`!va<!s@'ifffdfa!va/ff^!va,]f\O3S2v!va5v!va2jfg!va3dO2S2w!va'^!va'vO2S2x!va/^!va/^Q2xO2fe!va,x!va5e!va7w!va3w!va2w!va<!#5Sda!#5S7]O2S2yO3O9fh!#5S~!#5SOlfkfjfiff!}:$cfb!#5S%_!#5S/^f]!#kM$z!#5P:yO3S2{!v]%{!#5P'\!xu3e!#5P+dfc!#lv%e!#4w%`!#XN%!#m-'fQ!#5P+_!#5P5_!#Fx$!#5B&z!#5P1l!#5P3]!tH$!#GO,OOfHQ2KfGQ2Mfg!#5P2!|T5b!|T<c!|T+ifgfd!|T/ifa!|T,`f_O3S2|!|T5|!|T2mfj!v]3gO2S2}!v`'a!wQ'|O2S2~!|T/a!|T/aQ2~O2fh!|T,~!|T5h!|T7}!|T3}!|T2}!|T=!vE9d!vE+jfhfe!vE/jfb!vE,af`O3S30!vE430!vE2nfk!vE3hO2S31!vE'b!vE&30O2S32!vE/b!vE/bQ32O2fi!vE+32!vE5i!vE631!vE231!vE131!vE:!#3qde!#3q7aO2S33O3O9fl!#3q~!#3qOpfofnfmfjfi!#BR$!#3q%c!#3q/bfaO3O2S34!#3q933O3S35!v]$35!#3q'`!xs3i!#3q+hfg!#fR%i!#3@%d!#SP%!#fb'!#xK&!t_&!#3q3c!#Bt$!sK&!tk$!#3q-p!#3q3a!tH$!#CK,OOfLQ2KfKQ2Mfk!#3q2!|85f!|8+mfkfh!|8/mfe!|8,dfcO3S36!|856!|82qfn!vC3kO2S37!vF'e!|8'6O2S38!|8/e!|8/eQ38O2fl!|8,8!|85l!|877!|837!|827!|8;!v%%nflfi!v%/nff!v%,efdO3S39!v%59!v%2rfo!v%3lO2S3:!v%'f!v%'9O2S3;!v%/f!v%/fQ3;O2fm!v%,;!v%5m!v%7:!v%3:!v%2:!v%8!#39di!#397eO2S3<O3O9fp!#39~!#39Otfsfrfqfnfm!#@8$!#39%g!#39/ffeO3S3=O2S3>!#3<:<O3S3?!v`$3?!#3<'d!xt3m!#3<+lfk!#`w%m!~c&h!#No%!#a/'!#q[&!tb&!#3<3g!#@`$!#3<&>!#3<1t!#3<3!wL$@O2!#A:-OOfPQ2KfOQ2Mfo!#3?2ifpfnfk!{z/qfi!{z,hfgO3S3A!{z5A!{z2ufr!v+3oO2S3B!v/'i!{z'AO2S3C!{z/i!{z/iQ3CO2fp!{z,C!{z5p!{z7B!{z3B!{z2B!{z9!uq+rfj!uq,ifhO3S3D!uq5D!uq2vfs!uq3pO2S3E!uq'j!uq'DO2S3F!uq/j!uq/jQ3FO2fq!uq,F!uq5q!uq7E!uq3E!uq2E!uq6!~kem!~k8iO2S3G!~k$t!~k~!~kQxfwfvfu!~o$pfofn!~k&k!~k0jfi!#>~$H!~h;GO3S3I!v]$3I!~h+h!xo3q!~h,pfo!#[j%q!~7&l!#L/%!#[z'!#kT&!t_&!~h4k!#?W$!~h'H!~h2x!~h4i!tH$!#@-,OOfTQ2KfSQ2Mfs!~e3!{d$tfl!{d,kfjO3!{a4!sB%lfkO3S3J!{m2yfv!u|3sO2S3K!v#'m!{m'JO2S3L!{m/m!{m/mQ3LO2ft!{m,L!{m5t!{m7K!{m3K!{m2K!{m7!uX5mflO3S3M!uX2zfw!uX3tO2S3N!uX'n!uX'MO2S3O!uX/n!uX/nQ3OO2fu!uX,O!uX5u!uX7N!uX3N!uX2N!uX4!~Eeq!~E8mO2S3P!~E$x!~E~!~EQ|f{fzfy!~I$tfsfr!~E&o!~E0nfmO3S3QO2S3R!~H;PO3S3S!v`$3S!~H+l!xp3u!~H,tfs!#X_%u!}o&p!#J^%!#Xo'!#f#&!tb&!~H4o!#>c$!~H'R!~H2|!~H4!wL$TO2S3U!#?@-OOfXQ2KfWQ2Mfw!~N3!{T1ofnO3!{Q2}fz!u_3wO2S3V!ub'q!vo0pfoO3S3WO2S3X!{]/q!{]/qQ3XO2fx!{],X!{]5x!{]7V!{]3V!{]2V!{]5!uE/~f{!uE3xO2S3Y!uE'r!uE0qfpO3S3ZO2S3[!uE/r!uE/rQ3[O2fy!uE,[!uE5y!uE7Y!uE3Y!uE2Y!uE2!}zeu!}z8qO2S3\!}z$|!}z~!}zPp+01Ap+01@f~f}!~+$xfwfv!~$&s!wp0rfq!#=G$]!}};\O3S3^!}}%^!}}+p!x}3y!}},xfw!#Vk%y!}L&t!#IG%!#V{'!#bT&!t_&!}}4s!#=x$!}}']!}}1!uX$!~$4!wR$_O2!#>U-OOf\Q2Kf[Q2Mf{!$%^2!vO/f}!uH3z!uH,t!vR0sfrO3O!#]a/u!{>/u!sT0tfs!w$%`O2f|!{R,`!{R5|!{R6!tZ%{O2S3a!{\3a!{\2a!{\3!tn+v!tn/v!tn0uft!tn%bO2f}!tn,b!tn5}!tn<|O2S3c!tn3c!tn2c!tn0!}Jey!}J8uO2S3dO3O9!xG$!}M~!}MTEp+01Dp+01Cp+01B!}W$|f{fz!}S&w!wa0vfu!wa%eO!}S:dO3S3f!}S%f!}S+t!{13}!{1,|f{!#U,%!{W&fx!#H2%!#U='!#`6&!t_&!}S4w!#='$!}S'e!}S5E!}S4u!tK$!#=],OOf`Q2Kf_Q2Mp+01@!#<R2!zv$x!zv/y!v;0xfw!v;%gO2!~o%!zy+g!zy4!#5j$!z|:!tM$O2S3h!{#3h!{#2h!{#1!th+z!th0yfx!th%i!th%B!th,i!th8B!th?AO2S3!$1|23!$1|13!$1|-!|ge}!|g8yO2S3k!|g'E!|g~!|gTIp+01Hp+01Gp+01F!|q,p!#;T,!|s&{!wt0zfy!wt%l!|s;kO3S3m!|s%m!|s+x!|s2!xX+!|v$!tE-wfvfu!sD$!|N&|!#Fi%!#SQ'!#]y&!tk&!}#4{!#<,$!}#'l!}#5I!}#4y!}#$!#<_,OOfdQ2Kfc!}#&D!}#3!{0$|!v:0{fzO3!uE'D!{,+!sI/|f{O!zH$!{>6E!{>?DO2S3n!{>3n!{>2n!{>/!tL5}f|!tL<F!tL?EO2S3o!tL3o!tL2o!tL+!|bd!xo%!|e7}O2S3p!|e'I!|e~!|eT!y?$Lp+01Kp+01!z%$!|o,!#:l,!|h%p+01@!wf0~f}!|k%!$6s:3pO3S3!$6s$3!$6s+|!|k6F!|k0!tK%!#Qd$!sD$!sX%p!#60$!#]E'!|v&!su+!tq&!|q3!s=$!#;N$!|t'q!|t5M!|t4}!|t$!#<$,OOfhQ2Kfg!|t&H!#:u5!v>,!tE$f~!{%<I!{%?HO2S3s!{%3s!{%2s!{%+g00iZp+01Op+01Np!xN'!#3G$p!xI0!xb,!xS/!u&+!#6T$O3S3tfgO>!}O'o!sM$O2!u:%!sZ&!ud$3t!|S%8!tW&kF!|\eF!|\7!tl$O2S3uO3O9S3v!u]$!|b~!|bTQp+01Pp!wN0!|l,!#:g,!|b,D!yJ3!#:y$!|h%w!|h;uO3S3x!|h%xOMS3y!#4s1!v;'3yO6!}-%p+01A!}16J!}10!tr,@f~f}!sG$!|U,E!#E;%!#Q-'!#Zk&!uC,!}47D!#;[$!}4'w!}45Q!}43!u{%2O2!#<8-OO!#\Q+!%#j'E!s+-!s5/!s%%4Q24O1S3z!%#m,3{O1S3|!s2%}!%$0,2S3~fk!~<&L!~<,!w>%!%3x~!%3xNp!z#5!~1,!x-,!~c,!#7|,!y},Df0O3OO!#iV$!sV+F!#i\'!sU$f1!#i_&!#^T/!sP$f2!#^W$!~m'H!{/3Gf3!#?G+OO2!#5v5Hf4!#5v0!#3o&J!#3o-J!s]3If5!t$%!#3{+lbS40!{b$!#=beM!#=b76O2S41!#=b&T!#3~~!#3~RXp+01Wp+01Vp+01Up+01Rp!#4?5!#3~+K!vs3Jf6O3O2S42!#3{941O3S4!w>%43OM!#3_-H!#3_5Q!#3_'S44!tV1!#?N1Q!#31+LO2S45p!#SQ0p!#^40|!#3z/K!#3z-S46!sr,KO2S47f{!#f,'!uQ$!#4$1X!~V$48!#>9/6O2O2!#5:+ftOOfsQ3~fr!~{&S!#>9,3i212DBpB1121i224DLEN!s4$2i233DLO!s3$3i244DRNG!s4$4i254DATA!s4$5i262HW!s2$6!ui$!#3s~!#3sR!#:o;!#NS+!#D{+!#Dl,!#:r,Q1X!y[$!#3y0!s\$E!#3y/D!sP-!#4#8E!sH-!#4,,G!{63F!sN-!#43%N!#437G!sO/!#494I!#49-I!#4p3!t41!#4?+n6!#4<3g00oOS49!#4AC!#4#+;g010eS4:!sZ/4hopsg012GS4;g013iS4<g015HS4=!{t$7O1S4>Q4>O2!tn+2O1O3!~',!tTGYQ1DQ1BO2S4?!tZ%5eS4@!#6QE!#Vj%0Q!tT$!xZ$O:Q4?!sz+!sj'Q2;O2f0!t^Gg017@S4A!tX%7`!v14O2Q4Ag019C!uRE!sj$:XS4BQ1DQ2:f2g01;8S4Cf1Q1oO2O4O7pB0000O9i272x0i281fi291rn2001127000120128129!%Bk%4DO9i2:1s!s6$:S4E!#8}$S!#8}~!#8}R!#8x1Tp!#F99M!#8}+!#<r4!{_/S4FO2S4!}:+!z1'S4H!z@-MS4I!#9'-G!#9'5P!#9',J!t\1!#QN1PQ47p!#8q;!#u&,!u5&!#8s-K!#8s+JO2S4Lfz!#o6&Q!uA%M!#8v2W!uF%N!sL'HO2S4O!#QB-OOS4PfrQ3~fq!#8u%R!#8u+S4QQ2Gg01;US4RQ1<Q!s+@g01<B!%>E$4Sg01<oS4TQ1<f!{L$SO4Q!s5%}O2S4U!s8-p!#Yu%4V!su'S!s?%Q2I!sa&S4W!sT/OO2S4X!tQ1!sZ'4L!t=0p!#N@%4Y!sO2fw!t&+ZO4!sU/GO2S4[!u]7!sa'{!sa+\!tD'7O2S4]!t[4O!sP+^!t1/!ww$_!t'9y!sY+`!sW,@O2S4a!sQ3u!sQ+bO4!u;$2M!wk=!s\'|!s\+c!t/,PO2S4d!u64N!sR&!u3/NO2S4e!wD9!z%&>O2S4f!t6+g!sc,AO2S4h!ta3v!sQ+i!t:,Q4JO2!u?>Q4K!xY4CO2S4j!t,3x!t,+k!sS/EO2S4l!t&:M!zt1~O2S4m!t#3t!t#+n!wG%O4S4o!$A2+!%PE-EQ3}O1S4p!#O<'4qO2S4r!}29sg01=QQ1MQ1=!|d&tg01=lQ4QO1Q2MO3Q1Mg01?2S4ug01@:S4vO1g01AAQ10Q4QO2S4wg01B=S4xQ4vQ4sO2S4yO3g01CES4zQ4tQ2MO2g01C_S4{Q4uQ!sk&D=!t\'g01E[Q10g01G8!uP-6O1S4|O2S4}g01G_S4~g01HKS50g01I7S51Q1G!u{-FO1S52O1S53O1S54g01IZS55!sL1!#Rm&!%SP+S56O1S57O1O2O3Q!s}&oQ!s`&sO2O3S58!s?$3Q1bO1S59Q4>Q55Q!s/$!sG%:O4S5;g01JMS5<Q!#5P-O5O3!wH$O3O2!u{'Q1M!s1'f0Q!v`%2G!|n=!s+%nQ4m!yO&lQ!#4e$d!yy4]!sH&jQ4k!|k1HO2S5=!sW1!}]&Q45O2Q!#3O$[!zt8fz!zN'5>Q4hQ!|\%O4S5?!~xC!#77$S5@!tY,QO2S5A!t12Q48!~q+S5BQ!#7,+gQ4YQ!#6J-Q44O2S5C!t@:!sI%6!|u+VQ4`O4Q!#5m9!#L[-!#Oh,!#FJ0!sr+aQ!#5h$S5D!s,%EfsQ4r!#L{72S5FO3i2;1mpB012;Q4{!#:m$K6S5Gg01LTS5Hg01M9S5IQ59Q5:O2S5JO2S5K!tj$!y?+!y=3!w?5!vR0!x+10O2S5L!wO&M!vm-5CQ!u?'Nfsg01MaS5OQ1;Q3~Q4}O3!uO9Q!uO%<1b!uO$<!uO%!#@Q,oQ5JO2O2S5P!u=;5N!vX>!t/$!t&'z!sc,y!#^X+!#A_%!s5'oO2S5!yo$R!tJ+Sg01NFS5T!t_'S5UO6g01OkS5VQ50Q!wD$PSS5WQ59Q1;Q5:O3O3S5Xg01Q>S5YQ5H!w_&3S5ZO6Q4wg01R^Q10Q!#@q;Q51Q1HQ1!%_N'!#4/-4Q57!#_O,!#47%[Q55Q1HQ5[!#3Z$\Q5;Q4|Q4zQ1=Q1IO1S5]!x=$IQ5\O2S5^O2Q1MQ5]g01T9S5_Q10Q3~O2Q5^O3dS5`Q4zQ2:g01U;S5aO2S5bQ1M!s9&[S5cQ5\O1Q5a!sU$d!t:'Yg01V[S5e!#L^$5fO1S5gQ4TQ5fQ4BQ!s?$!tm%O!}?$h!tX&gg01WGS5i!s~&h!s~$jO>O6O4g01X8S5k!#]/4!#OlPQ!#Og5Q4;Q4<!w6$:O1S5l!#OP0S5mQ!#KC+4IO6Q4ofrQ!#;h6!x%:4!s54!s%2E!sM=RO1S5n!xW'o!xd/p!xw3!s$3S5q!y/'q!y/%rg01YXS5sg01ZDS5tQ!#;T+E!#:B%uO1S5v!#:e&OQ!t6$!#;$6OQ5oO1S5w!sD+3Q1QO1S5xQ5wQ55Q!s/$!tH%yO4S5zQ4|Q2G!v_%2:!#4~$[6S5{Q1;Q4OQ5QO3S5|!#@78!vc;25O1S5}!uh%~!uw06!#=D+61O2S62!t%4EQ!#A2,63O2S64n010!s#$20000S65!#AC6Q4zQ!|d,rO2S66!|d'Q!|_%4rO2Q66O3dS67Q!|O'Q5cQ5r!|J+68!sp$!|25z!|2'69!|2'Q5i!sa%69!sa$:g01[cS6;Q1<!#5t,Efsf0!#5s8i2=1ypB012=!wH%Q!wC,HO3Q!#7g$4rQ5WQ5xQ1;Q5yO3O3S6<!sB,4}O3S6=!vE-101Q65g01]@S6>Q5|Q4qQ61Q63Q4|!xv$yQ4zQ1BQ!wN%?!s4'!w7$@O9O4Q5|Q2:!#3}$f0O2S6A!vN'|f0O3S6BQ2:Q6BQ!#ho6!~fR5m!#Z`O4?!t2$!#ZPXQO:Q4DO!#X$$:!#3P$W!#Wm~!#WmR[p+01Zp+01Yp!#i{&!#Ww+Sp!#i{'!#Wm+N!#A&2M!#A&+S6CO2S6DO2S6E!#U7$6!#a{+MO6S6G!#F1EZQ4Y!#Ao$5=Q!#Sp0SO2S6H!#Bp=p!#Ow%6IO2S6J!#B^%_Q4\O4O4S6K!sr,KO2S6L!tO7SQ4a!#A,$6M!t'3OO2S6!t0$OQ4^O4S6P!sy,JO2S6Q!#B8&@!#Ds&O!#RiEh!t?&R!st,TO2S6S!u]8!#YI%[O!|b$T!#Rt5RO2S6U!sc'gQ4lQ5>O4S6V!#G6'!#AI0!t@&!#\&&6W!#RK@!sc'!y&&!#[b&S6XO2S6Y!#Fy'[Q4c!tf/!w^$Z!sz?!yV%[!sh+!#K[&O4S6\O4S6]fv!#4p$f1Q62Q!#7\4^fu!#5X%V!#m|0>1KpB112>f1!#3h'g01^aS6_O3!#Ef%!#Gj'1<f0Q4f!#E%&S6`!sH'PQ6`Q4z!u3$fO2Q5SQ5UO6Q5XQ5ZO6S6a!sf%Q5XQ4fQ1<eO3S6bQ!#@V$6GQ!u:$62!tv5!#D2A1EQ56O1S6cO!#>126d!#>1%6dO2O3S6eQ4~Q50!#>#/52O1S6fO1S6g!#=d+!st$2O3Q58Q5:O4S6h!#=F&!wm-6KQ!|=+6PQ!{N+4g!{N'S6i!{Q'!wp%j!$eK+!#<e,!#=2-kO2S6l!wv7!#<T/6eO2S6m!#<T162O2Q6mO3d!#<Q/6e!#<Q&!#<N8!uT$!#<N$n!#<N-!s^$6nO3dg01_AS6o!xw$<!#SrKk!zk$SO4Q6Z!#4g$!}u,!{P'6O!|#0O4S6p!|+,LO2S6q!w=1R!#412PO2S6r!#T&%S6s!w],5M!~F'!#3yF!#6c$S6t!tN,UO2S6u!sJ-!#3y3\!~D%v!#3y+!#76+g!#6h+!#3i;!&#D+S6w!#3iL!&#A,S6xO2S6!#bv&Q5=Q5@O4!zO-!sm8!#:T0N!#TX9!#7W+S6zO4fwQ6lfv!z\&W!#B-0?1t!~x$?!~E%f0O5!~@-jfvQ!{@7!~@4!~F+!#JI@!s%8EQ!#JA'6{!~q3!s$,S6|!s95}!#36&}!#36$~g01`^S70!#If5!sf$!#Ic+6fO1S71!s@${O1S72Q55Q71Q72!sr$73O2S74!#3K%!~e8!u9-!s%+!#I:&S75!t{276O2S77!#3-6S78!#310~O2S79!#312lO2Q79!#313~!#31@!u:$O4O2S7:!#31/~O1Q7:O3dQ!#HQ1!}q0pQ!~'+!}]%6V!#5w'!yt$f0!ys9!#Hv%!#HF$6lQ5WQ71Q1;Q73O3O3Q77g01aJS7;Q6kQ76!wB$3!#H%%!vK%<O5O4g01bfS7=!zS&78g01d?S7>p!#D+9!#u/6!#D6,p!$/316!$#~'Q6F!#Fw$Q6!so$!$<c7p!$F[5p!#t'0Q6IQ6[!$;&2p+0!~f%]p+01\f9fqfpftg01efS7?Q!t8%[Q1KQ!&IG$Q1n!#AZ+!#3B,7@g01fMS7AQ11!~p$JQ2JQ1ng01g2S7!tX$[!sa-!vq%!#BM,!t2'!s{'!sH&!t1-CO<ftO4S7DQ!t=$gTS7!ug$\O1Q1nQ1o!#6J/7Fg01h9S7!v=$OQ1SO2S7H!sP%p!$7`&!s]$!sA%I!s4'Np!$1q$SO2O2!&Nt$!&Nz%7Jg01hjS7KQ1TQ27O2S7L!$&p$Q1TO2S7M!tX'7O!$'Y$!$NL$!sf'N!s/'O!t;'!s\$Pg01iRS7Qg01inS7R!t,%f1O3!#~%$i2@2Ha!z}$@S7SQ7PQ7Q!t9'8!tt-!sF$TQ!to%1|O2S7UQ!td+1|!td+1}!td,V!s/'W!t#&!tO%1|!tO,!tI'X!tI0!sk,!tI'Yf1Q4zg01jRg01k8!uZ'O2Q7MeS7ZO1S7[Q7Vf4Q!s3%\Q7NQ1Xg01kYS7]O1Q1CQ7]O1g01lES7^!{n$g01lcS7_!s3'mAS7`g01meS7a!s;'nPS7bQ4A!$&L$noS7cg01oOS7dQ!sL&Q!sG'Q7cg0203S7eQ1Bg020^S7f!z12gg021AS7hQ!sA%4>O2S7iO4g021hS7jO7Q!t&9Q!s}$Q7iQ!sc+23O2O4Q7jO7O7g022H!s_,cO2S7kg022jf0f2!#Tc$Q6_!#5s$2:g023\f0f2O2Q6_O3dg024H!t|$of1O3O4S7li2A4__ffpB212Ai2B8__varmap!s8$Bi2C5__wit!s5$C!$Nv&!|~'>!{v%4>!tx%2f0i2D7__arith!sY$Di2E7__sat11!s7$Ei2F6!s7$9!s6$Fi2G!s6%8!s6$G!s<'H!s]&0!s7$H!sc%S7mi2I!s@&2!s:$Ii2J4cstr!s4$Ji2K3HK!s[%KS7nQ7n!#X6&EO2g024gS7oQ!$PW$!#SR,2J!#4a'1S7pO2S7q!s;$L!xF%rQ7qO3!s^,6X!#i&$7sQ6XO3Q7A!vy$B!sH%O1Q1Bf!{i%0!s9-!yN%5R!s9%f1f0O3S7tO1!#9]$!$0G%7uQ7rQ7sg0260S7v!t$'!s%-2C!t/0!s18!sJ$Q1B!uv%g026VS7w!tT+79S7xQ2C!tT$2O4!#;2%;i2L1n!s1$LS7yQ7qQ6XQ!tS81^!tSE!sJ$!tS+Q!tN'Q7xQ1^!tI3!tD'zp!$/O&N!s^%p!$:P%7p!z;'g027]S7{!#93&!v4%!#99$!tW9!#98+f0O1!tA&0S7|!#9>37CO<OBS7}!xo'Q1oQ!t9N7|Q1LQ1o!#:/&!y>$~O<S80OB!vo'}O<Q7DQ7@Q!#:1+7FQ7HQ7JQ7LQ7OQ7SQ7TQ7UQ7WQ7XQ7YQ7[Q7VQ!#5W%BQ1XQ!#5U028BS8!z:$1O2S82Q!#5U%!#3y?g028`S83!s1%9CS84!s1&fS85!t6$5O2S86Q7gO3S87!#4L%!uN$88O3g02:IS89Q87!#4\%Q7kQ7l!#3\$!#3P$!#3G$i2M4__x!{U%!$Zj$!}?,!&U@%!#6G$8:!t-$Q8:O3pB112Mf0p!$Ez$!#3_$!~o%!#34$!#3@-!#35-!#3#$!~w%!~p%O4!~Y7g02;0S8;Q1BQ6CO2!tP%<Q2JQ!s;%!#nM,S8=O2Q8<O3e!sq&6FQ6EO3eOeO4OBOBi2N3sf!tK%N!u`$>!#Ff&|Q5a!vN$;PS8>!#dt~!#dtvP!#dt5V!#dt~!#dtR!#Gi6!#G_7!xm,M!#QF2L!$=c/8?O2Q!$=P0!$=M$!#T};!s+%i!#a~&Q4[!#W#%U!#Rs=!tX$!#R[,!#V9&!#SQ3!sb+!$+y$S8@Q6J!$+%$!#`Z+c!#`9-!#Vz86M!#V+,!#V\6Z!{T$!#VY'5AQ6i!#VK=S!#VK'!#VHLM!~M,!uq-!#W^$Q!$-i2!sg18?!sX-!$%D&O4O4fuQ64ft!#O0%U!#bS-g02;oS8A!#A]$Q2:Q2:p-0f0Q7Qg02<KS8Bn0112<!#cF&i2O1e!{S$Og02<hS8CQ5af0O6Q8BQ8>Q8Bf0O2S8Di2P1!#3z$P!#9O%>!sq&1!#qP$f0!#4f%>i2Q2b!#@-$QOBO6Q!$ZJlL!$ZJ6!$EX,8E!$ZP&!$HQ~!$HQ~CQ!$H#'!$Z/08EO3S8!&^[$8F!}[$4QO3!x+%!#9e$!w^%!#gi$4!s+$5!s+$6!~]$!sn&!$cd~!$cdW!#US1!v1,!{G$Lp!#5-/!#UA,!$TE/VQ1Bf2f0O3!$Vs0!s`$J!$Vs/!s_&f3f1!sT$!$Vw8J!sL&4!$d$$!$V{-L!#6O2K!sR&5f!sP$O!$W#%SO!$W#6L!sS&6f4!sS%!$W'4NO!$W',!#u[6!sg$7f5!t<'!$W/%!|wnQ!|w9!tG$8f6O3S8GO2S8H!|~'X!|~~!|~T\p!#\a4!#\W7!#;l+O!#f448G!#;g$IO!$dQ88HO3S8J!}H%J!$dQ0LQ6w!t:1!#];1UQ6rp!#]CIQ6yQ6Np!%-y%!#8n%I!$cd$6v!#hC/8GO2O2!%9B&fyfxOOfwQ3~!#a27!#EN$1!$cE$!$c>$!$c6$!$c-$!$c$$f0!#34~!#34R!#@{1!#6:+!$o|+!#6X+!#aJ,!xG,G!{,&1!#A=,!#3:/!sf$I!#3:/!#3h'!sZ0!#3@8!#3f'!sR0!#3F,!$kS4!#3r&!sX0!#3L%R!#3L7!#3y'!sY1!#3R4M!#3R-M!#4;;!tH3!$ca'2=DS8K!uZ%f7!sM'g02=cS8L!s>%p!#4D-!$'%,8Mf3O5O5!sa$!s[$>GS8N!w,&Wp!},%!w,-N!#3h&!w,1S8!#qI'!{S$>f8O2S8Pg02?`S8QQ6xO1S8Rf5Q4zQ1@g02A2S8SQ1?Q8Og02APS8T!#Bj'1S8U!vK$!#fK'\!#fK6\!#fK/8VQ!#fF3Q!#fA$\!sW-!#fA-\!#fA77CO<fuO4Q8V!#Rv%]!#f%1]!s^$!#ey$PQ!#9=$!#ev&PO2Q!#ek1R!#ek5!#SeH!#Sb0Q!#b4%!#SXGQ88Q7hQ7g!#RmA!tx'!vf'f!#DF$!#R:GS8W!s/$!#R=/!w$$<Q8RO2O;Q1!$U9$CQ1?O1S8XO1S8Yg02B0S8Z!y~'Q8R!xN+4Q4TQ8X!y~$?Q8P!z#$!sb$[!{_$!#o>&1TO2S8\!#R^%!|D2O!ze&9!}33TO3Q6aQ!$&\'!$D4y4=Q1^g02C5S8]f!#u@$zO1S8^O2!w1,!$m#b!#SOV1^Q8]f<Q!tX4p+01U!#Sc5[!#>u~!#>uR_p!#rY0p!#t]:!#>u+R!y23Q!y2&;!#5^-_!#?/$`!#Sp5S8a!#>q%O!#Q'5XO!$$P'8b!tS1!%'x+L!sP$!#Sm+SO2S8cp!#uoI!#Qg/R!#Qg-S8d!s{,RO2S8ep!#@#'!#?m&`O2S8f!$j^2_!#62$g!#@&0_!s|%hp!$l,3OOfzQ3~fy!#@3%Z!$$P+!$P5&!#W8D\Q4_!$/9%q!$<z1WO2S8i!#Sv88e!#Sn&6QQ6M!$,$$X!#U99V!#W;%j!sc'cO2S8k!sz4h!#VW+!$fn'6t!$+n&!$/XFl!t8&l!u<,XO2S8!$dw2Q8gO!$<A4VO2S8n!sQ'gQ6ZQ8@!$/S,8b!#Wl@8d!v3+LQ6R!t%/MO2S8o!s]:!$i/&!$3:+O4O4S8pfzQ4r!xN5O7Q5`Q5dQ5jQ!$4rSc!t4$SO4Q8o!x_%!v<,!tf'8k!u=0O!$b23!w#'!{Q,!#w@$!uP2!{//!~@%<!~@/q!{A%r!wQ-!$]@4!$6o$S8s!wU,O4S8t!xyC!{<%S8u!wK,YO2S8v!ts9!}9%`!#]u/S8wQ!{g+5M!{Q/!uU/!#4%,!&zk+O2S8x!ti:!sc0p+01S!#^166qQ6t!{q/!v{Cp+01RQ8q!$5H0!|L+S8yO4O4f{Q4rfz!yj&[!$-S3!$5C48aQ!zI<Q5rQ!$US'!sL$!$Q1-8h!$UN$8z!$CN78{!{B867Q68Q6:!$108!xh5!wl/4g!wl-8xQ!uj'f0!ui>=!u'4HO3Q6<Q!$Rg38{Q6>Q8z!$Rb56?Q!$RL%8!#|a$!$RB'!s|%r!v%$f0O3!t<$!sA-!|45>!|4/|!yc%}!sf,!#m6e!#A^AQ8]f?!#?w1S8~!#AT~!#AT@@!#AT8Y!#AT5_!#AT~!#ATRcp+01bp+01ap+01`p!#A^/!#Yd,!#AT+V!~23U!y+&?!y+-90O3O2S91!#AT692!#8VD6MQ6Q!#9l%d!#>71[O2S93!#3|=!tu$!zU$94!sj&eQ8jO!$D\0!se15=!#77$95!sp3W!sp%6!#57>90!#5&,!#pE-8u!#6#&O4O4S97!#8fA6Z!tU&8!uf,\O2S99!tM9!#8f$c!#8f/!s`,ZO2S9:!s`'gQ8oQ8s!tW%;!#8s;\!#8s-9!tv:!#8s4V!#E=/9=!t]&S9>Q4XQ8l!#qE$!sm>9!u:,!#=p&S9?!vW'@f~Q6^f}!#5|%^!#^03!$SZ,!#4e9=!#OA,2O2!#8J$9AQ6_O3Q!#zvh!#4fE>!#4f29B!#4f~!#4f:8~!#4R%X!#4R5^!#4R~!#4RR!#4M1_p!#g39X!#4R+U!#4R2TQ8|!#4@$CO!#{`V8@!}P'Q4X!#4=$!|f,!{36!tS$!{5,!}-+!#|>3!sb+!#Fs$S9DQ94!sy38}!~:,!|R+8l!#F~+!#K@:95Q!#6#+!#3?6b!#3?0!#ET+g!#4e+!#3/;[O!#|+TU!#|+7!#7D$!%+H6!~~/C!~~-!#A{&O4O4f}Q62f|!~x&]!~x/Q!#|#$5a!#|#-8BQ7Q!#{z0!#{u$Q8CQ6_!#{p'!#]g$PS9E!#{d&!#3g%9AQ5a!$`>+GQ5HQ!%%@%1Q59!uY$E!s%7!$S%,S9F!s,%GO1S9H!%0j%9HO2O3S9IO2S9JO2!ut$!$a@%!ve&a!#3>'K!$aP'9L!%$Z59!#o+$9L!#_E%9KO!%#m,5R!sG'!%#O$!s3$6Q!%#G&Q!%#B'9IO3O3S9MQ!%#='!s9$6S9N!tj%Q9MQ9K!$bD%9O!#He%92Q!#7[$4!#7[4!$bDB!%4e,1!$V|<9G!vm/P!$T_-!s9%Q!s95R!$Vs%9R!w/%S!$c'252O1S9T!$Vy+!sl$!$y|8!tB$2O3Q9IO4S9U!#Wy/!#>%-9;Q!#<719>!{B&9KO2S9V!#;g'!#;8+W!#rv'1!$W\63|O1S9XO1S9YO1S9Z!u[,[O2S9\!#;r6Q!$WP-9SO2S9]O2S9^Q!$WS/4O2Q9]O3dS9_!$WV/9S!$y4'9`Q!$WY7!u}$O4O2S9aO!$WY,!sa$9!sa%b!#UnS6RQ6!%2%$Q5A!#7#%9!#34296!#7I'8l!#6m$!$d-0!#B4&!#7K+XO!#UnG@!#FZ-cO!#Cr0!#E$&9D!#87+O4S9d!#CrB!#F_$S9e!#C8+!wT$f!t_9!#7Y$d!#7Y0!#8-+g!#Fd+S9g!#7\;]!#Ce/h!ti9!#7_4!'?S/S9i!#Ce'jQ5LQ8u!$8:B!#=$2VQ9c!#U`0!#9g%S9!$7i%p+01@Q9\f~!{-&_!#Uc59MQ9K!#Uc,92Q!|G$!{e7!%/KK!#3|4!#4Q1!#4K05uO1S9lO1S9m!}7%n!s,%!%/[-9!%/[D9!%/[&9!%/[$9rQ5sQ!%/Q/!tD%6O1S9sO1S9tO1S9u!#4@,!%/Y0!#4v/o!sA,5x!#3Z+9nO1S9v!tP%!%/c&9!%/c$9xO4S9y!#5-%!vw$!#W1-9=Q9KO3S9z!#4W6!$g{-!$sF-}!uw={O2S9!%0S4EQ!#54-}O2S9~!#ZJ1:0!#5EDrO2S:1O!$eo09\O2Q:1O3dS:2!#5B0!%/P+:3!#5B9y!#5B&:4!#5B/rO1Q:4!sa$5!#[n8!~|/9gQ!}?29jQ9V!|d+!{x0f0!{w>!#[q&9z!$f:%9\!%/v+9xO3O3S:6!sB,4}O3S:7!#\51:0Q6>Q9zQ9[Q9{Q9}!#\5%9x!#vH%!wo$:8!s4'}O2S:9O9O4Q9!#\K69i!y>$!#\K=^p+01Y!#3i/::!s[,!#NX~!#NX+C!#NX2:;!#\@~!#\@@D!#\@8]!#Nl5c!#Nl~!#NlRgp+01fp+01ep+01dp!#N{4!#w4$!#Nl+Z!#8j2Y!#<d%!%mK,S:<O3O2S:=!#N~XjQ4e!#9]%S!#\=1_O2S:>!#:Y=p!#Y@%:?O2S:@!sm&UQ95O4O4S:AQ!#t52!sk'6q!#;k$:B!sv3[!{J%C!#;r>:<!#?O0!#rZ'9eQ4d!~|$S:DO4!#s~C8o!tU&E!ul,`O2S:F!tM9!#?O$g!#?O/S:G!sc,^O2S:!$|e,5AQ9!%Mg$:I!#?_;`!#?_-:J!ty9!#?_4Z!~t1!%]:&S:LQ9VQ98O4Q!$~p+!sm7:=!#?J+!#DH'!#6M&CQ!%1@&9|Q!#9L4Mp!&=/$!s-$b!#Ph-i2R2K!$;f$R!#\h8!u4$X!u4/!#;t$:N!#\`$!$qn+E!s%~!s%b!#Mz-!s$~!s$$S:O!#<3$1BQ:O!%RG%9KO2S:PO3S:QdS:RQ:QQ4{!sI$P!v^$!w?$4C!%Rv0!wB$!'Mg,S:S!yU%Tf0O2S:U!wI$i2S1zpB012Sf1Q:Of0O6!sw3!z/$:OO2S:V!#a`%A!tL$T!tL/f0!sJ&W!sJ$!sz%S:Xf0Q:Sg02CSS:Y!s1%E9S:ZQ:S!$9`+h!$9`6h!$9`/:[!$9`;h!sW-!$9`-!'P&%!$9`5!{:$O4Q:[!$9c%i!$9c1iO!$9c+\!$9c1\!$9c4^!$9cCKQ1TQ5lO2S:\!$vc+5lO!$vc'x!sH,]!$vn':^!s/'_!$vn/5l!$vn3:`!$vn/!sk,!$vn%:a!$;98:^f7!$v^$:bQ7Np-0!w%$BQ1VQ7]g02FSS:cg02G?S:d!$gG$GhS:!$gh%HQ!sR$!#Z2':fg02I2S:g!s>$K!s%'!$po$:hO1S:iO2S:jO3S:kQ!sy$Q!sT%:hO2S:l!s4&1LO2S:m!#C8$ng02I[S:o!#;>$7]!#?o&!$iv%JGS:pQ1B!$=E&f1Q!$j-$!{Z$qO4!$=V&g02JeS:r!$=[8!$=r?!$j1$E!u`+sQ89!$j1&TO2S:t!$>5%S:uQ2LQ4AO1Q!t8;`!$y]9KIS:v!sB7f4O6S:w!trB4!s+$6Q:sO3Q7hg02KmS:x!v|$tQ13Q26!#?3$y!tz+zO7!t|D!$A&@g02LPS:{Q86!s|+|!sz+!ua9!$A~F!$mm,!sS@7Q:{Q!u[,;O3S:}!$|-'O8S:~O8O8!$Bl:!|O$Mi2T4__x!#Jd$Ti2U4__p!$\0$U!{{-!$wf$Q1TO3S;0Q1Wf!$L2%f1!z&$;!'G4&!~6%f!s0$W!#34&^f3!#5&,;!sM&;2!}e$!#3F0!}s-M!s+$T!s+$U!&a2&!#58$2S;3!#Dk2g!#Dk%Q!#rL,3O2S;4!sZ$fGfJf^O6!$EI$i2V!$|E%3!s7$V!$EZF!$EW,Vi2W!sg&4!s7$!$Et$!$q,&!v1$5!#9K-:S!#8w$;6!#9C$!vv&W!#9@+1f0O2S;7!sF&!w8$2f1O3S;8!#5e%;9Q7t!sX,2f!vm$:!sX$S;;!#7$%;!$G1$Bf3f2O3S;<!s>%g02M7!t4%f1n20!#A$&12!s-%!#6P$!$z3&;=!tq&;9!wG$;!s+$LS;>f0!#<U%]!xB/?Q:O!t{%@!#=`%!s9$O3S;A!#vb~!#vb0G!#O02;B!#O0~!#O0@H!t[4C!#O3%a!#O35g!#O3~!#O3Rkp+01jp+01i!|K$p!#O=/!$+k,!#O3+^!}F3]!}F&!&;k,S;D!}I%E!#O3W95Q6!&-o%8m!#O31cO2S;F!#J,=!tr$!}O%G!sj&nQ:B!#dz1!se2d!#K9$;H!sp3_O2S;IO2S;J!#L29!v'$;D!#O00!#y25!#QT$S;KQ6SQ9eO!$D>F5A!s[&L!uw,dO2S;M!t[9!#Cd$k!#O>/!s`,bO2S;N!s`'g!#Ml,S!#kB&S;OO!#x`>dO!#x`T^!|$/PO2S;Q!#Nl&9VQ:E!#z5/!sm7;E!#OF+6HQ98!#OF-GQ9|p!&[U$Mp+01f!#xl/!#HQ'k!#HQ6k!#HQ/;R!#HQ;k!sW-!#HQ-k!#HQ?EO4Q;R!#HQ%l!#HQ1l!#HQ,_!#HQ1_!#HQ4a!$[6Yp-0!#Fq1Q:c!#El&e!s+$fQ:lO3S;S!s=4!#Fb'!%8;$;TO3Q:mO3S;UO3Q!#F'8Q!#E~$82f2Q!#Eo-!#BZX!#Cv$!#Ep$4!wo+VQ7gO3!#Eu+!#<_$W!#B{&;X!#CwB!#F?ZQ!#EwH;V!#Ew&Q!#E_+;Y!#E_-!#G&85O6S;ZO8!#CUD!#CM$!#CE$i2X4__p!#Ca$X!x`1M!td$:!#=8%[!#?U&!$]L$1Wf4!#Cd%2f3!$f~%S;\O2f6!#C2F!s+$X!$&O$;3Q!#B_&:fGfJO7!#B_$!#BNQ!#B7'!s-$R!s+$P!s2-!s8+012R!#AX%:N!$'4$!#V:::U!sF$!#U^8:V!sc%!#UK4:W!s]-S;]f0Q:SQ!#Ct,;6!sa%!#Ci1;7!%4|&MWS;^Q;8O1!#C^&_Q;^Q7tO!#\>&;:!sR$S;`!#CZ&`Q;^Q;<!sY'g02N0!#CSC!%AX&;a!t[&;_!wb$=!s+$0S;bQ;@!t#$AO1!$-T+;Q!$-T0o!$,{%1oO2O3S;cO2S;dO!$,{&4tQ1=Q8XQ4tQ!$e?'gf0!$e>01<g02NQS;eQ1>Q1;g02O<S;f!s1&eS;gQ1>g02PCS;hf0O1O4O3S;iO2S;jQ2Mi2Y2bsn101!u[%21112Y00!t'+QCS;!&{T$>fHO2S;lO1S;mO2S;n!$/X';o!$/X2;PQ;dO2O2Q;og02RVS;pp!#:>-!&pD%!#FS$P!sY&!v&%!y5&!#:o$!'t|,S;q!yG&!v;8!'QN%!#Ig$r!vF-!u_$!uY;Q!uT+IO2O1S;sO2S;t!zI'Q4{Q8YQ!$iI-;lQ8[O3S;uO2Q8Y!t^2f0!t>;S;vQ;tO3i2Z1o!t+$Z!vT&;m!xc,5LQ!tL+!&3~$tQ;nO2Q!xQ'Q!xL$Q!xG$Q;hQ;u!xC%g02S9S;wQ;lO1O6!yK-!#=p&qO2S;x!v7,f?O6!w?$q!w?$f0!#O-%!+S<2Q;QO2!x='5T!xJ+!#uP&;Q!$4N+;cO3S;yO3S;zg02TZS;{!sG$9!sA$!~,%4tg02V;S;|!tq&fQ;z!#=p'8XQ;i!uv$YS;}O5S;~!wq3G!%AU%<0!%A8%4tQ;~Q<0Q4teO3!$m2~<Q4=Q;C!#Lo~!#Lo@I!#Lo2<1!#Lo%b!#Lo5h!#Lo~!#LoRlp!#Lt4!#u31!#Lt$!#Lo+_!#Lo2^!#Lo%!&`w,S<2O3O2S<3!#Lo5S<4!#Ik<!s+$98Q6H!#L'%v!#Lo$;!#JG1SQ;!%~{%8iQ:E!#K<$!$5G0!#JT&!#L<+`O2O2S<5!#H}9!uM$<2!#L91!$SO4X!#JJ$<6Q6uQ!#JP$O4S<!$QqC!&Fr%<!$Qq,eO2S<!$Qq?l!#L<0!#Ob+g!#O?+S<:!#Ky;!+-4+O2S<;!ti9!~'&!&Qn'<<Q9VQ;K!$I=BQ<3!#Kb,!#O>$S<=!#Ke+HQ9~p!&}e$Mp!#UT$!$3rB!$0-4!s8-9t!#pc3<>!s95?!$3/%<?O2O3S<@g02W\S<Ag02XHS<BQ5a!$2a5!sq$!sW$C!sD'!$3B&9uO2O3Q;cO5S<D!$@W/!xg/<:Q!w&2<<Q;n!vi+!v:'S<Ep!&rs-!$2v09YO1S<F!uH+2S<G!vd8O7S<H!$1{/<@O2S<IO!$1{1~O2Q<IO3dS<J!$1{/<@!$1{'<K!$1{8!ue$O4O2S<LO!$1{,!sa$<L!sa$Mg02Y4S<NQ10!tk'!tx%!#:/%xQ;yO3!#9H';}!#<Q%4xQ1Yg02ZXS<OQ1AO2S<PQ4BQ!s4$Q5<g02[AS<Q!wi$<Q<Cf0!|s=!s+$9eQ6S!#Sg%:!#3D$<!$AA3<5!#3D%m!wb$O4Q!$?<+!w~%!$AA3a!|Q%R!{p9!$AD-!&fx,S<S!#3V1!tY';H!}w,O4S<T!#3EB!#5h$S<U!#3E+fO2S<V!t_9!#3E$m!#3E1!t1+g!#67+S<W!#3E;f!#3E/!$xp:!sc0p+0!,,B%!#~U%!#X=,<6!#6Q8!vg9p+01_Q<S!#9B$Y!#3q,!#6v$S<!%OH&5p+01I!$7^&!&Q[$S<[!|r%2M!sF%h!%b1'!&YU&<HO2S<\f0g02\1S<]Q<\O1O;!#@=%<4Q!}^'!}7:!$NgK!s;5EQ53!#4\$^!#4o4_!s95`!#5&&`!#4Q$a!$NX/!$@s-!sd$!$NP,!tk$9s!sm%b!sN-^!#5E&c!#Lq&T!#Lq&T!s?%dO4S<e!#5EM!y&>_!%qv%S<!${w'!#5p5p!#5m7EQ!#5e0g!wT8!$@_1<aO2S<h!#5b1<GO2Q<hO3dS<i!#5b0a!#5b+j!#5b9e!#5b'k!#5b/aO1Q<k!sa$l!$N{;!~B/<WQ!|]25MQ;t!|0+!{A'!{?%!ug%H!ug&h!$I_5!$W?$;I!#Io+<dO3S<mO3S<nQ<fg02]MS<!ti$<!+5c2Q;IO2!%v^&<fQ5Y!sq$9!sk$Q5T!x--6O5!&]H&2]kS<pQ;m!#SN/8^!y[&8^!y[%qO2S<rO!$ZK58]!tM'sO2!sV%2S<s!#N'-!y[+!sR,m!sR-tO2Q5Vg02_IS<u!tY$!uv+qO3S<vO3S<wg02`5S<x!sG$9!sA$!#Lg$1<Q<wQ<t!$Z<$!#Km~<Q4=Q<1!#Km~!#Km@J!#Km3y!#Km%c!#Km5i!#Km~!#KmRmp!#Kr4!$B#6c!#Km+`Q<Y!#q46!}@G!#:w@T!#:r,S<z!}kT!$`kQE!sM-!s+/!'BN-<!&8j3S<!&8`4<!&8`&<!&8`$<~Q4~Q<u!#G06!&8^-!sA2{!sA&<qO4S=0!#8k0!vv@<z!vp&<sO2!vS:!#G75!#G:$XO1S=1O1S=2!uJ+2S=3!w&8!#8X2~O2S=4O2S=5!#8[0gO2Q=4O3dS=6!#8[0!&90'S=7!#8[8!ur$O!s|$8!#8[/~O1Q=8!sa$9!$`XS;OQ6u!#Ag%3Q4WO4S=:Q!#Cl+!zZ'<R!z@%=;Q8v!vk$O4S=<Q:!$}W0!#D]&!#FF+bO2O2S==!{M:!#FF,!&oU,S=>!#FF/S=?!#GX+;L!#D{&S=@O4S=AO4S=B!#FOB!#Hs$S=C!#FO+gO2S=D!th9!#FO$n!#FO0!#IP+g!#IB+S=E!#FO;g!#FO-=F!ti9!~V5a!~V2=GQ5LQ;HO!$e>6!#FM=`Q=>O3O2S=HO2S=!',G&!#J%&S=J!{s,JQ!{D%I!{D&i!#>58<uQ;sQ<vO3Q<sf0!#=5&!$q-/<dO2S=K!#<r61TO2S=L!#g`'=M!$p:5=K!uq$=M!#=%%=LO!$p:0!sG&!$p:$!s3$!$p:,<mO3S=N!$p/+<dO3O6S=O!#<q%=NQ=L!$p/%=P!#<t~!#<t$y!#<t~!#<t@K!#<t2=Q!#<t%d!#<t5j!#<t~!#<tRnp!#<y4hp!#<y5!#<t+aQ=H!#a96=!#SL&!#3+-=EQ!}G2=G!|Z0!#D1+!#hE&J!#hE$!vr$S=SO2S=TO2!}N+!|\%S=U!|_B!#=%B!#<o-!&nF'S=V!#<Q3=W!#<Q%=WO2O3S=X!$v>224O1S=Y!#<>+!sl$!$v>55l!#<T$dO4S=Z!%O4;!#8j-=!%3{&=LO2S=[!#8d'\Q:HQ=A!$0?$=UO4S=]!v/%!#<]2EQ!#<M0^!vN8!#<M1=XO2S=_!#N#1=3O2Q=_O3dS=`!#<J/=X!#<J+a!#<J9Z!#<J'b!#<J-!sa$=b!sa$c!#<JS:BQ8n!#<J%9!#<J%dQ!#9g+!#7g&=!%:K%=e!#84&O4Q!$^B1!#:U&!#<G+c!#9J$!$tL9!#<G-K!#<G-g!#<G1h!#=Y+<8!#:s&S=!&_a'!uY<S!#>w&S=j!#<A+hO2S=k!tb9!#<A$o!#<A1!#?Q'g!#?@-l!#<A;h!#<A/m!ti9!#<A4b!#<A0!~HBK!~H0n!s]$;L!#`F4!#<m@aQ=g!$vT$S=o!#<j'!#^G&O4S=p!#31$KQ!{a%J!{a&j!#<j5=NQ=L!$vZ,=RQ!|e'!|F:!#3nE!s+2!s%'6fO1S=q!#3u2rO1S=s!#454t!#45&t!#45$u!#45/!&gB-!sd$!#I`8!t=$!se$vQ!%1/+5O1!#[k&!#`q'3S=wO4S=x!#4U5!#4'$!s2&?!wuC^Q=!%Rl/S=y!wm6!#4u+z!#4u8!#4x$!v%$!#M1'S=|O2S=}!#5$GuO2S=~!#5$2^O2Q=~O3dS>0!#5$0u!#5$'>1!#5$9x!#5$&>2!#5$/uO1Q>2!sa$3!#5$G!#4a-=eQ=[!#4P%S>!#4S,!#3M-5M!#GB+!v[&!{M,}!{MC!#CM$=T!#YP+=wO3S>5O3S>6Q=yQ!#\C$>!,?k2Q=T!#@x-O2Q=yQ5Y!sq$9!sk$Q5T!x^16!|[0!xK&!wy:Q5!%$=FE!|^7!s;/!s2/cO1S>!'6E%S>8!|`->9!|s3!s$3S>:!}'&>:!{y$>;Q5sg02aU!#><+3zO1S><!|r,!s~$!}5,!#>W-!tN$!%#w51EQ!tr'O1S>=!}D$xQ>=!tD%>O4S>?!}?&!va'!'0a%2bGS>@!$kM%=IQ=LO3O1S>A!#>F5!vL+75O1S>BO1S>C!ue/DO2S>E!#?$6!}%,>FO2S>G!$mM1>H!}:G>;O2S>!#ty2=}O2Q>I!|=$!#ty0>;!}:,!#ty9!v6$!}:%!#ty/!sa$>L!sa$M!&fp>!|p;!#4{;n!{f/!#4x'!}C:!&KR$!}B=!%$L&>A!#oP%=}!%$L+>>O3O3S>N!sB,4}O3S>O!%$L1>HQ6>Q>AQ=|Q>DQ>F!%$L%>>!$Hk%!xH%P!s4'!x1$QO9O4Q>!&@u$!%$L&!ya,o!ya&!%$Q0!sF+!#<z7c!#AC%!',7->RO3O2S>SO2S>T!s{/!$Xg~!$Xg+N!#N\2>U!#P9~!#P9@O!t[4V!#P9%h!#P95n!#P9~!#P9Q22p+021p+02!{9$op!$329h!#P9+e!y63d!y6&!&wq,S>W!y6%X!#Pc6>Y!#IxD<6Q8v!}<%:>!$Xj1jO2S>!'-9>!tu$O2O2S>!%pR%=[Q<U!#<j$\Q!$Us+!sh18i!#Hd$>]!ss3f!ss%^!#3F9!v-$>W!#J>/!t},aO2S>!'Q4@^!#Go5N!$<X%>`!#Gr$>a!#4Q693Q;LO4S>b!#K=E8!&PE%>!'`/,kO2S>d!tf92J!y:$!#K=0!s`+iO2S>!%o['gQ99Q<8!sI,!#?K1!t:&!$YMSe!#KD=>a!#@<$CO4Q:!$^k>Q>X!vQ-:!#Bf%O4S>fO4S>gp!&[P$!%%x%>EQ!#;Q4hp!&KJ$Mp+01m!#8A,3i2[2K!$PE$[!%%x'!#6Q@b!|A&!&Vl-!$6`$!#>$&i!%_t~!%_t5M!%6e4!#6L~!#6L7>U!#65%g!#655m!#65~!#65R!#601np!$h29g!#65+dQ>SO!$gLV;K!}n'Q:H!#5`$>!%ya>!t;$!#4^$j!#5S+!}O%!#452!se'!#Yc%S>kQ>[!}D:!#5;$R!#5;0!}+A!#5-7M!#Uw->l!#5'7!}X,!#5$8>]Q!#8O+!#4b61!#4b0!#YN+g!#60&!#4U=j!#4UUd!#4U>l!s>$<U!#]34!sr+>!'D&&!#Zi+O!#mu%MQ>Ep!&Z~$Mp+01l!#4'-Q!%_{'[!#4$&i!%_{4!$X+,1<f0Q5Q!#m]'>m!#m]5!$Q$%>m!#m]%5QO!#m]0!$QI+!sT'!#m],;yO3S>n!#m]+!$Q6+1<Q>nQ5Q!$'M/>YQ!#7%&>!+/j$!#6e2!#PQ2!%Ne$O1S>o!#O2&!$Zj$>p!#Y7/!'XT'5v!#f96!$XC%;cO4S>q!#Xb5!#>k4>]Q!#>E45!$lX&S>r!|t%!#<}+!#9X$s!uU%!va&!%]]44Q1EQ3!#~\4>tO2S>u!v38!#NE2pO2S>v!#NE1>GO2Q>v!'6-2>pO!'6-?!v+$!#N?$w!#N?/pO1Q>wO3d!#{vTHQ9:!#4v%F!#fR$>xQ>!%ia3>^!vi&yQ=[Q=C!#=>$zQ!$ud1!#@R&!#5K+g!#5K${Q5MO4!#Ck3!#4HEO!#4H/|!#4H7!#@r$S>}!#BMF!#F?$S>!$Y<%!}s$O2S?0!tc9!#4i$3!#4i0!#5>+gQ9f!#FD&?1!#4l;l!#4l,S?!#4oKf!#|#1?3!#4r0|!sA$=j!#9<5!#8w6!#@y'e!#@y%O!#@y0S?4!vt-!#FC%?!%Jg$?6!#5O$OQ!{`%N!{`&n!#^35>nQ5Q!#fZ,>YQ!|{'!|E:!#\}3!#\S14!s%Q!%^%$O1S?!'lE3!}~-?8!s959!#4i%?9O2O3S?:Q!'C97?!#\M,!'C1$?7O1S?;Q!'C1$?;!se%<O2S?=!#4s%!uz'77!#3A9S?>!#3D/?:O2S??!#3D2uO2Q??!#3D2?:!#3D@!tU$O4O2S?@!#3D-!s^$?@!'BLA!~J8>{Q>rO4S?AQ;NQ!}5,!yB+!#Z2$!yA=!'Bc&>u!'Bc+?<O!'Bc$Q7;Q>t!'B^%?<Q!'BS$Q!'BN$>YQ?>!$p~$fNQ1B!#HZ}>V!#Wl~!#Wl@P!#5N$?!':--?!%1X&i!#H`5o!#H`~!#H`R3!#Wt5!$?46i!#H`+fQ?4!#H`3!zK?!z:%!#6H?Q8]f0!vg&D!#975S?E!#S-+!#97-?1Q!#7R1!#7#1?D!#7w$F!#7&'!#6+$!#6%&!~H%!{f77!w{$Sg02beS?GfNfFO!%?t$!'<}/>UO2Q1nQ>U!'<}%Q!$|D%]Q1^Q>U!#P/+cO1S?HO2Q2!&Zy%!sq4V!sq&V!sq8V!sq%!si+!|_~?!$mE~!$mEAQ!#aM2?I!|\&j!|\520!|\~!|\T4!|a5!$2t7j!|\,g!#>72f!#>7%P!#>72J!}'D!s+5;LQ93!#>k$>_!#Rc$?!$aV1SQ>{!sH%=[!|2$!$md4!#Bg&!#Db+h!z\$>r!$k8/!~97?!&0C,!#Be'!#D0C!#Fo%S?!'nm,mO2S?L!t49!#D0$4!#D01!#GI'gQ:H!#G8%!#D,;!,Z{+!#QsLg!#Qs=?B!vA%k!#GzC?JO!#GN2!#4O+P!#4O%O!#4O%!,[&3!#3G/?!+V%%?I!#3G6!|m%R!|m4M!#3^27>p+027p+026p+025!{B:!#Zi2!{L4!{;+i!{;&S!{;/S?!#iq'!{v,!,YD&?NO2S?OO2S?P!'vI$?Q!u8&S!#8w%!&b7,S?SQ4>!si,TO2S?Tp!$<j6!w;&RO2Q=Lp!%mt:p!%]Q$]!#X%+S?!,lu&?O!&vD$!'[|I2:p+029p+028fQp!&e=/Qf1!%?''27!%?'527!%?'/?!&s8;27!sW-!%?',27O!%?'>QO4S?WQ?!&s>%28!%?-028!tE%X!%?1%k!'Yy$?Y!%?4+k!%?44m!'Z16?ZQ7m!%714Q!tL3?XQ?YQ?Z!'H\K!%?_,;U!%>u1S?[!%>x1:qf!&tD'O4S?\!%?$_;VQ89Q!%]Q'!%ZT+!%\UHtO3S?]Q89!s:,;VO3!%Ys&!%=;G!uz&;!'RO%Q1^!%YW$2Q;1O3!%<J4f0!#9h123!}S&]!#9h0p+024fSO!%X$$!%<XYQ!'UL4jQ2JQ:hO1S?!}}$_!'UG,?`Q?!%W]'Q2CQ?T!'L_$?aQ?T!'UGI7uQ?`Q?aQ!'Tr^7yQ?_Q?T!'T2_!'SY$j!ul%4!'SY&jO2Q?^Q1T!'R<Q:hQ1TQ8\O<OBS?b!'S,-80OB!t~&?bO<!|ce!&}]1!'R2IQ83Q1BQ?]Q88!%Gh$?]!&}cA!{1%Q1!'QJ3TO2S?c!'QE$?c!'QE/24!'QErj!'Q'+?!#y7&?dQ8=O2Q?d!'Q'+?QQ?PO3eOei2\2_H!u4$\i2]2SZ!s2$]!%B'$!%B%'1012!#ug%i2^1a!tO$^Q>`g02dFS?efN!#8O+2!#8O62!#8O0f!#8O;2!sW-!#8O-2!#8O?LO4Q?f!yA&3!#8L13O!%PT+f!%PT1f!#8F4h!'+d[!z0@!%MZP!%j8F!%k/'?g!sVB6Q:{!%nd&s!'g=,S?h!#8;'?h!#7PBS?i!sh$t!%iC'f!x;$jQ1qf1!t$%!%sv-MS?kf0fXfP!%Kp%!%LV[O6!'Xl$!s6$!'Xe$[!'M:9[!s+$QOB!sV,!s-,!sh,!%MND!t-:R!t-,!t\-!'Np;!sT3i2_3ZLb!s3$_i2`3RD!sP%`i2a3BR!s3%a!'EFmP!'EF78MO2S?l!'E:&!+?v~!+?v~!+?v=8!//>$?mO!'E:8?lO3S?!$Pq$?n!'E:0KQ6W!t:1Jp!'+Y/T!'Dd%!'{RHYQ6If~!,^<'!ta$2IQ6T!#jS/8!/-`$!'{z,OOfvQ3~!+:f8!'QUT!'EA~!'EAP!#K51!w,,!'QY+!x_,!'1E,!xN,!'C+,!s-$1!'QW%!'EE/!sj$M!'A>/!'Bu,!s-$2!'Qa%!'EI:!'B[,!s-$3!'Qk&O!'EM,!'LP5!sT%8!s-&4!'Qu%!'EQ'VO!'EQ6!';D,!uS%!'R#%!'EU7QO!'EU,Q!sq3P!si&:!uf'!'R1%!'R3/!'ET';!u\'f6O3S?oQ!'EV-!'6v+?oO3S?p!'EQ+;O1!sk,8f7!s^+f<!ux'f7O3S?q!sx0R!sC&<Q?qO3f4O5!sw'8O1Q!'FE'\p!|x$!x,/S!s`&=!vH'f8!x,'S?r!#>U'1]Q1>f=O2S?sQ8Q!vC&!'E~+2O1S?tf6Q4zQ1@Q!'FN$?rQ!'F<2a!%j/6a!#@Y0u!%j/;a!sW-!%j/-a!#@Y;fzO4Q?u!%j+%b!#@V0!&h5$!#@V%U!#@V1U!#@V4W!#@V6!'D#=?t!'D#&8Y!%W++\Q?t!%]R0!%YG'?sQ!'Cb'!w{+]!tl&!w{-!'X+&>!zR'f9!w{,vQ1!#5]$>f:O2S?w!wv,U!#]/$1S?xf7!wq1vQ8TQ1TO1!wv1b!wv7b!wv1y!wv<b!sW-!wv/b!wv={O4Q?y!wv&c!wv2c!wv-V!wv2V!wv5X!'K4~!'K4A!#UR+!'K4:7P!'K#N!y{=x!y{7]Q?x!y{;w!y{,!#T4+!+&O$!s%$8;!yj$O2S?zO1S?{O1S?|O1S?}O1S?~Q1^Q2JQ!sC$@!'xt$!/ML'@1O2S@2!#TY'!#b=$1^Q@!'yE-@!&0~-@4!s3/5Q!sd$!#T~J~Q@5!#S5Q?}!sZ-!s]+K!s]+Q8:!sS%S@6g02egS@7Q?|Q@4!s[<@6Q@7Q?{Q@3!sJCzQ@0!{r&@0O2O<!s$%Q@2Q@2!s?'2O2O<!};,c!};7c!};0@8!};<c!sW-!};/c!};=|O4Q@8!};&d!};2!-}B$7E!y>&<O2S@9!sJ-Q@9!}]-X!}]2X!}]5Z!#P,x!#_RF!s+%7!+&%$@:!%x/'!#_]'!#OI$!{<%;O3S@<!#W^Q!#j~%:!wr/=!s3,!#W{$!t-%>!#Ws+!#Vu'fEO2O1!#W}Ti2b5cstr!#3h$b!#3>-!#X4+!+&-'!#9N&!'5I,!#@/$f:!#9N$S@?O2O1!}R$!#XB&!#AV$@?!u;$!s4%f:O2!uC$O3S@@eQ@@!{',d!{'7d!{'1A!{'<d!sW-!{'/d!{'=}O4Q@A!{'&e!{'2e!{'1=O2S@B!{'0B!{'-Y!{'2Y!{'5[!#X2~!#X23?g!#Vd+g!#VdB!t1$pQ?j!#VH-!yz/FO2O1f8!#VRY!ys0!v2'!x|$;O2O2S@CeQ@C!'\Z~!'\Z/Q8]fB!#tz2@DQ9BO2f=!$$@~!$$@,:;Q8~p+01\!$1_5b!#Uq~!#UqR!%n46!#uK8!#Uq'Y!#M12!#?@$Bf!%',&>f=!#3;$EO3O2S@FO!#V/%!wF$2f=OMO6S@!#Ur&V!#|e5_O!'\;'@H!tX1!#W_1_Q:?p+!+SO9p!'\f/KQ::!#wb+YO2S@Ip!#W1'!tT&@FO2S@J!'[l2f!y^%K!#V_/@E!tp%!t+$!'ut<O!t[$BQ3!y%$A!#Vz%a!$A8+!'[~K8s!&dc&Q6!$V{%!$pZ:@!%@r'!&d4'!&f$+!s+%;OQ:@!s^4L!$%a+!&<Y'98!&c%-!$'+8:B!$ST,!st+K!st,!%$Q+g!&gN&!$%S'@H!$&=@::!uD'!&iW%!+g%5!sp&J!$&U'!'#]&O4O4S@!w;$BQ4r!wK8!'Z{L!&jv4:BQ!&jP@!{}%!,t9%f?f!$sy$@N!yT%O!vA,8nQ!&jX$S@P!w+3:G!%$$/!xD,!&i&1:L!&?U&!&hOA!}|2YQ@NO!'%0/!xa+S@Q!$,O&C!v_&!&hK6!%%0'!'Wp1@GQ!wDB!'Wv/!sR'!&}i-@L!'FU$@R!'Wy7@S!xC;!'W|@!w+/:IQ:JQ!u`-!$FA$!u_==!tp4!'Wf:@SQ6>Q@R!'Wf?@RQ!&zA4@O!'WfM!,ok%fAf@!#]/'!'Wd~!'Wd5F!#<h3TQ@DO2fA!#<h~!#<h,;BQ:;p+01`!#<h5f!#<h~!#<hR!$hj2p+!&Qv4!u?$!#<h+]!}j3\!x`&F!#<p&fA!#3a$U!#<h$V!#<h'AO2!wL$!&R$HD!&O&&Q8i!&+7%!$9b>!tj$!#3>+!&&}'!&$T2<6Q;G!#4;>@U!#5i$W!#5i,!&M{&:E!&M]-!#9z8;H!$>v,!$=b51jO!$=b0!$Y1'g!&R>+Q!$=b:cO!$=bN;!+FT,!%Ve%!'lb5!sX/@V!vb-!&}^&!#4=&FQ6!xr$E!#4>%e!#ny-pB!'V$G!,nw%f@f?!#3#/S@X!$u6$7~!#OC&oQ5RO3S@YdS@ZQ@Y!&Ew%5R!sD$!t4$!&u32!t7-!+3~&CfB!t7%S@!'#@$@\f0O2S@]!&t>,f1Q1o!&u:6!xu$1oO2S@^!&u:-@\!tS/f0!sJ&_!sz/0Q1NQ@[Q:]O2S@`g02fKQ@[O1S@a!t8/@`!sd&b!t0%;=Q!&az$!#uW/f!+5?&EfD!#mU&O!$]2S!s%~4Q2!$^&9!s$mS@cO2S@d!+hA%S@!#U`&!s9$O3S@f!${g~!${g&<yQ@TO2!#Xh%!#9H~!#9H$=QQ;!#W&$!%[o~!%[o~!%[o?!#9H1`!{O&!+=>&FfEO3S@gO3S@h!~$%i!#9K'EO2!wO$!#9K5!%j07!%is@@hO2S@j!#7F-9fQ=@!#8=0!%]D4!sy9!uU'!#tO'!$L{+:!%ggF@i!#7e3!#73+JQ6!-8c$!#73%!%gI-!#4T'j!#4T%1BQ1Nf0Q@c!#4}$!#4Q,!&hd&@g!#Ak0kg02goS@l!wQ%@g!$wW'BQ1NQ@k!ss,!&OJ&!#6|-fFO3S@mO2!tP/Q8:!tQ>fFO2S@!%Am,S@oQ!tN%!su$!tM/1^Q@!+;-,!tZ5N!#lf&!t$$G!uR/!t//p!s`&!&wg&0!ti1@pg02iRQ!sN$!$:l+0!#b#520!#b#0q!$:l;0!sW-!$:l-0!#b#;!x^$O4Q@q!$:l%1!#b&0!%$k$!#a`%d!#a`1d!#a`4f!#a`CG!v]0L!v];r!v]&!t&$@r!s1,!s<,!wP2NO2S@s!st7!s[$!tb3!#c82f5Q7ZO1!$M75!&eY$!&eb';TQ!'+Q$!&eD@!$MP'2!$MP+!$M\-!#d4M!'+i]6O2S@tQ89Q!#lK+!s}_@t!'%/03!'dN$3S@u!$O53!$?Q[@:!'&cG@:!$?N+!xP$!'&]+!&f'J!xY'p!}[&2!$Op$!#nq$vO3Q1qf3!-O-/oQ1^Q;!zi0wO2Q1qQ@w!y~6!#hd-!$PY91m!#50%W!s-&SfR!#LV$!-bR$@!-dS%fRO2S@zfFfGfMO5!#iE,I!#iEKV!#iE-!#5N,@p!#59$!#46'1!#4661!#460{!#46;1!sW-!#46-1!#46?KO4Q@{!#46%2!#4612!#46,e!#461e!#464g!&qR\!uF$!#ns1!'7O2!'7_32O4O4S@|!&pif!&po-yO2S@}!#wa$!#wf'8!~$g!|y&!'3{&S@~!&opB3O6O8SA0!|iH!'4/'!yv%=!yv%?jf!$YT%SA1!|&4U!&nu$@zf:fFO4!{H-!$+nS!s+$>!s+/!#r_%!s4%P!sF4!$HU$!'s3&@X!%:6$!#P+:@]!&n}0!#OI/@^!&n}-!#O6-@_!s]/0Q@`Q!#No,@b!s^%;aQ;bQ@eQ;^Q@fO1Q9NQ!'qX'!#KA|=QQ;BO2!#v/$!$tg~!$tg/L!#_:2A2Q;C!~4%!#KX4k!#KX~!#KXR!$l26!#^11!#K]$!#KX+b!#8J2a!#8B%KQ@mO3SA!#VN$A4O2Q@n!wS$MO6SA5!#J25!%kx1!%E^'!%yJ5!%y5@A!#j6-!#q'$!%xg$SA6!#Ka,lQ!%w,O!#Ka+SA7!t'&SA8!%6>&!%qjAA!%6p,!&7m&A9!#Kj+KQ6!#Kr%!#Kj$!%c^'Q9SQ!'w{1!u<AA8Q9V!ta+!t2'SA:!t5%9\!t58O7Q9_Q9`Q!'umU:E!%Z\&!u{$W!%Ij/!v''=f!sH&!%Ix'!%L,1=jQ>j!wJ:!#ME,!$KH&HfGO3O3SA;!x[2!yC'<U!%ID-SA<!%L<9k!%O8,!#bc5!#K2$!t-,!&%>+g!za,SA=!#bf;!/a]+O2SA>!vd7!z07!/aZ/SA?!z0+@Q5LQ<8!#yC=!vS4!{$%A;!#s70!&%k&AA!zE,L!y6&K!y6&k!#s75!'uD2A5Q!ysBQ9rQ!'qw'!sR'!#qE-A7!']+$AB!'^@7AC!zr;:2Q:3Q!'oE:!xb/A=Q!wC2A@Q9V!vh+!u|0!#sS$!u{=!#sS&ABQ:6Q!'ny3ACQ6>QAB!'ny5:8Q!'nc%AB!#sH5A?!'ncGe!y3/!'n`~!'n`0>VQ=QO2!&8_%!#<@~!#<@$?CQA2p!%;H~!%;H~!%;HC!}X2!%H{,!#<1$fJ!#58$!'E~$AEO!#`X&JO2!wL$!#r};!%OB->y!%-w,!%Cb7!#3E=A!'Db1!#s_'>k!%<9J!t+9!uy'!#5:-F!#a&'V!%LZFA!'BQ,!#9L'!}y'OQ!'jU$!%=&6!#q7$!'jO>d!|n4SAG!#n1$!'f{O!/f1,SAH!u\%If0O2SAJ!#pb0!'fv8!v1$:OO2SAK!#pb-AIQ:Xf0QAHQ:Y!s+$ZQAH!#RL+4!#RL64!#RL/AL!#RL;4!sW-!#RL-4!#RL?NO4QAL!#RL%5!#RL15!#RL,h!#RL1h!#RL4j!#RLB:\Q:_Q:`Q!'e%<Q!'dz2!#^@3!'Dj':!'h:$:n!#^B3SAM!#S:I2!'cs%3O2O4SANO4SAO!#SDB!#QZ-!#RQU!'d,$!#Sf$@}Q@;O3SAP!#R_&AQ!'DoY;ZQ:zO7SAR!sg,~!#\rLi2c4__x!{B%c!#SC0!s%%n!'_|%SAS!#]>-3!$Jl&ATQ1Wf5Q;\O2SAU!'`U%3O2SAV!'`X/!$VK-AW!#]M$AW!'`X>!#]S1!s+$c!#T['!$gD&24O2SAX!#6m%XO2SA!$A>2!%/W,2l!#{}%AZ!sb$fLfMfRfjO!,^U$!#UH$!'`cS!s+$!'`X4A[!#3,-AH!~}&\!#{W1^!#9d$!v=-]!'^S&A^!#Wk%!s9$O3SA_!#xX~!#xX&?SQ>VO2!%|I%!#T=~!#T=-T!#T=3`Q?Cp+01m!%I~53!#?:~!#?:R!%Aq6!%Ag7!%A-4!#?:'!%Ai,!#?B$fN!#?:$!0/&$AbO2Q@s!w\$!$32G=CQ:!'8C%;M!&+H1oO2SAc!#=H8?U!#=@&;NQ>c!#M`1!sX199!#LX%d!#>,-p!&%e%AeO2SA!#UV@a!#@C0!&N&'?KQ:FQ>!,Sd?!tU,!#Qg$SA!-c/+20O2SAh!tJ9!#;/$7!#P<0!v;+nO2SA!+pO,>_Q>]O!$4-=20O!%JjTj!{O/jO2SAk!#B2,>~!'0t7!#B2/b!#B2+:>!%O0%!#B2&S!']]%R!#B2$22!#|6/!%8|^!'Uf0!#=?4!'zB'lQ;U!#tY5SAlQ!'Zz33Q!#<t$m!#<tB!'Z&D!#=>D!#<[^!'YlF6O6!#<p$SAn!'YnM!#<m&B!'Yl4BQ;[!#<y%!~i$!$m3%f3!#<G$!#<y$Q1Wf6!sL$^f3f4!${B'f8!#<F4SAp!#<O@!s+$!'Z%%AXQAYQ!#;w&:!#;y$O9!#;w,!%4VU!s-$!'Z-HAG!#hj$!#IE:AJ!#j/0!#Hn/AK!#j/-AIQ;]!#H[$!#=3,A\!#is-A^Q;^QA_O!'X$,AkQ!'W_A23f!'W_-!'T?ITO2SAqO1SArO2SA!''o'SAt!&#T2Aj!&#3&AtQ!'Vh$!#3I'Q!'Vh,Aj!sT&!'Vh5!0#s,SAu!v`&!uD84Q!'V^VUO2O1SAvO2SAw!wX'!'V^5Aq!'V^$Ax!'V^-;vQ!s\+!'V6&Ar!w:,5L!sF,!'V6&As!'V6=Ax!'V6$Q;wQAq!'V1/23!#6D&uO2SAy!ub,fF!'V1$AuQ!'V1@Ak!'V1/!wf'!'V1&Ak!&'f$AzQ;{QAk!&'f04tQ!'Uq&22QA!'Uq+;}O5SA{!vx3S!%Ez%A|!'Ue+A{QA|!'Ue~!'Ue,A`Q?CO2!%~9%!#D@~!#D@-U!#D@3}Q?I!#=:$!#D@44!#D@~!#D@R8p!#DE4!%_-7!#D@+k!#D@2!%_6%fTQ2QO3SA~O3O2SB0!#\K'OO2!wZ$MO6SB1!#AX<!s+$=jQ:>!#>m$<!&lZ$QA!+_t1SQA!#li%;FQ>~!#D%$!#m50Ag!#Cp2lO2O2SB!+c[?A~!#Cm0!&mx4!%i+%SB3!#BN+O4SB!#D%B!#Fa%SB5!#D%+1O2SB!,%u9!#D%$8!#D%0!#G1+g!#Fs+SB7!#Cw;1!#m?-B8!ti9!sc%A!/+>'B9Q9VQ?K!&mi/!tr7B0!#C`,!#G'$SB:!#Cc+T!'U[%S!#Cc%3!#l''<@Q!'SS1!v_/B7Q!tz2B9QAs!ta+!t2'SB!xG$T!'Hs%!t54O7SB<Q<JQ<KQ<MQ!'Q[22!-dJ&Ay!'Q[3!#7v$4xQ!'QK0Q!'QFN>kQ:F!{/&V!{/%!x\,!vn'B!#L2&M!uU$!&CS4B!,0F3m!x<%!'1~EUQ2UO3SB!'1y0!|9,Ad!y],O4SB!-}TB!}N&SB!-}T+2!tZ$A!tZ9!{'%9!{'2!~'+g!}u,SBB!{'<2!{'0!-}}?1!#L#,!&Dx8VQB3!~78!vb:!#5G$B!'1r$BD!sp,!~\&SB!&oA%!'Py$UQ!'Q3$T!'Q3&24!'Q33B<O2SBFf0Q<]QBF!'Q-,B1Q!{9BQ<aQ!'NV1!|HA!v?>k!'NV&BG!uK'!|s6!t]&g!|p:Q<iQ<jQ!'Lk=!yl/BBQ!x/25MQAw!wZ+!vk'!vi&g!vi'!vg$!#y-5!&E9$Ae!'3p$BHQBG!&o;%B!/S>2QAeO!'LX'BGQ5YQAe!'LX1k!'LX1Q<pQArQ!'L2AAv!'K^+BI!#D#-!w7+!sR,r!sR-JO2!'7n%ArQ<vO3SBKQ<xQAr!'Kr3BKQBJ!'Kr~!'Kr,A}Q?IO2fP!#Az~!#Az3V!#Az2BLQ?Mp+01o!#Az55!#Az~!#AzR!%vA$p!#B#/!%z/7!#Az+lQB!1`+'!w/$2fP!'Km,!|BA!#5K@!&C</B!|mUQ<~Q!'IT1!t]AB!-pZ&BIO2!t::!'6~$!~%6Q=6Q=7Q!'GVU>]Q>!,]Y%=D!&J^$BNQB!,AA3B!'22%BOQ<9!tm$!&Gl/!u9%@!#<S2n!}Y%P!w3:!#<S,VQ2XO3SBQ!#<S/SBR!#=`+A!#;0/!t[$!'ftB!#>x%SB!'ft+23O2SB!'ft>2:!#<Y0!#?U+g!#?G+SB!'ft;!/uZ$!#<Y'!'R{Km!z43YQ5LQAd!$6t7!#<W=lQBQ!#<W$ZO2SB!-s1'!#@3%SB\!yj,V!yj&U!yj&5!#8m8<uQAv!'GK$BIf0O5Q=OQ!'EA~!'EA%BLQ?MO2fQ!#6C~!#6C3W!#6C3]Q?Sp+020!#6C56!#6C~!#6CR!&,c,p!#6H&4p!#6H5!#6C+mQBZO2Q2[!w-$MO6SB!&Z%&!|n/BWQ!{12BY!zD0!&UP4V!#Wm$!&1F$B_O2SB`O2!{8+!zF%SBa!zIBQ=XQ!'CI=!#4]-BOQ=[!#4L%SBbQ>ZQBS!#mg$BaO4SBc!t8&^!{[:Q=`Q=aQ!'ASU>cQ;N!#6G%k!#6G%dQB!#Oa3BP!~<&e!~<'!&:'/!u=%!'Vt3o!~u%!sk'!~\5@x!#671f!#7D+B5!#4f+!#plC!#8\%SB!#pl,4O2SB!#pl?;!#611!#96'g!#8},!#6-:4!#p_Un!'A5OW!zH0!$mi$Ag!&lbBQ@yO2SBj!#6?'!#9t&O4SBk!zt%W!yb&V!yb&6!#6?5!'@x2B^Q!zGBQ=uQ!'>M7!{:%!s2&R!u5B1^QB!14k/SBl!uB6!|+,m!tc&}!|+;>0Q>1Q!'<WI!{e/BeQ=[!{T&SBn!{W,!zf/5M!zf3!w+-}!w+C!#L4$B`Q>5O3SBoQBl!#L4&!0}H2QB`!#8--O2QBlQ5YQB`!'<I-!vZ06!x+0!vGAQ>;Q!'9:'!sR'!'4&%!&z_&B[!&z3&Bp!&{a7Bq!wK<JQ>KQ!'6h@!w%;!y><i!#U>6!wT;!$Gl$!wS=!$Gl&BpQ>NQ!'6A3BqQ6>QBp!'6A5>PQ!'6'%BpQ!'6'7Bj!'6'Uo!#E<%YQ2b!%0A'!'5u~!'5u7Z!#?>1QBL!24>$!#@j~!#@j1[!#@j3rQB]!#7+$!#@j4:!#@j~!#@jR>p+02=p+02<p+02;p!#k?94!#@j'21!$8&20!xw&ZQ2eO3SB!0]u$BtO2Q2h!wS$!$0<GB3Q<!$/3$!|u$!$0<-26O2SB!%I$>!tg$!|s,=[QB!%&;$A!,7N9;!#L4&v!sm32!#>UBBs!#>U/Q?L!~gB!#<&4Z!#<&/w!#3-6=DQAg!#?DG;M!uA&x!vO,7O2SBy!t`9!#?D$>O!$12725O2SBz!s`'gQ=kQB5!#?Q?7!#?QT21!#?Q=Bw!#95$U!&Y17!sP0tO2SB!/sR&Q<V!#;T%O!#NH%ZQ!'4{$Y!#6T%9!#6T,3i2d2K!$LL$d!'4{In!{P&XQ2^!#5I1SB|!$K:%!->l'T!xd&=LO2SB}O3SB~dSC0QB~!$&b%B}Q!$&b'>@!%>t=!vQ&!tK$[!s-&WfVO!&&D%SC!#?q$C2f0O2O1SC3!%?'1T!$'W,!t8/!v[$!%{@%C4!$ML-C2!tj2f0!sO+5!%?50C1Q:Y!s+$ZQC!&Sd,?!$Mo6?!$Mo/C6!$Mo;?!sW-!$Mo-?O!$Mo>YO4QC6!$6X%@!$Mo1@O!$Mo'23!$Mo023!$Mo325!$Mok!uU$!$7P4j!%,4,!%,'E!$Md<:q!}X$!$MW~BQ86Q89Q!$MI'!src:{Q!%+eK!&DcH!,/j/!%+3Q?j!}m%f1Q1^f!%qa&Q1qf!&4}+Ao!%+@$!,-zF!%'o&fcO2SC7!~'3!&,u&hQ36O3SC8!}}%9fWfXf^!%'f/!$LzjC:!~`2C1!~/+;!~/$g02j5SC<!#3-0!u/12!u/&\Q2i!%Ie&TO2SC=O1SC>!#3H$!$N0+Z!sD&?!$8o%!|Q$!sE%C=!s:$SC@!t>,C?O1SC!,}6$!sS%g02jPQC=O1f0O4QC@!$8r$!%/n324!tg&^Q2p!#5l&BQ1Tf1O3SCCQ;!$O/&!s<$O3SCD!$|K~!$|K/!#DU$`!#DU2CE!s@&\!s@4FO2f[!#FC~!#FC3a!tR4G!s@&]!s@2p+02:!#FW5@!#FW~!#FWRDp+02Cp+02!y4$Ap!#Fk9:!#FW+!}[4!&BV&`Q2sO3SCH!yl%!-g/'!wh$2f[OMO6SCJ!#C&<!s+$BgQ>!,,l$QB6!#F^1<O2SCK!#@y=!tn$!}}%L!#Fa'!sO+!#G^%SC!->d$B!,lQ9>!,-0%CN!t%38!t%%O!#C99!v5$CHO!#Fu/B!$0P?!#Fu7`!#Fu-CP!#Fu6?LQBv!#CH$SCQ!#_>B!-5Q%C!/ba+2=O2SC!/ba>2D!#Fx9;O2SCT!s`'gQAiQBx!tW%U!#F{;=!#F{,SCV!tv9!#F~47!$$p&C!%`^&SCX!sN0CPO!#KN/<!-Q&%CY!#aB/!t17CI!vn-!'<p,!#dz%SCZO4SC[!#GN+`!'HF%!0|j%2?!#Yl'!%&-4!w[/CUQ!ui2CXQ9VQ!tr'!t2'SC\!t5%!uy&!'uk0>CO1SC]!%YB'C!y4$_!t_8O7Q!,zX1>E!,zX&!%&oYCZ!vC$S!vu&WO4QC!%v?3CO!}++CY!{e%z!sl1!/^2229O!#PVA!#3c$aQ2vO3SC`!|l2!$>W3!|lDa!|l-!|i7!{6+O4SCa!|iC!,;G%Cb!|/,>O2SCc!t`9!|i%E!|i1!#5%+gQAcQ!#4M$SCd!|\<>!|\0e!ti9!|\58!|\+!0A$'CgQ5!'$I,=D!s=&h!#4hD!#8S07QC`!%+90!#4Q%SCi!|P,aQ!zo%`!zo&@!#d{5!%+92CJQ!{~'!{T:!'yFH!s%8!+'G99l!|u,j!%cF,CkO1!s$ASCl!'CL%ClO2O3SCm!,zJ/!+`=-!st$!+'H8!tD$!'y9+!'Cb$!s/$!s{%nO4SCo!#3x%!v='!%-|-CW!$yY$CpQ!,y-7!#3O-qO2SCr!#g'1Cs!#3`:!'DT-CmO2SCtO!'DT0C_O2QCt!'DT2Cm!'DT@!uG$O4O2SCuO!'DT,!s^$Cu!'DT;!}\/CdQ!{w2CgQ9VQ!{8'!zL0!#gs$!zK=!#gs&Cp!$DW%C_!'w]+C!1KD$!s?+4}O3!#h<1CsQ6>QCpQC^Q9{QCq!#h<%CnQ!,xr'CqO2O9O4QC!#hD0!x5&f!%12F2:!$:v&!,xg~!,xg5d!#G43vQCEO2f_!#Hc~!#Hc3e!tU4wQCG!#6$$!#HO4D!#HO~!#HORHp+02!ty$Fp+02Ep!#HY/@!}2$!u?$!#HO+!#6z3!&aG&dQ2|O3SC!%Wy$Cy!#HO'_O2!wZ$!#h/GCMQAc!#>#%z!#HO1@O2SCz!#8e=!tn$!#8R+=[QCN!#Dm08O2SC{!tL7SQ?!,Mc%C|!sz3<!#>dBC!$#k0Q!#fT+!sZ8!#>W6dO2SC}O1SC~!#>]=B6QChO!#h?FA!'y4%D0!ut,AO2SD1!tc9!#>Z$H!#HE9?O2SD!uy+g!#FZ,SQ=!-k}$SD!$${@AO!#hPT;!#>r&D4!ux'9VQCRO4Q!#n$?QCy!vR,Ah!#D=%!#6x&dQ2!,yS+!#9q2p!&V1$Mp+02C!#hY0e2K!/6+$e!%6#<29!#5c-SD5!%5zT2<!#Z-$D6!uq%7f0O2SD8!%5uF!vF$:OO2SD9!#gO-D7!%5u$D6Q:Y!s+$ZQD6!#g++I!#g+6I!#g+/D:!#g+;I!sW-!#g+-!1@/%!#g+9cO4QD:!#g+%J!#g+1JO!#g++=!#g+1=!#g+4?!%5ux!%5B,!%4if!$vQD!%3g-!sH9!,o&g!'3E,!sS??]!#f07!$wTU!vs0SQATQAUQ!%4i4!{]$;O2Q1qQD;!%4deIO2SD<Q3T!#:T2!/=|&rQ3Q!#bh%D=!sX$fafbfgp+01@!%4]wD>!}m/D6!}e&?!%4]52>!v1&@!%4X&DA!#dO%!s9$O3SDB!+&s~!+&s0h!#[Z$DC!~t/DQCvO2fc!#BQ~!#BQ3i!tX&E!tX/FQCwp+02B!#BT5H!#BT~!#BTRLp+02Kp+0!#5|%p!#B^/!#dC,!#BT+?QC9O2QC7!w1$!#B$HNQB!#\}$!#=]+9O2SDG!#B51DO2SD!0F;A!#>?$I!#B8-|!#V<1!se1B!-Tb$SDJ!sp3@O2SDKO2SD!'Vt9!#B1%8!#B10!#a'+!#>m8!#B15h!#YbABzQC!0rpHB!,l@%DM!vU,EO2SDN!t]9!xG%L!#B'9CO2SD!#fE'g!#@Y,S!#]|&SDP!#B'?E!#B'U?!#B''!,l8-D0!ti/:O2SDR!sr?C9!v_-hQCR!#B8-h!%5f%!1Lw%2G!#Aw-!#?T+L!#?T6L!#?T0S!#?T;L!sW-!#?T-L!#?T?fO4QDS!#?T%M!#?T1M!#?T,@!#?T1@!#?T4B!%yq\!#;P0!%7J+!%7:D!%yNE;VQ:t!%y8$!,jv'!#>l'!%5|l!#9x$?cQ:OO3Q!%5:N!#<y$!#<W&:!#<Y$!%5:ge!s+$P!s2-!s8+012e!#<_%D5!%5:@D8!%5:=D9!%5:-D7!%5:$D6Q!#=h,D?!%5:-DAQ;^QDB!%5:-DIQ!+{W,!%2t7H!%5:VeO2O1SDTO2SDU!%57'DV!%571!~g%!+{}%!sD%!%3<1C}!%3<$DW!%3<1!s}+!%3<&C~!u<,5L!sF,!%3<&!tp%C~O2SDX!%3G=DW!%3G+C}!%3G0GQDQ!%3<,YO!+`|3DIO2!+~F+!uV-!%3%&DI!$qV$DYQ;{QD!,>^'!%3%4GQDY!%3%0DZQDX!%2j+!s5$!%2j~!%2j,DFQCw!2h[$!#B8~!#B81j!#]c2D[!s@&f!s@4\p+02C!#BL5!1cU~!1cUR!#:#$!#BQ1!#^11!#BQ$!#BL+@!#JL2!&~O&iQ39O3SD!2e1$D^!#]z'dO2!wq$MO6SD_!#?1<!s+$CRQB!/|>%DR!#Bk$D!&\M3D!$#%+D0O4O4SD`!#uJ2D!0a=22A!#=w$a!#>F9!uL$D]!#B81K!#>z@!#B85i!#B8BuQDPO4SD!1#E$Dc!#B>B!#{~%Dd!#?q+FO2SD!%y~?M!#B>0!#FB+gQBy!#Ew%SDf!#A{;!1h&+O2SDg!ti9!#A~4@!$FU0SDhQ9!$o},!#cE%SDi!#F4CD^O2SDj!#Ef1SD!-g>,iQCr!#B8$!{/%H!#s}D4!#s\6!s8'!,Td5Dl!s95m!#sM%DmO2O3SDnQ<AQ!,b^:!sg$!sM$oQ<cQ<dO5SDp!$#w/!xp/DfQ!w32DhQDUQ!vO'!uu'SDq!ux%!wC&!,B:3>BO1SDrO1SD!+z&+2SDt!vO8O7SDu!#sE/DnO2SD!+E92CrO2QD!+E93Dn!#sE@!ug$O4O2SD!+E9/!s^$DwO3d!%7h4H!#:@&KQ<m!%7h0D!y=$!%7h=Do!%7hCCbQBz!yq%CT!#3n%!$c~3Da!#3n+!&21$DxQC!%]K0D!%\f22B!|B%!$Q39!$%q-jQ3=O3SDz!#3{1S!|#?!#3{7j!#3{$SD{!#3~<!~U%SD!~Z&}!#3~B!0oE%D!+FQ+2GO2SE!+FQ?N!#3~/SE1!#7e,gQC{!#7W&E2!#4%;G!#4%-E!-@-:!#4%3A!#4%0!#3~0!uB&E!#7zE!#:|0@QDzO3O2SE5!#7i4E!+Tk&5p+01j!#yh&!0|b$!}V%!%8z&I!%8z3DuO2SE7!%8z$E7!%8z,D_Q!~='!}f:Q5!,c&]!s2&y!#5$'E!+F04E!+|J3SE!+|:&E!+|:$E;!,c4;E!+|00!,c#-E!+|0-9Q@!,-7&!%r&%E<O4SE=!#5vM!y$>@!s|%2SE>!x$'!#6I3SE?O4SE@!#6L8EQ!#6</EA!#6<9!#69/E;O2SEB!#691DtO2QEB!#692E;!#69@E!+H-'EC!#69-!s^$EC!+TL>!~@/E2Q!|X25!#AV&!#3J'fO2O1SEDO2SEEQ!|9'!{J'!{H%!ux%i!ux&I!$2C5!$p@$DK!,,q+E<O3O3SEFQE>!$pK%EF!~V2QDK!'Ce&2QE>Q5Y!si$9!sc$!#L%%!x=&!$pC+D_Q!x#'!w`:!|6CE!|#7!s82!s/'!/?c%E!/<0-EH!|55I!s95J!|H'J!{K%K!+]P81OQ!sd$!|H,!,,m-!t:$!|H,1OQEGO1SEL!|P&EL!t'%MO4SEN!$x55!#GJ7!#G5;^QD^Q1a!us$5!u=%O!|[%P!#GE/D!+^='E?!#Bu&!#?{5EQDrO1SE!/?F+2SER!|]HKO2SES!|]2EAO2QES!|]4K!|]BN!|]+T!|]0KO1QET!+^'D!#>?7Dy!+\w$CSQ!#<L$!}/?!w5:!#:a$@!#=I-SEUQ!}@4SEV!}C+R!}CJj!}C-M!}C%WQEP!}C'W!}C4jO2Q!x]%QEP!}C$j!yy$M!$zc$D^!sD%!%Gt/DT!%GtB!#3a$X!#n^$EYO2SEZ!%Gz@DT!%Gz+E[!%Gz'DT!%Gz$E\Q<xQDT!%Gz3E\QE[!%Gz~!%Gz,D[QD\!3=+$!#W2~!#W21k!#Vp2E]!s@&g!s@4!yr$D!#W25J!#W2~!#W2RNp!#W74!$6B6D!#W2+AQE5O2Q3@!wE$MO6SE_!}dH!#5I:E5!{?$SE`!#H^1!#G[%EaQ2MQ!}8D!%H65Ea!~r?E!$Sf&EZO2!~O0SE!#U}$Ec!t@%!#@04!#6Q0d!~q:Q!,jD1ER!,jD&!%HrYDPQB!,iJ%CK!#MW$E!$tZ3Dy!#MW'E!#Qn$EeQD!#qL0D!+Nh22C!~N%!&'<:!-eE22A!#Me%!2s1&gff!$rw'Eg!x@&h!#K]/i!y-3!#M{Fk!#ZxA!#LL'O4SEj!#MuB!#Q4$SEkQ!#Mu'HO2SEl!t`9!#Mu$O!#Mu1m!#Ql,gQDG!#Q^%Q!#Mr:H!#Mr/n!ti9!#:74B!#:72oQ5LQDJ!#QcCEgO!#Q73Ep!#E$+kQ!zp%j!zp&J!#:c8<uQED!%Ia$EZ!$PP,E_Q!|#'!{`:!#M@D=rO1SEq!#C<4r!#C<&r!#B7$s!#C<04!#By,!,S\%Q=vQ=wO4SEt!~[<!s8&1!#c]5!#4;2!/Cc0Eu!y~4QE3Q!~~%!uz%!+S~$!~\6SEv!#B20sO2SEw!#B22dO2QEw!#B23s!#B2At!#B2'x!#B2/sO1QEx!#B2>!|45!{8/5M!{8-!zk2Eo!vM0!}c5g!$eA-E!$@A$!zo'EpO4SEz!zC,!vW%!zCB50QEZ!%=_$E{QEu!#Au&!2r#2!#7k$!x%-QEuQ5YQEZ!%=_-!xL06O5!+n@%E_QEv!#v|$fjQ1!+n@~E]QE^O2!#O^$!#@G~!#@G/l!#@,3|QDDp+02E!#@01SE}p+02K!#@3~!#@3ROp!#@84Ip!#@85!#@3+BQEgO!#or&fO2SE~!w;$MSF0!#<U2!#;d-!#:B-?E!#9S-!|B?!#3S;y!#:P6!|m0!{wI!+my%!za&f!za5!w|'!uTM!u&8E]!#<G7!ur??E!#36??F!~_0!ucO!$0l'N!$0l6N!$0l/F1!$0l;N!sW-!$0l-NO!$0l>hO4SF2QF1!$0o%O!$0o1O!tE%3!$0r%!$0O$SF4!$0u+B!$0u4D!$0u5SF5!+]XM!+]=,!+]$g!'5x4!%0[E!$1R'!'46$EOO2!+\zX!%-z&@>!&9}&!%//&!sz%!%-_<!#E^+!'FV&tQ3W!%+I&!~T$oO2fdO!+]'`!$2w$3@QE`!$06'E~!#8p~=QE|QDDO2!#<:%!#8p~!#8p-m!#8p2F6QDFp+02F!#Qz5L!#8m~!#8mRPp!#8r4!$E^+!#8r,!#8m+!%3#3!#r{&lQ3A!#L3%F7!ya+gO2!wW$!+vGEC|QB!#N>%C!/Z_%E!2313Ef!#N`'DJO4O4Q!$a<1!#Kf&!#N]+!,$+$F8!#7^2;!0I+,!#OJ1!#8&2|!#9y5!$DWD!,{P%F9!#MH+IO2SF:!t49!w@%P!#MH/!#QZ5!sY/D!&+4,DR!#Qj%!#Mc;IO!$DWTC!#M`0!tL1!+yo$DMO4!#;cAF7!#;c7!#:o$l!#:o%!2_:%2K!#:o5?Gfkf_O!,'W5E]!#:y$E]!+w66E!%4z%!,+B?E|!si&|!si&SF;!sl1|!sl2SF<!#4u}F6QDF!3l`$!#4u~!#4u1n!#KA$F!+6P,SF>QD[!~d$!#4x5!2js~!2jsR2Qp!#4}4!$S]1!#4}$!#4x+!2js22!'z3&mQ3!'c`%SF?!#4x'hO2SF@!w]$!#4{ED0QC!,'z%Cc!#4{$F!-nE3F8!#4{+!%7p$D!&E%0!#3A&!#4{+E!}s/!|s2@!#3?-!$p'?QF6!#3?5!#5$D!#7E$SFA!#5$+J!t];!w@%Q!#4}1l!td?DF!#3,,T!#8/&!#4}:J!#4}UD!#4}>!vz%Dd!#8^CF!'o5,!#8^,!#4}$m!#4}%l!#4}%!2m9,!,+}5F!1P8%F>!,+}<o!#?G3B!#4>1Q?Gflf!3<,%F;QF<!#5>6F6!t:&6!t:7F6!s{3!$az~Q8]fr!uN4C!v-$fm!#5O~!#5O3s!tU2QF!$VY$!#5I5R!#5I~!#5IRVp+02Up+02Tp+02Sp!#CW9L!#5I+IQD=O2Q3T!w'$!#4uFdQC!-t7%DO!$ab1NO!|3?!t=$!|5,=[QFA!#59$!%849CT!}I4p!~D%!#3h43U!#3Y+!#bv@F!,:{,D2QE!&oDHCK!tZ-!vq$!#5<@V!#5<0!s]+M!vA@!{S$!#5F'zQF9!#5F?O!#5FUI!#5F=F=!vy1!#:N%!$Gd/!t$7D!/vk,CcQD~!#5T,22!#5T$21!#5T%Q!#5T@B!#4@%B!#5T<p!}U3!#4T1!,;P$Yp+02Xp+02Wp!|&:Rp!#>f9!|4&!#>F'!+l,&!3Z=&q!,1'/3SFDfp!|b,!1=m2!se-3Z!#?,&!'9T+pO2SFFO2!uT&u!uT3!s=%q!#Bk%G!s@0!t=%@1O2SFHp!#Ne6!xH&G!,<$&!%Rp2!%1=-!|q+!-XW+FE!%UD$!s=$!&4u6!&|_1\p+02[p+02Zfop!&_L-23f6f!#[|&!vG1F!#NO%IO2!$_]%1^QFF!uN&J!#X+'!w%,Mf0O2Q3_!u{+!14?2!x+'fv!s-&r!wy1!{i$!&j;&!,5E32LQ!+_m$!+O%$pO2O1SFK!$7E&FKO2SFL!sR+2JQ:iO1SFMO2SFN!#Yv&QFLQFH!+_VLFLQF!0N6$BQFLO2QFNQFH!,4zd!#fc$!t$&p!xM&FMQ@1!,4zRiQ@!x0'!v%$<OB!+_1,2Y!#b:6Y!#b:0O!#b:;Y!sW-!#b:-Y!#b:>23O4QFO!#b7%Z!#b71Z!sa$!+W/'rO2SFP!sJ-QFPO!$lJ+N!$lJ1N!#bS4P!+W/^!'g=4!#bU,!#aa@3Q!'fW+6!#aj+@;O3O3Q;V!$lE$!+^~I!#am4!{_%f0Q@vO2f1O2Q!+^n+!#ab'!{u+{O2!$QX$WO!+W{e!+^p'!|_1!+^{$!~x$1O!+^W,!}Y-FJO2QFFO2QFIO3eQFEfeO6O!,#P$\i2f3SZ!#uT$f!,8/<!tS$^!sY'g3SZ!,$2$g!sYCQEh!&tF,EXQ?effQ!#i]2F3QF4Q!#heI?iQ?kf0fpfgO!,3IcQD{Q?efj!taitfhO!,5+o!,4`-!s+$!$qZA!,3x9!sJ%Q!sr2d!sr-d!s+4!sx%dQ!#~^$B!1h7$Q!%}+:C3!$rT0!%|7/C4!$rT-!%{w-C5!s]/0QC1Q!%q5,C;!tC&!%px&C>!s7%!s4&?!%of,!s:'=!s:$SFQ!s7'!0b/$!%p3'k1!%p3+FQ!%2J$QCCQCD!%1{~!%1{0_!#@K2BrO2!&-j%!#N|~!#N|$CEQCFp+029!#Nh5?!#Nh~!#NhR!#Bc6!%nU2!u?$!#5F+6!#@p2!,2j&_!s-&[fZ!#Ec$!-K5$FS!#E8'ZO2SFT!wO$!&6FHU!%jv&QAh!%d>%!$hy>!tm$!#O@/!%bD$!%_M2D3QC!%1M?F!-601!%i[@!$:A7_!$/\-F!0mP7?0QCZ!#O\>CN!$^a,!#OD6C!#OD0!%/:+g!%n|+!#Nt;<!#NtU6!$`i1!#Nt/!0s:$CMO!&w&6!sP0S!sh,>dQBg!#Nf,1_!-3V%^!#Nf%>!#Nf,!#57&FS!#>q'f0Q1T!#56,1^QFT!#I$%VfO!$KO%BQFV!sN$!#DS+D!#DS6D!#DS0W!#DS;D!sW-!#DS-D!#DS>1^O4QFW!#;J%E!#DS1E!#D1,8!#D118!#D14:!++Hp!+'yaAP!,]b8!+&DX>!wr%!+&9<3@f:fY!+&9ed!#?4%!#=@G!#>:9!sJ%!,Lj~!,Lj3!++/D!,M0Lh3ZL!#Dz$hi2i3ZL!sP%ii2j3RD!v=%j!s+$`i2k3BR!s9%k!s+$!,MInT!,MI7?pO2SFX!,MI&!1Sf~!1Sf~!1Sf=?p!#;o$!5BL:FXO3SF!5BL$F!#<%'!1Sj&!1SMC!1S@M8dQ!1Rq5F!5BH%!1R\1?pO2!3rl/!1RYB!,MUKi2l2d!sD%li2m2b!s2%m!#Ly$i2n1l!%8y$n!{F%2112S12!2:`$ni2o2b!t0%o!#MS%!sS7fhfFfBf6f2f0O6Q4v!{&hG!3f8:CO2SF[!{+'N!{+~!{+T!+|C6!1n;+!yJ-!{+,E!{+3!+{J%!#dY%!{'7[O3SF\!{'%\OMf0O7f0i2p2H!#4`$pi2q3ms'!s3$qO:pB2121i2r3_H!$&K$r!yL%!#Ro'1!#Ro40!#5V&3!sLCi2s4DPOS!s4$s!sTEt3_H6!s3$t!sS'1!tO?4!tuH5!tGEu3_H!{~%u!sSEv3_H!|Y%v!sSEw3_H!}4%w!sSEx3_H!}=%x!sSEy3_H!}8%y!vKCi2z3_H!s3%z!vRH\!sL?2!sy${4ROO!#?@${i2|3FR!s3%|!s+$6i2}2HB!s2$}i2~2HK!s2$~i302fcpB0130i311F!s1$1i322t!xj$32i332t!wU$33i342t!w4$34i352t!vk$35i364s11v!s4$6i374s10!s4%7i383s5!s3%8i393s4!s3%9i3:2a!{O$3:i3;2a!t@%;i3<2a!t@%<i3=2a!t@%=i3>2a!t@%>i3?2a!wd$3?i3@2a!wC$3@i3A2a!vZ$3Ai3B2t!sJ%Bi3C2t!sJ%Ci3D2t!sJ%Di3E2ra!s2$Ei3F2d!}D$3!u~$2<i3G2dp!s8$Gi3H4file!s4$!,o0$9i3I4rsa!uF%Ii3J2t!sT%Ji3K2g!s2%Ki3L3sp!t?%Li3M2lo!s2$!wh%!0Ny$:i3N3m!xd%3Ni3O4s0st!s4$Oi3P1!wj%Pi3Q1k!s1$Qg02kS!#6P?!#7W6!#6f~!#6f0Q1TOFei3R4GZFW!u&$Ri3S4ZRI!z;$3Si3T4ZRD!s4%To").
Qed.

End Case.
