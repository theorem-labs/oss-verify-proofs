(* SPDX-License-Identifier: MIT *)

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.Contracts.Command Require Reader.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Bytes ITree Nodes SysStep FP ZBridge StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUH Require Import UHarnessDefs UHarnessKit.
Import ITree.Exc.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_UHarnessLoop () := KReplay.lz_vm "#$$VI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00I99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only2Gz6GzDefs4gzst!tD/!tf24list!v>/!sF81!sf=prod00C!u-l;GzContracts5ownedC!xM@7Z_to_bvC56Stdlib6ZArith6BinInt1Z3ad!siB;bv_unsigned!y?>Z03!xrG1!v&y3gzf!t$j3GzU6UImage5usegs!u$y7mode_ok!t+y6api!t'm3Lib5Frame3st!s{o3Mem8bytes_at!v$m5GzRel8gz_!t&$!}U,5Lists7ListDef6Forall!~^45Logic3and00!|G<2le!{t@1!s`>t!s`@2C!#5=szlen!~a=pow!ux82eq!uw>6modulo!yyt5munch!#6qA2K!#6q@1!teuwmono!{br7mem_inv!s}n4Step8rw_cellsI!u}nCells4cell00K!s~y!|C=4lnot!tDz5!yc<3na!z&?!sE$1C!sE<app!#:3lH;GzioHarness9GZIO_NAME!#33l9GzEnvLaws8env_laws!t'w;law_!{^q!t-07law_!#:El!t&0=!t&%ack_sep!wAxlaw_perm!u5|own_write!u5}ush!xH|po!w>x?law_frame_local!t2w>!t2,refl!u=~ame_trans!u=~ame_!#;Ym!u=;above!u=|client!~'{@!t1-!}%o4GzUH<U!#8Z%Defs6hworld!t-|7rsav_o!#MzkLib7SysStep=stk_lo_nonneg!#QB@D!#QB,_in_range!sYA:bv_modulus!u3n6MState<!t[+litC4!#@J%9micromega;ZifyClasses7rew_iff!#@q<of_N!skB9and_morph!sOB6eq_iffK!#IN:1!sfB5mkrelC!se78iff!#4o$!tQBmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#\,=N!#L9=>pow_pos!zB&!#L{74True!sj>:pow!{&+!ty49SatDivModCZ_mod!sP&!t?9!#Dp+:comparison!tI>7!sL%eI!tF5:ZM!vL,!s\$!{^$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!sR66VarMap1t03!sD@2!sD@1I!sD?!v@75Tauto8GFormula08I!ugC7!sQ'0C!su;5eKind!#ay<uni!t\?4kind!vD8!t|35!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp2!#UF=!v>$!uvG3!sj<!#hM&2!tWE7!sIE3!ulI5!y$<8B!u%&!sH6!|5-CZ!sT$Checker_sou!y]?bool!#i@>!sF$1!t@A=!t@0!sR6!|M&4find!#928eq_ind_r!#<zm!#Z>$<munch_weaken!t+t7outside!uK83not!#<W73and!#Wz=7div_mod!#`$<mul!sC=di!#lE<=mod_pos_boundK!#9VF2K!#;=<!#_5n9LiaTuning9zify_done!}tF7!#=+75False!#ppk!x_,6sub_f!#J4m!#hb$5fp_of!#eD8or00!#\:<s!|`4!sC-fs!#j\j3GzP6GzCall;!|`%keeps!t+u>!|`&_one_of!#3S'!#ki$4List;!#kf$_impl!y8F6!xstB!#nY&!#SS$port!#6_;3nat!x->6length!tqt=disjoint_from!#ks<of_nat!sF34Znat5Nat2Z9i!#F}&!u:,!#p=03map!wm7:!uQ%_map!#m]9x!#9o3!s@,!#>bI1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** The switch's index: [op % 26] by multiply and shift, for every byte. *)
Lemma disp_mod : forall b, 0 <= b < 256 ->
  Z.land (bv_unsigned (wz (bv_swrap 32 (b - bv_unsigned (wz (bv_unsigned (wz (Z.shiftr (bv_unsigned (wz (b * 79))) 11)) * 26))))))
    255 = b mod 26.
Proof.
  intros b Hb.
  assert (Hall : forallb (fun k => Z.land (bv_unsigned (wz (bv_swrap 32 (k - bv_unsigned (wz (bv_unsigned
                                     (wz (Z.shiftr (bv_unsigned (wz (k * 79))) 11)) * 26)))))) 255 =? k mod 26)
                   (map Z.of_nat (seq 0 256)) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in Hall.
  assert (Hk : In b (map Z.of_nat (seq 0 256))).
  { apply in_map_iff. exists (Z.to_nat b). split; [lia|]. apply in_seq. lia. }
  apply Z.eqb_eq. exact (Hall b Hk).
Qed.

Lemma cases26 : forall cs, 0 <= cs < 26 ->
  cs = 0 \/ cs = 1 \/ cs = 2 \/ cs = 3 \/ cs = 4 \/ cs = 5 \/ cs = 6 \/ cs = 7 \/ cs = 8 \/ cs = 9 \/ cs = 10 \/
  cs = 11 \/ cs = 12 \/ cs = 13 \/ cs = 14 \/ cs = 15 \/ cs = 16 \/ cs = 17 \/ cs = 18 \/ cs = 19 \/ cs = 20 \/
  cs = 21 \/ cs = 22 \/ cs = 23 \/ cs = 24 \/ cs = 25.
Proof. intros cs H. lia. Qed.

Lemma zlen_cons : forall {A} (x : A) l, zlen (x :: l) = zlen l + 1.
Proof. intros. unfold zlen. cbn [length]. lia. Qed.

(** A case of the dispatch, [cs] concrete: the table's load, the target, the input left without the byte (s9),
    and the case's registers. *)
Ltac disp_case K :=
  do 6 step; apply evt_done;
  lazymatch goal with
  | |- context [zlen (?b :: ?d) + -1] => replace (zlen (b :: d) + -1) with (zlen d) by (rewrite zlen_cons; lia)
  end;
  apply K.

Section Loop.
Context {St ptr DS IS Cl : Type}.
Variable gops : gz_ops (M St) ptr DS IS.
Variable hops : h_ops (M St).
Variable gfuel : nat.
Variable addr : ptr -> Z.
Variable GZ_STACK : Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Hypothesis GBIND : forall A B (m : M St A) (f : A -> M St B), gbind gops m f = mbind m f.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
Local Notation G := (gzst ptr DS IS).
Local Notation gzf := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned := (owned dblocks iblocks).
Local Notation hworld := (hworld addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client).
Local Notation at_join := (at_join addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client).
Local Notation epik := (epik gops hops gfuel).

Hypothesis LAWS : env_laws usegs addr env frame client.
Hypothesis GZS : 0 <= GZ_STACK.
Hypothesis EPI : epi_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client.
(** The epilogue from its parts, with any word at sp0 - 168 (GzUH/UHarnessEpi's [epi]): the exit before the first
    operation. *)
Hypothesis EPI0 : forall (c : Cl) (s0st : St) (m00 : mem) (s : St) (m : mem) (lo : Z)
    (ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o : word)
    (f : option G) (file : Z) (stop : bool)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (z0 w0 : word) (j1 j2 cb : list byte),
  env c s0st m00 [] sp0 tp lo ->
  frame c s0st s m00 m sp0 [] ->
  env c s m (owned f) (wz (bv_unsigned sp0 + -192)) tp lo ->
  gzf s m file f -> mode_ok f -> api_ok f -> gz_room f 0 -> frm0 fc ->
  rw_cells usegs m (bv_unsigned sp0 + -176) [C8 z0; C8 w0; C8 (wz (bv_unsigned sp0 + -176)); CB 32 j1] ->
  rw_cells usegs m (bv_unsigned sp0 + -120) [CB 12 (gz_bytes (GZIO_NAME ++ [0]))] ->
  rw_cells usegs m (bv_unsigned sp0 + -120 + 12) [CB 4 j2] ->
  rw_cells usegs m (bv_unsigned sp0 + -104)
    [C8 s11o; C8 s10o; C8 s9o; C8 s8o; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra0] ->
  rw_cells usegs m (bv_unsigned sp0 + -192) [CB 16 cb] ->
  lo + GZ_STACK + 131072 <= bv_unsigned sp0 -> bv_unsigned sp0 mod 16 = 0 -> bv_unsigned sp0 <= 2 ^ 47 ->
  implM usegs (epik (f, stop)) s
    (hpost env frame ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o c s0st m00 lo)
    (MS (mkR ra (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v
             (wz (if stop then -1 else 0)) s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6)
        F (wz loop_exit) fc None m (seg_rom usegs)).
Hypothesis CASES : forall cs, 0 <= cs < 26 ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cs.
(** The handle survives writes that keep its blocks (the store at sp0 - 168). *)
Hypothesis ZRDK : zrd_keep_law usegs addr zrd dblocks.
Hypothesis ZRIK : zri_keep_law usegs addr zri iblocks.
(** The kit's section variables, for its [gzf_keep]. *)
Variable stack_of : gz_fn -> Z.
Hypothesis STK : forall f, 0 <= stack_of f <= GZ_STACK.
Hypothesis L_fclient : forall c s s' m m' sp X a n,
  frame c s s' m m' sp X -> client c s sp a n -> (forall x, a <= x < a + n -> outside X x) ->
  agree_on m m' a n /\ client c s' sp a n.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis VLA_OPEN : forall B i (k : list Z -> M St B) s Q ms A bs,
  bytes_at usegs (ms_mem ms) A (gz_bytes bs) -> vla_ok i bs -> implM usegs (k bs) s Q ms ->
  implM usegs (gbind gops (h_vla_open hops i) k) s Q ms.
Hypothesis VLA_CLOSE : forall B (k : unit -> M St B) s Q ms,
  implM usegs (k tt) s Q ms -> implM usegs (gbind gops (h_vla_close hops) k) s Q ms.
Let gzf_keep := @UHarnessKit.gzf_keep St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.

Lemma igb : forall A B (m : M St A) (f : A -> M St B) s Q1 Q ms,
  implM usegs m s Q1 ms -> (forall a s' ms', Q1 a s' ms' -> implM usegs (f a) s' Q ms') ->
  implM usegs (gbind gops m f) s Q ms.
Proof. intros. rewrite GBIND. eapply implM_bind; eauto. Qed.

Lemma igb_k : forall A B (m : M St A) (f : A -> M St B) s Q ms,
  implM usegs m s (fun a s' ms' => implM usegs (f a) s' Q ms') ms -> implM usegs (gbind gops m f) s Q ms.
Proof. intros. eapply igb; [exact H | intros a s' ms' Ha; exact Ha]. Qed.

Lemma gz_room_mono : forall (f : option G) a b, b <= a -> gz_room f a -> gz_room f b.
Proof. intros f a b Hab H g Hg. specialize (H g Hg). lia. Qed.

Ltac cst := apply Z.leb_le; vm_compute; reflexivity.

(** The loop head's dispatch: from 0x16b7c (UBSan's check of dp + 1) to the switch's target [jt (b mod 26)], with
    s2 past the byte and s9 the input left without it (a0, a1 and a2 clobbered). *)
Lemma lh_disp : forall A (P : M St A) (s : St) Q (m : mem) (dp b cs : Z) (d' : list Z)
    (ra sp gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s4v s5v s8v s9v s10v s11v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  mem_inv usegs m -> bytes_at usegs m dp [Z_to_bv 8 b] -> 0 <= b < 256 -> b mod 26 = cs ->
  0 < dp -> dp + zlen (b :: d') <= 2 ^ 48 ->
  (forall a0' a1' a2' : word,
     implM usegs P s Q
       (MS (mkR ra sp gp tp t0 t1 t2 s0v s1v a0' a1' a2' a3 a4 a5 a6 a7 (wz (dp + 1)) (wz dp) s4v s5v
                (wz (zlen (b :: d'))) (wz TABLE) s8v (wz (zlen d')) s10v s11v t3 t4 t5 t6)
           F (wz (jt cs)) fc None m (seg_rom usegs))) ->
  implM usegs P s Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v (wz dp) s4v s5v (wz (zlen (b :: d')))
             (wz TABLE) s8v s9v s10v s11v t3 t4 t5 t6)
        F (wz loop_head) fc None m (seg_rom usegs)).
Proof.
  intros until fc. intros MI DATA BR Hcs DPOS DLEN K.
  pose proof (u8ro_read usegs _ dp [Z_to_bv 8 b] 0 (Z_to_bv 8 b) _ DATA eq_refl ltac:(lia) eq_refl) as RD0.
  assert (ZL0 : 0 <= zlen d') by (unfold zlen; lia). pose proof (zlen_cons b d') as ZLc.
  unfold loop_head, TABLE.
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 3 step. if_cases K0; zify_cond K0.
  { exfalso. rewrite ?Z.mod_small in K0 by lia. lia. }
  do 8 step.
  rewrite (zxb_byte b) by lia.
  rewrite (disp_mod b) by lia.
  rewrite Hcs.
  assert (Hc := cases26 cs ltac:(lia)). clear Hcs.
  repeat (destruct Hc as [Hc|Hc]; [subst cs; disp_case K|]).
  subst cs. disp_case K.
Qed.

(** The loop head of the last iteration (s8 = 0): its operation, then the exit. *)
Lemma lh0 : forall (c : Cl) (s0st : St) (m00 : mem) (s : St) (m : mem) (lo : Z)
    (ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o : word)
    (r : option G) (file dp b : Z) (d' : list Z)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s4v s5v s9v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  hworld c s0st m00 lo sp0 tp (rsav_of ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o) s m r file dp (b :: d') ->
  frm0 fc -> croom 0 r ->
  implM usegs (run_ops_p gops hops gfuel r (ops_k 0 (b :: d'))) s
    (fun y s' ms' => implM usegs (epik y) s'
       (hpost env frame ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o c s0st m00 lo) ms')
    (MS (mkR ra (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7
             s2v (wz dp) s4v s5v (wz (zlen (b :: d'))) (wz TABLE) (wz 0) s9v s10v s11v t3 t4 t5 t6)
        F (wz loop_head) fc None m (seg_rom usegs)).
Proof.
  intros until fc. intros HW FRM ROOM.
  pose proof HW as (ENV0 & FACC & ENV & GZF & MOK & API & CELLS & DATA & DRNG & CLI & DPOS & DLO & DLEN & LO & AL
                    & SPB).
  pose proof LAWS as (L_mi & L_stk & _).
  pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  pose proof (stk_lo_nonneg _ _ _ _ (L_stk _ _ _ _ _ _ _ ENV)) as LO0.
  destruct (Command.Reader.plain CASES (seg_rom usegs) m dp b d' DATA DRNG)
    as (Selected & BR & BY).
  eapply (lh_disp _ _ _ _ _ dp b _ d'); [exact MI | exact BY | exact BR | reflexivity | exact DPOS | lia | ].
  intros a0' a1' a2'.
  rewrite ops_k0_cons. cbn [run_ops_p].
  eapply igb; [eapply (Selected 0%nat); [lia | reflexivity | exact HW | exact FRM | exact ROOM] |].
  intros [f' stop] s' ms' J. cbv beta iota.
  destruct J as (file' & ra' & t0' & t1' & t2' & a0'' & a1'' & a2'' & a3' & a4' & a5' & a6' & a7' & s2' & s3' & s4'
                 & s5' & s6' & s7' & s8' & s9' & s10' & s11' & t3' & t4' & t5' & t6' & F' & fc' & m' & HW' & FRM' & ROOM'
                 & MSJ).
  cbn [fst snd] in HW', ROOM', MSJ.
  destruct stop; cbv iota in MSJ; subst ms'; cbn [run_ops_p]; rewrite GRET; apply implM_ret; apply evt_done; cbv beta.
  - eapply (EPI c s0st m00 s' m' lo ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o f' file' _ _ true);
      [exact HW' | exact (proj1 ROOM') | exact FRM'].
  - eapply implM_evt; [| intros ms'' HP; exact HP].
    unfold loop_join. change (Z.of_nat 0) with 0.
    do 2 step. apply evt_done.
    eapply (EPI c s0st m00 s' m' lo ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o f' file' _ _ false);
      [exact HW' | exact (proj1 ROOM') | exact FRM'].
Qed.

(** The loop head of the first iteration (s8 = 1): its operation, then the join, the second iteration's loop head
    or the exit. *)
Lemma lh1 : forall (c : Cl) (s0st : St) (m00 : mem) (s : St) (m : mem) (lo : Z)
    (ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o : word)
    (r : option G) (file dp b : Z) (d' : list Z)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s4v s5v s9v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  hworld c s0st m00 lo sp0 tp (rsav_of ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o) s m r file dp (b :: d') ->
  frm0 fc -> hroom 2 r ->
  implM usegs (run_ops_p gops hops gfuel r (ops_k 1 (b :: d'))) s
    (fun y s' ms' => implM usegs (epik y) s'
       (hpost env frame ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o c s0st m00 lo) ms')
    (MS (mkR ra (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7
             s2v (wz dp) s4v s5v (wz (zlen (b :: d'))) (wz TABLE) (wz 1) s9v s10v s11v t3 t4 t5 t6)
        F (wz loop_head) fc None m (seg_rom usegs)).
Proof.
  intros until fc. intros HW FRM ROOM.
  pose proof HW as (ENV0 & FACC & ENV & GZF & MOK & API & CELLS & DATA & DRNG & CLI & DPOS & DLO & DLEN & LO & AL
                    & SPB).
  pose proof LAWS as (L_mi & L_stk & _).
  pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  pose proof (stk_lo_nonneg _ _ _ _ (L_stk _ _ _ _ _ _ _ ENV)) as LO0.
  destruct (Command.Reader.plain CASES (seg_rom usegs) m dp b d' DATA DRNG)
    as (Selected & BR & BY).
  eapply (lh_disp _ _ _ _ _ dp b _ d'); [exact MI | exact BY | exact BR | reflexivity | exact DPOS | lia | ].
  intros a0' a1' a2'.
  change (ops_k 1 (b :: d')) with (ops_of (b :: d')). rewrite ops_of_cons. cbn [run_ops_p].
  eapply igb; [eapply (Selected 1%nat);
                 [lia | reflexivity | exact HW | exact FRM | exact (croom_of_hroom _ _ ROOM ltac:(lia))] |].
  intros [f' stop] s' ms' J. cbv beta iota.
  destruct J as (file' & ra' & t0' & t1' & t2' & a0'' & a1'' & a2'' & a3' & a4' & a5' & a6' & a7' & s2' & s3' & s4'
                 & s5' & s6' & s7' & s8' & s9' & s10' & s11' & t3' & t4' & t5' & t6' & F' & fc' & m' & HW' & FRM' & ROOM'
                 & MSJ).
  cbn [fst snd] in HW', ROOM', MSJ.
  assert (ROOM0 : gz_room f' 0) by (eapply gz_room_mono; [| exact (proj1 ROOM')]; cst).
  destruct stop; cbv iota in MSJ; subst ms'.
  - rewrite GRET. apply implM_ret. apply evt_done. cbv beta.
    eapply (EPI c s0st m00 s' m' lo ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o f' file' _ _ true);
      [exact HW' | exact ROOM0 | exact FRM'].
  - set (rest' := snd (dec_op_body (b mod 26) d')) in *. clearbody rest'.
    pose proof HW' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & DPOS' & DLO' & DLEN' & _).
    eapply implM_evt; [| intros ms'' HP; exact HP].
    unfold loop_join. change (Z.of_nat 1) with 1.
    destruct rest' as [|b2 d2].
    + change (zlen (@nil Z)) with 0.
      do 2 step. br_lit. do 4 step. br_lit. step. apply evt_done.
      cbn [ops_k dec_op run_ops_p]. rewrite GRET. apply implM_ret. apply evt_done. cbv beta.
      eapply (EPI c s0st m00 s' m' lo ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o f' file' _ _ false);
        [exact HW' | exact ROOM0 | exact FRM'].
    + assert (ZL : zlen (b2 :: d2) = zlen d2 + 1) by apply zlen_cons.
      assert (ZL0 : 0 <= zlen d2) by (unfold zlen; lia).
      do 2 step. br_lit. do 4 step.
      if_cases K2; zify_cond K2; try (exfalso; rewrite ?unsigned_lit in K2 by lia; lia).
      apply evt_done.
      eapply lh0; [exact HW' | exact FRM' | exact (croom_of_hroom _ _ ROOM' ltac:(lia))].
Qed.

Lemma cells_size_map_C8 : forall l, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|x l IH]; cbn [map cells_size csize length]; [reflexivity|]. rewrite IH. lia. Qed.

(** The world at the loop's first head, from its parts after gzopen and the store of ~(sp0 - 144) at sp0 - 168:
    env and the frame since the harness's entry go up to sp0 (the frame is stack) and back over the store, the
    handle and the input lie outside the frame (GzUH/UHarnessCaseFr's hw_spill, for this one word). *)
Lemma hw_init : forall (c : Cl) (s0st : St) (m00 : mem) (s : St) (m m1 : mem) (lo : Z)
    (ra0 sp0 tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o : word)
    (r : option G) (file dp : Z) (rest : list Z) (z0 w0 : word) (j1 j2 cb : list byte),
  env c s0st m00 [] sp0 tp lo ->
  frame c s0st s m00 m sp0 [] ->
  env c s m (owned r) (wz (bv_unsigned sp0 + -192)) tp lo ->
  gzf s m file r -> mode_ok r -> api_ok r ->
  stk usegs m (bv_unsigned sp0 + -192) (bv_unsigned sp0) ->
  bytes_at usegs m dp (gz_bytes rest) -> Forall (fun x => 0 <= x < 256) rest ->
  client c s (wz (bv_unsigned sp0 + -192)) dp (zlen rest) -> 0 < dp -> dp + zlen rest <= lo -> zlen rest < 2 ^ 31 ->
  lo + GZ_STACK + 131072 <= bv_unsigned sp0 -> bv_unsigned sp0 mod 16 = 0 -> bv_unsigned sp0 <= 2 ^ 47 ->
  munch [(bv_unsigned sp0 + -168, bv_unsigned sp0 + -160)] m m1 -> wmono usegs m m1 -> mem_inv usegs m1 ->
  rw_cells usegs m1 (bv_unsigned sp0 + -176)
    [C8 z0; C8 (wz (Z.lnot (bv_unsigned sp0 + -144))); C8 (wz (bv_unsigned sp0 + -176)); CB 32 j1] ->
  rw_cells usegs m1 (bv_unsigned sp0 + -120) [CB 12 (gz_bytes (GZIO_NAME ++ [0]))] ->
  rw_cells usegs m1 (bv_unsigned sp0 + -120 + 12) [CB 4 j2] ->
  rw_cells usegs m1 (bv_unsigned sp0 + -104)
    [C8 s11o; C8 s10o; C8 s9o; C8 s8o; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra0] ->
  rw_cells usegs m1 (bv_unsigned sp0 + -192) [CB 16 cb] ->
  hworld c s0st m00 lo sp0 tp (rsav_of ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o) s m1 r file dp rest.
Proof.
  ltac2:(KReplay.run1z (kr_t_UHarnessLoop ()) [] "#&Cip%1p%2p%3p%4p%5p%6p'2p'3p,2Clp,2Stg0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;S1:Q10Q11Q!sM%;O1S1<O1pB1!t=$=!tJ$Q1=Q1=g002]S1>Q19!s%O:g003;p,3ptrp,2DSp,2ISO3O1Q1>Q1>g004SS1?Q1>O1!s['?Q1<O1S1@Q!s%$p,3envfNfMfLg0053S1Ag005SS1B!t$%Q1>O2S1CO1S1DfFfEfHO7p,5framefOfNfLfMfKfGQ1AQ1B!tI%O2S1EO1S1FO7!t1&P!t1&63S1G!u'3p,7dblocksp,7i!s0%f:O6g007OS1HQ18g0085S1Ig008RS1JQ18fHO2g009<S1KQ!ww79ZS1LQ!wz'MO1S1NO1!s$'S1OO2O2fGfJO7g00:?S1Pg00;YS1Q!we$!tu54addrp,3zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&!uR6NfMf:f;OBg00=1S1R!t93f<O4g00>OS1S!sB4=!sB$?lS1TQ1QfPQ1IQ!v0%LO2S1UQ1OO2Q1U!sM$AAS1VQ1QfQf=g00BYS1Wf<O1!sC$D2S1X!yE+DSS1Yg00DnS1Zg00EJS1[f0O2S1\g00EhS1]f0g00FDS1^!w0'7!vk%_O1O2O2i201xpB0120S1`f=O3p,6clientfWfTQ!x;$!u#,!tw$!wN%?g00FbS1aQ1>f>O2O5Q1]Q1[f@O2Q1ZQ1IfAQ!sD%@!sW$SO2!sH$!s9$A!xz$H8S1bQ!tj&!xf&c!s6$L!s%-!s?&dO1S1eO1S1fO1S1gO2S1h!t:'Q1IfUp,8GZ_STACKO2Q!ui,!s%8_!yq,!y{/iO2!ub&SO2!ts%US1j!w8%HoS1k!sE&T!t1&6O1S1lO2Q1[O3!t[$!sE$UO2Q1bQ!uE6!ua,mO1S1n!s2%oO1S1pO2S1q!tD$IOS1rg00JfS1sQ1Eg00KFS1t!xl%!wX,VO2S1uQ!|a0!t3%!t+$v!uR/wO2!s_$!sU22Q!sM1xO2O4Q1FO3fZfYO3g00KfQ1Qf[fZ!s4$M=!s4$!tv$NTS1yQ1Qf\!tb,YO2S1z!t34n!t3/{O2S1|Q1sg00OmS1}g00QES1~fGO1Q1sQ1}Q1~Q!#3S&R]S20!t0$!s~5LQ14O!x3/21O2!{E$!so3Q1|!s<,g00S;S22g00TSS23Q!s%~3g00U2S2!tv$S25O1S26O1S27!u//!sC%8O1S29!s4':!sG3!s$3S2;fEO2Q1AQ1}O1O3!s$&4Q!w^%]!w^,ZO2!v[1e!sk,<O2!vK&22Q28Q1Wg00UQ!{^%Un!sB$>Q1[!t6$>!t6&1!tF/S2=!tC+^!}I%!tF&[O2Q!t/%^Q1NO1S2>!t<07fF!u70!sl'_!si,\!u13LQ1M!u{/?!sx+1~fO!xh-fP!s3/Q!s3/R!s3/S!s3/T!s3/U!s3/V!s3/W!s3/X!s3/Y!s3/Z!s3/]O1!wr4!s$5!uy'`!uy,]O!#6z$!vW-:fG!vW1p,4LAWSg00WOQ!#;]2Cl!#;X+env!#>T&!#8?'O8Q1Yg00Xl!sa83envO5S2@!sL%ZL!sL@A!sL%[h!tR@O5S2B!sP%]J!ss:4S2C!sI%^g!uJKO7S2D!s[%`I!s[CO6S2E!sS%af!uK@F!sL%cB!sL<!tO+6S2G!sT%df!sQ&!sK$!sE&3S2H!sE%fI!sE9I!sE%gm!sE9J!sE%iP!sE9K!sE%k4!vMB!xi'6S2Lg00lW!uPD!sZ,7S2MO2S2NO2S2OO2S2PO2S2QO2S2RO2S2SO2S2TO2S2UO2S2VO2S2WO2S2XO2S2Yg00n<S2Z!#CC9!t{/!#=n'!#CSd!uD:fhfgfffbf`f_g00o\S2[faf^f]f\f[fZfYfXfWfVfUfTfSO=fefcfRfQfPfOOOf0Q2@Q2YQ1YQ2AQ2XQ!uM~!uMPlfkfjfffdfcQ2[fefbfaf`f_!uP3O=fifg!uV+!uH$!u?$1YQ2BQ2W!uH~!uHQpfofnfjfhfgQ2[fifffefdfc!uP3O=fmfk!uV+!uH$!u?$1YQ2CQ2V!uH~!uHQtfsfrfnflfkQ2[fmfjfi!zN&!uP0O=fqfo!uV+!uH$!u?$1YQ2DQ2U!uH~!uHQxfwfvfrfpfoQ2[fqfnfm!zI&!uP0O=fufs!uV+!uH$!u?$1YQ2EQ2T!uH~!uHQ|f{fzfvftfsQ2[fufrfq!zI&!uP0O=fyfw!uV+!uH$!u?$1YQ2FQ2S!uH~!uHPp+01Ap+01@f~fzfxfwQ2[fyfvfu!zO&!uV0O=f}f{!u\+!uN$!uE$1YQ2GQ2R!uN~!uNTEp+01Dp+01Cf~f|f{Q2[f}fzfy!zX&!uY0O=p+01B!v&%!ue'!uW$!uN$1YQ2HQ2Q!uW~!uWTIp+01Hp+01G!u\$!x;,Q2[!uD$f~f}!zs&!uk0!uc%F!v?$!uw+!uc$!uZ$1YQ2IQ2P!uc~!ucTMp+01Lp+01K!uh+!xP%!uc&F!uz+Bp!{</!uw0!uo%Jp+01H!v'+!uo$!uf$1YQ2JQ2O!uo~!uoTQp+01Pp+01O!ut+!xh%!uo&!uD$G!uy+!{]-p!v'9!u{%Np+01L!v7+!u{$!ur$1YQ2KQ2N!u{~!u{TUp+01Tp+01Sp!v$'!y$%!u{&!uD$!v:$!v,$!|%2!v7B!v/%Rp+01P!vC+!v/$!u~$1YQ2LQ2M!v/~!v/TYp+01Xp+01Wp!v4'!y@%!v/&!uD$!vF$!v9$!|M2!vCB!v/%Vp!w;'!vO4!v;$LQ2Mg011=Q!tI%!t]$V!#Q_$!#aj1!sp$!#Qq%O2S2\O2f]p+01\p!uC+Q!#h2H!ty$O6Q2!sa$!uo$VfzO8O5Q1ZQ1!us$VO2g012^!tH&UO2Q1Y!sE%!t^,UO2S2]O2Q1]Q2]g013QQ18!#d@$g014:!u40VO2S2^!u7$S2_g015YS2`!s},2^O2S2a!ss$^!#a'$g016@S2b!s|$S2cO2S2dO2S2e!t^%!sT1Q1^Q17O1S2fO2S2g!vG%hg016^S2iQ2aQ2e!sZ4>f0!#f7$Q2fO1S2jO2S2k!u7$7GS2l!s]$ag017mS2mp-0Q2aO2Q1j!s1%Q2aO3eO3g018GS2n!#b7&]!t$/!s4$Q1>g018lQ1]f1f0O2O1i211y!sJ$1!#gc%2oQ2^!s%$mQ1>!v2$Q2dQ2kg019J!t''!s%/b!t70!s19b!sS&!s{$g01:0!t^+:SQ1b!t^&4O2i221m!s]$2i231n!s1$3!vG$c!tb&1cO2Q2cQ2jg01;7g01;\S2p!ta,2bQ2!td;2p!uP'bf0O1O2!sI'8Q2f!sA'fO2O<OBS2qO<O6f0O4Q!x5$<:S2r!tZ$pO2S2s!#jH$!t_$S2t!z\'p!zO%1[Q1qO2!#t%%2u!s/'v!sN'!s\$wg01<bS2xg01=>S2y!t,%f1O3pB0000i242Ha!tt$4S2zQ2wQ2x!si'qO2S2{!t$%pB1!sI$|Q!tr%!zC%}Q!tg+2f!tg+2g!tg,~!s/&30!t&&!tR%2f!tR,!tL&31!tL02gO2S32!tL033!tL&1!sC$4!tL,1g!v5,h!tL+35!s/'6!tL01g!tL57!ur1hO2S38!tL19g01=bS3:!~T,]O2S3;Q!#lI$!s`$3;O2S3<!sn'lO2S3=!s4'k!s`,_O2S3>!sG$O!u\,000f2Q2mg01>SS3?g01?9!x>'O2Q2teS3@O1S3AQ35f5Q!s3%BQ2~f8!s3&CQ2up-0!|S-sg01?ZS3Dg01@FS3Eg01A2S3F!|3%A[S3G!zY$7O2S3HQ!s?$Q!s:&5O2S3I!s:13Q24O1O2S3J!s9'4O2O3O3S3KO3g01BDS3L!#bU$3DO1O3Q1?!s0$g01C0S3M!tI%CNS3NQ1>f2O2S3Of1Q!s@$Q!s;%3O2S3Pf3g01ClS3Q!#gz$4O4g01DJS3R!s7$g01DhS3Sg01ELS3T!s;'F7S3Ug01FVS3VQ3Vg01G6S3Wg01GVS3XQ!sQ&Q3UQ!sG$Q!sB$H:S3Y!sB;^S3Z!u0%IIS3[!v|$[O2S3\g01IlS3]g01JSS3^!sA$!u7$_!t~$K6S3`O7S3ag01KVS3b!t27f5O6S3cO7g01L:S3dQ3VO1Q3S!sS7Q!tv9Q!tq$Q3\Q3]Q!tW&mO2S3eO4Q3`O7Q!s}`_Q!u[$L\S3f!s7$!u|%cO2S3gQ11Q1o!#kf%!uf%h!t=_g01M?S3i!t7$!s+%e!uJ'!#uy%2S3jO3!tU'iO2S3kO3!ur$_!ugh!vf%j!uG+l!su,X!su\i!vj'!u,%OO2S3mO3S3n!u&+!sl@ng01MbS3oQ!wL&gQ18!w<+O7O8!s$'g01NI!sq,WO2S3pg01Nkf!#3r'O]S3qg01P=S3rO2Q1jQ!s6%]f0f2O2Q3rO3dg01QI!t}$[f!xP$S3si254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x!#>N$8i294__x!#;l$9i2:4__x3!s4$:i2;4__p!sP%;!#4~0YQ1\f3!#6q&!s0&f2Q1qO!#~$,5f4O2!y$&t!#3R$u!sX&5O2S3v!#Cz,If5!wK&w!#9?$3wQ!#BA$!#7A-!s+8128!s+$9!s+$:!s+$;f!#AL$!#8;&bO2S3x!#;_$+01d!#I|,Q3xf;f=f{f}p,3GZSO9i2<7__arith!vT$<i2=6__sat9!s6$=i2>!s6%7!s6$>i2?!s6%5!s6$?i2@!s6%3!s6$@i2A!s6%4!s6$A!sL'B!s<%6!s6$B!sr'C!s<%8!s6$C!t@'D4SPR0!s4$D!y8%1>!#IA/2_!#:@$_O3fLp+01_!#I6'[!#I1MIO6S3yp+01W!#JB5!z|$z!wq&{O2S3|p!#KP&Yp+01^p+01]Q1Df}p+01@g01QhS3}!|2${!u&$Zf0!sw,XO2S3~O2i2E1z!z&$EQ!#I,-3zO2S4!x<$3zQ2dO2S41!#Hm$!s<,!#HZ$42Q2iQ40Q41!sB-kO2Q2l!s=$0Q!#H0$40!#H0'!s=$O3eO3Q!#H'<2oQ3z!ss$m!u=$z!#G\&Q!#Dq%1O4Q42Q2sQ2vQ2zQ2|Q2}Q30Q31Q33Q34Q36Q37Q39Q!#@K-^O2S43!#@K-43O2S44Q!#@@7`O2S45!#@@5Q3AQ35Q3BQ2~Q3CQ2u!u=$!#>8$!#>6&!#=i%1O2S46Q!#=Q%!#5;B!#7l1pQ3s!#3o$!#3c$!#3Z$!#3R$!xI%Q1If0!y5$f0!ts$128!x]/cO2O1!|c%!{?%!{[%!{w%!|;%!|1/!|#/!{u/!{m%!{e&3|O2S47f0O6Q!z#0T!#RV%\f0Q3~O4!yu%fyQ!sS%O?!#Tn%!|:2!{d&!{>,O7g01RFS48Q1sQ1EQ!$1W-3~Q!$1%&3~Q!$0e,S49!sU2p+01Z!tX$!sG&:!tD-1>g01SdS4;!s\6!#Rt,YO2S4<O4S4=!$1t$!{3$Yg01U=S4!#7C$Z!ul%!|6$]f1!sc,ZO2S4?O2O2O1Q4;Q1F!sK$!tB4!~R0[O2S4@!u\$S4AQ1IQ4@!u_$S4B!uA+Cf2O2f0Q!tP/^!#8h$]f3!ss,\O2S4D!tP04O2g01UVS4E!se+!t4$3!tB&Ff5!sn%5!s='!tK$G!sl05O2S4H!#3B%44Q1]Q43!#37%I!#37%!s<+!#37%JQ2iQ44Q4I!sB-!#37&4Q44!#37&4!#37+4Q44!#37E43!ss$mQ1>!~4$!#3708O4Q4J!#37SeO2S4K!#37/KO2!#348gO2S4L!#Lo$4MO2S4N!#3:-g01V1S4O!sW,fO2S4P!t'%4>!#9W&lQ1[O3O1S4Q!s9&4LQ1Ig01VRS4RQ1lg01VoS4SQ!t<&O2Q4MO2O3!t7+WLS4T!sE%Q2mQ3?g01X!y1%!#Nb&eS4UO3!wk$N!wO$M!sr&g01XYS4Vg01Y5S4W!t~,hO2S4X!uW&YeQ4Yf0Q2xQ2wf6f0f1O2i2F1!#Sb$FS4ZQ2wQ3!#>i$FS4[f7!#Nm$4\Q35f3!s`&;!s`%!s[']!s[$2!s['^f<!s[&_Q2~f6!s[&@!s[1`Q2wQ2{!s['afA!s[&b!#P#3>Q1sQ3DQ3E!#OF&!#Oc16O2S4c!s:'IQ3J!$3A$Q!#OC0S4d!#86+!#O#$!s+%!#Nq$f2!#8L%4O2S4eO4f1Q3PO4!#8U+!#Hf9!#H-9aQ!#MT96O6!#IdCg01ZTS4f!t@P!#:E?!#KU$!{J$g!#JJ/!s^BjQ3o!#:}+O7O6!#Ko`!#M<,4g!te'!$FY%2S4hO3Q!#M1v4h!#M1&4i!su+!v~o!#MB1wO2S4j!u>&!w1P!so2xO2S4k!#MK-6!#MK&!#?R@!#Kv$!#Kn&G4__x!#=s$G!#Kt$S4l!|v4YQ1\!#KW$YQ1Zf4f2!#9J$2f!#gw&[8S4m!#B0%1ZQ3t!#N8$!#Km'If4!us$!#:+-f4!#>1$2O2Q!sc'!#KrQG!#Kx$S4n!#K{023O2S4o!#K{&25!#K{,fJQ4ofDfFp+01O!#K~&!#B6$i2H7__sat1!#JL$H!#Ai$i2I2z!#L>$I!#B%,>!s8-!#BG$!#BS$I!#<y/!#6s'iO2S4p!u}%@!u}%@Q1IQ4p!x=&q!#='$ei2J2H!#Cp$Ji2K2H!t[%Ki2L1!t`%L!s+$!#CoF!sV%DQ4VO4!#@:54FQ4G!$L:&5O2ei2M2_H!xy$Mi2N2H!$RZ$N!#hV$n200100001012!s/$!#bc%L!#=W$g01[US4rQ49Q4:O2efpO6Q1rQ!#C5-O3fRp+01ap!#Lb'!sC$!#N#MKO6S4!s0$Y!#N#+4<!#Mr$4tO2S4up!#ql&[f1!#FZ%4t!{5'!#Cl%0O2!#Mj$!#C_$!#Fc$!#MZ/4<O2S4vQ1]Q4<!#AI%w!#AI%!s<+!#AI%xQ2iQ4vQ4w!sB-!#AI&vQ4v!#AI&v!#AI+vQ4v!#AIF<!ss$!#AI$<!#AI23O4Q4x!#AIJ!#Lv%!uW'5!#A<13x!#M=G!#e|1!#<x&KQ!#di8!#<C&O!#<,%S4y!#<0ZlQ3c!#8Kb!#_{-_Q!#9U0j!#9UI!#9$,!#8iW_!#_3,jQ3mO3S4z!#8aG4z!tw0!#^p&!#8GL!#89$!#]/3Z!#^\$2S4{!#]9'IQ1If1!s5%iO2!#8I$!sO$!#8_+3!#7t%!}4$|!sG%4|f4O!#\r:!#\f=4K!#7\$!#\T,4Kp+01gf;p+01A!#7X%!#\,$!#Rhl4u!uS$6Q!#Q`74<!#Q`'4<!#Q`0}!sU&4=g01\mS4~!#4t&4addrQ4sO3O3S50!#5@->Q!#Qb7\Q4?O4Q!si3!#5oLLO6S51O3S52!#R='!#Pf/]!#R8+4@!#Ok+!t@]MO6O3S53!#Rk<4D!#A-$54!s4'xO2S55!v`'56!#R^5_!#R^+3;!tvgPO6S57O3!zu$!#S413!#Bx%58!#S4/3!#BF%59!tO'H!#_F0>O2S5:Q1]Q3>!#8j$5;!w9%!s<,!#8j$5<Q2iQ5:Q5;!sB-!#8j%5:Q5:!#8j%5:!#8j'!s=$!#_FF>!ss$!#_F$>!#8j29O4Q5<!#8jKP!#8j/P!#8j1!#PB&5=O2S5>!#8p/4O!#Q|&Q!#RN+X!xa$RQ1lQ4S!se'O2Q5=!#RD+Q4T!s@%Q!#Q~&5!u_$5=!#Rr'VQ4WQ4p!tK&?eQ5?!#Qg$4ZQ4[Q!#Q>,4]Q4^Q!#Pr,4`Q4aQ4bQ2uQ4lQ!#DX34O2S5@!#DX'6!#DX05@!#DX&P!#DX0!s+$H!#3N,!#DG]jO2S5A!#DG45A!#GG'O1e!sh$J!s+$K!s+$!#D3k58Q59!#D3-!#D,$!#D#NQ4rQ4}Q50O2efqO6fpfoO>!#aZ+!#Cr+\Q4sQ!#B|-O7f_p+01bp!#b&&^Q51p+0!~g%Y!s[$f2O8Q1X!u,$Eg01^CS5BQ1Zg01^]S5C!u@%f0O3S5Dp!$$k$Q1ZQ4@g01_:S5E!sH/FO2O2i2O2iv!u5$OQ52O3p,8gzf_keepp+01`!t^,p!$8n&Mp,4ZRDK!s,$IKp+01Af~g01_WQ1QQ4CQ53!s],fsfrg01a5Q53Q4AQ4Bg01bV!u;%Q!u6$Q!t|%^!t|&DQ!tj%!td&!sL-Q54!sJ%55!sJ4!ss2_!sO%3;!sO0f0O1!#4l%3<Q1]Q3;!#4a%G!#4a$!s<,!#4a%HQ2iQ3<Q5G!sB-!#4a%3<Q3<!#4a%3<!#4a'!s=$!#4aF;!ss$!#4a$;!#4a27O4S5IQ5H!#`sS!uF$J!#3,%K!#4f%5J!#4t2!#5;$S5LO2S5M!#4t-S5NQ4OQ!#a_&!#4w+P!#4w0P!#4w'L!#4w1P!#4w/MQ1]Q5L!#4w1!#b9%5OeQ5O!#4wU!#TO3>Q!#][94ef2!#]`&O4S5P!$,|+!#]u%3!#]u%5O2S5QO4!#]p\l!#]p:7O6S5R!#]sFc6S5!$'^Z!#[{&!xr$T!#YQK!#[J,!#Jsm5T!t]'4O2S5U!#J~V!#]UE5U!#]U&5V!su+!v`^!#KS&4j!#\H'!ujHjQ4!uT&!vk-!#\~T!s+$Gi2P4__x5!s4$P!#Kq6!#Kw&4{f5O2!#5S$f1!#CB$Zf2f3O!#Kl&IQ1If6!s@%iO2!$&W,6O2S5W!sb&4!$%|%w!s_,f5Q1xO2f6O!$&#@!#],<P!#LE-!#?V'2O2S5X!#?V'4!#LW-!#:D'FO3Q5XQ!#:v'FO3fDfEp+01N!#?n%:!vc$!#?nZ!#8~%!t-'<O3Q1IQ4X!uy0!s6$xO2!tf,<O!vy$!#?rf!tP21!tP%3;!#HX%Y!tS+3;!#HT%Z!tV,1!tV&i2Q3H!#=[%Q!#=a&3f0O6O4O8O:Q1PQ!%4j~!#J{&`!#>e1OBg01cZQ1QQ56!#?30LQ!#{e$KO1f}ftQ3}g01e>S5[g01e]S5\!#Or%KO2S5]Q!s>$f=S5^!#C=3YQ5Z!#C=%!tD$g01g\S5_f0O!$Ci$123Q4!#>[&!$R1$LQ5_Q5]O1S5`O2!#?<,!sC$!#>7$aQ2x!#^C0DO2S5bQ1]Q4D!#>t%c!#>t$!s<,!#>t%dQ2iQ5bQ5c!sB-!#LW&bQ5b!#LW&b!#>t'!s=$!#^CFD!ss$!#^C$D!#>t26O4Q5dg01h<Q!vc+LO2S5eO1!#>I&_Q5eO1O!$,FH5KQ5N!#^87!#4=6!#t;04cQ3K!#sr3!#=:1!#<},5Qf3!#=?+!#<s[4iQ!#<XE!#^[MeQ!#:[/!#8,'!t0g_Q3jO3S5fQ3]Q!$C$K!#;0a!t<&!#sp$h!#;00!#@M88O6!#:k\!#:c-i2R4__p!#H_$R!y]:!#_m&!|[$gf5O2Q!$=Q%I!#:x$f6O2Q!#:X&Q1If4!#:}$If6!#7d%f:!#:P`!s+$Rf0Q1ZQ4qp!$/_$!~%$p!$QQ$5hp+01k!#`2/p!|k$!}-'XO2O1!s`$f<p!$^y&G!#:Y%;!vQ$!#`I_i2S4cstr!s4$S!#9I&ae!#RA$5^!#6u%LQ5`O3e!tf$<g01haS5!xh$1<Q1HQ1;O1S5j!#6l$!$/q$i=!sE&!s=,6!sv0!u[%<!#7l+O2O1O3eO9Q1V!$5K%!#872O4Q4E!#Rk+ep+01dp+01cQ!$eK$!$`}+_O7Q1Y!$c]'!sT0b!sY$p!#9E&]Q1FO7S5k!sW$!t'0!sP$`!#^\MOO6S5l!#pZ+3;!$bm&5m!tj/S5n!za$!#<E~!#<E+b!ub+N!ts%BS5o!tN$!%J>3!sF%4S5p!sF$S!sF<q!sF$Yg01i\S5r!%On%5r!%Of$!%8c$!tJ$!#a8&{O2S5s!%9U+1O!%A'3!%Ao$3>Q!%AN<5s!s<-22Q2;!#et$!%=r'5t!%:7&i2T2j!$Ir$T!#tB&S5uO2S5!#|>$!tq'`!wp&2<O2Q2=O4S5wQ1Y!uC6a!#G0$Q43!sS&!%>]2!tZ0O4i2U2j!tI%US5xO2S5y!tI9?O2Q5i!vd$!ud%sQ19p+01P!s1,Q!s1,R!s1,S!s1,T!s1,U!s1,V!s1,W!s1,X!s1,Y!s1,Z!s1,[!s1,^!uJ$9!%>F>S5zO4O4S5{!vX>43!%>V4!vP4V2cb!vP$VS5|O2S5}Q1jQ5[Q5\!yx$zO2Q29O3S5~O2S60O2S61O2S62O2S63O2S64!w&$!#3L&!{_$M!#3L%LO1O4S65!sH$!%QX$!sF$LO3S66!~`$!$oh,!~c%Q!}r%M!%Ox$!sT%2S67O5S68!so$]!$m&%MO2S69!#9s&I!s\%67!$Np$_O2S6:!sV&67!$aV$6;!sT+!sW&_!#8],!#N,%!$aG$6<!sQ$!$:r$kQ!$ai'[O3S6=Q!#]A$1qO2S6>O2S6?O2S6@O2S6AO2S6BO2S6CO2S6DO2S6EO2S6FO2S6GO2S6HO2S6IO2S6JO2S6K!u%%FQ4EQ5kQ6K!#f;$!#6B1!#6G+ap!#6L-p+01EfNp!#6E/!sI5_f4ftg01j6S6LQ1?Q1CO1S6MQ6MQ!#3X/!#=h%!#7C+h!t[,f!tw$`f1f0O7Q1Zf0!t@$O2O2i2W2lo!yb$WO2i2X2tp!s4$XO2i2Y1O!s3$YQ5lQ6L!t=?gp!#9_,!#8ZKQO6!u\%!ti1a!#b&'W!s-&Xp+01\!tR$!tI4fp!w%'bQ57p!$'p'!sy0`!sy,!t@$!#;l4!wH%Q5lp!#;l4!#s-$!s5%2f5Q!#aiL!#IO9!u:$!$Nx1!$NnK_Q!$NnRf0!$Nf-p+01k!$N^lO4!s$&:O;!{s$nQ6Jf!#Ou$oQ6If1!s1$pQ6Hp+01B!s4$qQ6Gp+01AQ4EQ64Q6!|V%vQ63!z$&5up+01K!s4$!#6#9{O2S6N!#6&%1~p!#4k$!s6+!#;y/43!#;y=6N!s<$!#;_+!#;Y$p+01IfrO4O4!tl$wQ62fq!s1$yQ61!ti&5xp+01Hfp!sL&{Q60fo!s1$}Q5~!sL'|p+01GfnO4Q2mQ5[Q29O2!vZ+!sa$65Q6Ef0!s1$6Q6Df}!s1$8Q6Cf|!s1$9Q6B!z<~!z<&!#a[Y!$BD,S6O!#MQ'6O!#L:B!t^$]Q!%cw$!s0&1!#Jw,!zt+Y!w0$O2!zyk!vr$:Q6A!vrj>!vx8y!vx`!#PT$!$D++6P!vx,P!#P4N!tp-!$Z_$f1O2S6Q!$06'If1f2O2S6Rf3!wD1!#O'-!#3F%!#>$+XO2S6S!we+GO4!wep;Q6@!we6!wY/!wq/!we+2~Q3B!wk$!{Y{_Q!$m-/1Q1f!$qI-6T!wo,T!{iIf0Q!%i}$]f1!$|P,!{i'Q!w,%F!{gr<Q6?!{g~!{gc!#oM%f!#[`4S6U!w%,U!{r^Q6Q!$9%0IQ6R!#l5'!{p=Q4p!%8x-+01kp+01E!{ir=Q6>!wge!#[I,!$gZ2!$VJ8O!$V@$!#a`&!x3D!#sb[4g!x?+V!#tYe!$Q-%lO2!#`v3a!#_?$!t1B!#cw86V!#`E:4!$X^E!#3RBg01jPQ3\!v$+W!{A,W!#aGQ!#tr,4{Q3=Q5g!#`#-Q1YQ5g!#tO$jQ1>f!%uF&!s3$3!s3$!#`]E;f0Q5hQ4pQ1k!$5H&f4!$A1$DO6!{hl!#@}~!#@}>!%&0,h!#7eGZf0!${b&f1!%8F,!#7e'4pp+01C!#7el!#Dm+!s$7!%Fg~!%FgR!#bg,p!#Mb&!$E8%!%Fg$^p+0!#Ux$!$6J+!%G?+Vp!%J\4Rp!%GS'!%Fg$!#`R+!%GW2OOei2Z5DATA!#Le$Zi2[4GZF!s4%[i2\3SEP!s3$\i2]4ENV!sA%]i2^3MU!$W}$^i2_4ENVT!s4$_i2`3SPU!s3$`i2a3SPR!s3$ai2b3LO!s[%bi2c4L_cw!y@$ci2d6L_cse!#Sn$d!$:S10!$:S2i2e7L_abov!$;2$e!sWEf7L_fmon!#U-$f!sWEg5L_ftr!s5$g!sUEh7L_frefl!s7$h!sWEi4L_!sT&i!sTEj5L_po!v=%j!sUEk6L_push!s6$k!sV+1!sV;l5L_ow!%E&$l!sUEm6L_per!%Ee$m!sVEn5L_!xK'n!sUEo5L_stk!s5$o!sUEp4L_mi!s4$p!sT?2!sT$q4CEL!$A,$qi2r3FR!#}A$ri2s3FRJ!s3$si2t4RTP!sN%ti2u4FR0'!s4$ui2v3MI!#gH$vi2w2W!$BJ$wi2x2MU!s2$xi2y3SPB!s3$yi2z2A!sr%zi2{2L!#\1${i2|4DLEN!s4$|i2}3D!sA&}i2~4DPOS!s4$~i303CLIpB0130i314DRNG!s4$1i324DATA!s4$2i333STF!s3$3i343AP!s\%4i353MOK!s3$5i363GZ!sM%6i373ENV!s3$7i384FACC!s4$8i394ENV!w1$3!#<6$!sN$2!u\%Ti3:2w!sD%:i3;2z!s2%;i3<4rest!s4$<i3=2d!xl$3=i3>4fil!}n$3>i3?1!|q$3?i3@4s11!}V$3@i3A4s10!s4%Ai3B3s9!s3%Bi3C3s8!s3%Ci3D3s7!s3%Di3E3s6!s3%Ei3F3s5!s3%Fi3G3s4!s3%Gi3H3s3!s3%Hi3I3s2!s3%Ii3J3s!tQ&Ji3K3s!tP&!vU$2Xi3L3sp!uZ%Li3M3ra!s3%!xo%Wi3N2m!y/$3!xB%2i3O1s!s7$Oi3P3m!zt%3Pi3Q4s0!v?&Qi3R1c!s1$Ro").
Qed.

(** gzopen's return: the handle in s1, then the loop's first iteration (after the store at sp0 - 168), or the
    exit for an input with no operation byte. *)
Lemma after_proof : forall (c : Cl) (s0st : St) (m00 : mem) (s : St) (m : mem) (lo : Z)
    (ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o : word)
    (r : option G) (file : Z) (dp : Z) (rest : list Z)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1v s2v s4v s5v s7v s8v s9v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (w0 : word) (j1 j2 cb : list byte),
  env c s0st m00 [] sp0 tp lo ->
  frame c s0st s m00 m sp0 [] ->
  env c s m (owned r) (wz (bv_unsigned sp0 + -192)) tp lo ->
  gzf s m file r ->
  frm0 fc ->
  rw_cells usegs m (bv_unsigned sp0 + -176) [C8 (wz 0); C8 w0; C8 (wz (bv_unsigned sp0 + -176)); CB 32 j1] ->
  rw_cells usegs m (bv_unsigned sp0 + -120) [CB 12 (gz_bytes (GZIO_NAME ++ [0]))] ->
  rw_cells usegs m (bv_unsigned sp0 + -120 + 12) [CB 4 j2] ->
  rw_cells usegs m (bv_unsigned sp0 + -104)
    [C8 s11o; C8 s10o; C8 s9o; C8 s8o; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra0] ->
  rw_cells usegs m (bv_unsigned sp0 + -192) [CB 16 cb] ->
  bytes_at usegs m dp (gz_bytes rest) -> Forall (fun x => 0 <= x < 256) rest ->
  client c s (wz (bv_unsigned sp0 + -192)) dp (zlen rest) -> 0 < dp -> dp + zlen rest <= lo -> zlen rest < 2 ^ 31 ->
  lo + GZ_STACK + 131072 <= bv_unsigned sp0 -> bv_unsigned sp0 mod 16 = 0 -> bv_unsigned sp0 <= 2 ^ 47 ->
  open_ok r -> api_ok r ->
  implM usegs (gbind gops (run_ops_p gops hops gfuel r (ops_of rest)) epik)
    s (hpost env frame ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o c s0st m00 lo)
    (MS (mkR (wz 93300) (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 s1v (wz file)
             a1 a2 a3 a4 a5 a6 a7 s2v (wz dp) s4v s5v (wz (zlen rest)) s7v s8v s9v s10v s11v t3 t4 t5 t6)
        F (wz 93300) fc None m (seg_rom usegs)).
Proof.
  intros until cb. intros ENV0 FACC ENV GZF FRM FR0 RTPL FRJ FR3 CELL DATA DRNG CLI DPOS DLO DLEN LO AL SPB OPEN API.
  pose proof OPEN as [MOK USED].
  pose proof LAWS as (L_mi & L_stk & _).
  pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI. pose proof (stk_lo_nonneg _ _ _ _ (L_stk _ _ _ _ _ _ _ ENV)) as LO0.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
  (* gzopen's handle: position 0, no seek pending, so both rooms are whole *)
  assert (ROOM : hroom 2 r).
  { assert (E : Z.of_nat 2 * 2 ^ 61 = POS_MAX) by reflexivity.
    split; intros g Hg; specialize (USED g Hg); unfold gz_used in USED; rewrite E; lia. }
  eapply implM_evt; [| intros ms' HP; exact HP].
  destruct rest as [|b d'].
  - change (zlen (@nil Z)) with 0.
    do 2 step. br_lit. do 2 step. apply evt_done.
    apply igb_k. cbn [ops_of dec_op run_ops_p]. rewrite GRET. apply implM_ret. apply evt_done. cbv beta.
    eapply (EPI0 c s0st m00 s m lo ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o r file false);
      try eassumption.
    eapply gz_room_mono; [| exact (proj1 ROOM)]. cst.
  - assert (ZL : zlen (b :: d') = zlen d' + 1) by apply zlen_cons.
    assert (ZL0 : 0 <= zlen d') by (unfold zlen; lia).
    pose proof (munch_refl [(bv_unsigned sp0 + -168, bv_unsigned sp0 + -160)] m) as MU.
    pose proof (wmono_refl usegs m) as WM.
    (* the frame [sp0 - 192, sp0) is stack; it and the input, hidden from the store's bookkeeping *)
    assert (STF : stk usegs m (bv_unsigned sp0 + -192) (bv_unsigned sp0)).
    { pose proof (stk_of_rw_cells _ _ _ _ CELL) as K1. pose proof (stk_of_rw_cells _ _ _ _ FR0) as K2.
      pose proof (stk_of_rw_cells _ _ _ _ RTPL) as K3. pose proof (stk_of_rw_cells _ _ _ _ FRJ) as K4.
      pose proof (stk_of_rw_cells _ _ _ _ FR3) as K5.
      cbn [cells_size csize Nat.add] in K1, K2, K3, K4, K5. nat_lits K1. nat_lits K2. nat_lits K3. nat_lits K4.
      nat_lits K5.
      replace (bv_unsigned sp0 + -192 + 16) with (bv_unsigned sp0 + -176) in K1 by lia.
      replace (bv_unsigned sp0 + -176 + 56) with (bv_unsigned sp0 + -120) in K2 by lia.
      replace (bv_unsigned sp0 + -120 + 12 + 4) with (bv_unsigned sp0 + -104) in K4 by lia.
      replace (bv_unsigned sp0 + -104 + 104) with (bv_unsigned sp0) in K5 by lia.
      apply (stk_merge usegs _ _ (bv_unsigned sp0 + -176) _ K1); [| lia].
      apply (stk_merge usegs _ _ (bv_unsigned sp0 + -120) _ K2); [| lia].
      apply (stk_merge usegs _ _ (bv_unsigned sp0 + -120 + 12) _ K3); [| lia].
      apply (stk_merge usegs _ _ (bv_unsigned sp0 + -104) _ K4 K5). lia. }
    assert (PRE : sf_hide (stk usegs m (bv_unsigned sp0 + -192) (bv_unsigned sp0)
                           /\ bytes_at usegs m dp (gz_bytes (b :: d')))) by (split; assumption).
    clear STF DATA.
    do 2 step. if_cases K; zify_cond K; try (exfalso; rewrite ?unsigned_lit in K by lia; lia).
    do 4 step. lstep. step. apply evt_done.
    unfold sf_hide in PRE. destruct PRE as [STF DATA].
    (* the stored word is ~(sp0 - 144) *)
    lazymatch goal with H : rw_cells usegs ?m1 (bv_unsigned sp0 + -176) [_; C8 ?v; _; _] |- _ =>
      assert (EV : v = wz (Z.lnot (bv_unsigned sp0 + -144)))
        by (rewrite (unsigned_lit (bv_unsigned sp0 + -144)) by lia; rewrite zb_lxor_ones by lia;
            apply bv_eq; rewrite !Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; change (Z.of_N 64) with 64;
            unfold Z.lnot;
            rewrite (Z.mod_small (18446744073709551615 - (bv_unsigned sp0 + -144))) by lia;
            apply Z.mod_unique with (-1); lia);
      rewrite EV in H
    end.
    lazymatch goal with H : rw_cells usegs ?m1 (bv_unsigned sp0 + -176) _ |- _ =>
      assert (HW : hworld c s0st m00 lo sp0 tp (rsav_of ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o)
                     s m1 r file dp (b :: d'))
        by (eapply hw_init; try eassumption)
    end.
    apply igb_k. change (ops_of (b :: d')) with (ops_k 1 (b :: d')).
    eapply lh1; [exact HW | exact FRM | exact ROOM].
Qed.

End Loop.
