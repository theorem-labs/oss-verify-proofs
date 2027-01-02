(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/openssl/bndiv/proofs/lib/A/R_allocate3L.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA Arr Walk Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import MallocKit_AB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_small R_m2s R_setshadow R_thread R_cache_defs R_prim_defs
  R_sizeclass R_classid R_leaves F_memset R_depot_defs R_asan_defs R_allocate1 R_allocate2 R_allocate3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_R_allocate3L () := KReplay.lz_vm "#$?KI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1I!sK+4Init9Datatypes6option00I!uQ=Z!sD/!sf24list!sF45Logic3and00C56Stdlib6ZArith6BinInt1Z2le!vn>Z02!s`<3pow!s}>t!s_=addC99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only1A;R_!sH$defs7needed2!t&k5R_m2s;kHighMemEnd!vH@1!uJollocate1;!sF&rameC!|%@;bv_unsigne!v|j3Lib4Step8rw_cells!s~m6ImageA5asegsK!{>A2I!tEl5Cells4cell00K!s}x5!uD<3nat!#4%-!sE71!v&B!y{osizeclass7rz!s3$!{E@3!vMy4!{<A7Z_to_bv!tKy!uJz2!s}y1!#6P;6to_na!#6p=min!yOk6Layout@g_GOT!#6{$flags!t-r<g!t&v;R_setshadow?!s0+!#52n1A8R_thread3tpA!v3r9g_MFHook!#70m5Frame3stk!yU=sub!t?m3Mem7mem_inv!#>Ev=!#>E%_range!#AJ72eq!#AI=6modulo!tjw:!tj'ge!tM<>pow_pos_nonneg!u784True!u9>:pow!sf&C4!sJ&9micromega9SatDivModCZ_mod!sP&!t?+!sW4:ZM!s1';!t8%!v-$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#Gb<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#?}<!v>%!uvG3K!#LNB2!wk<8B!sl&C!z<@CZ!sT$Checker_sou!#Hc-!~@2!#N-<4bool!#PW-!sF81!tZA=!tZ0C!{R<4fin!#L^w=!#C=%!#5?$!#8`r:munch_refl!vf=prod!vf?!sF$1!tis5!ti$!ugtwmono!ug$!u#t!t%$C!zg75proj!#Qik<!#PI+3L6zal_ex!x+<:comparison!#9A=7!sL%!#<7:x!sa>3mu!vin4Exec3evt!|Zo!vK'=!s0'_post!u'm6MState2MS!#C8smkR!szi6Common8PropExec7seg_rom!zn88eq_ind_r!tJzv_auipc!#B{<shiftl!#PD@9bv_!#XX$K!#b,C1!sqAD!#Q7%_obligation_!#5#m4StepF!#ZV&_!t;'add_r!tgA6!sM%!#c'H4sext!vREconcat!xHzb!xH&!vZl8!vZ$ast;sf_evt_stepK!v-@5Instr5instr02K!vZItree!sSQ1!#A@C1!w~;?!s<2>!t,$!sE+:fetch_word!#@LA2!t0Z8is_ecallI!vhM0!zDBDecodeC:d!s-$_any!xtv8sf_congTK!uoY>machine_result01I!snY=!sn'state00!zPN6!sRHmsize04!vav?sf_install_load!#38@:bv_extract!#ap=N!{RM6BvBase@le_bytes_to!{P$!zHA3Sem4cor!w1D!sO,1!#64H9bvmap_set!w2zload8_direc!t1w=sf_addr_ztobv!#<A<of_nat!#>,;trans!#8cx9b_addsext!#<AqD!#<A6!w%v6!w%$!}Bw7sf!#KRm!w?36!v/$i!#8rY=ov_read!}]%!usm3Mem4sx32!#GSmCells6c!txv3le4!sxq@sext!#6R&_!t,p!{|$@!#wo&!x+%at!w-s7cell_at!#Q&;3nat00!tEs5csize!wRq2wa!~4v<!#8D%_goal!#>+M3!#?+M5!sRG;branch_cond!#;VJ6bv_eqb!v5v!#CB&!tWB3Sem2w0!w^z!v0&pc!#;P76eq_sym!sB<ind!#XW<eqb!#YW<add_0_r!uqE5alu64!xxHaluop!#_`j!#9328alu_addi!zSN8!zST5!zSMltu!v}<8ltb_spec!#4B;8BoolSpec!#]a>lt!x0=6ltb_lt!#kSH5!z|m!#\K%<!#@z'lit!#lYD7!tOi!#bK1B!s1'_p3b_fillL!vN<5min_l!vmA!#uw=!se$!#\ni1A7R_small<sx32!s1%_A!#u-?1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.

Local Ltac arith_goal := lazymatch goal with
  | |- @eq Z _ _ => idtac | |- @eq nat _ _ => idtac | |- Z.le _ _ => idtac | |- Z.lt _ _ => idtac | |- Z.ge _ _ => idtac
  | |- Z.gt _ _ => idtac | |- le _ _ => idtac | |- lt _ _ => idtac | |- _ /\ _ => idtac | |- _ \/ _ => idtac | |- ~ _ => idtac
  | |- False => idtac end.

Local Definition zal (k x r : Z) : Prop := (x mod k = r)%Z.
Local Lemma zal_ex : forall k x r : Z, (0 < k)%Z -> (x mod k = r)%Z -> exists q, x = (k * q + r)%Z.
Proof. intros k x r Hk H. exists (x / k)%Z. rewrite <- H. apply Z.div_mod. lia. Qed.
Local Ltac zlit x := lazymatch x with Zpos _ => idtac | Z0 => idtac | Zneg _ => idtac end.
Local Ltac zget_mod t :=
  lazymatch type of t with
  | (?x mod ?k = ?r)%Z => let H' := fresh "Hzm" in pose proof t as H'
  | ?A /\ ?B => first [ zget_mod constr:(proj1 t) | zget_mod constr:(proj2 t) ]
  end.
Local Ltac zhide :=
  repeat match goal with
  | H : context [(?x mod ?k)%Z] |- _ => zlit x; zlit k; let v := eval cbv in (x mod k)%Z in change (x mod k)%Z with v in H
  end;
  repeat match goal with
  | H : (?x mod ?k = ?r)%Z |- _ =>
      let q := fresh "zq" in let Hq := fresh "Hzq" in
      destruct (zal_ex k x r (eq_refl : (0 < k)%Z) H) as [q Hq]; change (zal k x r) in H
  | H : context [(?x mod ?k = ?r)%Z] |- _ =>
      lazymatch type of H with (_ mod _ = _)%Z => fail | _ => idtac end;
      (try zget_mod H); change (x mod k = r)%Z with (zal k x r) in H
  end;
  repeat match goal with
  | H : context [(2 ^ ?k)%Z] |- _ => let T := type of H in zify_arith_prop T;
      let v := eval cbv in (2 ^ k)%Z in lazymatch v with Zpos _ => change (2 ^ k)%Z with v in H end
  end.

Local Definition zidle (P : Prop) : Prop := P.
Local Ltac zidle1 H := let T := type of H in change (zidle T) in H.
Local Ltac zidle_nsp H A sp := lazymatch A with context [bv_unsigned sp] => fail | _ => zidle1 H end.
Local Ltac zidle_begin sp n MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl [(bv_unsigned sp - n, bv_unsigned sp)]%Z m) as MUz; pose proof (wmono_refl segs m) as WMz;
    repeat match goal with
    | H : rw_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : ro_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u32arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u64arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : bytes_at segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8ro segs m ?A _ |- _ => zidle_nsp H A sp
    end
  end.
Local Ltac zidle_end MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch type of MUz with munch _ ?m _ =>
      try unfold zidle in *; transport_after_call segs m mm MUz WMz; clear MUz WMz end end.

Local Ltac zidle_end_m m :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch goal with MU : munch _ m mm, WM : wmono _ m mm |- _ =>
      unfold zidle in *; transport_after_call asegs m mm MU WM end end.
Open Scope bv_scope.
Notation mem := (word -> option byte).
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

Lemma allocate_p3a_specL : forall sp gp ra0 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 s0v s9v
    fr0 fr1 fr2 fr3 fr4 fr5 fr6 fr7 fr8 fr9 fr10 fr11 fr12
    (F : bvmap 5 word) fc (m : mem) (n AB B TCX T lo : Z) (pb : byte),
  (1 <= n <= 2^31)%Z -> (0x624000 < AB)%Z -> (AB + needed2 n <= kLowMemEnd + 1)%Z ->
  alloc_frame m (bv_unsigned sp) fr0 fr1 fr2 fr3 fr4 fr5 fr6 fr7 fr8 fr9 fr10 fr11 fr12 ->
  m2s_cells m -> rw_cells asegs m g_GOT_asan_flags [C8 (Z_to_bv 64 g_asan_flags)] ->
  rw_cells asegs m (g_asan_flags + 85) [C1 (Z_to_bv 8 1)] -> rw_cells asegs m g_can_poison_memory [C1 (Z_to_bv 8 1)] ->
  (n mod 8 <> 0 -> rw_cells asegs m (shad (AB + rz_size n + size_rd n)) [C1 pb])%Z ->
  thread_cells TCX T m -> (0 < TCX)%Z -> (TCX + 0xa0 <= 0x7fff7000 \/ 0x10007fff8000 <= TCX)%Z ->
  (TCX + 0xa0 <= 0x10000 \/ 0x624000 <= TCX)%Z -> (TCX + 0xa0 <= lo)%Z ->
  (0 < T)%Z -> (T + 4096 <= 0x7fff7000 \/ 0x10007fff8000 <= T)%Z -> (T + 4096 <= 0x10000 \/ 0x624000 <= T)%Z -> (T + 4096 <= lo)%Z ->
  p3_stats m T ->
  stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 32)%Z -> (0x10007fff8000 <= lo)%Z -> (bv_unsigned sp <= 2^63)%Z ->
  mem_inv asegs m ->
  evt asegs (allocate_p3a_post sp gp (Z_to_bv 64 tpA) F fc s0v s9v n AB B T lo m)
    (MS (mkR ra0 sp gp (Z_to_bv 64 tpA) t0 t1 t2 s0v (Z_to_bv 64 n) a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 AB) (Z_to_bv 64 (needed2 n))
             (Z_to_bv 64 (AB + rz_size n)) (Z_to_bv 64 (AB + rz_size n + -16)) (Z_to_bv 64 (size_rd n)) (Z_to_bv 64 B) (Z_to_bv 64 0) s9v
             (Z_to_bv 64 T) (Z_to_bv 64 1) t3 t4 t5 t6)
        F (Z_to_bv 64 0x36f6c) fc None m (seg_rom asegs)).
Proof.
  intros until pb. intros Hn HAB HABl FR M2S GAF PP CP PB TC HTCX HTCXs HTCXi HTCXl HT HTs HTi HTl SC ST HLO HIMG HSP MI.
  pose proof (needed2_range n Hn) as NR. pose proof (needed2_ge n ltac:(lia)) as NG. pose proof (rz_size_range n) as RZR.
  pose proof FR as FR'. unfold alloc_frame in FR'. destruct M2S as (M2a & M2b & M2c). apply box in TC. apply box in SC. apply box in FR'.
  unfold kLowMemEnd, kHighShadowEnd, kHighMemEnd, g_GOT_asan_flags, g_asan_flags, g_can_poison_memory in *.
  unfold SHB in M2b.
  move GAF at bottom. move M2a at bottom. move PP at bottom. move CP at bottom.
  move M2b at bottom. move M2c at bottom.
  change (838776 + 85)%Z with 838861%Z in PP.
  pose proof (munch_refl [(shad (AB + rz_size n + size_rd n), shad (AB + rz_size n + size_rd n) + 1); (T + 2800, T + 2824);
                          (T + 2904, T + 2912 + 256); (bv_unsigned sp - 32, bv_unsigned sp)]%Z m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  assert (RRD : (size_rd n <= n < size_rd n + 8 /\ size_rd n mod 8 = 0)%Z).
  { unfold size_rd. split; [Z.div_mod_to_equations; lia| rewrite Z.mul_comm; apply Z.mod_mul; lia]. }
  zhide.
  zstep.
  destruct (Z.eq_dec n (size_rd n)) as [E0|N0].
  - ifT.
    eapply evt_mono; [eapply allocate_p3a_tail with (TCX := TCX); try exact (unbox _ TC); try exact (unbox _ SC); eassumption || lia|].
    intros ms' P. destruct P as (ra' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' &
                                 E & MU' & WM' & MI' & SC' & ST').
    unfold allocate_p3a_post. do 17 eexists. exists m'. split; [exact E|].
    assert (Hm0 : (n mod 8 = 0)%Z) by (rewrite E0; unfold size_rd; rewrite Z.mul_comm, Z.mod_mul by lia; reflexivity).
    rewrite (proj2 (Z.eqb_eq (n mod 8) 0) Hm0).
    split; [eapply munch_weaken; [| exact MU']; unfold sub_fp; cbn [outside]; intros; lia|].
    split; [exact WM'| split; [exact MI'| split; [exact SC'| split; [| exact ST']]]].
    intros Hm8. exfalso. apply Hm8. rewrite E0. unfold size_rd. rewrite Z.mul_comm, Z.mod_mul by lia. reflexivity.
  - ifF.
    assert (Nm8 : (n mod 8 <> 0)%Z) by (intro Hm; apply N0; unfold size_rd; Z.div_mod_to_equations; lia).
    pose proof (PB Nm8) as PBC. clear PB.
    pose proof (munch_refl [(shad (AB + rz_size n + size_rd n), shad (AB + rz_size n + size_rd n) + 1)]%Z m) as MUp.
    zstep.
    call (can_poison_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _).
    all: try eassumption.
    zstep. ifF.
    do 9 zstep.
    fold_reg 12%Z. ifT_p (AB + rz_size n + size_rd n)%Z.
    do 8 zstep.
    replace (2147450880 + Z.shiftr (AB + rz_size n + size_rd n) 3)%Z with (shad (AB + rz_size n + size_rd n))
      by (unfold shad, SHB; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3)%Z with 8%Z; lia).
    replace (Z.land (Z.land n 18446744073709551615) 7) with (n mod 8)%Z
      by (change 18446744073709551615%Z with (Z.ones 64); change 7%Z with (Z.ones 3); rewrite !Z.land_ones by lia;
          rewrite (Z.mod_small n (2^64)) by lia; reflexivity).
    remember (shad (AB + rz_size n + size_rd n)) as SPB eqn:ESPB.
    assert (RSPB : (2147450880 <= SPB <= 17594333495295)%Z) by (rewrite ESPB; unfold shad, SHB; Z.div_mod_to_equations; lia).
    zstep. sb_fix.
    let mm := amem in
    pose proof (thread_cells_frame TCX T _ m mm (unbox _ TC) MUp WM ltac:(unfold img_hull_lo, img_hull_hi; cbn [disjoint_from]; lia)
                  ltac:(cbn [disjoint_from]; lia)) as TCm;
    pose proof (p3_stats_frame T _ m mm (unbox _ SC) MUp WM ltac:(cbn [disjoint_from]; lia)) as SCm;
    pose proof (rw_cells_transport asegs _ m mm _ _ (unbox _ FR') MUp WM ltac:(cbn [disjoint_from cells_size csize Nat.add]; lia)) as FRm.
    clear MUp.
    eapply evt_mono; [eapply allocate_p3a_tail with (TCX := TCX); try exact TCm; try exact SCm; try (unfold alloc_frame; exact FRm);
                      eassumption || lia|].
    intros ms' P. destruct P as (ra' & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' &
                                 E & MU' & WM' & MI' & SC' & ST').
    subst SPB.
    unfold allocate_p3a_post. do 17 eexists. exists m'. split; [exact E|].
    rewrite (proj2 (Z.eqb_neq (n mod 8) 0) Nm8).
    split; [eapply munch_trans; [exact MU| eapply munch_weaken; [| exact MU']; unfold sub_fp; cbn [outside]; intros; lia]|].
    split; [eapply wmono_trans; eassumption| split; [exact MI'| split; [exact SC'| split; [| exact ST']]]].
    intros _. lazymatch goal with H : rw_cells asegs ?m1 (shad _) [C1 (Z_to_bv 8 (n mod 8))] |- _ =>
      apply (rw_cells_transport asegs _ m1 m' _ _ H MU' WM'); cbn [disjoint_from cells_size csize Nat.add]; lia end.
Qed.

Lemma allocate_p3b_fillL : forall sp gp ra0 t0 t1 t2 a1 a2v a3 a4 a5 a6 a7 t3 t4 t5 t6 s0v s6v s9v s3v
    fr0 fr1 fr2 fr3 fr4 fr5 fr6 fr7 fr8 fr9 fr10 fr11 fr12
    (F : bvmap 5 word) fc (m : mem) (n AB B T lo b1 : Z) (h0 uj lj j0 : list byte) (ctx : word),
  a2v = Z_to_bv 64 (Z.min n 4096) ->
  (1 <= n <= 2^31)%Z -> (0x624000 < AB)%Z -> (AB + needed2 n <= kHighMemEnd + 1)%Z -> (0 <= b1 < 256)%Z ->
  alloc_frame m (bv_unsigned sp) fr0 fr1 fr2 fr3 fr4 fr5 fr6 fr7 fr8 fr9 fr10 fr11 fr12 -> rw_cells asegs m (bv_unsigned sp) [CB 8 j0] ->
  rw_cells asegs m (AB + rz_size n + -16) [CB 1 h0; C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 ctx] ->
  rw_cells asegs m (AB + rz_size n) [CB (Z.to_nat (Z.min n 4096)) uj] ->
  (16 < rz_size n -> rw_cells asegs m AB [CB 16 lj])%Z ->
  rw_cells asegs m g_GOT_asan_flags [C8 (Z_to_bv 64 g_asan_flags)] ->
  rw_cells asegs m (g_asan_flags + 44) [C4 (Z_to_bv 64 4096)] -> rw_cells asegs m (g_asan_flags + 52) [C4 (Z_to_bv 64 190)] ->
  setshadow_cells m ->
  rw_cells asegs m 0xc6da8 [C8 (Z_to_bv 64 16)] -> rw_cells asegs m (tpA + 16) [C4 (Z_to_bv 64 0)] ->
  rw_cells asegs m g_MFHooks [C8 (Z_to_bv 64 0)] ->
  stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 32)%Z -> (0x624000 <= lo)%Z -> (bv_unsigned sp + 128 <= 2^63)%Z ->
  (AB + needed2 n <= lo)%Z ->
  mem_inv asegs m ->
  evt asegs (allocate_post fr0 fr1 fr2 fr3 fr4 fr5 fr6 fr7 fr8 fr9 fr10 fr11 fr12 sp gp (Z_to_bv 64 tpA) F fc n AB b1 ctx lo m)
    (MS (mkR ra0 sp gp (Z_to_bv 64 tpA) t0 t1 t2 s0v (Z_to_bv 64 n) (Z_to_bv 64 838776) a1 a2v a3 a4 a5
             a6 a7 (Z_to_bv 64 AB) s3v
             (Z_to_bv 64 (AB + rz_size n)) (Z_to_bv 64 (AB + rz_size n + -16)) s6v (Z_to_bv 64 B) (Z_to_bv 64 0) s9v
             (Z_to_bv 64 T) (Z_to_bv 64 1) t3 t4 t5 t6)
        F (Z_to_bv 64 0x3717c) fc None m (seg_rom asegs)).
Proof.
  intros until ctx. intros Ea2 Hn HAB HABl Hb1 FR FRj HD UJ LJ GAF FL1 FL2 SS GLS TLS MFH ST HLO HIMG HSP HABlo MI. subst a2v.
  pose proof (needed2_range n Hn) as NR. pose proof (needed2_ge n ltac:(lia)) as NG. pose proof (rz_size_range n) as RZR.
  pose proof (rz_size_mod16 n) as RZM.
  unfold alloc_frame in FR. destruct SS as (SS1 & SS2).
  unfold kHighShadowEnd, kHighMemEnd, g_GOT_asan_flags, g_asan_flags, g_MFHooks, tpA, g_got_real_memset, g_real_memset,
    musl_memset_entry in *.
  change (838776 + 44)%Z with 838820%Z in FL1. change (838776 + 52)%Z with 838828%Z in FL2. change (6300696 + 16)%Z with 6300712%Z in TLS.
  move GAF at bottom. move SS1 at bottom. move GLS at bottom. move SS2 at bottom. move FL1 at bottom. move FL2 at bottom.
  move MFH at bottom. move TLS at bottom.
  pose proof (munch_refl [(AB, AB + 16); (AB + rz_size n + -16, AB + rz_size n + Z.min n 4096); (bv_unsigned sp - 32, bv_unsigned sp + 128)]%Z m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  pose proof (munch_refl [(AB + rz_size n + -16, AB + rz_size n + Z.min n 4096); (bv_unsigned sp - 32, bv_unsigned sp + 128)]%Z m) as MU3.
  zhide.
  do 6 zstep. rewrite (sx32_small_A 190) by lia.
  call (memset_callZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ (AB + rz_size n)%Z 190 (Z.min n 4096) uj).
  all: try (arith_goal; lia); try eassumption.
  do 6 zstep. fold_reg 10%Z.
  zstep.
  do 6 zstep.
  replace (bv_unsigned (Z_to_bv 8 b1)) with b1 by (rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 8) with 256%Z;
                                                   rewrite Z.mod_small by lia; reflexivity).
  zstep. sb_fix.
  zstep. zstep; fix_lit_store.
  zstep.
  destruct (Z.eq_dec (rz_size n) 16) as [R16|R16].
  - ifT. p3b_hooks sp FR FRj ST.
    rewrite R16 in *. lia.
  - ifF.
    pose proof (rw_cells_transport asegs _ m _ AB _ (LJ ltac:(lia)) MU3 WM ltac:(cbn [disjoint_from]; simpl_sizes; slia)) as LJC.
    clear LJ MU3.
    zstep. zstep. ifF.
    let mm := amem in
    let bs := eval vm_compute in (option.default [] (image_bytes asegs 0x10338 8)) in
    assert (RCM : ro_cells asegs mm 0x10338 [CB (length bs) bs])
      by (apply ro_cells_image; [eassumption| vm_compute; reflexivity| lia| cbn; lia]).
    cbn [length] in RCM.
    zstep. zstep. fold_reg 10%Z. clear RCM.
    zstep. zstep. zstep; fix_lit_store.
    p3b_hooks sp FR FRj ST.
    all: try (intros _; eassumption).
Qed.

Lemma allocate_p3b_specL : forall sp gp ra0 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 s0v s6v s9v s3v
    fr0 fr1 fr2 fr3 fr4 fr5 fr6 fr7 fr8 fr9 fr10 fr11 fr12
    (F : bvmap 5 word) fc (m : mem) (n AB B T lo b1 : Z) (h0 uj lj j0 : list byte) (ctx : word),
  (1 <= n <= 2^31)%Z -> (0x624000 < AB)%Z -> (AB + needed2 n <= kHighMemEnd + 1)%Z -> (0 <= b1 < 256)%Z ->
  alloc_frame m (bv_unsigned sp) fr0 fr1 fr2 fr3 fr4 fr5 fr6 fr7 fr8 fr9 fr10 fr11 fr12 -> rw_cells asegs m (bv_unsigned sp) [CB 8 j0] ->
  rw_cells asegs m (AB + rz_size n + -16) [CB 1 h0; C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 ctx] ->
  rw_cells asegs m (AB + rz_size n) [CB (Z.to_nat (Z.min n 4096)) uj] ->
  (16 < rz_size n -> rw_cells asegs m AB [CB 16 lj])%Z ->
  rw_cells asegs m g_GOT_asan_flags [C8 (Z_to_bv 64 g_asan_flags)] ->
  rw_cells asegs m (g_asan_flags + 44) [C4 (Z_to_bv 64 4096)] -> rw_cells asegs m (g_asan_flags + 52) [C4 (Z_to_bv 64 190)] ->
  setshadow_cells m ->
  rw_cells asegs m 0xc6da8 [C8 (Z_to_bv 64 16)] -> rw_cells asegs m (tpA + 16) [C4 (Z_to_bv 64 0)] ->
  rw_cells asegs m g_MFHooks [C8 (Z_to_bv 64 0)] ->
  stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 32)%Z -> (0x624000 <= lo)%Z -> (bv_unsigned sp + 128 <= 2^63)%Z ->
  (AB + needed2 n <= lo)%Z ->
  mem_inv asegs m ->
  evt asegs (allocate_post fr0 fr1 fr2 fr3 fr4 fr5 fr6 fr7 fr8 fr9 fr10 fr11 fr12 sp gp (Z_to_bv 64 tpA) F fc n AB b1 ctx lo m)
    (MS (mkR ra0 sp gp (Z_to_bv 64 tpA) t0 t1 t2 s0v (Z_to_bv 64 n) a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 AB) s3v
             (Z_to_bv 64 (AB + rz_size n)) (Z_to_bv 64 (AB + rz_size n + -16)) s6v (Z_to_bv 64 B) (Z_to_bv 64 0) s9v
             (Z_to_bv 64 T) (Z_to_bv 64 1) t3 t4 t5 t6)
        F (Z_to_bv 64 0x37160) fc None m (seg_rom asegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_R_allocate3L ()) [] "#%aDp%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%~!s%,g002;Q!u$$2gS1;!tw$!to&<O1S1=Q1:O2Q10Q11Q!ts%>O1S1?!sc%3LS1@!sD'!uC$AO1S1BO1pB1!v3$Cg003nS1DQ!s%1g004LS1EQ1BO1S1FQ!s%,:g004lS1Gg005GS1Hg005cS1I!ti$f!t^$Hf:g006AS1JQ1I!u,/K!s6$;!s%-!s?&L!s,%MO1S1NO2S1OO2O2g006^S1P!sl'!s%J;!s/42!t:/QO1S1RO1S1SO1S1TO1!s$ES1U!uR&g007:S1Vf;g007WS1Wf<O1O2Q1Vg0093Q!v%&O2O2Q1G!sX%:MS1Xf8O2Q1Pf8!uE-!yk$YO1S1Z!sY%g00:kf?g00<KS1[Q19fdO2fNfMfLfKfJfIfHfGfFfEfDfCfBO?g00=5S1\g00>MS1]f@Q!s^%e!st$?dS1^g00@DS1_g00A[S1`g00C2S1aQ!s%7g00CQS1b!ur,c!s1,df6!s}$D0S1eQ1_O1O3O4Q1\Q1]fAQ1VQ1V!u5$DPS1ff@O1!sU$ElS1gQ!|\%hO2Q1^Q1_Q1`!t@$b!yO'^Q!tq$FJg00GaS1iQ1Af;O2O1!sB+HGQ1iQ19Q1XO2S1j!sA-I^S1k!sD%f@!s[0K5S1lf6O1Q!u&,!s$'!u2'BQ1Vf@Q1ffA!x=%!tp&g00LLg00LlS1mfA!zI4Z!v8'nO1S1oO1S1pO2!uH'!vA/!{,%!uy$qQ1ffB!t6%!tL$DfB!v21!s%8d!zU3f;!t31!~7%!sz'g00MI!s}'l!v8%g00NiS1r!v>%!x04E!x0$r!u\-;Q!#3s$sO1S1tO1S1uO1S1v!vA,!w:&Q1pO2S1wO1S1x!t%,S1y!t++F!t+7!}E$z!uH&!s{5I!sN'!s%%s!uu-!u92g00PEfGO1!t<&H!wr1;!s+1!s/5!~g$S1{!w'3!s$,!vj2Q1q!ve:I!~l%QiS1|!sL$!uM-j!sX8Jg00S>!t/-j!uS4TWQ1]fKfF!~>&pO2O4Q1HfGg00UkS1}!s?&!t>$I!#8`%~!#47$HQ1UfH!s0&V!sO&s!sO&YO1S20O2Q1JQ!#7J+MO1S21O1S22O2S23!sc'fMQ1WfNO1O2fJ!~<$VHQ1]fP!s2$W^fPfEO!#5R$G!sX$IQ1SO1S24Q1WfP!xT%H!s2&!#38%!|&%LO1S25O2!ya$!#5d%Y@S26!#:2$YZS27!s^+I!#:s$28O2Q1XO3!sT$Z:fQg00[YS29Q1KQ2!us$PQ1XQ1KO2S2:!tI$X!s?/23O2!|G%!|M'H!sV,;g00\AS2<g00\]S2=!s|%f1O3pB0000i202HapB0120Q2;Q2<!t0'!s}/120g00]AQ1WfSO1Q!u+%!t6%!s8$!s5+!s@-!uc%U!sU&S2>!tv2!uY%1NO2S2?Q!uQ+1N!uj,O!sY1S2@!tr&!u?%1N!u?,!u9%S2A!u<0!sh0!sF$Bp-0Q1DQ1eg00^2S2CO1Q1EQ2CO1g00^^Q1Df1O2S2Dg00_<S2EQ1D!sB$_ZS2Fg00`>S2G!s;'`iS2Hg00aHS2IQ2Ig00ahS2Jg00bHS2KQ!sQ&Q2HQ!sG$Q!sB%lS2L!sB:cPS2M!yJ%d;S2N!t}$!#=,&g00d^S2Og00eE!s@$3O2S2P!|r$ehS2QO7S2Rg00fH!t-7f3O6O7g00flS2SQ2IO1Q2RO8g00gN!sW,JO2S2Tg00h0f0f2g00hbS2Ug00i<S2Vg00i\S2WO2Q26Q!s6$j<f0f2O2Q2WO3dg00jh!tm$Xf!~`$S2Xi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!xH$4i254__p!s4%5!x3'!}X+3O1f0O2S2Yf!zK'!s<&1!xp04!s+$5f0Q1HfW!y6$fWfLO3i267__arith!tM$6i277__sat13!s7$7i28!s7&4!s7$8i29!s7&5!s7$9i2:!s7&6!s7$:i2;!s7&7!s7$;!#43'QQ1ffQ!|G%W!s/%g00kGfRO1!uM'qQ1ffR!|k+!s2$!uM$n!#BK'liQ1^g00nDS2Z!#F|$O2S2[g00ndS2\!s9%fRQ1VfR!#8?$4Q1^Q2[Q!sC'!#4q%RQ1f!~$%S2]Q1hO2S2^Q1VQ2]Q1mfS!#5'&!se5!#7^&yO2S2_Q1~O2!s^$_Q20!sW%eQ2[!#@D&S2`fT!u2$oDQ2`fTfTO3g010ZQ1]fUO2g0125!s2$fU!s@$3K!v/&!#7$$U!#7$,U!#7$'UQ!#6x/Q26Q1DQ2>Q1XO3S2af4O3Q2ag013fQ28Q1WfVO1Q1XQ2Ug015Bg015h!#4p&!#6[+8O2ef0O5g016IS2b!uk&!t,%1WfW!tP$g016cQ28f0!#7t$2S2cO3i2<1q!zn$<O2Q!sb5XO1Q2cO3!sI%g017@S2dQ1]g018SS2efhfgfffefdfcfbfaf`f_f^f]f\f~f}!#?I02!#>O02!#>y32!sA4S!#>i<!s$02S2ff[fZfXfWfSfNfTfYOHg01:5S2gg01;IS2hf|!tc$2ff{fzfyf!#?L%fXO2fxfwfvfuftfsfrfq!s@&WO2fi!u<'VfWQ1ffX!t>%iO2!s?+Q2i!zN$O2f!#GF&VO2Q1jfj!s5&U!sT,!#5}&S2jfpfofnfmOOf[!vJ7!vP2;!s;4z!u|/S2k!s/'lO1S2mO1S2n!sD,oO2S2pfZQ2SQ1:O1S2qfYg01<]S2rQ1]O1O7O3f0!xp0Z!xp&g01>;S2sQ1:g01>YQ2pg01@7g01@WS2tQ11!ti'<O1S2uO1S2vO1S2wg01A?S2xQ2w!#A0&!s%+5!tm,yO1S2zg01AbS2{Q2wQ2zO2O3S2|O!#A|$RO1S2}O2S2!}w$:!tt$:f0!vYR!#EV/S30!s5/O1S31O2S32O3i2=1b!{`$=S33Q!ur$!xa-~Q2o!}>$33Q2UQ1:Q3!~5':Q32Q32O3e!sV01[Q19Q2!#BY'1BUQ2oQ2~O2O6g01D;S34!sI%g01D`S35Q1>Q19g01EKQ1>!v`$1!v#%36Q2|Q1iQ36!~-$O5O3O3S37g01F3Q2pQ2|O2O6!t_'7Q32Q1:e!x9$GQS38Q1]Q2eflfkfjfi!~$5p+01Cp+01BQ2f!~5$\f[fWfRfXf]OHS39Q2hp+01A!sP0p+01@f~f}fp!{c&\O2S3:f|!},&!|y&!sC&[O2S3;fm!|t,[Q1ff\!|1$3<O2S3=!vd,3<!|w&S3>fo!si&ZO2S3?Q1jfn!s8&YO2S3@Q2j!~-'OOf_Q2pf^Q2qf]Q!{V&Q2x!w#$!zS/!|v5!s+'2y!y</A!yM1O1S3BQ2{Q1>Q3B!zv$3Cg01I0!t3$=Q1IQ!{{$3D!sL$!s7$!sk$2O3!wq$S3E!tX$4O1S3FQ2gg01I\S3G!x,$!s+?g01JI!~1%3Hg01K6S3IQ1:fqO2S3JQ3HO4S3KQ!s;%wO2S3L!s;$!s8&}O2S3M!sx'H!s<%Q3?O2!sa&N!sQ'!xR$O2S3O!tT1!sZ&fm!sY&!s5&{O2S3P!t#32j!t#+QO4!t%/AO2S3R!u]7!t/'u!sa+S!tu':O2S3T!sO3n!sO+U!t0/@O2S3V!t&8Q3>!u41yO2S3W!t#3sO2S3X!t&&YO4O4O4S3ZQ2q!wk=!sb'v!tc+[!s8&pO2S3\!tX31!v@,]!t]'Q2fO2S3^!u2:=!u21zO2S3_!tN3tO2S3`!t$&a!u0%b!v;,CO2S3c!u7>Q3;!tg+d!s9'!}C$e!sP4@!sP+f!td+~O2S3g!v:9o!sV+h!s8&xO2S3i!sN3rO2S3j!sQ&kO4S3l!wK'mf_!#8Y3;Q!#;I+O2S3n!~a2O7Q2UQ1@Q1?O1S3o!t4$?Q3!v&$p!#7v$3og01KXS3qQ1]Q2pO2Q3pO3dQ2UQ2Vg01LZS3!tf$s!#K2&1M:S3tQ3CO1Q3r!sR&1@Q2Zg01N:S3u!#G-$3vO1S3wQ3IQ3vQ2\Q!s?$Q3EQ3FO4O2S3x!tR&wg01NfS3y!s{&xO3dg01OWS3zQ!#iE%1Q3S3{g01R;S3|Q2g!zQ=!s+%kQ3i!yM&gQ3dO4S3}Q!xq,U!w:&|O2S3~Q!}e'!~[2!{2&!#6y%]O2O2S40Q3hO4Q!~+3H!sR/!#G?%\Q1ff]!we$41!#8,%!{4+_Q!zg&42O4S43!|vC!#5/$S44Q3JQ!|L%^!tQ?41!t;-PQ3S!t;%5!{|,DO2S46!t=:T!t=&7!vH&0O2S48Q!#60$!#3n4\!sU&9Q3WQ3YO4S4:!z|%f`Q3nf_Q2qf^!zZ,O2i2>1tpB012>!#=Z$f0O5Q!#=S$39Q!{Z$!{;4!#:v32!s%4!#`;72!#;H6!s;-2!#;704;!s3/<!sB/!s9%=!s95>!#;j%4>O2O3S4?g01SBS4@g01SnQ2W!#;u%!#;m-!sn$!sT$A!sD7<!#<3&xQ36!s8$;O1S4BQ2{Q36Q4!#<|$4CO5S4DQ3F!{~-!#7]-bQ!#5R2d!zk1!#L44!v{2!vf2;Q1R!uw5E!s93O1S4FO2S4GO2S4HQ!#6-$gQ!#5-&!#5'5!wS%mO1S4I!sm+2S4J!#533S4KQ2UQ!#5-'4?O2S4L!#5-&Q!#5%$3nO2Q4LO3dQ!#4q&Q3tQ4?!#4l-!#4T4!vl$O4O2S4M!#4T&Q3y!s^%4M!#4O$TZS4NQ1!tb+f]Q!#Fc$32Q35!wx$9Q4CO3O3S4OQ1dQ1Fg01V=S4P!#Fy$VfS4Q!s1%WDS4Rf0O1O4i2?2bs!|$$?Q4!ww%{!#6^$XDS4SQ1CO2S4TQ2\Q!s4$g01XmS4Ug01YVS4V!yU$:Q4Af0!x_&!#3d-45Q!~S247Q3e!~8+!}n'O5f`!uG'!#ET%Q3!x=$WO3!~-$O5f^O4O2i2@1x!t~$@Q3{Q3|Q4KO2S4Xg01ZFQ1]f]!yz4!s/$!#Kh34Y!#i=+4GO1S4Z!#i@+Q1bQ4GQ4OfH!#:x&_O1!xm$_Q4Z!#K@%[iQ4OQ4YQ1VQ4Yg01]JS4[Q1b!#[,$1]j!ui$O!#7O,[!w{%O2Q1g!#h>$4\!#W-$!#Hk'1Q!s9%g01^HS4]!xR$6!xL$g01_hS4^!sK+6g01aL!tQ$b!tw$D!#W=$4_O3O5O:g01bfS4`Q4XO1O;Q!#Q1&dAS4aQ4GQ2tQ36!~S'v!~K&1v!~K%bO2S4c!#P4+@!#GE$4d!s1$FQ4dg01e^S4eQ1]f^f0Q1c!#BH'!#N5&Q!z@$Q4QQ1>Q!z6'O3S4fO2S4gQ2qn10112@00021112?00!si%g01fcQ1wO1S4hO2S4i!#Y:%=S4j!#PX24FQ4c!vh$!sB&@Q1FO1S4k!ss$Fg01h6Q1xO1O2Q4kQ26Q!u>-f0Q!tY;4iO3i2A1o!tI$A!tF&4h!v3&4dQ48Q!ti,Q2U!s:$i!~&%!s1$!sE$e!v0;g01iM!u]$!v8%g01j_!s6%6Q!vy%]!#Bp5!s/0;Q!#5i8lO2S4m!w]$g01l>!ss%4lQ1yQ1bQ1xQ1cQ4mfG!{L51xO2S4n!#T;%!sA%g01m^!sb%O2Q4nO3e!#_>$o6S4oQ1c!uk&oQ1cg01oU!w7%!sL$!x?$20k!ws$lQ!|6+O1S4p!#UI'4mQ4pO3eO<O6!|E34GO2!xS+^!x`+6!#3@%4G!#5a,b!#5a$qQ4]!s?$6!s9%6!wZ%g022<!v&&qQ1c!xs$f!#5]$S4rO5S4s!w{&!x2&s!x5$deO3Q!#UJ'm!#UL:p+01Dp+01CQ2ff`f_f]f\fXfSfYf^OHS4t!#6&J4H!#6&1S4uO4f`Q4J!#@u1!#@<B!#TF4!#@<7uO1S4v!yW,w!yj5x!s95y!#?v&y!#3?$zQ4@g023\!#?q+1IQ1sO1S4{!#?[,x!#?y&|!#?y6w!#?y%4bO5S4}!#?[0!s+/!#H<04i!#H2,42O4Q2qQ4uO4S4~f`!|X6!#>=+S50O2S51!#Dq3S52!#>@0zO2S53!#>@14JO2Q53!#>@3z!#>@A}!#>@&54!#>@/zO1Q54O3dQ!#>;0^!zt&4r!#46%3{Q!#=:,Q4UQ!#=0+|!#=0'!s+<YQ3W!#I3%VQ47O4S5!zK/hQ3M!vq+!#Cd044!#K}/^O2S56O2S57Q49!#LT5!#L$6]Q1ff^O1O2S58!#L$2!#Jk'59!x7%!u;<H!#ND&S5:Q3j!#K}F58!t8-~Q3[O!#Y?/EO2S5;!t:940!t:&<!}Z$dO!#Nd-K!#N0+O4S5=O4O5fa!#4U&JQ4WO3f`!#@d$_O4O2!#@_/52O2S5>f0Q4`Q5>O1O;!#3z%4tQ!{%$!z_4!~[=!s55!~s;8!{k,?!~@3!s$3S5@!~P&5@!}w$5Ag024HS5Bg0254!~+&!~J/!s{$!#K#%1=Q1X!sA'~!s<+1Q1zO1S5C!}T&2v!t:%!~r$5CQ5D!t:%EO4S5F!~m&!v/$2V!#9T$5fS5G!w'$hQ1jO3S5H!#<$9!#5S,!#l_&!uW1IO2S5J!#JS6!s[%lO1S5KO1S5L!s[,MO2S5Nn010!s#$20000S5O!#3U3!#3R/5AO2S5P!#3R151O2Q5P!#3R25A!#3R@!v6$!#3R$Q!#3R-!s^$5QO3dg026SS5R!zh$!z/$!#6S7!~`2!#6S,cQ!}B'5=O4S5Sfaf0!{5$f_!#S{0B1y!{@$B!wg%Q!wb'g027oO3!{w&51Q35Q5C!s2$EO3!s?/4WO3!vm-101Q5Og028TS5TQ5HQ50Q5IQ5MQ3F!y9$E!#G+%5IO2!s1'MO2O9O4g02:4S5UQ2VQ5HQ3rQ4_Q!#qY%X!#?I%1jO2S5VO3S5WdQ5Wg02:PS5X!sK'D!wP%g02:lS5Y!#@#&hO2S5Zf0O2!wb$i2C1z!up$CQ3sQ5Vf0O6i2D1HpB212!sk&Q5YQ5ZQ5V!s\&e!s='H!s5%O4!xe'rQ5HO3Q5X!s4&2VQ2d!#?k%ofn!#?o8p+01Fp+01EQ2ffbfaf_f^fZfUf[f`OHS5[!#]qEaQ3_!#5v%RQ5<O4Q!#5g'49!y'-!#@H15:!#8e/_O2S5\O2S5]Q3K!#9<4!#8e7^Q1ff_!#8e$^!#8e2!#7S&O4S5_!#8eB!#:z$S5`Q3XQ3]O4S5a!#8hB^!t;+S5bQ3MQ44!#8k0FO2S5!#fe957!s`&dQ4HQ47!#;O/k!#:s-e!s,%ffb!|1%f0Q5JQ!#3I2faQ2qf`!|k-!#K3'!#KS$aQ56!#O10X!#O1&X!#62$gO2S5h!#x?05\!#Mf'5i!#Mf1f^Q5!w9$Q!sA&Df^!#zq&!xE'0O2S5j!sm,C!#I\$Q56!#IE'56Q56O3e!x?&XO2g02;If^O1!#IV4!s^$!tD&4^!tP'6g02;jS5kg02<RS5lQ56!#I_+5gO3S5mO3S5ng02=>S5o!sG$6!sA$!#w`'5nQ56!#w`$!#<;%5[Q!w>$5N!v}2!#<;9!#<%:!s8/4O1S5p!#9C4q!s95r!#</&r!wg%sg02>]S5tQ5l!#;j%2}!#<,,q!#<,0IQ5pO1S5u!sI&5u!sD$5gO4S5v!#GQ/!|/5!{e/5bQ5]!{D'5cQ!zQ'wfb!#<%5!#;3-xO2S5y!zZ4!#:z0sO2S5z!#:z2NO2Q5z!#:z3s!#:zAv!#:z'{!#:z/sO1Q5{!su$!#l4%!#:x>!s+0S!}D$H!}X%5dO4S5|Q!~6,K!#5:,!#D915`!#5:/`O2S5}O2S5~Q3k!#5i4!#5:7_Q1ff`O1O2S60!#5:2!#3z&S61O4S62!#5=B!#7O$S63Q3`!#5=$6!#G#B60!#5=+65Q48Q5:!#5=0GO2S6!#k~95]!tx%4H!#8i$!#7|+Y!#7H+S67O4O4fcQ5yfbQ2qfa!#>c-!#k[%5kQ5lQ5\Q5mO3Q5\!#kf,5[Q!zK$!z%4!#FsT;!~04t!{5+68!}Z3!s$3S69!}j&69!}j$6:Q5Bg02?I!}L&!}D+1IQ!sv$!}g,!#G1'4{!sb%;Q2xQ5CQ28!#F\%28!s?%<O4S6=!}x&!up$!#F\&@;S6>Q19Q5\Q4hO3S6?!#F\6;Q5KO1S6@!u/,AO2S6B!#FK5!sK/CO2S6D!#F;16E!~?A6:O2S6F!~?3yO2Q6F!~?36:!~?A!um$!~?$6G!~?/!s^$6GO3dQ!#F67!|&5!{`/65Q5~!{?'66Q67O4S6HO4fcf0!zQ;!#F1&6?!#Ec&y!#E|+6<!#E|-y!#E|66EQ5TQ6?Q5xQ6AQ6C!#Ew%6<!#El%6A!#Ew'6C!#Ew$!#<q&wQ1:!#Cg+p!#Ci:!}U$p+01FQ2ffcfbf`f_f[fVf\faOH!#IM9!#5418!#54,61!#IM$!v:%!uw'!z0%}f0O3Q6BQ!y83!v_5!#?:%g02@hf_Q1pO2g02AJS6IQ1P!s8&Q1HQ1pf_!sB%nS6J!s?&O3Q6Jf`!sK%2VQ!s[%a!s[/aO2!v=,sfrfq!vC7p+01Jp+01IQ2f!vP$cfbf^fYf_fd!v=;!vI0:Q3g!#58$!#8I+!#6>/fa!#6=,K!#65-IO2S6L!s['a!s['wO2S6!#YB+!sT'HO2S6N!tW7HQ3~!t-&O!tH0cO2S6PO2S6QQ3S!{?%!s`3!#9e3bQ1ffc!#9e$R!#9e2RQ63!#Gy$!#9_BM!t`&SQ3L!#Y]F6R!t5,6Q!sJ-!#<h$S6T!v,1JO2S6U!tK:!uz-b!wD-VQ4H!sL,5!vS%!#@`$!s<&[Q3VQ5`!uY%O4ff!{G06PQ1wO3S6W!{K8eQ2qfd!{K/f1Q1Pfb!zV%!#Pc$6WQ2W!~2&1!#iI&DQ1p!#Pk&!xm$XO3S6YdS6ZQ6YQ!#Pi%p!#Pi'Q6J!sU'!u[$eO2S6[O2f0O2S6\Q2W!#H<+sQ1Dfd!sa/f0!$b~$6]!sO/!$N?%G!sM,!$Rc$6^!sL$Q1Pf2f!y+$_!$[b&P!sI%!sX,!sG&`!s~&1000S6aQ6_!sI,3f2O2S6b!sI-g02BK!sq%f0n20!vt'1!vu$000i2E1m!tu$Ei2F1n!s1$F!u$&6apB112E!s+$Ff0fe!vH&1eQ!$Z--Q2DQ!$Yu%Q2F!$Wt6Q!$Y;8Q2M!v\$Pg02BkS6cQ!$Y<%!vb$dO4Q2QO7S6eQ!$XQ&6eO8Q2TQ2X!$WD$!$W8$!$W/$!u2$4!sf$P!wO+f!vj$!s3$!$V]-f0fff3O2S6g!$VE$O!$V<$D!xk0dO2S6hO2S6ig02CRfd!$^L&I!$pc$6jO2!$^Q+!s4$!$^Q%JQ1K!s7$S6k!$_72!$^Y,6j!$^Y2!$^V/!sb0120!wCZ!$]t7Q2R!w]CQ2OQ!$]n+2!s%[oO1!s$IS6lO2!xd&O7!xc+!u6;!u3@!u,%XO2S6m!u>$P!t#&!ukD6cg02E0S6n!so-KO2S6oQ19O3!to+!zIHGQ2YQ1Hf0Q!uS$!$wT%!$_V$2!z[%6kO2!z]4gf\O!st%!$];$!$]0$8O2S6pO6Q6Xf0O6!#]f/!#4h'6PO2Q6!uq$q!~k$!#]q&6W!s5%!#]q'2WQ6W!#]q'2WQ!#]q-!$U^'!#=u2p+01Lp+01KQ2ffhfgfefdf`f[faffOHS6r!#=tD63Q3R!#:2%!#<%'HQ6Q!#9G%s!#:0-!wC$t!#9@+!#=Z+!#:F;!#>x$S6u!#:Q%6[O2S6vQ4!s\$L!#:v=!#=C%dQ1ffe!#=C$w!#=C2cQ6O!#:f$S6x!#=FBV!tY&yQ3W!#P#%z!#=IBw!#<J,{Q6vQ6S!#=;0LO2S6|!t@:!uh%hO2S6}!sk&~Q4HQ6VO4Q!#@x'5:Q3OQ!#><$S70!s,%1fhQ!#^I&!#<x6gQ2qff!#EE4S72g02ESS73!wx$!#D,+p+01H!#GS,1wQ6hp+01Bp!$S=&!$S0$!$Ry1!z<;!$_T=[fZ!#=+1!xh$Q5j!#^a16hO2Q1mfd!#GE&G;!s2$!#6^X!#:>,!#6OE!#:v'!#3EF6fQ1H!#:^8ef2!#3#&O3O6fYfXfWfVfUfTfSfRfQfPfO!%'Y8Ow!~D,!w+<!x5,Q2f!w9$dfcf_fZf`feOHS74!#I:E`!{e'Q5c!z=&!}h+S!}~/!}H16SQ6}Q3[!zm/!|78!}b%cQ1ffd!}b$75!}b3!{I'!#H#:6uQ3i!#GnF75!#Gn,}!~`&Q!#4F+!st%s!|w$K!#5--4!#IU/O4S76fgQ6BffQ2qfe!|[/e!#G6&h!#G6$77!#85+i2G1C!y1$Gf0O1!#NL%b!#F~-3rQ!#FV;\Q3r!#F:=]!sE/!#F02^!sC$!zI$f2O2S78!#F#&Hf0f1!#F#+`!sl&1000S79Q78!s@'b!s@-g02GZ!#Em>!#UZ$!s+$@!t[&79!{`$B!s+$@!#Ec|6d!#>l/S7:!~;+7:!#>0G!w]$0!#S5'!$u/1Q!#EH&S7;!#EK'6iQ!#=l;q!#tL/!xS$!#tL1!#=Y,3rQ72!#nU+1wQ!#n421w!#7Y+<!$<t21p!#lo&7!#Xw$!#S;%7=!#6K%1w!sg$!$fQ,6X!#mJ+!sf+6!#b0%1wQ5mO3S7>Q5oQ1w!#m-37>!#Yf$!#m-+6rQ71fhQ6D!#9b1!#m-P!$5[+O1S7!$&03S7!$%x&7!$%x$7AQ!#lj:7!$%q&6;!#lO$7B!#lO/!#>@4!#=v-6{Q6M!#=U&6|Q!#<W$fhQ6B!#<;3!#`i/7AO2S7C!#`i16DO2Q7C!#`i27!$#~A!u%$O4O2S7D!#`i-!s^$7D!#l&V6TQ3O!#5d%NQ6~!uU%!#5H'!#8&,!#5x1y!#VD/f!yR$5:!#CS5!#896eQ1fff!#89$E!#89146!w-&!#Y:D!#EQ%3_!#8GGE!t2-8Q6u!#Bi0MO2!t496v!sZ&HQ6s!#;'-5`!#Dq-O4fiQ6BfhQ2qfg!#kd5!|3$f0O5Q!#B;$L!#B@;!}V%p!$nH'!#B@t!#90$!#9P+!~r%!#B?,7=Q1mfe!#B7&H:!#7O$7;O3O6fZ!#@5LOwOBi2H3sfEpB212H!#@B%!#?^$!#<1$D!#<17!#;{-!#;v+n200212=000010211000!s'$i2I2b0!sU$I!s+$=!$/J$HYQ1pQ2?Q2@Q2AQ2B!#9a2g02J6!#9>%!#9h&!#QaU!#QV$!#DE'!#:=C6cQ!#QQ$6oQ11Q1M!%=9%!#S<&!#:?8!#Q-'!#fI%P!x2$OO2O2f!us%!#Pv1O6OBOB!wA02e!y==p+01Ep+01DQ2f!yJ$^f]fYfTfZf_!#fn$5SfaQ5N!$3r43eQ5H!wz,!tF,!s0,i2J3Hz!%',$Ji2K2!s2&!#]t%!#?''1012!$Oi%i2L1e!sd$Li2M3Hzm!s3$Mi2N2WM!s2$Ni2O2MU!s2$O!u[,!#Jv5!zv&yfx!#4=&|O2S7F!{0$SfRfNfIfOfT!u`%2hfw!sR$7F!|w&g!#5E%SO2!}'3!s@&RO2fd!t'&2]!$VQ'2^O2ff!sJ&QO2Q1jf!#<m%fPO2Q2j!wT'OOfVQ2pfUQ2qfT!v}0i2P3RZR!u^$Pi2Q2NG!s2$Qi2R2N!s>%Ri2S2MI!vt$Si2T5HABl!$S<$Ti2U3HSP!s3$Ui2V4HIMG!s4$Vi2W3HLO!s3$Wi2X2ST!s2$Xi2Y3MFH!s3$Yi2Z3TLS!s3$Zi2[3G!s3&[i2\2S!s2%\i2]3FL!#5M$]i2^3FL!%8W$^i2_3GAF!s3$_i2`2LJ!s2$`i2a2U!s2%ai2b2H!~P%bi2c3FRj!s3$ci2d2FR!s2$di2e3Hb!s}%ei2f4HABl!s4$fi2g3HA!#EM$gi2h2H!#d>$hi2i3ct!$]N$ii2j2j!#Ex$ji2k2l!t3%ki2l2u!s2%li2m2h!sJ%mi2n2!t>&ni2o2!vr&oi2p1!vI%pi2q1!tE%qi2r2!tQ&r!s+$!uj%Ei2s2fc!s2$si2t1!s=%ti2u4fr1!vQ%ui2v4fr1!t;%vi2w4fr1!tU%wi2x3fr9!s3$xi2y3fr8!s3$yi2z3fr7!s3$zi2{3fr6!s3${i2|3fr5!s3$|i2}3fr4!s3$}i2~3fr!#8B$~i303fr!tR$30i313fr!tQ$31i323fr!tP$32i333s3v!s3$3i343s9!s3%4i353s6!s3%5i363s0!s3%6i372t!t\$37i382t!t[$38i392t!tZ$39i3:2t!tY$3:i3;2a!uA$3;i3<2a!sb%<i3=2a!sb%=i3>2a!sb%>i3?2a!sb%?i3@2a!u<%@i3A2a!u;%Ai3B2a!u:%Bi3C2t!sJ%Ci3D2t!sJ%Di3E2t!sJ%Ei3F3r!sW&Fi3G2gp!s2$Gi3H2s!s2%Ho").
Qed.
