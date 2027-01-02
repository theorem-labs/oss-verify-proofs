From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.AS Require Import MainExport MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import MState Mem Cells Step Frame Arr InitMem RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AImg ABase ALayout FsKit AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_j2pBase A_j2pStk A_j2pImg A_j2pKb A_j2pSym A_j2pRep2 A_j2pLay.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_A_j2pFake () := KReplay.lz_vm "##3|K47Corelib4Init5Logic2eq01I!s@+7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3mulK!sa?2!sD=8positive!sKI3!u329Datatypes3nat!sj/!sE7!uW-!uq20I!s_;4bool!us-5!ur$8PeanoNat3Nat3eqb!v;=divC45stdpp9bitvector;definitions;bv_unsigned!ve>N02C4ELinuxProcessSemantics?!s<23Run5en_sp!te<6moduloC<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr22Sp9A_j2pBase:jV_top_idx!s~p2jV!svc5AsanW5ABase4al_VK!swn7alayout01K!y\A1C!tDq_fake!w1rL!tri7AL!v2$7al_dtls".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

Lemma rwc_at : forall (m : mem) A A' cs, rw_cells asegs m A cs -> A = A' -> rw_cells asegs m A' cs.
Proof. intros m A A' cs H <-. exact H. Qed.

Lemma zbyte : forall (m : mem) A n k, rw_cells asegs m A [CB (Z.to_nat n) (zeros n)] -> 0 <= k < n ->
  mrd asegs m (wa (A + k)) = Some (Z_to_bv 8 0).
Proof.
  intros m A n k H Hk. pose proof (rw_zeros_sub asegs m A n k 1 H ltac:(lia) ltac:(lia) ltac:(lia)) as [[_ B] _].
  destruct B as (_ & _ & B). specialize (B 0%nat ltac:(vm_compute; lia)).
  change (nth_error (cells_bytes [CB (Z.to_nat 1) (zeros 1)]) 0) with (Some (Z_to_bv 8 0)) in B.
  change (Z.of_nat 0) with 0 in B. rewrite Z.add_0_r in B. exact B.
Qed.

Section JFAKE.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.
  Hypothesis HAT : ATOP = bv_unsigned (en_sp en) - 8388608.
  Variable U : list (list Z).
  Hypothesis HU : (length U <= 4096)%nat.
  Local Notation LL := (jL (bv_unsigned (en_sp en)) V U).

  Ltac jconj := repeat (match goal with |- _ /\ _ => split end).

  Lemma j_fake_eq : ABase.al_fake LL = 4096 * V 377%nat.
  Proof. ltac2:(KReplay.run1z (kr_t_A_j2pFake ()) [] "##Tup%1g0000g000JS1!s-$hS11g001ES12g001cS13Q!s%Cg002HO1!s$%S14!s,%5!s8'!s5%6O1S17p,1Vg002mS18Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%Fg003LS19!#4>0:!s5/!s$~!s$LS1;!sC?<!sC=!s$~!s$~!s$;S1=O1S1>O1S1?!sI;@O1S1AO1S1B!s;,CO1S1DO1S1E!s^;FO1S1GO1S1!#:O,I!sT9!sC%J!sC=!s$qS1K!sC?L!sC=!s$uS1MO1S1NO2S1OO2g003kS1PQ10Q11Q17g004ES1QQ10g004eS1R!}OV!s%IM!t}E!s$;S1SQ19!u6$5ES1Tg005bg006LQ15O1g006jp,2enO1O2S1UQ12!#@f,6!sm,VO2Q!ud$Q1RQ1SQ1:O2Q!sv$7\Q1UQ!sG%2Q14O1!sQ3<O2p,1VQ1;O1!s@1@!s@'=!s@3A!s@'>!s@3B!s@'?!s@3F!s@'C!s@3G!s@'D!s@3H!s@'E!s@3J!s@'I!s@3L!s@'K!s@3SO2Q1N!s:18!s%~!s%~!s%YSO1!s$~1S1WO1S1X!sPGY!sEAZ!x3'W!x338Q1ZO1S1[!sH'X!sH6!s%S[!t\?!tb'\!t@'Y!t@f!s%~!s%~!s%,\!vPE!s$~!s$I2!#O4%8<O1!x$%SO1n010!s#$2000!s4/1!s4~!s4~!s40001O2Q1OO3eQ!#;U09TS1]Q1U!u~'3!sN::dg00<5Q!sS+O2g00=Kp,1UO3Q1SO2!s`1g00=kg00??!sW&!sP%O1!sK%o").
Qed.
  Lemma j_dtls_eq : ALayout.al_dtls LL = 4096 * V 310%nat.
  Proof. ltac2:(KReplay.run1z (kr_t_A_j2pFake ()) [] "##Tup%1g0000g000JS1!s-$hS11g001ES12g001cS13Q!s%Cg002HO1!s$%S14!s,%5!s8'!s5%6O1S17p,1Vg002mS18Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%3g003LS19!}}1:!s5/!s$~!s$LS1;!sC?<!sC=!s$~!s$~!s$;S1=O1S1>O1S1?!sI;@O1S1AO1S1B!s;,CO1S1DO1S1E!s^;FO1S1GO1S1!#86,I!sT9!sC%J!sC=!s$qS1KO1S1LO2S1MO2g003kS1NQ10Q11Q17g004ES1OQ10g004eS1P!{jLK!tE?QQ19!t>$5ES1Rg005bg006LQ15O1g006jp,2enO1O2S1SQ12!#;y,6!sm,TO2Q!tl$Q1PQ1QQ1:O2Q!sv$7\Q1SQ!sG%2Q14O1!sQ3<O2p,1VQ1;O1!s@1@!s@'=!s@3A!s@'>!s@3B!s@'?!s@3F!s@'C!s@3G!s@'D!s@3H!s@'E!s@3J!s@'I!s@3QO2Q1L!s:18!s%~!s%~!s%eQ!z;=!s$uS1U!sKE!s$;S1V!xA'U!xA38!s%~!s%~!s%YV!vJE!s$_S1WO1S1X!sPGY!sEAZ!ww'W!ww6ZO1S1[!sH'X!xAf[!t\?!tb'\!t@'Y!y[~!y[~!y[j!s%%\!vPE!s$~!s$I2!#O4%8<O1!x$%QO1n010!s#$2000!s4/1!s4~!s4~!s40001O2Q1MO3eQ!#?J09TS1]Q1S!u~'3!sN::dg00<5Q!sS+O2g00=Kp,1UO3Q1QO2!s`1g00@Og00??!sW&!sP%O1!sK%o").
Qed.
  Lemma j_t_eq : ABase.al_t LL = 4096 * V 227%nat.
  Proof. unfold ABase.al_t, jL. cbn [ABase.al_V]. unfold jV. cbn [Nat.eqb]. reflexivity. Qed.

  Lemma j_afake_geom : AFake_iface.afake_geom LL.
  Proof.
    pose proof (j_alayout_ok en inp w V m mo J HAT U HU) as AO.
    pose proof (ALayout.ao_fake _ AO) as F. pose proof (ALayout.ao_dtls _ AO) as D. pose proof (ALayout.ao_t _ AO) as T.
    pose proof (ALayout.ad_fake_dtls _ AO) as FD. pose proof (ALayout.ad_t_dtls _ AO) as TD.
    pose proof (ALayout.ad_t_fake _ AO) as TF.
    unfold AFake_iface.afake_geom, AFake_iface.FAKESZ, ABase.ablk.
    unfold ALayout.aobj, ALayout.adisj in F, D, T, FD, TD, TF.
    destruct F as (F1 & F2 & F3 & F4 & F5). destruct D as (D1 & D2 & D3 & D4 & D5). destruct T as (T1 & T2 & T3 & T4 & T5).
    unfold ABase.sclr, ABase.iclr, ABase.AIMG_LO, ABase.AIMG_HI, ABase.KLS in *.
    jconj; lia.
  Qed.

  Lemma j_afake_cells : AFake_iface.afake_cells LL m.
  Proof.
    unfold AFake_iface.afake_cells. jconj.
    - jauto en inp w V m mo J.
    - apply rw_cells_cons2; [jauto en inp w V m mo J|].
      exact (j_find en inp w V m mo J (MCell (ZLit (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.AddrA.d_builtin_tls + 0xc8)) 8 (ZMul (ZLit 4096) (ZV 377))) ltac:(vm_compute; reflexivity)).
    - exact (j_find en inp w V m mo J (MCell (ZLit (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.AddrA.d_builtin_tls + 0xd0)) 8 (ZMul (ZLit 4096) (ZV 310))) ltac:(vm_compute; reflexivity)).
    - jauto en inp w V m mo J.
    - rewrite j_dtls_eq. jsym1 en inp w V m mo J.
    - jauto en inp w V m mo J.
    - jauto en inp w V m mo J.
    - rewrite j_t_eq. unfold FsKit.dc_at.
      exists (cells_bytes [C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.AddrA.d_builtin_tls + 0x800));
                           C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.AddrA.d_builtin_tls + 0x8dc))]).
      apply (rw_cells_recast asegs m _ [C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.AddrA.d_builtin_tls + 0x800));
                                        C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.AddrA.d_builtin_tls + 0x8dc))]).
      + apply rw_cells_cons2; jsym1 en inp w V m mo J.
      + cbn; repeat split; first [exact I | reflexivity].
      + vm_compute. reflexivity.
      + reflexivity.
  Qed.

  Lemma j_afake : AFake_iface.AFAKE LL [] m.
  Proof.
    pose proof (j_find en inp w V m mo J (MZeroC (ZMul (ZLit 4096) (ZV 377)) 88) ltac:(vm_compute; reflexivity)) as FZ0.
    pose proof (j_find en inp w V m mo J (MZeroC (ZAdd (ZMul (ZLit 4096) (ZV 377)) (ZLit 96)) 11571104)
                  ltac:(vm_compute; reflexivity)) as FZ96.
    pose proof (j_find en inp w V m mo J (MZeroC (ZAdd (ZMul (ZLit 512) (ZV 377)) (ZLit 2147450880)) 1446400)
                  ltac:(vm_compute; reflexivity)) as FSH.
    cbn [mfact_ok zv] in FZ0, FZ96, FSH.
    unfold AFake_iface.AFAKE. jconj.
    - exact j_afake_geom.
    - exact j_afake_cells.
    - exists (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (repeat (Z_to_bv 8 0) 64). rewrite j_fake_eq.
      apply (rw_cells_recast asegs m _ _ _ FZ0).
      + cbn; repeat split; first [exact I | reflexivity].
      + vm_compute. reflexivity.
      + vm_compute. reflexivity.
    - rewrite j_fake_eq. jsym1 en inp w V m mo J.
    - rewrite j_fake_eq. pose proof (rw_zeros_sub asegs m _ _ 0 1 FZ96 ltac:(lia) ltac:(lia) ltac:(lia)) as Z1.
      rewrite Z.add_0_r in Z1. apply (rw_cells_recast asegs m _ _ _ Z1).
      + cbn; repeat split; exact I.
      + vm_compute. reflexivity.
      + reflexivity.
    - rewrite j_fake_eq. unfold FsKit.dc_at. change (AFake_iface.FAKESZ - 4096) with 11567104.
      exists (zeros 11567104).
      pose proof (rw_zeros_sub asegs m _ _ 4000 11567104 FZ96 ltac:(lia) ltac:(lia) ltac:(lia)) as Z1.
      apply (rwc_at _ _ _ _ Z1). ring.
    - rewrite j_fake_eq. unfold FsKit.dc_at. change (shlen AFake_iface.FAKESZ) with 1446400.
      exists (zeros 1446400). apply (rwc_at _ _ _ _ FSH).
      unfold shad, ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
    -  
      intros c pos b Hc Hp Hm Hb. exfalso. apply Hb.
      unfold AFake_iface.fk_flag, AFake_iface.fk_flags in Hm. rewrite j_fake_eq in Hm.
      unfold AFake_iface.FK_NCLS in Hc. unfold AFake_iface.fk_nframes in Hp.
      assert (P1 : 1 <= 2 ^ (14 - c) <= 16384).
      { split.
        - pose proof (Z.pow_pos_nonneg 2 (14 - c) ltac:(lia) ltac:(lia)). lia.
        - change 16384 with (2 ^ 14). apply Z.pow_le_mono_r; lia. }
      assert (P2 : 2 ^ (15 - c) = 2 * 2 ^ (14 - c)).
      { replace (15 - c) with (Z.succ (14 - c)) by lia. apply Z.pow_succ_r. lia. }
      pose proof (zbyte m _ _ (4096 + (32768 - 2 ^ (15 - c)) + pos - 96) FZ96 ltac:(lia)) as Z0.
      replace (4096 * V 377%nat + 96 + (4096 + (32768 - 2 ^ (15 - c)) + pos - 96))
        with (4096 * V 377%nat + 4096 + (32768 - 2 ^ (15 - c)) + pos) in Z0 by ring.
      unfold mrd in Z0. rewrite Hm in Z0. injection Z0 as E. exact E.
    - intros c F n H. destruct H.
  Qed.
End JFAKE.
