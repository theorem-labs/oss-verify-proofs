(*         (the RDI API posts, third seat;           item 1): dsk_rdi does not read the stream. DI reads it only through
   zin (the input erased to arr0), dwf / HWI / the header normalization / LZ0s not at all, and r_dadler2 reads the
   z_stream argument, not the state's cstrm. So a call that only installs its own cstrm (deflateParams' paths that
   return the call's stream) keeps dsk_rdi. Model-level, image free; U and P share it. Every record is rebuilt field by
   field after the state is destructed (no context search, no cbn over the record). *)
From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require RefDeflateRel DeflateInv DeflateInvKeep DeflateDeqLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU.
Local Open Scope Z_scope.

Lemma dcfg_set_strm_r : forall s c, DeflateInv.dcfg s -> DeflateInv.dcfg (set_strm s c).
Proof.
  intros s c C. destruct s.
  destruct C as [c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27].
  eapply DeflateInv.MkDCFG;
    [ exact c1 | exact c2 | exact c3 | exact c4 | exact c5 | exact c6 | exact c7 | exact c8 | exact c9 | exact c10
    | exact c11 | exact c12 | exact c13 | exact c14 | exact c15 | exact c16 | exact c17 | exact c18 | exact c19
    | exact c20 | exact c21 | exact c22 | exact c23 | exact c24 | exact c25 | exact c26 | exact c27 ].
Qed.

(* zin (set_strm s c) and zin s differ only in their cstrm's fields other than the (erased) input *)
Lemma dinv_zin_set_strm : forall s c, DeflateInv.dinv (DeflateInv.zin s) -> DeflateInv.dinv (DeflateInv.zin (set_strm s c)).
Proof.
  intros s c I. destruct s.
  destruct I as [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27
                 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41].
  eapply (DeflateInv.MkDINV 3 0 true);
    [ destruct H1 as [k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13];
      eapply DeflateInvKeep.CTY;
        [ exact k1 | exact k2 | exact k3 | exact k4 | exact k5 | exact k6 | exact k7 | exact k8 | exact k9
        | exact k10 | exact k11 | exact k12 | exact k13 ]
    | exact H2 | exact H3 | exact H4 | exact H5 | exact H6 | exact H7 | exact H8 | exact H9 | exact H10 | exact H11
    | exact H12 | exact H13 | exact H14 | exact H15 | exact H16 | exact H17 | exact H18 | exact H19 | exact H20
    | exact H21
    | destruct H22 as (syms & DS & COV); exists syms; split; [| exact COV];
      destruct DS as [SYN SYV SYD SYB SYL SYDD SYBB SYO SYS]; eapply (DeflateInv.MkDSYMS syms);
        [ exact SYN | exact SYV | exact SYD | exact SYB | exact SYL | exact SYDD | exact SYBB | exact SYO | exact SYS ]
    | exact H23 | exact H24 | exact H25 | exact H26 | exact H27 | exact H28 | exact H29 | exact H30 | exact H31
    | exact H32 | exact H33 | exact H34 | exact H35 | exact H36 | exact H37 | exact H38 | exact H39 | exact H40
    | exact H41 ].
Qed.

Lemma DI_set_strm : forall s c, DeflateInv.DI s -> DeflateInv.DI (set_strm s c).
Proof.
  intros s c [C I]. split; [exact (dcfg_set_strm_r s c C) | exact (dinv_zin_set_strm s c I)].
Qed.

Lemma dwf_set_strm : forall s c, RefDeflateRel.dwf s -> RefDeflateRel.dwf (set_strm s c).
Proof.
  intros s c W. destruct s.
  destruct W as [f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 f29
                 f30 f31 f32 f33 f34 f35 f36 f37].
  eapply RefDeflateRel.DWF;
    [ exact f1 | exact f2 | exact f3 | exact f4 | exact f5 | exact f6 | exact f7 | exact f8 | exact f9 | exact f10
    | exact f11 | exact f12 | exact f13 | exact f14 | exact f15 | exact f16 | exact f17 | exact f18 | exact f19
    | exact f20 | exact f21 | exact f22 | exact f23 | exact f24 | exact f25 | exact f26 | exact f27 | exact f28 | exact f29
    | exact f30 | exact f31 | exact f32 | exact f33 | exact f34 | exact f35 | exact f36 | exact f37 ].
Qed.

(* the header normalization commutes with installing a cstrm *)
Lemma r_hn_set_strm : forall s c, ZdRdiDefU.r_hn (set_strm s c) = set_strm (ZdRdiDefU.r_hn s) c.
Proof.
  intros s c.
  assert (E : ZdRdiDefU.r_hz (set_strm s c) = ZdRdiDefU.r_hz s) by (destruct s; reflexivity).
  unfold ZdRdiDefU.r_hn. rewrite E. destruct (ZdRdiDefU.r_hz s); destruct s; reflexivity.
Qed.

Theorem rdi_set_strm : forall ds z c, ZdRdiDefU.dsk_rdi ds z -> ZdRdiDefU.dsk_rdi (set_strm ds c) z.
Proof.
  intros ds z c (DW & D0 & DG & HW & AD & LZ).
  assert (EG : ds_gzhead (set_strm ds c) = ds_gzhead ds) by (destruct ds; reflexivity).
  unfold ZdRdiDefU.dsk_rdi. rewrite EG.
  split; [intros G; exact (dwf_set_strm ds c (DW G))|].
  split; [intros G; exact (DI_set_strm ds c (D0 G))|].
  split.
  { intros G. destruct (DG G) as ((D & RB) & ST & WR).
    split; [split; [rewrite r_hn_set_strm; exact (DI_set_strm _ c D) | destruct ds; exact RB]|].
    destruct ds. split; [exact ST | exact WR]. }
  destruct ds. split; [exact HW|]. split; [exact AD | exact LZ].
Qed.
