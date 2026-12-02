(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.

Definition hkeyA (id k : Z) : Z := - (4 * id + k).
Definition zbytesA (l : list Z) : cell := CB (length l) (map (fun v => Z_to_bv 8 v) l).
Definition obuf_ptrA (HA : Z -> option Z) (key : Z) (o : option (list Z)) (p : Z) : Prop :=
  match o with None => p = 0 | Some _ => HA key = Some p end.
Definition obuf_cellsA (m : mem) (LA : list ablk3) (HA : Z -> option Z) (key : Z) (o : option (list Z)) : Prop :=
  match o with
  | None => True
  | Some l => exists p, HA key = Some p /\ LibRepA.in_lib_arenaA LA p (Z.of_nat (length l)) /\ rw_cells psegsAS m p [zbytesA l]
                      /\ 0 < p /\ p + Z.of_nat (length l) < 2^64 /\ Z.of_nat (length l) < 2^16
                      /\ Forall (fun v => 0 <= v < 256) l
  end.
Definition obuf_rangeA (HA : Z -> option Z) (key : Z) (o : option (list Z)) : list (Z * Z) :=
  match o, HA key with Some l, Some p => [(p, Z.of_nat (length l))] | _, _ => [] end.

Definition gzh_cellsA (m : mem) (HA : Z -> option Z) (id s : Z) (g : gz_header) : Prop :=
  0 < s /\ s mod 8 = 0 /\ s + 2^8 <= 2^64
  /\ exists ex nm cm : Z,
    obuf_ptrA HA (hkeyA id 1) (gzh_extra g) ex /\ obuf_ptrA HA (hkeyA id 2) (gzh_name g) nm
    /\ obuf_ptrA HA (hkeyA id 3) (gzh_comment g) cm
    /\ rw_cells psegsAS m (s + AddrAS.o_gz_header__text) [C4 (Z_to_bv 64 (gzh_text g))]
    /\ rw_cells psegsAS m (s + AddrAS.o_gz_header__time) [C8 (Z_to_bv 64 (gzh_time g))]
    /\ rw_cells psegsAS m (s + AddrAS.o_gz_header__xflags) [C4 (Z_to_bv 64 (gzh_xflags g))]
    /\ rw_cells psegsAS m (s + AddrAS.o_gz_header__os) [C4 (Z_to_bv 64 (gzh_os g))]
    /\ rw_cells psegsAS m (s + AddrAS.o_gz_header__extra) [C8 (Z_to_bv 64 ex)]
    /\ rw_cells psegsAS m (s + AddrAS.o_gz_header__extra_len) [C4 (Z_to_bv 64 (gzh_extra_len g))]
    /\ rw_cells psegsAS m (s + AddrAS.o_gz_header__extra_max) [C4 (Z_to_bv 64 (gzh_extra_max g))]
    /\ rw_cells psegsAS m (s + AddrAS.o_gz_header__name) [C8 (Z_to_bv 64 nm)]
    /\ rw_cells psegsAS m (s + AddrAS.o_gz_header__name_max) [C4 (Z_to_bv 64 (gzh_name_max g))]
    /\ rw_cells psegsAS m (s + AddrAS.o_gz_header__comment) [C8 (Z_to_bv 64 cm)]
    /\ rw_cells psegsAS m (s + AddrAS.o_gz_header__comm_max) [C4 (Z_to_bv 64 (gzh_comm_max g))]
    /\ rw_cells psegsAS m (s + AddrAS.o_gz_header__hcrc) [C4 (Z_to_bv 64 (gzh_hcrc g))]
    /\ rw_cells psegsAS m (s + AddrAS.o_gz_header__done) [C4 (Z_to_bv 64 (gzh_done g))]
    /\ 0 <= gzh_time g < 2^64 /\ 0 <= gzh_extra_len g < 2^32 /\ 0 <= gzh_extra_max g < 2^32
    /\ 0 <= gzh_name_max g < 2^32 /\ 0 <= gzh_comm_max g < 2^32
    /\ -2^31 <= gzh_text g < 2^31 /\ -2^31 <= gzh_xflags g < 2^31 /\ -2^31 <= gzh_os g < 2^31
    /\ -2^31 <= gzh_hcrc g < 2^31 /\ -2^31 <= gzh_done g < 2^31.

Definition head_repA (m : mem) (LA : list ablk3) (HA : Z -> option Z) (e : Z * gz_header) : Prop :=
  let '(id, g) := e in
  0 < id /\ (exists s, HA id = Some s /\ LibRepA.in_lib_arenaA LA s (Z.of_N SIZEOF_gz_header) /\ gzh_cellsA m HA id s g)
  /\ obuf_cellsA m LA HA (hkeyA id 1) (gzh_extra g) /\ obuf_cellsA m LA HA (hkeyA id 2) (gzh_name g)
  /\ obuf_cellsA m LA HA (hkeyA id 3) (gzh_comment g).
Definition head_rangesA (HA : Z -> option Z) (e : Z * gz_header) : list (Z * Z) :=
  let '(id, g) := e in
  (match HA id with Some s => [(s, Z.of_N SIZEOF_gz_header)] | None => [] end)
  ++ obuf_rangeA HA (hkeyA id 1) (gzh_extra g) ++ obuf_rangeA HA (hkeyA id 2) (gzh_name g)
  ++ obuf_rangeA HA (hkeyA id 3) (gzh_comment g).

Definition clearedA (o v : option (list Z)) : option (list Z) := match o with Some _ => None | None => v end.
Definition view_repA (m : mem) (LA : list ablk3) (HA : Z -> option Z) (t : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (e : Z * DslZlib.ibufs) : Prop :=
  let '(id, b) := e in
  let g := DslZlib.hd_lookup (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads t) id in
  obuf_cellsA m LA HA (hkeyA id 1) (clearedA (gzh_extra g) (DslZlib.ib_extra b))
  /\ obuf_cellsA m LA HA (hkeyA id 2) (clearedA (gzh_name g) (DslZlib.ib_name b))
  /\ obuf_cellsA m LA HA (hkeyA id 3) (clearedA (gzh_comment g) (DslZlib.ib_comm b)).
Definition view_rangesA (HA : Z -> option Z) (t : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (e : Z * DslZlib.ibufs) : list (Z * Z) :=
  let '(id, b) := e in
  let g := DslZlib.hd_lookup (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads t) id in
  obuf_rangeA HA (hkeyA id 1) (clearedA (gzh_extra g) (DslZlib.ib_extra b))
  ++ obuf_rangeA HA (hkeyA id 2) (clearedA (gzh_name g) (DslZlib.ib_name b))
  ++ obuf_rangeA HA (hkeyA id 3) (clearedA (gzh_comment g) (DslZlib.ib_comm b)).
Definition hviewA (t : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (id : Z) : DslZlib.ibufs :=
  DslZlib.ib_sync (DslZlib.ib_lookup (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ibufs t) id) (DslZlib.hd_lookup (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads t) id).

Definition sc_win_blkA (LA : list ablk3) : option ablk3 := nth_error LA (length LA - 4).
Definition win_bytesA (t : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) : list Z :=
  map (fun i => arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_win t) (Z.of_nat i)) (seq 0 (N.to_nat DslZlib.SC_WIN)).
Definition win_repA (m : mem) (t : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (LA : list ablk3) : Prop :=
  (4 <= length LA)%nat /\ exists b, sc_win_blkA LA = Some b /\ ArmStmtSA.ab3_size b = 16 + Z.of_N DslZlib.SC_WIN
    /\ rw_cells psegsAS m (ArmStmtSA.ab3_addr b + 16) [zbytesA (win_bytesA t)].

Definition ihdr_repA (m : mem) (t : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (HA : Z -> option Z) : Prop :=
  exists (h e n c emax nmax cmax : Z) (pad : list byte),
    rw_cells psegsAS m AddrAS.d_ihdr
      [C8 (Z_to_bv 64 h); C8 (Z_to_bv 64 e); C8 (Z_to_bv 64 n); C8 (Z_to_bv 64 c);
       C4 (Z_to_bv 64 emax); C4 (Z_to_bv 64 nmax); C4 (Z_to_bv 64 cmax); CB 4 pad]
    /\ length pad = 4%nat
    /\ (if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ihdr t =? 0 then h = 0
        else let id := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ihdr t in
             let g := DslZlib.hd_lookup (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads t) id in
             let v := hviewA t id in
             In id (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads t)) /\ HA id = Some h
             /\ obuf_ptrA HA (hkeyA id 1) (DslZlib.ib_extra v) e /\ obuf_ptrA HA (hkeyA id 2) (DslZlib.ib_name v) n
             /\ obuf_ptrA HA (hkeyA id 3) (DslZlib.ib_comm v) c
             /\ emax = gzh_extra_max g /\ nmax = gzh_name_max g /\ cmax = gzh_comm_max g
             /\ (forall l, DslZlib.ib_extra v = Some l -> Z.of_nat (length l) = emax)
             /\ (forall l, DslZlib.ib_name v = Some l -> Z.of_nat (length l) = nmax)
             /\ (forall l, DslZlib.ib_comm v = Some l -> Z.of_nat (length l) = cmax)).

Definition trep_rangesA (t : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (LA : list ablk3) (HA : Z -> option Z) : list (Z * Z) :=
  (match sc_win_blkA LA with Some b => [(ArmStmtSA.ab3_addr b + 16, Z.of_N DslZlib.SC_WIN)] | None => [] end)
  ++ flat_map (view_rangesA HA t) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ibufs t)
  ++ flat_map (head_rangesA HA) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads t).
Definition ranges_apartA (rs : list (Z * Z)) : Prop :=
  forall i j a b, i <> j -> nth_error rs i = Some a -> nth_error rs j = Some b ->
    fst a + snd a <= fst b \/ fst b + snd b <= fst a.
Definition tfpA (t : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (LA : list ablk3) (HA : Z -> option Z) (x : Z) : Prop :=
  LibRepA.ihdr_rangeA x \/ exists r, In r (trep_rangesA t LA HA) /\ fst r <= x < fst r + snd r.

Definition trepA (m : mem) (t : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt) (LA : list ablk3) (HA : Z -> option Z) : Prop :=
  ihdr_repA m t HA /\ win_repA m t LA
  /\ Forall (head_repA m LA HA) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads t) /\ NoDup (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads t))
  /\ (forall id b, In (id, b) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ibufs t) -> 0 < id)
  /\ ranges_apartA (trep_rangesA t LA HA)
  /\ (forall id b, In (id, b) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ibufs t) ->
        let g := DslZlib.hd_lookup (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_heads t) id in
        (forall l, gzh_extra g = Some l -> DslZlib.ib_extra b = Some l)
        /\ (forall l, gzh_name g = Some l -> DslZlib.ib_name b = Some l)
        /\ (forall l, gzh_comment g = Some l -> DslZlib.ib_comm b = Some l))
  /\ Forall (view_repA m LA HA t) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ibufs t) /\ NoDup (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_ibufs t)).
